module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola D'Aquino, Angus Macintyre,
   "Commutative unital rings elementarily equivalent to prescribed product rings",
   arXiv:2307.10465, https://arxiv.org/abs/2307.10465, DOI:
   https://doi.org/10.4064/fm232-8-2023. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10465.BooleanValues
public import Papers.arxiv_2307_10465.ResidueRing
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# $\Delta_0$-Relativization and Feferman–Vaught Axioms 2–5 for `M / nM`

This module formalizes the uniform $\Delta_0$ relativization of first-order ring formulas to the
residue rings `PAQuotRing M q`, verifies Feferman–Vaught Axioms 2, 3, 4, and 5 for `PAQuotRing M n`
(`n ≠ 0`) using definable Chinese Remainder Theorem (`crt_maxPrimePowers`), bundles all five axioms
in `satisfiesFefermanVaughtAxioms_paQuotRing`, and constructs the canonical product stalk ring
isomorphism `prodStalkEquivProdMaxPrimePowers` from D'Aquino–Macintyre
(*Commutative unital rings elementarily equivalent to prescribed product rings*,
`arXiv:2307.10465`, Section 3).

All proofs use only standard Lean axioms.
-/

public section

open scoped FirstOrder Papers.arxiv_2307_10465

namespace Papers.arxiv_2307_10465

open FirstOrder (Language)
open FirstOrder.Language (BoundedFormula Formula Term)
open FirstOrder.Arithmetic

/-! ### 1. Uniform $\Delta_0$ Relativization of `Language.ring` Formulas to `PAQuotRing M q` -/

section Delta0Relativization

private lemma isOrderDelta0_term_le {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.arithmetic.Term (α ⊕ Fin n)) : (t₁.le t₂).IsOrderDelta0 :=
  BoundedFormula.IsOrderDelta0.of_isAtomic (BoundedFormula.IsAtomic.rel _ _)

private lemma isOrderDelta0_term_lt {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.arithmetic.Term (α ⊕ Fin n)) : (t₁.lt t₂).IsOrderDelta0 :=
  (isOrderDelta0_term_le t₁ t₂).inf (isOrderDelta0_term_le t₂ t₁).not

/-- $\Delta_0$-form of strict bounded universal quantification `∀ x < t, φ(x)` built from
`bdAllLe`. -/
private def delta0AllLt {α : Type*} {n : ℕ} (t : Language.arithmetic.Term (α ⊕ Fin n))
    (φ : Language.arithmetic.BoundedFormula α (n + 1)) :
    Language.arithmetic.BoundedFormula α n :=
  BoundedFormula.bdAllLe t
    (((Term.var (Sum.inr (Fin.last n))).lt (t.relabel (Sum.map id Fin.castSucc))) ⟹ φ)

/-- $\Delta_0$-form of strict bounded existential quantification `∃ x < t, φ(x)` built from
`bdExLe`. -/
private def delta0ExLt {α : Type*} {n : ℕ} (t : Language.arithmetic.Term (α ⊕ Fin n))
    (φ : Language.arithmetic.BoundedFormula α (n + 1)) :
    Language.arithmetic.BoundedFormula α n :=
  BoundedFormula.bdExLe t
    (((Term.var (Sum.inr (Fin.last n))).lt (t.relabel (Sum.map id Fin.castSucc))) ⊓ φ)

private lemma isOrderDelta0_delta0AllLt {α : Type*} {n : ℕ}
    (t : Language.arithmetic.Term (α ⊕ Fin n)) {φ : Language.arithmetic.BoundedFormula α (n + 1)}
    (hφ : φ.IsOrderDelta0) : (delta0AllLt t φ).IsOrderDelta0 :=
  BoundedFormula.IsOrderDelta0.bdAllLe t ((isOrderDelta0_term_lt _ _).imp hφ)

private lemma isOrderDelta0_delta0ExLt {α : Type*} {n : ℕ}
    (t : Language.arithmetic.Term (α ⊕ Fin n)) {φ : Language.arithmetic.BoundedFormula α (n + 1)}
    (hφ : φ.IsOrderDelta0) : (delta0ExLt t φ).IsOrderDelta0 :=
  BoundedFormula.IsOrderDelta0.bdExLe t ((isOrderDelta0_term_lt _ _).inf hφ)

private lemma sumElim_snoc_comp_castSucc {α M : Type*} {n : ℕ}
    (v : α → M) (xs : Fin n → M) (x : M) :
    Sum.elim v (Fin.snoc xs x) ∘ Sum.map id Fin.castSucc = Sum.elim v xs :=
  funext fun | .inl _ => rfl | .inr i => @Fin.snoc_castSucc n (fun _ ↦ M) x xs i

private lemma realize_relabel_castSucc {α M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {n : ℕ} (t : Language.arithmetic.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) (x : M) :
    (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs x)) =
      t.realize (Sum.elim v xs) := by
  rw [Term.realize_relabel, sumElim_snoc_comp_castSucc]

private lemma realize_delta0AllLt {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {α : Type*} {n : ℕ}
    (t : Language.arithmetic.Term (α ⊕ Fin n)) (φ : Language.arithmetic.BoundedFormula α (n + 1))
    (v : α → M) (xs : Fin n → M) :
    (delta0AllLt t φ).Realize v xs ↔
      ∀ x < t.realize (Sum.elim v xs), φ.Realize v (Fin.snoc xs x) := by
  simp only [delta0AllLt, BoundedFormula.realize_bdAllLe, BoundedFormula.realize_imp,
    Term.realize_lt, Term.realize_var, Sum.elim_inr, Fin.snoc_last, realize_relabel_castSucc]
  exact ⟨fun h x hx ↦ h x hx.le hx, fun h x _ hx ↦ h x hx⟩

private lemma realize_delta0ExLt {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {α : Type*} {n : ℕ}
    (t : Language.arithmetic.Term (α ⊕ Fin n)) (φ : Language.arithmetic.BoundedFormula α (n + 1))
    (v : α → M) (xs : Fin n → M) :
    (delta0ExLt t φ).Realize v xs ↔
      ∃ x < t.realize (Sum.elim v xs), φ.Realize v (Fin.snoc xs x) := by
  simp only [delta0ExLt, BoundedFormula.realize_bdExLe, BoundedFormula.realize_inf,
    Term.realize_lt, Term.realize_var, Sum.elim_inr, Fin.snoc_last, realize_relabel_castSucc]
  exact ⟨fun ⟨x, _, hlt, hφ⟩ ↦ ⟨x, hlt, hφ⟩, fun ⟨x, hlt, hφ⟩ ↦ ⟨x, hlt.le, hlt, hφ⟩⟩

/-- $\Delta_0$-formula expressing `paMod x q = y` (valid whenever `q ≠ 0`). -/
private def paModEqF {α : Type*} {n : ℕ}
    (x q y : Language.arithmetic.Term (α ⊕ Fin n)) : Language.arithmetic.BoundedFormula α n :=
  let lift : Language.arithmetic.Term (α ⊕ Fin n) → Language.arithmetic.Term (α ⊕ Fin (n + 1)) :=
    Term.relabel (Sum.map id Fin.castSucc)
  y.lt q ⊓ BoundedFormula.bdExLe x
    ((Term.var (.inr (Fin.last n)) * lift q + lift y) =' lift x)

private lemma isOrderDelta0_paModEqF {α : Type*} {n : ℕ}
    (x q y : Language.arithmetic.Term (α ⊕ Fin n)) : (paModEqF x q y).IsOrderDelta0 :=
  (isOrderDelta0_term_lt y q).inf
    (BoundedFormula.IsOrderDelta0.bdExLe x
      (BoundedFormula.IsOrderDelta0.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)))

private lemma realize_paModEqF {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory]
    {α : Type*} {n : ℕ} (x q y : Language.arithmetic.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) (hq : q.realize (Sum.elim v xs) ≠ 0) :
    (paModEqF x q y).Realize v xs ↔
      paMod (x.realize (Sum.elim v xs)) (q.realize (Sum.elim v xs)) =
        y.realize (Sum.elim v xs) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simp only [paModEqF, BoundedFormula.realize_inf, Term.realize_lt, BoundedFormula.realize_bdExLe,
    BoundedFormula.realize_bdEqual, realize_add, realize_mul, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, realize_relabel_castSucc]
  set xV := x.realize (Sum.elim v xs)
  set qV := q.realize (Sum.elim v xs)
  set yV := y.realize (Sum.elim v xs)
  constructor
  · rintro ⟨hyq, d, _, hd⟩
    exact (paDiv_mod_unique (q := d) (r := yV) (by rw [mul_comm, hd]) hyq).2
  · intro hy
    rw [← hy]
    refine ⟨paMod_lt xV hq, paDiv xV qV, ?_, by rw [mul_comm]; exact paDiv_add_paMod xV hq⟩
    have hq1 : (1 : M) ≤ qV := pa_one_le_of_pos (pa_pos_of_ne_zero hq)
    calc paDiv xV qV = paDiv xV qV * 1 := (mul_one _).symm
      _ ≤ paDiv xV qV * qV := mul_le_mul_of_nonneg_left hq1 zero_le
      _ = qV * paDiv xV qV := mul_comm _ _
      _ ≤ qV * paDiv xV qV + paMod xV qV := le_self_add
      _ = xV := paDiv_add_paMod xV hq

/-- The distinguished free variable `Fin.last k` holding the modulus `q`. -/
private def qTerm {k m : ℕ} : Language.arithmetic.Term (Fin (k + 1) ⊕ Fin m) :=
  Term.var (.inl (Fin.last k))

/-- Uniform $\Delta_0$ evaluation formula for a `Language.ring` term modulo `qTerm`:
`termModFormula t env y` asserts that `y` is the canonical representative `< q` of `t` evaluated
at `paQuotMk q ∘ env` in `PAQuotRing M q`. -/
private def termModFormula {α : Type*} {k : ℕ} :
    Language.ring.Term α →
    ∀ {n : ℕ}, (α → Language.arithmetic.Term (Fin (k + 1) ⊕ Fin n)) →
    Language.arithmetic.Term (Fin (k + 1) ⊕ Fin n) →
    Language.arithmetic.BoundedFormula (Fin (k + 1)) n
  | .var a, _, env, y => paModEqF (env a) qTerm y
  | .func f ts, n, env, y =>
      match f with
      | .zero => (y =' 0) ⊓ Term.lt 0 qTerm
      | .one => paModEqF 1 qTerm y
      | .add =>
          let env₁ := fun a ↦ (env a).relabel (Sum.map id Fin.castSucc)
          let env₂ := fun a ↦ (env₁ a).relabel (Sum.map id Fin.castSucc)
          let y₂ := (y.relabel (Sum.map id Fin.castSucc)).relabel (Sum.map id Fin.castSucc)
          delta0ExLt qTerm <|
            termModFormula (ts 0) env₁ (.var (.inr (Fin.last n))) ⊓
              delta0ExLt qTerm (
                termModFormula (ts 1) env₂ (.var (.inr (Fin.last (n + 1)))) ⊓
                  paModEqF
                    (.var (.inr (Fin.castSucc (Fin.last n))) + .var (.inr (Fin.last (n + 1))))
                    qTerm y₂)
      | .mul =>
          let env₁ := fun a ↦ (env a).relabel (Sum.map id Fin.castSucc)
          let env₂ := fun a ↦ (env₁ a).relabel (Sum.map id Fin.castSucc)
          let y₂ := (y.relabel (Sum.map id Fin.castSucc)).relabel (Sum.map id Fin.castSucc)
          delta0ExLt qTerm <|
            termModFormula (ts 0) env₁ (.var (.inr (Fin.last n))) ⊓
              delta0ExLt qTerm (
                termModFormula (ts 1) env₂ (.var (.inr (Fin.last (n + 1)))) ⊓
                  paModEqF
                    (.var (.inr (Fin.castSucc (Fin.last n))) * .var (.inr (Fin.last (n + 1))))
                    qTerm y₂)
      | .neg =>
          let env₁ := fun a ↦ (env a).relabel (Sum.map id Fin.castSucc)
          let y₁ := y.relabel (Sum.map id Fin.castSucc)
          let v₁ : Language.arithmetic.Term (Fin (k + 1) ⊕ Fin (n + 1)) :=
            .var (.inr (Fin.last n))
          delta0ExLt qTerm <|
            termModFormula (ts 0) env₁ v₁ ⊓
              y₁.lt qTerm ⊓
              (((v₁ =' 0) ⊓ (y₁ =' 0)) ⊔ (Term.lt 0 v₁ ⊓ ((v₁ + y₁) =' qTerm)))

private lemma isOrderDelta0_termModFormula {α : Type*} {k : ℕ} (t : Language.ring.Term α) :
    ∀ {n : ℕ} (env : α → Language.arithmetic.Term (Fin (k + 1) ⊕ Fin n))
      (y : Language.arithmetic.Term (Fin (k + 1) ⊕ Fin n)),
      (termModFormula t env y).IsOrderDelta0 := by
  induction t with
  | var a =>
      intro n env y
      exact isOrderDelta0_paModEqF (env a) qTerm y
  | func f ts ih =>
      intro n env y
      cases f with
      | zero =>
          exact (BoundedFormula.IsOrderDelta0.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)).inf
            (isOrderDelta0_term_lt 0 qTerm)
      | one =>
          exact isOrderDelta0_paModEqF 1 qTerm y
      | add =>
          exact isOrderDelta0_delta0ExLt qTerm <|
            (ih 0 _ _).inf <|
              isOrderDelta0_delta0ExLt qTerm <|
                (ih 1 _ _).inf (isOrderDelta0_paModEqF _ _ _)
      | mul =>
          exact isOrderDelta0_delta0ExLt qTerm <|
            (ih 0 _ _).inf <|
              isOrderDelta0_delta0ExLt qTerm <|
                (ih 1 _ _).inf (isOrderDelta0_paModEqF _ _ _)
      | neg =>
          exact isOrderDelta0_delta0ExLt qTerm <|
            ((ih 0 _ _).inf (isOrderDelta0_term_lt _ _)).inf <|
              ((BoundedFormula.IsOrderDelta0.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)).inf
                (BoundedFormula.IsOrderDelta0.of_isAtomic (BoundedFormula.IsAtomic.equal _ _))).sup
                ((isOrderDelta0_term_lt _ _).inf
                  (BoundedFormula.IsOrderDelta0.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)))

private lemma neg_rep_iff {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ FirstOrder.Arithmetic.peanoTheory] {q r y : M} (hq : q ≠ 0) (hr : r < q) :
    (y < q ∧ ((r = 0 ∧ y = 0) ∨ (0 < r ∧ r + y = q))) ↔ y = paMod (paSub q r) q := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hq0 : (0 : M) < q := pa_pos_of_ne_zero hq
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [paSub_zero, paMod_self, lt_irrefl, false_and, or_false, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hq0, h⟩⟩
  · have hr_pos : (0 : M) < r := pa_pos_of_ne_zero hr0
    have hsub_lt : paSub q r < q := by
      have hadd := add_paSub_cancel hr.le
      calc paSub q r = paSub q r + 0 := (add_zero _).symm
        _ < paSub q r + r := add_lt_add_right hr_pos _
        _ = q := hadd
    rw [paMod_eq_self_of_lt hsub_lt]
    simp only [hr0, false_and, hr_pos, true_and, false_or]
    exact ⟨fun ⟨_, hadd⟩ ↦ (paSub_eq_of_eq_add hadd.symm).symm,
      fun h ↦ ⟨h ▸ hsub_lt, h ▸ paSub_add_cancel hr.le⟩⟩

private lemma realize_termModFormula {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory]
    {α : Type*} {k : ℕ} (t : Language.ring.Term α) {q : M} (hq : q ≠ 0) (a : Fin k → M) :
    ∀ {n : ℕ} (env : α → Language.arithmetic.Term (Fin (k + 1) ⊕ Fin n))
      (y : Language.arithmetic.Term (Fin (k + 1) ⊕ Fin n)) (xs : Fin n → M),
      (termModFormula t env y).Realize (Fin.snoc a q) xs ↔
        y.realize (Sum.elim (Fin.snoc a q) xs) =
          paQuotRep hq
            (t.realize (fun x ↦ paQuotMk q ((env x).realize (Sum.elim (Fin.snoc a q) xs)))) := by
  induction t with
  | var x =>
      intro n env y xs
      have hqTerm : (qTerm (k := k) (m := n)).realize (Sum.elim (Fin.snoc a q) xs) = q := by
        simp [qTerm]
      rw [termModFormula, realize_paModEqF _ _ _ _ _ (hqTerm.symm ▸ hq), hqTerm,
        Term.realize_var, paQuotRep_paQuotMk hq, eq_comm]
  | func f ts ih =>
      intro n env y xs
      have hqTerm : ∀ {m : ℕ} (ys : Fin m → M),
          (qTerm (k := k) (m := m)).realize (Sum.elim (Fin.snoc a q) ys) = q :=
        fun _ ↦ by simp [qTerm]
      set w : α → PAQuotRing M q :=
        fun x ↦ paQuotMk q ((env x).realize (Sum.elim (Fin.snoc a q) xs))
      cases f with
      | zero =>
          simp only [termModFormula, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
            Term.realize_lt, realize_zero, hqTerm, pa_pos_of_ne_zero hq, and_true]
          have hval : (Term.func (L := Language.ring) FirstOrder.Ring.zeroFunc ts).realize w =
              0 := by
            rw [Term.realize_func, FirstOrder.Ring.CompatibleRing.funMap_zero]
          change y.realize (Sum.elim (Fin.snoc a q) xs) = 0 ↔
            y.realize (Sum.elim (Fin.snoc a q) xs) =
              paQuotRep hq ((Term.func (L := Language.ring) FirstOrder.Ring.zeroFunc ts).realize w)
          rw [hval, paQuotRep_zero hq]
      | one =>
          rw [termModFormula, realize_paModEqF _ _ _ _ _ ((hqTerm xs).symm ▸ hq), hqTerm,
            realize_one]
          have hval : (Term.func (L := Language.ring) FirstOrder.Ring.oneFunc ts).realize w =
              1 := by
            rw [Term.realize_func, FirstOrder.Ring.CompatibleRing.funMap_one]
          change paMod 1 q = y.realize (Sum.elim (Fin.snoc a q) xs) ↔
            y.realize (Sum.elim (Fin.snoc a q) xs) =
              paQuotRep hq ((Term.func (L := Language.ring) FirstOrder.Ring.oneFunc ts).realize w)
          rw [hval, paQuotRep_one hq, eq_comm]
      | add =>
          simp only [termModFormula, realize_delta0ExLt, BoundedFormula.realize_inf, hqTerm,
            ih 0, ih 1, Term.realize_var, Sum.elim_inr, Fin.snoc_last, realize_relabel_castSucc]
          have hmod_step : ∀ (y₁ y₂ : M),
              (paModEqF
                (.var (.inr (Fin.castSucc (Fin.last n))) + .var (.inr (Fin.last (n + 1))))
                qTerm
                ((y.relabel (Sum.map id Fin.castSucc)).relabel (Sum.map id Fin.castSucc))).Realize
                  (Fin.snoc a q) (Fin.snoc (Fin.snoc xs y₁) y₂) ↔
                paMod (y₁ + y₂) q = y.realize (Sum.elim (Fin.snoc a q) xs) := fun y₁ y₂ ↦ by
            rw [realize_paModEqF _ _ _ _ _ ((hqTerm _).symm ▸ hq)]
            simp only [realize_add, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
              Fin.snoc_last, hqTerm, realize_relabel_castSucc]
          simp only [hmod_step]
          have hval : (Term.func (L := Language.ring) FirstOrder.Ring.addFunc ts).realize w =
              (ts 0).realize w + (ts 1).realize w := by
            rw [Term.realize_func, FirstOrder.Ring.CompatibleRing.funMap_add]
          change (∃ y₁ < q, y₁ = paQuotRep hq ((ts 0).realize w) ∧
              ∃ y₂ < q, y₂ = paQuotRep hq ((ts 1).realize w) ∧
                paMod (y₁ + y₂) q = y.realize (Sum.elim (Fin.snoc a q) xs)) ↔
            y.realize (Sum.elim (Fin.snoc a q) xs) =
              paQuotRep hq ((Term.func (L := Language.ring) FirstOrder.Ring.addFunc ts).realize w)
          rw [hval, paQuotRep_add hq]
          constructor
          · rintro ⟨y₁, _, rfl, y₂, _, rfl, heq⟩
            exact heq.symm
          · intro heq
            exact ⟨paQuotRep hq ((ts 0).realize w), paQuotRep_lt hq _, rfl,
              paQuotRep hq ((ts 1).realize w), paQuotRep_lt hq _, rfl, heq.symm⟩
      | mul =>
          simp only [termModFormula, realize_delta0ExLt, BoundedFormula.realize_inf, hqTerm,
            ih 0, ih 1, Term.realize_var, Sum.elim_inr, Fin.snoc_last, realize_relabel_castSucc]
          have hmod_step : ∀ (y₁ y₂ : M),
              (paModEqF
                (.var (.inr (Fin.castSucc (Fin.last n))) * .var (.inr (Fin.last (n + 1))))
                qTerm
                ((y.relabel (Sum.map id Fin.castSucc)).relabel (Sum.map id Fin.castSucc))).Realize
                  (Fin.snoc a q) (Fin.snoc (Fin.snoc xs y₁) y₂) ↔
                paMod (y₁ * y₂) q = y.realize (Sum.elim (Fin.snoc a q) xs) := fun y₁ y₂ ↦ by
            rw [realize_paModEqF _ _ _ _ _ ((hqTerm _).symm ▸ hq)]
            simp only [realize_mul, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
              Fin.snoc_last, hqTerm, realize_relabel_castSucc]
          simp only [hmod_step]
          have hval : (Term.func (L := Language.ring) FirstOrder.Ring.mulFunc ts).realize w =
              (ts 0).realize w * (ts 1).realize w := by
            rw [Term.realize_func, FirstOrder.Ring.CompatibleRing.funMap_mul]
          change (∃ y₁ < q, y₁ = paQuotRep hq ((ts 0).realize w) ∧
              ∃ y₂ < q, y₂ = paQuotRep hq ((ts 1).realize w) ∧
                paMod (y₁ * y₂) q = y.realize (Sum.elim (Fin.snoc a q) xs)) ↔
            y.realize (Sum.elim (Fin.snoc a q) xs) =
              paQuotRep hq ((Term.func (L := Language.ring) FirstOrder.Ring.mulFunc ts).realize w)
          rw [hval, paQuotRep_mul hq]
          constructor
          · rintro ⟨y₁, _, rfl, y₂, _, rfl, heq⟩
            exact heq.symm
          · intro heq
            exact ⟨paQuotRep hq ((ts 0).realize w), paQuotRep_lt hq _, rfl,
              paQuotRep hq ((ts 1).realize w), paQuotRep_lt hq _, rfl, heq.symm⟩
      | neg =>
          simp only [termModFormula, realize_delta0ExLt, BoundedFormula.realize_inf,
            BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Term.realize_lt,
            realize_zero, realize_add, hqTerm, ih 0, Term.realize_var, Sum.elim_inr,
            Fin.snoc_last, realize_relabel_castSucc]
          have hval : (Term.func (L := Language.ring) FirstOrder.Ring.negFunc ts).realize w =
              -((ts 0).realize w) := by
            rw [Term.realize_func, FirstOrder.Ring.CompatibleRing.funMap_neg]
          change (∃ y₁ < q,
              (y₁ = paQuotRep hq ((ts 0).realize w) ∧ y.realize (Sum.elim (Fin.snoc a q) xs) < q) ∧
                ((y₁ = 0 ∧ y.realize (Sum.elim (Fin.snoc a q) xs) = 0) ∨
                  0 < y₁ ∧ y₁ + y.realize (Sum.elim (Fin.snoc a q) xs) = q)) ↔
            y.realize (Sum.elim (Fin.snoc a q) xs) =
              paQuotRep hq ((Term.func (L := Language.ring) FirstOrder.Ring.negFunc ts).realize w)
          rw [hval, paQuotRep_neg hq]
          constructor
          · rintro ⟨y₁, hy₁q, ⟨rfl, hyq⟩, hcase⟩
            exact (neg_rep_iff hq hy₁q).mp ⟨hyq, hcase⟩
          · intro hy
            have ⟨hyq, hcase⟩ := (neg_rep_iff hq (paQuotRep_lt hq ((ts 0).realize w))).mpr hy
            exact ⟨paQuotRep hq ((ts 0).realize w), paQuotRep_lt hq _, ⟨rfl, hyq⟩, hcase⟩

/-- Standard variable translation mapping `Fin k ⊕ Fin m` into `Fin (k + 1) ⊕ Fin m` while reserving
`Fin.last k` for the modulus `q`. -/
private def stdModEnv {k m : ℕ} : Fin k ⊕ Fin m → Language.arithmetic.Term (Fin (k + 1) ⊕ Fin m)
  | .inl i => .var (.inl (Fin.castSucc i))
  | .inr j => .var (.inr j)

/-- Uniform $\Delta_0$ translation of any bounded `Language.ring` formula to `Language.arithmetic`,
relativized to `PAQuotRing M q` where `q` is passed in the last free variable `Fin.last k`. -/
private def modBoundedFormula {k : ℕ} :
    ∀ {m : ℕ}, Language.ring.BoundedFormula (Fin k) m →
      Language.arithmetic.BoundedFormula (Fin (k + 1)) m
  | _, .falsum => ⊥
  | m, .equal t₁ t₂ =>
      let env₁ := fun x ↦ (stdModEnv (k := k) (m := m) x).relabel (Sum.map id Fin.castSucc)
      delta0ExLt qTerm
        (termModFormula t₁ env₁ (.var (.inr (Fin.last m))) ⊓
          termModFormula t₂ env₁ (.var (.inr (Fin.last m))))
  | _, .rel r _ => r.elim
  | _, .imp φ₁ φ₂ => modBoundedFormula φ₁ ⟹ modBoundedFormula φ₂
  | _, .all φ => delta0AllLt qTerm (modBoundedFormula φ)

private lemma modBoundedFormula_isOrderDelta0 {k : ℕ} :
    ∀ {m : ℕ} (φ : Language.ring.BoundedFormula (Fin k) m),
      (modBoundedFormula φ).IsOrderDelta0
  | _, .falsum => BoundedFormula.IsOrderDelta0.falsum
  | _, .equal t₁ t₂ =>
      isOrderDelta0_delta0ExLt qTerm
        ((isOrderDelta0_termModFormula t₁ _ _).inf (isOrderDelta0_termModFormula t₂ _ _))
  | _, .rel r _ => r.elim
  | _, .imp φ₁ φ₂ =>
      (modBoundedFormula_isOrderDelta0 φ₁).imp (modBoundedFormula_isOrderDelta0 φ₂)
  | _, .all φ =>
      isOrderDelta0_delta0AllLt qTerm (modBoundedFormula_isOrderDelta0 φ)

private lemma realize_modBoundedFormula {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory]
    {k : ℕ} {q : M} (hq : q ≠ 0) (a : Fin k → M) :
    ∀ {m : ℕ} (φ : Language.ring.BoundedFormula (Fin k) m) (xs : Fin m → M),
      (modBoundedFormula φ).Realize (Fin.snoc a q) xs ↔
        φ.Realize (fun i ↦ paQuotMk q (a i)) (fun j ↦ paQuotMk q (xs j))
  | _, .falsum, _ => by simp [modBoundedFormula, BoundedFormula.Realize]
  | m, .equal t₁ t₂, xs => by
      have hqTerm : (qTerm (k := k) (m := m)).realize (Sum.elim (Fin.snoc a q) xs) = q := by
        simp [qTerm]
      have henv : ∀ y : M,
          (fun x : Fin k ⊕ Fin m ↦
            paQuotMk q (((stdModEnv (k := k) (m := m) x).relabel
              (Sum.map id Fin.castSucc)).realize (Sum.elim (Fin.snoc a q) (Fin.snoc xs y)))) =
            Sum.elim (fun i ↦ paQuotMk q (a i)) (fun j ↦ paQuotMk q (xs j)) := fun y ↦ by
        funext x
        cases x with
        | inl i => simp [stdModEnv]
        | inr j => simp [stdModEnv]
      simp only [modBoundedFormula, realize_delta0ExLt, BoundedFormula.realize_inf, hqTerm,
        realize_termModFormula _ hq, Term.realize_var, Sum.elim_inr, Fin.snoc_last, henv]
      change (∃ x < q,
          x = paQuotRep hq (t₁.realize (Sum.elim (fun i ↦ paQuotMk q (a i))
            (fun j ↦ paQuotMk q (xs j)))) ∧
          x = paQuotRep hq (t₂.realize (Sum.elim (fun i ↦ paQuotMk q (a i))
            (fun j ↦ paQuotMk q (xs j))))) ↔
        t₁.realize (Sum.elim (fun i ↦ paQuotMk q (a i)) (fun j ↦ paQuotMk q (xs j))) =
          t₂.realize (Sum.elim (fun i ↦ paQuotMk q (a i)) (fun j ↦ paQuotMk q (xs j)))
      constructor
      · rintro ⟨y, _, hy₁, hy₂⟩
        exact paQuotRep_injective hq (hy₁.symm.trans hy₂)
      · intro h
        exact ⟨paQuotRep hq (t₁.realize _), paQuotRep_lt hq _, rfl, congrArg (paQuotRep hq) h⟩
  | _, .rel r _, _ => r.elim
  | _, .imp φ₁ φ₂, xs => by
      simp only [modBoundedFormula, BoundedFormula.realize_imp,
        realize_modBoundedFormula hq a φ₁ xs, realize_modBoundedFormula hq a φ₂ xs]
  | m, .all φ, xs => by
      have hqTerm : (qTerm (k := k) (m := m)).realize (Sum.elim (Fin.snoc a q) xs) = q := by
        simp [qTerm]
      have hsnoc : ∀ x : M,
          (fun j : Fin (m + 1) ↦ paQuotMk q (Fin.snoc (α := fun _ ↦ M) xs x j)) =
            Fin.snoc (α := fun _ ↦ PAQuotRing M q) (fun j ↦ paQuotMk q (xs j)) (paQuotMk q x) :=
        fun x ↦ funext fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j
      simp only [modBoundedFormula, realize_delta0AllLt, hqTerm,
        realize_modBoundedFormula hq a φ, hsnoc, BoundedFormula.realize_all]
      constructor
      · intro h z
        simpa only [paQuotMk_paQuotRep hq z] using h (paQuotRep hq z) (paQuotRep_lt hq z)
      · intro h x _
        exact h (paQuotMk q x)

/-- Uniform $\Delta_0$ relativization of a `Language.ring` formula `θ` in `k` variables to the
residue ring `PAQuotRing M q`, where the modulus `q` is the last free variable `Fin.last k`. -/
def modRingFormula {k : ℕ} (θ : Language.ring.Formula (Fin k)) :
    Language.arithmetic.Formula (Fin (k + 1)) :=
  modBoundedFormula θ

/-- `modRingFormula θ` is syntactically $\Delta_0$ (`IsOrderDelta0`). -/
theorem modRingFormula_isOrderDelta0 {k : ℕ} (θ : Language.ring.Formula (Fin k)) :
    (modRingFormula θ).IsOrderDelta0 :=
  modBoundedFormula_isOrderDelta0 θ

/-- `modRingFormula θ` faithfully evaluates `θ` in `PAQuotRing M q` for every nonzero `q : M`. -/
theorem realize_modRingFormula {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory]
    {k : ℕ} (θ : Language.ring.Formula (Fin k)) {q : M} (hq : q ≠ 0) (a : Fin k → M) :
    (modRingFormula θ).Realize (Fin.snoc a q) ↔ θ.Realize (fun i ↦ paQuotMk q (a i)) := by
  have h := realize_modBoundedFormula hq a θ default
  rw [Formula.Realize, Formula.Realize, modRingFormula]
  have hdef : (fun j : Fin 0 ↦ paQuotMk q ((default : Fin 0 → M) j)) =
      @default (Fin 0 → PAQuotRing M q) Unique.instInhabited :=
    Subsingleton.elim _ _
  rwa [hdef] at h

end Delta0Relativization

/-! ### 2. Verification of Feferman–Vaught Axioms 2, 3, 4, and 5 for `PAQuotRing M n` -/

section ArithmeticAxiomsSection

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
  [M ⊨ FirstOrder.Arithmetic.peanoTheory]

/-- Relabel a `(k + 1)`-ary arithmetic formula by plugging in parameters `a : Fin k → M` from `S`
and a single variable `qVar` for the modulus. -/
private def embedMod0 {S : Set M} {k m d : ℕ} (a : Fin k → M) (ha : ∀ i, a i ∈ S)
    (φ : Language.arithmetic.Formula (Fin (k + 1))) (qVar : (S ⊕ Fin m) ⊕ Fin d) :
    Language.arithmetic.BoundedFormula (S ⊕ Fin m) d :=
  (BoundedFormula.relabel
    (Fin.lastCases (motive := fun _ ↦ (S ⊕ Fin m) ⊕ Fin d)
      qVar (fun i ↦ .inl (.inl ⟨a i, ha i⟩))) φ).castLE (Nat.add_zero d).le

omit [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
  [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
private lemma isOrderDelta0_embedMod0 {S : Set M} {k m d : ℕ} (a : Fin k → M) (ha : ∀ i, a i ∈ S)
    {φ : Language.arithmetic.Formula (Fin (k + 1))} (hφ : φ.IsOrderDelta0)
    (qVar : (S ⊕ Fin m) ⊕ Fin d) : (embedMod0 a ha φ qVar).IsOrderDelta0 :=
  (hφ.relabel _).castLE_of_eq (Nat.add_zero d) (Nat.add_zero d).le

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
private lemma realize_embedMod0 {S : Set M} {k m d : ℕ} (a : Fin k → M) (ha : ∀ i, a i ∈ S)
    (φ : Language.arithmetic.Formula (Fin (k + 1))) (qVar : (S ⊕ Fin m) ⊕ Fin d)
    (v : Fin m → M) (xs : Fin d → M) :
    (embedMod0 a ha φ qVar).Realize (Sum.elim Subtype.val v) xs ↔
      φ.Realize (Fin.snoc a (Sum.elim (Sum.elim Subtype.val v) xs qVar)) := by
  simp only [embedMod0, Formula.Realize, BoundedFormula.realize_castLE_of_eq (Nat.add_zero d),
    BoundedFormula.realize_relabel]
  refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ) ?_ (Subsingleton.elim _ _))
  funext i
  refine Fin.lastCases ?_ (fun j ↦ by simp) i
  simp

/-- Relabel a `(k + 2)`-ary arithmetic formula by plugging in parameters `a : Fin k → M` from `S`
and two variables `hVar`, `qVar` for the witness and modulus. -/
private def embedMod1 {S : Set M} {k m d : ℕ} (a : Fin k → M) (ha : ∀ i, a i ∈ S)
    (φ : Language.arithmetic.Formula (Fin (k + 2)))
    (hVar qVar : (S ⊕ Fin m) ⊕ Fin d) :
    Language.arithmetic.BoundedFormula (S ⊕ Fin m) d :=
  (BoundedFormula.relabel
    (Fin.lastCases (motive := fun _ ↦ (S ⊕ Fin m) ⊕ Fin d)
      qVar
      (Fin.lastCases (motive := fun _ ↦ (S ⊕ Fin m) ⊕ Fin d)
        hVar (fun i ↦ .inl (.inl ⟨a i, ha i⟩)))) φ).castLE (Nat.add_zero d).le

omit [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
  [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
private lemma isOrderDelta0_embedMod1 {S : Set M} {k m d : ℕ} (a : Fin k → M) (ha : ∀ i, a i ∈ S)
    {φ : Language.arithmetic.Formula (Fin (k + 2))} (hφ : φ.IsOrderDelta0)
    (hVar qVar : (S ⊕ Fin m) ⊕ Fin d) : (embedMod1 a ha φ hVar qVar).IsOrderDelta0 :=
  (hφ.relabel _).castLE_of_eq (Nat.add_zero d) (Nat.add_zero d).le

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
private lemma realize_embedMod1 {S : Set M} {k m d : ℕ} (a : Fin k → M) (ha : ∀ i, a i ∈ S)
    (φ : Language.arithmetic.Formula (Fin (k + 2)))
    (hVar qVar : (S ⊕ Fin m) ⊕ Fin d) (v : Fin m → M) (xs : Fin d → M) :
    (embedMod1 a ha φ hVar qVar).Realize (Sum.elim Subtype.val v) xs ↔
      φ.Realize (Fin.snoc (Fin.snoc a (Sum.elim (Sum.elim Subtype.val v) xs hVar))
        (Sum.elim (Sum.elim Subtype.val v) xs qVar)) := by
  simp only [embedMod1, Formula.Realize, BoundedFormula.realize_castLE_of_eq (Nat.add_zero d),
    BoundedFormula.realize_relabel]
  refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ) ?_ (Subsingleton.elim _ _))
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · refine Fin.lastCases ?_ (fun l ↦ by simp) j
    simp

/-- Truth of a ring formula at the stalk of an atom `e` in `PAQuotRing M n` is equivalent to truth
at its canonical projection modulo the associated maximal prime power `q_e`. -/
theorem realize_stalkTuple_paQuotRing_iff {n : M} (hn : n ≠ 0)
    (e : AtomIdem (PAQuotRing M n)) {k : ℕ} (θ : Language.ring.Formula (Fin k))
    (f : Fin k → PAQuotRing M n) :
    θ.Realize (stalkTuple f e.1) ↔
      θ.Realize (fun i ↦
        paQuotProj (maxPrimePowers_dvd (atomIdemEquivMaxPrimePowers hn e)) (f i)) := by
  let σ := FirstOrder.Ring.languageEquivEquivRingEquiv.symm (paQuotStalkEquiv hn e)
  have hmap := FirstOrder.Language.StrongHomClass.realize_formula σ θ (v := stalkTuple f e.1)
  rw [show σ ∘ stalkTuple f e.1 =
      fun i ↦ paQuotProj (maxPrimePowers_dvd (atomIdemEquivMaxPrimePowers hn e)) (f i) from
    funext fun i ↦ by
      simp only [Function.comp_apply, stalkTuple_apply]
      exact paQuotStalkEquiv_stalkMap hn e (f i)] at hmap
  exact hmap.symm

/-- Truth of a ring formula at the stalk of an atom `e` in `PAQuotRing M n` is equivalent to the
$\Delta_0$ relativized formula `modRingFormula θ` on canonical representatives modulo `q_e`. -/
theorem realize_stalkTuple_paQuotRing_iff_modRingFormula {n : M} (hn : n ≠ 0)
    (e : AtomIdem (PAQuotRing M n)) {k : ℕ} (θ : Language.ring.Formula (Fin k))
    (f : Fin k → PAQuotRing M n) :
    θ.Realize (stalkTuple f e.1) ↔
      (modRingFormula θ).Realize
        (Fin.snoc (fun i ↦ paQuotRep hn (f i)) (atomIdemEquivMaxPrimePowers hn e).1) := by
  let q := atomIdemEquivMaxPrimePowers hn e
  have hq0 : q.1 ≠ 0 := (maxPrimePowers_isPrimePowerM q).ne_zero
  rw [realize_stalkTuple_paQuotRing_iff hn e θ f, realize_modRingFormula θ hq0]
  have harg : (fun i ↦ paQuotProj (maxPrimePowers_dvd q) (f i)) =
      fun i ↦ paQuotMk q.1 (paQuotRep hn (f i)) :=
    funext fun i ↦ by
      conv_lhs => rw [← paQuotMk_paQuotRep hn (f i)]
      exact paQuotProj_paQuotMk (maxPrimePowers_dvd q) (paQuotRep hn (f i))
  rw [harg]

/-- **Axiom 2 for `PAQuotRing M n`**: every first-order ring formula `θ` and tuple `f` has a unique
Boolean truth value in `IdemBool (PAQuotRing M n)`, obtained via $\Delta_0$-CRT. -/
theorem hasAxiom2_paQuotRing {n : M} (hn : n ≠ 0) : HasAxiom2 (PAQuotRing M n) := by
  classical
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsAtomic (IdemBool (PAQuotRing M n)) := hasAxiom1_paQuotRing hn
  intro k θ f
  let a : Fin k → M := fun i ↦ paQuotRep hn (f i)
  let S : Set M := Set.range a
  have ha : ∀ i, a i ∈ S := fun i ↦ ⟨i, rfl⟩
  let r : M → M := fun q ↦ if 1 < q ∧ (modRingFormula θ).Realize (Fin.snoc a q) then 1 else 0
  have hr_delta0 : IsDelta0DefinableFun S r := by
    rw [isDelta0DefinableFun_iff]
    let qT : Language.arithmetic.Term ((S ⊕ Fin 2) ⊕ Fin 0) := .var (.inl (.inr 0))
    let yT : Language.arithmetic.Term ((S ⊕ Fin 2) ⊕ Fin 0) := .var (.inl (.inr 1))
    let condF : Language.arithmetic.Formula (S ⊕ Fin 2) :=
      Term.lt 1 qT ⊓ embedMod0 a ha (modRingFormula θ) (.inl (.inr 0))
    let ψ : Language.arithmetic.Formula (S ⊕ Fin 2) :=
      (condF ⊓ (yT =' 1)) ⊔ (∼condF ⊓ (yT =' 0))
    have hcond_d0 : condF.IsOrderDelta0 :=
      (isOrderDelta0_term_lt 1 qT).inf
        (isOrderDelta0_embedMod0 a ha (modRingFormula_isOrderDelta0 θ) _)
    refine ⟨ψ,
      (hcond_d0.inf (.of_isAtomic (BoundedFormula.IsAtomic.equal _ _))).sup
        (hcond_d0.not.inf (.of_isAtomic (BoundedFormula.IsAtomic.equal _ _))), ?_⟩
    intro q y
    rw [Formula.Realize]
    simp only [ψ, condF, qT, yT, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_lt, realize_one,
      realize_zero, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, realize_embedMod0]
    by_cases hcond : 1 < q ∧ (modRingFormula θ).Realize (Fin.snoc a q)
    · simp [r, hcond, eq_comm]
    · simp [r, hcond, eq_comm]
  have hr_lt : ∀ q : M, IsMaxPrimePowerDvd q n → r q < q := fun q hq ↦ by
    dsimp only [r]
    split_ifs
    · exact hq.isPrimePowerM.one_lt
    · exact pa_pos_of_ne_zero hq.isPrimePowerM.ne_zero
  obtain ⟨u, ⟨_, hmod⟩, _⟩ := crt_maxPrimePowers hn hr_delta0.definable₂_graph hr_lt
  have hidem : IsIdempotentElem (paQuotMk n u) :=
    (isIdempotentElem_paQuotMk_iff hn u).mpr fun q hq ↦ by
      rw [hmod q hq]
      dsimp only [r]
      split_ifs <;> simp
  let γ : IdemBool (PAQuotRing M n) := mkIdem (paQuotMk n u) hidem
  have hγ : HasBooleanValue (PAQuotRing M n) θ f γ := by
    intro e
    let q := atomIdemEquivMaxPrimePowers hn e
    have hq0 : q.1 ≠ 0 := (maxPrimePowers_isPrimePowerM q).ne_zero
    have hq1 : 1 < q.1 := (maxPrimePowers_isPrimePowerM q).one_lt
    rw [realize_stalkTuple_paQuotRing_iff_modRingFormula hn e θ f,
      atom_le_idem_iff_paQuotProj_eq_one hn e γ]
    simp only [γ, coe_mkIdem, paQuotProj_paQuotMk]
    rw [← map_one (paQuotMk q.1), paQuotMk_eq_iff hq0, hmod q.1 (maxPrimePowers_spec q),
      paMod_eq_self_of_lt hq1]
    dsimp only [r]
    by_cases hθ : (modRingFormula θ).Realize (Fin.snoc a q.1)
    · simp [hq1, hθ, a, q]
    · simp [hq1, hθ, a, q, zero_ne_one]
  refine ⟨γ, hγ, fun b' hb' ↦ ?_⟩
  rw [idemBool_eq_iff_forall_atom]
  intro e
  exact (hb' e).symm.trans (hγ e)

/-- Characterization of atom membership in `boolVal (hasAxiom2_paQuotRing hn) θ f` via
`modRingFormula θ`. -/
theorem atom_le_boolVal_paQuotRing_iff {n : M} (hn : n ≠ 0)
    {k : ℕ} (θ : Language.ring.Formula (Fin k)) (f : Fin k → PAQuotRing M n)
    (e : AtomIdem (PAQuotRing M n)) :
    e.1 ≤ boolVal (hasAxiom2_paQuotRing hn) θ f ↔
      (modRingFormula θ).Realize
        (Fin.snoc (fun i ↦ paQuotRep hn (f i)) (atomIdemEquivMaxPrimePowers hn e).1) := by
  rw [atom_le_boolVal_iff, realize_stalkTuple_paQuotRing_iff_modRingFormula hn e θ f]

/-- Modular characterization of `boolVal (hasAxiom2_paQuotRing hn) θ f` on canonical
representatives modulo `q_e`. -/
theorem paMod_rep_boolVal_paQuotRing_eq_one_iff {n : M} (hn : n ≠ 0)
    {k : ℕ} (θ : Language.ring.Formula (Fin k)) (f : Fin k → PAQuotRing M n)
    (e : AtomIdem (PAQuotRing M n)) :
    paMod (paQuotRep hn (boolVal (hasAxiom2_paQuotRing hn) θ f : PAQuotRing M n))
        (atomIdemEquivMaxPrimePowers hn e).1 = 1 ↔
      (modRingFormula θ).Realize
        (Fin.snoc (fun i ↦ paQuotRep hn (f i)) (atomIdemEquivMaxPrimePowers hn e).1) := by
  rw [← atom_le_idem_iff_paMod_rep_eq_one hn e, atom_le_boolVal_paQuotRing_iff hn θ f e]

/-- Every nonempty bounded set of witnesses `< q` for `modRingFormula θ` has a unique least
element in `M`. -/
private lemma exists_least_modRingFormula {k : ℕ} (θ : Language.ring.Formula (Fin (k + 1)))
    (a : Fin k → M) (q : M)
    (hex : ∃ h < q, (modRingFormula θ).Realize (Fin.snoc (Fin.snoc a h) q)) :
    ∃! h : M, h < q ∧ (modRingFormula θ).Realize (Fin.snoc (Fin.snoc a h) q) ∧
      ∀ h' < h, ¬ (modRingFormula θ).Realize (Fin.snoc (Fin.snoc a h') q) := by
  let S : Set M := insert q (Set.range a)
  have hqS : q ∈ S := Set.mem_insert q _
  have haS : ∀ i, a i ∈ S := fun i ↦ Set.mem_insert_of_mem q ⟨i, rfl⟩
  let W : Set M := {h : M | h < q ∧ (modRingFormula θ).Realize (Fin.snoc (Fin.snoc a h) q)}
  have hW_def : S.Definable₁ Language.arithmetic W := by
    rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
    refine ⟨Term.lt (.var (.inl (.inr 0))) (.var (.inl (.inl ⟨q, hqS⟩))) ⊓
      embedMod1 a haS (modRingFormula θ) (.inl (.inr 0)) (.inl (.inl ⟨q, hqS⟩)), ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, W, Formula.Realize, BoundedFormula.realize_inf, Term.realize_lt,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_embedMod1]
  obtain ⟨h, ⟨hhq, hhθ⟩, hmin⟩ := definable₁_exists_least hW_def hex
  refine ⟨h, ⟨hhq, hhθ, fun h' hh' hθ' ↦ not_lt_of_ge (hmin h' ⟨lt_trans hh' hhq, hθ'⟩) hh'⟩, ?_⟩
  rintro h₁ ⟨_, h₁θ, h₁min⟩
  rcases lt_trichotomy h₁ h with hlt | rfl | hgt
  · exact absurd h₁θ (not_lt_of_ge (hmin h₁ ⟨lt_trans hlt hhq, h₁θ⟩) hlt |>.elim)
  · rfl
  · exact absurd hhθ (h₁min h hgt)

/-- $\Delta_0$-formula asserting that `∃ h < q, modRingFormula θ (a, h, q)`. -/
private def existsWitF {S : Set M} {k m : ℕ} (a : Fin k → M) (ha : ∀ i, a i ∈ S)
    (θ : Language.ring.Formula (Fin (k + 1))) (idxQ : Fin m) :
    Language.arithmetic.Formula (S ⊕ Fin m) :=
  delta0ExLt (.var (.inl (.inr idxQ)))
    (embedMod1 a ha (modRingFormula θ) (.inr (Fin.last 0)) (.inl (.inr idxQ)))

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
private lemma realize_existsWitF {S : Set M} {k m : ℕ} (a : Fin k → M) (ha : ∀ i, a i ∈ S)
    (θ : Language.ring.Formula (Fin (k + 1))) (idxQ : Fin m) (v : Fin m → M) :
    BoundedFormula.Realize (existsWitF a ha θ idxQ) (Sum.elim Subtype.val v) default ↔
      ∃ h < v idxQ, (modRingFormula θ).Realize (Fin.snoc (Fin.snoc a h) (v idxQ)) := by
  simp only [existsWitF, realize_delta0ExLt, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    realize_embedMod1, Fin.snoc_last]

/-- $\Delta_0$-formula asserting that `v idxH` is the least witness `< v idxQ` of
`modRingFormula θ`. -/
private def leastWitF {S : Set M} {k m : ℕ} (a : Fin k → M) (ha : ∀ i, a i ∈ S)
    (θ : Language.ring.Formula (Fin (k + 1))) (idxQ idxH : Fin m) :
    Language.arithmetic.Formula (S ⊕ Fin m) :=
  Term.lt (.var (.inl (.inr idxH))) (.var (.inl (.inr idxQ))) ⊓
    embedMod1 a ha (modRingFormula θ) (.inl (.inr idxH)) (.inl (.inr idxQ)) ⊓
    delta0AllLt (.var (.inl (.inr idxH)))
      (∼(embedMod1 a ha (modRingFormula θ) (.inr (Fin.last 0)) (.inl (.inr idxQ))))

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
private lemma realize_leastWitF {S : Set M} {k m : ℕ} (a : Fin k → M) (ha : ∀ i, a i ∈ S)
    (θ : Language.ring.Formula (Fin (k + 1))) (idxQ idxH : Fin m) (v : Fin m → M) :
    BoundedFormula.Realize (leastWitF a ha θ idxQ idxH) (Sum.elim Subtype.val v) default ↔
      v idxH < v idxQ ∧
        (modRingFormula θ).Realize (Fin.snoc (Fin.snoc a (v idxH)) (v idxQ)) ∧
        ∀ h' < v idxH, ¬ (modRingFormula θ).Realize (Fin.snoc (Fin.snoc a h') (v idxQ)) := by
  simp only [leastWitF, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    Term.realize_lt, Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_embedMod1,
    realize_delta0AllLt, Fin.snoc_last, and_assoc]

/-- Helper connecting stalk truth of `existsLastFormula θ` at an atom `e` to existence of a
witness `< q_e` for `modRingFormula θ`. -/
private lemma exists_modRingFormula_of_atom_le_existsLast {n : M} (hn : n ≠ 0)
    {k : ℕ} (θ : Language.ring.Formula (Fin (k + 1))) (f : Fin k → PAQuotRing M n)
    (e : AtomIdem (PAQuotRing M n))
    (he : e.1 ≤ boolVal (hasAxiom2_paQuotRing hn) (existsLastFormula θ) f) :
    ∃ x < (atomIdemEquivMaxPrimePowers hn e).1,
      (modRingFormula θ).Realize
        (Fin.snoc (Fin.snoc (fun i ↦ paQuotRep hn (f i)) x)
          (atomIdemEquivMaxPrimePowers hn e).1) := by
  let q := atomIdemEquivMaxPrimePowers hn e
  have hq0 : q.1 ≠ 0 := (maxPrimePowers_isPrimePowerM q).ne_zero
  rw [atom_le_boolVal_iff, realize_stalkTuple_paQuotRing_iff hn e, realize_existsLastFormula] at he
  obtain ⟨z, hz⟩ := he
  refine ⟨paQuotRep hq0 z, paQuotRep_lt hq0 z, ?_⟩
  rw [realize_modRingFormula θ hq0]
  have harg : (fun i : Fin (k + 1) ↦
      paQuotMk q.1 (Fin.snoc (α := fun _ ↦ M) (fun j ↦ paQuotRep hn (f j)) (paQuotRep hq0 z) i)) =
      Fin.snoc (α := fun _ ↦ PAQuotRing M q.1)
        (fun j ↦ paQuotProj (maxPrimePowers_dvd q) (f j)) z := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [paQuotMk_paQuotRep hq0]
    · simp only [Fin.snoc_castSucc]
      conv_rhs => rw [← paQuotMk_paQuotRep hn (f j)]
      exact (paQuotProj_paQuotMk (maxPrimePowers_dvd q) (paQuotRep hn (f j))).symm
  rwa [harg]

/-- Helper transferring a witness `u` with `paMod u q_e = w` to `e ≤ ⟦θ(f, paQuotMk n u)⟧`. -/
private lemma atom_le_boolVal_snoc_of_modRingFormula {n : M} (hn : n ≠ 0)
    {k : ℕ} (θ : Language.ring.Formula (Fin (k + 1))) (f : Fin k → PAQuotRing M n)
    (e : AtomIdem (PAQuotRing M n)) {u w : M}
    (hmod : paMod u (atomIdemEquivMaxPrimePowers hn e).1 = w)
    (hθ : (modRingFormula θ).Realize
      (Fin.snoc (Fin.snoc (fun i ↦ paQuotRep hn (f i)) w)
        (atomIdemEquivMaxPrimePowers hn e).1)) :
    e.1 ≤ boolVal (hasAxiom2_paQuotRing hn) θ (Fin.snoc f (paQuotMk n u)) := by
  let q := atomIdemEquivMaxPrimePowers hn e
  have hq0 : q.1 ≠ 0 := (maxPrimePowers_isPrimePowerM q).ne_zero
  rw [atom_le_boolVal_iff, realize_stalkTuple_paQuotRing_iff hn e]
  rw [realize_modRingFormula θ hq0] at hθ
  have harg : (fun i : Fin (k + 1) ↦
      paQuotMk q.1 (Fin.snoc (α := fun _ ↦ M) (fun j ↦ paQuotRep hn (f j)) w i)) =
      fun i ↦ paQuotProj (maxPrimePowers_dvd q)
        (Fin.snoc (α := fun _ ↦ PAQuotRing M n) f (paQuotMk n u) i) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last, paQuotProj_paQuotMk]
      rw [← hmod, paQuotMk_paMod hq0]
    · simp only [Fin.snoc_castSucc]
      conv_rhs => rw [← paQuotMk_paQuotRep hn (f j)]
      exact (paQuotProj_paQuotMk (maxPrimePowers_dvd q) (paQuotRep hn (f j))).symm
  rwa [harg] at hθ

/-- **Axiom 3 for `PAQuotRing M n`** (maximum principle): for every `(k + 1)`-ary ring formula `θ`
and tuple `f`, there exists `g ∈ PAQuotRing M n` such that `⟦∃ w, θ(f, w)⟧ ≤ ⟦θ(f, g)⟧`. -/
theorem hasAxiom3_paQuotRing {n : M} (hn : n ≠ 0) :
    HasAxiom3 (hasAxiom2_paQuotRing hn) := by
  classical
  have : IsAtomic (IdemBool (PAQuotRing M n)) := hasAxiom1_paQuotRing hn
  intro k θ f
  let a : Fin k → M := fun i ↦ paQuotRep hn (f i)
  let S : Set M := Set.range a
  have ha : ∀ i, a i ∈ S := fun i ↦ ⟨i, rfl⟩
  let r : M → M := fun q ↦
    if h : ∃ x < q, (modRingFormula θ).Realize (Fin.snoc (Fin.snoc a x) q) then
      (exists_least_modRingFormula θ a q h).choose
    else 0
  have hr_def : S.Definable₂ Language.arithmetic {p : M × M | r p.1 = p.2} := by
    rw [Set.Definable₂, Set.definable_iff_exists_formula_sum]
    refine ⟨(existsWitF a ha θ 0 ⊓ leastWitF a ha θ 0 1) ⊔
      (∼(existsWitF a ha θ 0) ⊓ (Term.var (.inl (.inr 1)) =' 0)), ?_⟩
    ext v
    change r (v 0) = v 1 ↔
      BoundedFormula.Realize
        ((existsWitF a ha θ 0 ⊓ leastWitF a ha θ 0 1) ⊔
          (∼(existsWitF a ha θ 0) ⊓ (Term.var (.inl (.inr 1)) =' 0)))
        (Sum.elim Subtype.val v) default
    simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, realize_existsWitF, realize_leastWitF, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, realize_zero]
    by_cases h : ∃ x < v 0, (modRingFormula θ).Realize (Fin.snoc (Fin.snoc a x) (v 0))
    · simp only [r, dite_eq_left h, h, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun heq ↦ heq ▸ (exists_least_modRingFormula θ a (v 0) h).choose_spec.1,
        fun hlw ↦ ((exists_least_modRingFormula θ a (v 0) h).choose_spec.2 (v 1) hlw).symm⟩
    · simp [r, dite_eq_right h, h, eq_comm]
  have hr_lt : ∀ q : M, IsMaxPrimePowerDvd q n → r q < q := fun q hq ↦ by
    dsimp only [r]
    split_ifs with h
    · exact (exists_least_modRingFormula θ a q h).choose_spec.1.1
    · exact pa_pos_of_ne_zero hq.isPrimePowerM.ne_zero
  obtain ⟨u, ⟨_, hmod⟩, _⟩ := crt_maxPrimePowers hn hr_def hr_lt
  refine ⟨paQuotMk n u, ?_⟩
  rw [idemBool_le_iff_forall_atom]
  intro e he
  let q := atomIdemEquivMaxPrimePowers hn e
  have hex : ∃ x < q.1, (modRingFormula θ).Realize (Fin.snoc (Fin.snoc a x) q.1) :=
    exists_modRingFormula_of_atom_le_existsLast hn θ f e he
  have hθw : (modRingFormula θ).Realize (Fin.snoc (Fin.snoc a (r q.1)) q.1) := by
    dsimp only [r]
    rw [dite_eq_left hex]
    exact (exists_least_modRingFormula θ a q.1 hex).choose_spec.1.2.1
  exact atom_le_boolVal_snoc_of_modRingFormula hn θ f e (hmod q.1 (maxPrimePowers_spec q)) hθw

/-- Canonical `Language.ring`-homomorphism induced by `paQuotProj`. -/
private noncomputable def paQuotProjHom {q n : M} (hqn : q ∣ n) :
    PAQuotRing M n →[Language.ring] PAQuotRing M q where
  toFun := paQuotProj hqn
  map_fun' {arity} fn x := by
    cases fn with
    | add =>
        rw [FirstOrder.Ring.CompatibleRing.funMap_add, FirstOrder.Ring.CompatibleRing.funMap_add,
          map_add]; rfl
    | mul =>
        rw [FirstOrder.Ring.CompatibleRing.funMap_mul, FirstOrder.Ring.CompatibleRing.funMap_mul,
          map_mul]; rfl
    | neg =>
        rw [FirstOrder.Ring.CompatibleRing.funMap_neg, FirstOrder.Ring.CompatibleRing.funMap_neg,
          map_neg]; rfl
    | zero =>
        rw [FirstOrder.Ring.CompatibleRing.funMap_zero, FirstOrder.Ring.CompatibleRing.funMap_zero,
          map_zero]
    | one =>
        rw [FirstOrder.Ring.CompatibleRing.funMap_one, FirstOrder.Ring.CompatibleRing.funMap_one,
          map_one]
  map_rel' r := r.elim

/-- **Axiom 4 for `PAQuotRing M n`**: an atomic `Language.ring` formula holds in `PAQuotRing M n`
if and only if its Boolean truth value is `⊤`. -/
theorem hasAxiom4_paQuotRing {n : M} (hn : n ≠ 0) :
    HasAxiom4 (hasAxiom2_paQuotRing hn) := by
  have : IsAtomic (IdemBool (PAQuotRing M n)) := hasAxiom1_paQuotRing hn
  intro k θ hθ f
  cases hθ with
  | equal t₁ t₂ =>
      rw [idemBool_eq_iff_forall_atom]
      simp only [le_top, iff_true, atom_le_boolVal_iff]
      simp only [realize_stalkTuple_paQuotRing_iff hn]
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual]
      have hterm : ∀ (q : maxPrimePowers n) (t : Language.ring.Term (Fin k ⊕ Fin 0))
          (u : Fin 0 → PAQuotRing M q.1) (w : Fin 0 → PAQuotRing M n),
          t.realize (Sum.elim (fun i ↦ paQuotProj (maxPrimePowers_dvd q) (f i)) u) =
            paQuotProj (maxPrimePowers_dvd q) (t.realize (Sum.elim f w)) := fun q t u w ↦ by
        have hcomp :
            Sum.elim (fun i ↦ paQuotProj (maxPrimePowers_dvd q) (f i)) u =
              (paQuotProjHom (maxPrimePowers_dvd q)) ∘ Sum.elim f w := by
          funext x
          cases x with
          | inl i => rfl
          | inr j => exact j.elim0
        rw [hcomp]
        exact FirstOrder.Language.HomClass.realize_term (paQuotProjHom (maxPrimePowers_dvd q))
      rw [paQuotRing_eq_iff_forall_paQuotProj hn]
      constructor
      · intro h e
        let q := atomIdemEquivMaxPrimePowers hn e
        rw [hterm q t₁ _ (@default (Fin 0 → PAQuotRing M n) Unique.instInhabited),
          hterm q t₂ _ (@default (Fin 0 → PAQuotRing M n) Unique.instInhabited)]
        exact h q.1 (maxPrimePowers_spec q)
      · intro h q hq
        let q' : maxPrimePowers n := ⟨q, mem_maxPrimePowers_iff.mpr hq⟩
        let e : AtomIdem (PAQuotRing M n) := (atomIdemEquivMaxPrimePowers hn).symm q'
        have he := h e
        have heq : atomIdemEquivMaxPrimePowers hn e = q' :=
          (atomIdemEquivMaxPrimePowers hn).apply_symm_apply q'
        rw [hterm (atomIdemEquivMaxPrimePowers hn e) t₁ _
            (@default (Fin 0 → PAQuotRing M n) Unique.instInhabited),
          hterm (atomIdemEquivMaxPrimePowers hn e) t₂ _
            (@default (Fin 0 → PAQuotRing M n) Unique.instInhabited)] at he
        generalize atomIdemEquivMaxPrimePowers hn e = q'' at he heq
        subst heq
        exact he
  | rel r _ => exact r.elim

/-- **Axiom 5 for `PAQuotRing M n`** (patching axiom): proved constructively via definable CRT on
maximal prime powers dividing `n`, without invoking the axiom of choice across stalks. -/
theorem hasAxiom5_paQuotRing {n : M} (hn : n ≠ 0) :
    HasAxiom5 (hasAxiom2_paQuotRing hn) := by
  classical
  have h1 : HasAxiom1 (PAQuotRing M n) := hasAxiom1_paQuotRing hn
  have : IsAtomic (IdemBool (PAQuotRing M n)) := h1
  let h2 : HasAxiom2 (PAQuotRing M n) := hasAxiom2_paQuotRing hn
  intro k m φ θs _ f
  constructor
  · rintro ⟨g, hg⟩
    rw [realize_starFormula] at hg ⊢
    obtain ⟨Y, hY_part, hY_le, hY_φ⟩ := hg
    exact ⟨Y, hY_part, fun j ↦ le_trans (hY_le j) (boolVal_le_existsLast h1 h2 (θs j) f g), hY_φ⟩
  · intro hstar
    rw [realize_starFormula] at hstar
    obtain ⟨Y, hY_part, hY_le, hY_φ⟩ := hstar
    let a : Fin k → M := fun i ↦ paQuotRep hn (f i)
    let yRep : Fin m → M := fun j ↦ paQuotRep hn (Y j : PAQuotRing M n)
    let S : Set M := Set.range a ∪ Set.range yRep
    have ha : ∀ i, a i ∈ S := fun i ↦ Or.inl ⟨i, rfl⟩
    have hy : ∀ j, yRep j ∈ S := fun j ↦ Or.inr ⟨j, rfl⟩
    let P : Fin m → M → Prop := fun j q ↦
      (paMod (yRep j) q = 1 ∧ ∀ j' : Fin m, j' ≠ j → paMod (yRep j') q ≠ 1) ∧
        ∃ x < q, (modRingFormula (θs j)).Realize (Fin.snoc (Fin.snoc a x) q)
    have hP_uniq : ∀ {q : M} {j₁ j₂ : Fin m}, P j₁ q → P j₂ q → j₁ = j₂ := by
      intro q j₁ j₂ h₁ h₂
      by_contra hne
      exact h₁.1.2 j₂ (Ne.symm hne) h₂.1.1
    let r : M → M := fun q ↦
      if h : ∃ j : Fin m, P j q then
        (exists_least_modRingFormula (θs h.choose) a q h.choose_spec.2).choose
      else 0
    have hr_def : S.Definable₂ Language.arithmetic {p : M × M | r p.1 = p.2} := by
      rw [Set.Definable₂, Set.definable_iff_exists_formula_sum]
      let qT : Language.arithmetic.Term ((S ⊕ Fin 2) ⊕ Fin 0) := .var (.inl (.inr 0))
      let modOneF : Fin m → Language.arithmetic.Formula (S ⊕ Fin 2) := fun j ↦
        paModEqF (.var (.inl (.inl ⟨yRep j, hy j⟩))) qT 1
      let condJ : Fin m → Language.arithmetic.Formula (S ⊕ Fin 2) := fun j ↦
        existsWitF a ha (θs j) 0 ⊓ modOneF j ⊓
          finConjFormula fun j' : Fin m ↦ if j' = j then ⊤ else ∼(modOneF j')
      have hcondJ_iff : ∀ (j : Fin m) (v : Fin 2 → M),
          BoundedFormula.Realize (condJ j) (Sum.elim Subtype.val v) default ↔ P j (v 0) :=
        fun j v ↦ by
          have hconj :
              BoundedFormula.Realize
                  (finConjFormula fun j' : Fin m ↦ if j' = j then ⊤ else ∼(modOneF j'))
                  (Sum.elim Subtype.val v) default ↔
                ∀ j' : Fin m,
                  BoundedFormula.Realize (if j' = j then ⊤ else ∼(modOneF j'))
                    (Sum.elim Subtype.val v) default :=
            realize_finConjFormula _ (Sum.elim Subtype.val v)
          simp only [condJ, BoundedFormula.realize_inf, realize_existsWitF, hconj]
          constructor
          · rintro ⟨⟨hex, h1⟩, hothers⟩
            have ⟨x, hxq, _⟩ := hex
            have hq0 : v 0 ≠ 0 := ne_of_gt (lt_of_le_of_lt (pa_zero_le x) hxq)
            have hqT : qT.realize (Sum.elim (Sum.elim Subtype.val v) default) = v 0 := rfl
            have hj1 : paMod (yRep j) (v 0) = 1 := by
              simpa only [modOneF, realize_paModEqF _ _ _ _ _ (hqT.symm ▸ hq0), Term.realize_var,
                Sum.elim_inl, Sum.elim_inr, realize_one, hqT] using h1
            refine ⟨⟨hj1, fun j' hj' ↦ ?_⟩, hex⟩
            have ho := hothers j'
            rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hj')] at ho
            simpa only [modOneF, BoundedFormula.realize_not,
              realize_paModEqF _ _ _ _ _ (hqT.symm ▸ hq0), Term.realize_var, Sum.elim_inl,
              Sum.elim_inr, realize_one, hqT] using ho
          · rintro ⟨⟨hj1, hothers⟩, hex⟩
            have ⟨x, hxq, _⟩ := hex
            have hq0 : v 0 ≠ 0 := ne_of_gt (lt_of_le_of_lt (pa_zero_le x) hxq)
            have hqT : qT.realize (Sum.elim (Sum.elim Subtype.val v) default) = v 0 := rfl
            refine ⟨⟨hex, ?_⟩, fun j' ↦ ?_⟩
            · simpa only [modOneF, realize_paModEqF _ _ _ _ _ (hqT.symm ▸ hq0), Term.realize_var,
                Sum.elim_inl, Sum.elim_inr, realize_one, hqT] using hj1
            · split_ifs with hj'
              · simp
              · simpa only [modOneF, BoundedFormula.realize_not,
                  realize_paModEqF _ _ _ _ _ (hqT.symm ▸ hq0), Term.realize_var, Sum.elim_inl,
                  Sum.elim_inr, realize_one, hqT] using hothers j' hj'
      let graphF : Language.arithmetic.Formula (S ⊕ Fin 2) :=
        finDisjFormula (fun j ↦ condJ j ⊓ leastWitF a ha (θs j) 0 1) ⊔
          (∼(finDisjFormula condJ) ⊓ (.var (.inl (.inr 1)) =' 0))
      refine ⟨graphF, ?_⟩
      ext v
      have hdisj1 :
          BoundedFormula.Realize (finDisjFormula (fun j ↦ condJ j ⊓ leastWitF a ha (θs j) 0 1))
              (Sum.elim Subtype.val v) default ↔
            ∃ j : Fin m, BoundedFormula.Realize (condJ j ⊓ leastWitF a ha (θs j) 0 1)
              (Sum.elim Subtype.val v) default :=
        realize_finDisjFormula _ (Sum.elim Subtype.val v)
      have hdisj2 :
          BoundedFormula.Realize (finDisjFormula condJ) (Sum.elim Subtype.val v) default ↔
            ∃ j : Fin m, BoundedFormula.Realize (condJ j) (Sum.elim Subtype.val v) default :=
        realize_finDisjFormula _ (Sum.elim Subtype.val v)
      change r (v 0) = v 1 ↔ BoundedFormula.Realize graphF (Sum.elim Subtype.val v) default
      simp only [graphF, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, hdisj1, hdisj2, hcondJ_iff,
        realize_leastWitF, Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_zero]
      by_cases h : ∃ j : Fin m, P j (v 0)
      · simp only [r, dite_eq_left h, h, not_true_eq_false, false_and, or_false]
        constructor
        · intro heq
          rw [← heq]
          exact ⟨h.choose, h.choose_spec,
            (exists_least_modRingFormula (θs h.choose) a (v 0) h.choose_spec.2).choose_spec.1⟩
        · rintro ⟨j, hjP, hjLW⟩
          have hj_eq : j = h.choose := hP_uniq hjP h.choose_spec
          exact ((exists_least_modRingFormula (θs h.choose) a (v 0) h.choose_spec.2).choose_spec.2
            (v 1) (hj_eq ▸ hjLW)).symm
      · simp only [r, dite_eq_right h, h, not_false_eq_true, true_and]
        have hno : ¬ ∃ j : Fin m, P j (v 0) ∧ v 1 < v 0 ∧
            (modRingFormula (θs j)).Realize (Fin.snoc (Fin.snoc a (v 1)) (v 0)) ∧
            ∀ h' < v 1, ¬ (modRingFormula (θs j)).Realize (Fin.snoc (Fin.snoc a h') (v 0)) :=
          fun ⟨j, hjP, _⟩ ↦ h ⟨j, hjP⟩
        simp [hno, eq_comm]
    have hr_lt : ∀ q : M, IsMaxPrimePowerDvd q n → r q < q := fun q hq ↦ by
      dsimp only [r]
      split_ifs with h
      · exact (exists_least_modRingFormula (θs h.choose) a q h.choose_spec.2).choose_spec.1.1
      · exact pa_pos_of_ne_zero hq.isPrimePowerM.ne_zero
    obtain ⟨u, ⟨_, hmod⟩, _⟩ := crt_maxPrimePowers hn hr_def hr_lt
    refine ⟨paQuotMk n u, ?_⟩
    rw [realize_starFormula]
    refine ⟨Y, hY_part, fun j ↦ ?_, hY_φ⟩
    rw [idemBool_le_iff_forall_atom]
    intro e heY
    let q := atomIdemEquivMaxPrimePowers hn e
    have hj1 : paMod (yRep j) q.1 = 1 :=
      (atom_le_idem_iff_paMod_rep_eq_one hn e (Y j)).mp heY
    have hothers : ∀ j' : Fin m, j' ≠ j → paMod (yRep j') q.1 ≠ 1 := fun j' hj' h1' ↦ by
      have heY' : e.1 ≤ Y j' := (atom_le_idem_iff_paMod_rep_eq_one hn e (Y j')).mpr h1'
      exact hj' ((hY_part.existsUnique_atom_le e.2).unique heY' heY)
    have hex : ∃ x < q.1, (modRingFormula (θs j)).Realize (Fin.snoc (Fin.snoc a x) q.1) :=
      exists_modRingFormula_of_atom_le_existsLast hn (θs j) f e (le_trans heY (hY_le j))
    have hPj : P j q.1 := ⟨⟨hj1, hothers⟩, hex⟩
    have hexP : ∃ j' : Fin m, P j' q.1 := ⟨j, hPj⟩
    have hchoose_eq : hexP.choose = j := hP_uniq hexP.choose_spec hPj
    have hθw : (modRingFormula (θs j)).Realize (Fin.snoc (Fin.snoc a (r q.1)) q.1) := by
      have hspec :=
        (exists_least_modRingFormula (θs hexP.choose) a q.1 hexP.choose_spec.2).choose_spec.1.2.1
      have hr_eq : r q.1 =
          (exists_least_modRingFormula (θs hexP.choose) a q.1 hexP.choose_spec.2).choose := by
        dsimp only [r]
        exact dite_eq_left hexP
      rw [hr_eq]
      simpa only [hchoose_eq] using hspec
    exact atom_le_boolVal_snoc_of_modRingFormula hn (θs j) f e
      (hmod q.1 (maxPrimePowers_spec q)) hθw

/-- **Bundled Feferman–Vaught Axioms for `PAQuotRing M n`**: for every compatible model
`M ⊨ peanoTheory` and every nonzero `n : M`, the residue ring `PAQuotRing M n` satisfies all five
Feferman–Vaught axioms. -/
theorem satisfiesFefermanVaughtAxioms_paQuotRing {n : M} (hn : n ≠ 0) :
    SatisfiesFefermanVaughtAxioms (PAQuotRing M n) where
  axiom1 := hasAxiom1_paQuotRing hn
  axiom2 := hasAxiom2_paQuotRing hn
  axiom3 := hasAxiom3_paQuotRing hn
  axiom4 := hasAxiom4_paQuotRing hn
  axiom5 := hasAxiom5_paQuotRing hn

/-! ### 3. Canonical Product Stalk Ring Isomorphism -/

private lemma eq_rec_paQuotStalkEquiv {n : M} (hn : n ≠ 0)
    (x : ∀ e : AtomIdem (PAQuotRing M n), Stalk (PAQuotRing M n) e.1)
    {e₁ e₂ : AtomIdem (PAQuotRing M n)} (he : e₁ = e₂)
    (hq : (atomIdemEquivMaxPrimePowers hn e₁).1 = (atomIdemEquivMaxPrimePowers hn e₂).1) :
    hq ▸ paQuotStalkEquiv hn e₁ (x e₁) = paQuotStalkEquiv hn e₂ (x e₂) := by
  subst he; rfl

/-- Canonical ring isomorphism identifying the product of atom stalks of `PAQuotRing M n` with the
product of local residue rings `PAQuotRing M q` over maximal prime powers `q` dividing `n`. -/
noncomputable def prodStalkEquivProdMaxPrimePowers {n : M} (hn : n ≠ 0) :
    (∀ e : AtomIdem (PAQuotRing M n), Stalk (PAQuotRing M n) e.1) ≃+*
      (∀ q : maxPrimePowers n, PAQuotRing M q.1) := by
  let invHom : (∀ q : maxPrimePowers n, PAQuotRing M q.1) →+*
      (∀ e : AtomIdem (PAQuotRing M n), Stalk (PAQuotRing M n) e.1) :=
    { toFun := fun y e ↦ (paQuotStalkEquiv hn e).symm (y (atomIdemEquivMaxPrimePowers hn e))
      map_one' := funext fun e ↦ map_one (paQuotStalkEquiv hn e).symm
      map_mul' := fun y₁ y₂ ↦ funext fun e ↦ map_mul (paQuotStalkEquiv hn e).symm _ _
      map_zero' := funext fun e ↦ map_zero (paQuotStalkEquiv hn e).symm
      map_add' := fun y₁ y₂ ↦ funext fun e ↦ map_add (paQuotStalkEquiv hn e).symm _ _ }
  refine (RingEquiv.ofBijective invHom ⟨?_, ?_⟩).symm
  · intro y₁ y₂ hy
    funext q
    let e := (atomIdemEquivMaxPrimePowers hn).symm q
    have he := (paQuotStalkEquiv hn e).symm.injective (congrFun hy e)
    have hq : atomIdemEquivMaxPrimePowers hn e = q :=
      (atomIdemEquivMaxPrimePowers hn).apply_symm_apply q
    generalize hq' : atomIdemEquivMaxPrimePowers hn e = q' at he hq
    subst hq
    exact he
  · intro x
    let y : ∀ q : maxPrimePowers n, PAQuotRing M q.1 := fun q ↦
      let e := (atomIdemEquivMaxPrimePowers hn).symm q
      let hq : (atomIdemEquivMaxPrimePowers hn e).1 = q.1 :=
        congrArg Subtype.val ((atomIdemEquivMaxPrimePowers hn).apply_symm_apply q)
      hq ▸ paQuotStalkEquiv hn e (x e)
    refine ⟨y, funext fun e ↦ ?_⟩
    dsimp only [invHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    apply (paQuotStalkEquiv hn e).injective
    rw [RingEquiv.apply_symm_apply]
    exact eq_rec_paQuotStalkEquiv hn x ((atomIdemEquivMaxPrimePowers hn).symm_apply_apply e) _

/-- Evaluation of `(prodStalkEquivProdMaxPrimePowers hn).symm` at an atom coordinate `e`. -/
@[simp]
theorem prodStalkEquivProdMaxPrimePowers_symm_apply {n : M} (hn : n ≠ 0)
    (y : ∀ q : maxPrimePowers n, PAQuotRing M q.1) (e : AtomIdem (PAQuotRing M n)) :
    (prodStalkEquivProdMaxPrimePowers hn).symm y e =
      (paQuotStalkEquiv hn e).symm (y (atomIdemEquivMaxPrimePowers hn e)) := by
  rfl

/-- Compatibility of `prodStalkEquivProdMaxPrimePowers` with the diagonal stalk map. -/
@[simp]
theorem prodStalkEquivProdMaxPrimePowers_stalkMap {n : M} (hn : n ≠ 0)
    (r : PAQuotRing M n) (q : maxPrimePowers n) :
    prodStalkEquivProdMaxPrimePowers hn (fun e ↦ stalkMap e.1 r) q =
      paQuotProj (maxPrimePowers_dvd q) r := by
  have heq : prodStalkEquivProdMaxPrimePowers hn (fun e ↦ stalkMap e.1 r) =
      fun q' : maxPrimePowers n ↦ paQuotProj (maxPrimePowers_dvd q') r := by
    apply (prodStalkEquivProdMaxPrimePowers hn).symm.injective
    rw [RingEquiv.symm_apply_apply]
    funext e
    rw [prodStalkEquivProdMaxPrimePowers_symm_apply, RingEquiv.eq_symm_apply]
    exact paQuotStalkEquiv_stalkMap hn e r
  exact congrFun heq q

end ArithmeticAxiomsSection

end Papers.arxiv_2307_10465
