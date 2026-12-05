module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "Dual of the Hopf Algebra
   Consisting of the Adjacency Matrices", arXiv:2309.05009 (v1),
   https://arxiv.org/abs/2309.05009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05009/README.md.
-/

public import Mathlib.RingTheory.Bialgebra.Equiv
public import Papers.arxiv_2309_05009.InsertionMul

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The Insertion Hopf Algebra `(HAdjInsert, •, {0}, Δ₁, η)`

Formalizes the second half of Section 4.2 (`main.tex`, lines
3983–4260) of Zhou Mai (`arXiv:2309.05009v1`):

- `autCard_sigmaSum_conn` and `autCard_eq_prod_factorial`: the exact automorphism-group cardinality
  formula `|{M}| = ∏_a (μ(a)! * |Aut(a)| ^ μ(a))` for `M = ⨁_{i} M_i` via
  `sigmaSumMatrixIsoEquiv`.
- `choose_prod_mul_autCard_eq`: the binomial-factorial pairing identity linking `Δ₁` to `Δ` on
  `HAdjDual`.
- `instCoalgebraHAdjInsert`, `def_4_2_eq_4_9`: Definition 4.2 / Equation (4.9) coproduct `Δ₁`
  on `HAdjInsert`.
- `thm_4_3_comulInsert_coassoc`, `instIsCocommHAdjInsert`, `thm_4_3_comulInsert_threePart`:
  Theorem 4.3 / Equation (4.10) (coassociativity, cocommutativity, and 3-part subset expansion).
- `instBialgebraHAdjInsert`, `thm_4_4_comulInsert_eq_4_11`: Theorem 4.4 / Equation (4.11)
  multiplicativity `Δ₁(a * b) = Δ₁(a) * Δ₁(b)`.
- `scaledDualBialgEquiv : HAdjInsert ≃ₐc[ℂ] HAdjDual`: full `ℂ`-bialgebra isomorphism.
- `hadjInsertGrade`, `instGradedAlgebraHAdjInsert`, `instIsConnectedGradedHAdjInsert`,
  `instHopfAlgebraHAdjInsert`, `reducedComulInsert`, `iterReducedComulInsert`,
  `prop_4_4_conilpotent`: connected edge-degree grading, Proposition 4.4 conilpotency, and the
  Takeuchi Hopf algebra structure and antipode `S₁` on `HAdjInsert`.
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators DirectSum TensorProduct

/-! ### Automorphism-group cardinality of direct sums and binomial-automorphism identity -/

private lemma toAdd_decompMulEquiv_prod_fin {ι : Type*} [Fintype ι] (c : ι → ConnClass) :
    Multiplicative.toAdd (AdjClass.decompMulEquiv (∏ i : ι, (c i).1)) =
      ∑ i : ι, Finsupp.single (c i) 1 := by
  classical
  have h : ∀ s : Finset ι,
      Multiplicative.toAdd (AdjClass.decompMulEquiv (∏ i ∈ s, (c i).1)) =
        ∑ i ∈ s, Finsupp.single (c i) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, map_mul, toAdd_mul, ih, (c i).2.decompMulEquiv_apply,
        toAdd_ofAdd, Finset.sum_insert hi]
  exact h Finset.univ

private lemma fiber_card_eq_decompMulEquiv {I₀ : Type*} [Fintype I₀] [DecidableEq ConnClass]
    (c : I₀ → ConnClass) (a : ConnClass) :
    let μ := Multiplicative.toAdd (AdjClass.decompMulEquiv (∏ i : I₀, (c i).1))
    (Finset.univ.filter fun i : I₀ ↦ c i = a).card = μ a := by
  intro μ
  dsimp only [μ]
  rw [toAdd_decompMulEquiv_prod_fin, Finset.sum_apply']
  simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]

private lemma mem_support_decompMulEquiv_prod {I₀ : Type*} [Fintype I₀] (c : I₀ → ConnClass)
    (i : I₀) :
    c i ∈ (Multiplicative.toAdd (AdjClass.decompMulEquiv (∏ j : I₀, (c j).1))).support := by
  classical
  rw [Finsupp.mem_support_iff, ← fiber_card_eq_decompMulEquiv c (c i), ← Nat.pos_iff_ne_zero,
    Finset.card_pos]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

/-- Automorphism count of `SymMat.sigmaSum A_fam` for any finite family of connected symmetric
matrices: `|{⨁_i A_i}| = ∏_{a ∈ supp μ} μ(a)! * |Aut(a)| ^ μ(a)`. -/
theorem autCard_sigmaSum_conn {I₀ : Type*} [Fintype I₀] {U : I₀ → Type*} [∀ i, Fintype (U i)]
    {A_fam : ∀ i : I₀, SymMat (U i)} (hA : ∀ i : I₀, (A_fam i).IsConn) :
    let hSig : (SymMat.sigmaSum A_fam).NoIsolated :=
      (SymMat.noIsolated_sigmaSum_iff A_fam).mpr fun i ↦ (hA i).noIsolated
    let x := AdjClass.ofSymMat (SymMat.sigmaSum A_fam) hSig
    let μ := Multiplicative.toAdd (AdjClass.decompMulEquiv x)
    x.autCard = ∏ a ∈ μ.support, Nat.factorial (μ a) * a.1.autCard ^ (μ a) := by
  classical
  intro hSig x μ
  let c : I₀ → ConnClass := fun i ↦
    ⟨AdjClass.ofSymMat (A_fam i) (hA i).noIsolated,
      (AdjClass.isConn_ofSymMat (A_fam i) (hA i).noIsolated).mpr (hA i)⟩
  have hxProd : x = ∏ i : I₀, (c i).1 :=
    AdjClass.ofSymMat_sigmaSum A_fam fun i ↦ (hA i).noIsolated
  have hμ_def : μ = Multiplicative.toAdd (AdjClass.decompMulEquiv (∏ i : I₀, (c i).1)) := by
    rw [← hxProd]
  let fiber (a : ConnClass) : Finset I₀ := Finset.univ.filter fun i ↦ c i = a
  have hfib_card (a : ConnClass) : (fiber a).card = μ a := by
    rw [hμ_def]; exact fiber_card_eq_decompMulEquiv c a
  rw [AdjClass.autCard_ofSymMat (SymMat.sigmaSum A_fam) hSig,
    ← card_matrixIso_eq_autCard ⟨MatrixIso.refl (SymMat.sigmaSum A_fam)⟩,
    Fintype.card_congr (sigmaSumMatrixIsoEquiv hA hA), Fintype.card_sigma]
  have hterm : ∀ e : Equiv.Perm I₀,
      Fintype.card (∀ i : I₀, MatrixIso (A_fam i) (A_fam (e i))) =
        if ∀ i : I₀, c (e i) = c i then
          ∏ a ∈ μ.support, a.1.autCard ^ (μ a)
        else 0 := fun e ↦ by
    rw [Fintype.card_pi]
    by_cases he : ∀ i : I₀, c (e i) = c i
    · simp only [he, implies_true, ↓reduceIte]
      have hcard : ∀ i : I₀, Fintype.card (MatrixIso (A_fam i) (A_fam (e i))) =
          (c i).1.autCard := fun i ↦ by
        have hEq : AdjClass.ofSymMat (A_fam i) (hA i).noIsolated =
            AdjClass.ofSymMat (A_fam (e i)) (hA (e i)).noIsolated :=
          congrArg Subtype.val (he i).symm
        exact (card_matrixIso_eq_autCard (AdjClass.ofSymMat_eq_iff.mp hEq)).trans
          ((AdjClass.autCard_ofSymMat (A_fam (e i)) (hA (e i)).noIsolated).symm.trans
            (congrArg AdjClass.autCard hEq.symm))
      rw [Finset.prod_congr rfl fun i _ ↦ hcard i]
      have hmaps : ∀ i ∈ (Finset.univ : Finset I₀), c i ∈ μ.support := fun i _ ↦ by
        rw [hμ_def]; exact mem_support_decompMulEquiv_prod c i
      rw [← Finset.prod_fiberwise_of_maps_to (M := ℕ) hmaps (fun i ↦ (c i).1.autCard)]
      apply Finset.prod_congr rfl
      intro a _
      rw [Finset.prod_congr rfl fun i hi ↦ congrArg (fun d : ConnClass ↦ d.1.autCard)
        (Finset.mem_filter.mp hi).2]
      rw [Finset.prod_const]
      congr 1
      rw [← hfib_card a]
    · simp only [he, ↓reduceIte]
      push Not at he
      obtain ⟨i₀, hi₀⟩ := he
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun φ ↦ hi₀ (Subtype.ext (AdjClass.ofSymMat_eq_iff.mpr ⟨φ⟩).symm)⟩
  simp only [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  let PresPerm := {e : Equiv.Perm I₀ // ∀ i : I₀, c (e i) = c i}
  let FiberPerms := ∀ a : μ.support, Equiv.Perm (fiber a.1)
  have hpermEquiv : PresPerm ≃ FiberPerms :=
    { toFun := fun ⟨e, he⟩ a ↦
        { toFun := fun ⟨i, hi⟩ ↦
            ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (he i).trans (Finset.mem_filter.mp hi).2⟩⟩
          invFun := fun ⟨i, hi⟩ ↦
            ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ((he (e.symm i)).symm.trans (by simp)).trans (Finset.mem_filter.mp hi).2⟩⟩
          left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (e.symm_apply_apply i)
          right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (e.apply_symm_apply i) }
      invFun := fun σ ↦
        ⟨{  toFun := fun i ↦
              have hs : c i ∈ μ.support := hμ_def ▸ mem_support_decompMulEquiv_prod c i
              have hf : i ∈ fiber (c i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
              (σ ⟨c i, hs⟩ ⟨i, hf⟩).1
            invFun := fun i ↦
              have hs : c i ∈ μ.support := hμ_def ▸ mem_support_decompMulEquiv_prod c i
              have hf : i ∈ fiber (c i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
              ((σ ⟨c i, hs⟩).symm ⟨i, hf⟩).1
            left_inv := fun i ↦ by
              dsimp only
              have hs : c i ∈ μ.support := hμ_def ▸ mem_support_decompMulEquiv_prod c i
              have hf : i ∈ fiber (c i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
              let y := σ ⟨c i, hs⟩ ⟨i, hf⟩
              have hcy : c y.1 = c i := (Finset.mem_filter.mp y.2).2
              have hsig : ∀ {a b : μ.support} (hab : a = b) (x : I₀)
                  (hx₁ : x ∈ fiber a.1) (hx₂ : x ∈ fiber b.1),
                  ((σ b).symm ⟨x, hx₂⟩).1 = ((σ a).symm ⟨x, hx₁⟩).1 := by
                intro a b hab x hx₁ hx₂; subst hab; rfl
              rw [hsig (Subtype.ext hcy.symm) y.1 y.2 _]
              exact congrArg Subtype.val ((σ ⟨c i, hs⟩).symm_apply_apply ⟨i, hf⟩)
            right_inv := fun i ↦ by
              dsimp only
              have hs : c i ∈ μ.support := hμ_def ▸ mem_support_decompMulEquiv_prod c i
              have hf : i ∈ fiber (c i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
              let y := (σ ⟨c i, hs⟩).symm ⟨i, hf⟩
              have hcy : c y.1 = c i := (Finset.mem_filter.mp y.2).2
              have hsig : ∀ {a b : μ.support} (hab : a = b) (x : I₀)
                  (hx₁ : x ∈ fiber a.1) (hx₂ : x ∈ fiber b.1),
                  (σ b ⟨x, hx₂⟩).1 = (σ a ⟨x, hx₁⟩).1 := by
                intro a b hab x hx₁ hx₂; subst hab; rfl
              rw [hsig (Subtype.ext hcy.symm) y.1 y.2 _]
              exact congrArg Subtype.val ((σ ⟨c i, hs⟩).apply_symm_apply ⟨i, hf⟩) },
          fun i ↦ by
            dsimp only
            have hs : c i ∈ μ.support := hμ_def ▸ mem_support_decompMulEquiv_prod c i
            have hf : i ∈ fiber (c i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
            exact (Finset.mem_filter.mp (σ ⟨c i, hs⟩ ⟨i, hf⟩).2).2⟩
      left_inv := fun ⟨e, he⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
      right_inv := fun σ ↦ funext fun a ↦ Equiv.ext fun ⟨i, hi⟩ ↦ by
        dsimp only
        have hci : c i = a.1 := (Finset.mem_filter.mp hi).2
        have hsig : ∀ {b : μ.support} (hb : b = a) (x : I₀)
            (hx₁ : x ∈ fiber b.1) (hx₂ : x ∈ fiber a.1),
            (σ b ⟨x, hx₁⟩).1 = (σ a ⟨x, hx₂⟩).1 := by
          intro b hb x hx₁ hx₂; subst hb; rfl
        exact Subtype.ext (hsig (Subtype.ext hci) i _ hi) }
  have hcardFilt : (Finset.univ.filter fun e : Equiv.Perm I₀ ↦ ∀ i : I₀, c (e i) = c i).card =
      ∏ a ∈ μ.support, Nat.factorial (μ a) := by
    calc (Finset.univ.filter fun e : Equiv.Perm I₀ ↦ ∀ i : I₀, c (e i) = c i).card
        = Fintype.card PresPerm := by convert (Fintype.card_subtype _).symm
      _ = Fintype.card FiberPerms := Fintype.card_congr hpermEquiv
      _ = ∏ a ∈ μ.support, Nat.factorial (μ a) := by
            rw [Fintype.card_pi]
            simp_rw [Fintype.card_perm, Fintype.card_coe, hfib_card]
            exact Finset.prod_coe_sort μ.support fun a ↦ Nat.factorial (μ a)
  rw [Finset.prod_mul_distrib]
  have hL : (Finset.univ.filter fun x : Equiv.Perm I₀ ↦ ∀ i : I₀, c (x i) = c i).card =
      ∏ a ∈ μ.support, Nat.factorial (μ a) := by
    convert hcardFilt
  rw [hL]

private lemma exists_sigmaSum_conn_rep (x : AdjClass) :
    ∃ (I₀ : Type) (_ : Fintype I₀) (U : I₀ → Type) (_ : ∀ i, Fintype (U i))
      (A_fam : ∀ i : I₀, SymMat (U i)) (hA : ∀ i, (A_fam i).IsConn),
      x = AdjClass.ofSymMat (SymMat.sigmaSum A_fam)
        ((SymMat.noIsolated_sigmaSum_iff A_fam).mpr fun i ↦ (hA i).noIsolated) := by
  classical
  let μ : ConnClass →₀ ℕ := Multiplicative.toAdd (AdjClass.decompMulEquiv x)
  let rep (a : ConnClass) := AdjClass.exists_rep a.1
  let I₀ : Type := Σ a : μ.support, Fin (μ a.1)
  let U : I₀ → Type := fun p ↦ Fin (rep p.1.1).choose
  let A_fam : ∀ p : I₀, SymMat (U p) := fun p ↦ (rep p.1.1).choose_spec.choose
  have hNo : ∀ p : I₀, (A_fam p).NoIsolated := fun p ↦ (rep p.1.1).choose_spec.choose_spec.choose
  have hEq : ∀ p : I₀, p.1.1.1 = AdjClass.ofSymMat (A_fam p) (hNo p) :=
    fun p ↦ (rep p.1.1).choose_spec.choose_spec.choose_spec
  have hConn : ∀ p : I₀, (A_fam p).IsConn := fun p ↦
    (AdjClass.isConn_ofSymMat (A_fam p) (hNo p)).mp (hEq p ▸ p.1.1.2)
  refine ⟨I₀, inferInstance, U, fun _ ↦ inferInstance, A_fam, hConn, ?_⟩
  rw [AdjClass.ofSymMat_sigmaSum A_fam fun p ↦ (hConn p).noIsolated]
  have hprod : (∏ p : I₀, AdjClass.ofSymMat (A_fam p) (hConn p).noIsolated) =
      ∏ a ∈ μ.support, a.1 ^ μ a := by
    have h1 : (∏ p : I₀, AdjClass.ofSymMat (A_fam p) (hConn p).noIsolated) =
        ∏ p : I₀, p.1.1.1 := Finset.prod_congr rfl fun p _ ↦ (hEq p).symm
    rw [h1, Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Finset.prod_coe_sort μ.support fun a ↦ a.1 ^ μ a
  rw [hprod]
  apply AdjClass.decompMulEquiv.injective
  apply Multiplicative.toAdd.injective
  rw [map_prod, toAdd_prod]
  simp_rw [map_pow, toAdd_pow, fun a : ConnClass ↦ a.2.decompMulEquiv_apply, toAdd_ofAdd]
  have hsum : (∑ a ∈ μ.support, μ a • Finsupp.single a 1) = μ := by
    rw [Finset.sum_congr rfl fun a _ ↦ ?_]
    · exact Finsupp.sum_single μ
    · ext d; simp [Finsupp.single_apply]
  exact hsum.symm

/-- Universal `AdjClass` formula for `x.autCard` in terms of its connected-component multiplicity
vector `μ = toAdd (AdjClass.decompMulEquiv x)`. -/
theorem autCard_eq_prod_factorial (x : AdjClass) :
    let μ := Multiplicative.toAdd (AdjClass.decompMulEquiv x)
    x.autCard = ∏ a ∈ μ.support, Nat.factorial (μ a) * a.1.autCard ^ (μ a) := by
  intro μ
  obtain ⟨I₀, _, U, _, A_fam, hA, rfl⟩ := exists_sigmaSum_conn_rep x
  exact autCard_sigmaSum_conn hA

/-- Key combinatorial-automorphism identity underlying `HAdjInsert ≃ₐc[ℂ] HAdjDual`:
for every factorization `(p.1, p.2) ∈ x.factorPairs`, multiplying `(p.1.autCard * p.2.autCard)`
by the componentwise binomial weight `∏_{a ∈ supp μ} \binom{μ(a)}{μ₁(a)}` gives `x.autCard`. -/
theorem choose_prod_mul_autCard_eq {x : AdjClass} {p : AdjClass × AdjClass}
    (hp : p ∈ x.factorPairs) :
    let μ : ConnClass →₀ ℕ := Multiplicative.toAdd (AdjClass.decompMulEquiv x)
    let μ₁ : ConnClass →₀ ℕ := Multiplicative.toAdd (AdjClass.decompMulEquiv p.1)
    (∏ a ∈ μ.support, (μ a).choose (μ₁ a)) * (p.1.autCard * p.2.autCard) = x.autCard := by
  classical
  intro μ μ₁
  let μ₂ : ConnClass →₀ ℕ := Multiplicative.toAdd (AdjClass.decompMulEquiv p.2)
  have hadd : μ₁ + μ₂ = μ := by
    dsimp only [μ₁, μ₂, μ]
    rw [← toAdd_mul, ← map_mul, AdjClass.mem_factorPairs_iff.mp hp]
  have hsub₁ : μ₁.support ⊆ μ.support := fun a ha ↦ by
    rw [Finsupp.mem_support_iff] at ha ⊢
    have hval := congrArg (fun f : ConnClass →₀ ℕ ↦ f a) hadd
    simp only [Finsupp.coe_add, Pi.add_apply] at hval
    omega
  have hsub₂ : μ₂.support ⊆ μ.support := fun a ha ↦ by
    rw [Finsupp.mem_support_iff] at ha ⊢
    have hval := congrArg (fun f : ConnClass →₀ ℕ ↦ f a) hadd
    simp only [Finsupp.coe_add, Pi.add_apply] at hval
    omega
  have hp1 : p.1.autCard = ∏ a ∈ μ.support, Nat.factorial (μ₁ a) * a.1.autCard ^ (μ₁ a) := by
    rw [autCard_eq_prod_factorial p.1]
    exact Finset.prod_subset hsub₁ fun a _ ha ↦ by
      rw [Finsupp.notMem_support_iff.mp ha, Nat.factorial_zero, pow_zero, mul_one]
  have hp2 : p.2.autCard = ∏ a ∈ μ.support, Nat.factorial (μ₂ a) * a.1.autCard ^ (μ₂ a) := by
    rw [autCard_eq_prod_factorial p.2]
    exact Finset.prod_subset hsub₂ fun a _ ha ↦ by
      rw [Finsupp.notMem_support_iff.mp ha, Nat.factorial_zero, pow_zero, mul_one]
  rw [hp1, hp2, autCard_eq_prod_factorial x, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have ha : μ₁ a + μ₂ a = μ a := congrArg (fun f : ConnClass →₀ ℕ ↦ f a) hadd
  have hle : μ₁ a ≤ μ a := ha ▸ Nat.le_add_right _ _
  have hsub : μ a - μ₁ a = μ₂ a := by omega
  have hch := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hch
  calc
    (μ a).choose (μ₁ a) *
        (Nat.factorial (μ₁ a) * a.1.autCard ^ μ₁ a *
          (Nat.factorial (μ₂ a) * a.1.autCard ^ μ₂ a))
        = ((μ a).choose (μ₁ a) * Nat.factorial (μ₁ a) * Nat.factorial (μ₂ a)) *
            (a.1.autCard ^ μ₁ a * a.1.autCard ^ μ₂ a) := by ring
    _ = Nat.factorial (μ a) * a.1.autCard ^ (μ₁ a + μ₂ a) := by rw [hch, pow_add]
    _ = Nat.factorial (μ a) * a.1.autCard ^ μ a := by rw [ha]

/-! ### Coproduct `Δ₁` (Definition 4.2, Eq. (4.9)), bialgebra isomorphism, and Theorems 4.3–4.4 -/

/-- Binomial componentwise multiplicity weight `∏_a \binom{μ(a)}{μ₁(a)}` for `Δ₁`. -/
noncomputable def comulWeight (x : AdjClass) (p : AdjClass × AdjClass) : ℕ :=
  let μ : ConnClass →₀ ℕ := Multiplicative.toAdd (AdjClass.decompMulEquiv x)
  let μ₁ : ConnClass →₀ ℕ := Multiplicative.toAdd (AdjClass.decompMulEquiv p.1)
  ∏ a ∈ μ.support, (μ a).choose (μ₁ a)

/-- Underlying `ℂ`-linear coproduct `Δ₁ : HAdjInsert →ₗ[ℂ] HAdjInsert ⊗[ℂ] HAdjInsert`. -/
noncomputable def comulInsertLinear : HAdjInsert →ₗ[ℂ] HAdjInsert ⊗[ℂ] HAdjInsert :=
  hadjInsertBasis.constr ℂ fun x ↦
    ∑ p ∈ x.factorPairs, comulWeight x p •
      (HAdjInsert.single p.1 1 ⊗ₜ[ℂ] HAdjInsert.single p.2 1)

/-- Underlying `ℂ`-linear counit `η : HAdjInsert →ₗ[ℂ] ℂ`. -/
noncomputable def counitInsertLinear : HAdjInsert →ₗ[ℂ] ℂ :=
  hadjInsertBasis.constr ℂ fun x ↦ @ite ℂ (x = 1) (Classical.propDecidable _) 1 0

private lemma comulInsertLinear_single (x : AdjClass) :
    comulInsertLinear (HAdjInsert.single x 1) =
      ∑ p ∈ x.factorPairs, comulWeight x p •
        (HAdjInsert.single p.1 1 ⊗ₜ[ℂ] HAdjInsert.single p.2 1) := by
  rw [← hadjInsertBasis_apply x, comulInsertLinear, Module.Basis.constr_basis]

private lemma counitInsertLinear_single (x : AdjClass) :
    counitInsertLinear (HAdjInsert.single x 1) =
      @ite ℂ (x = 1) (Classical.propDecidable _) 1 0 := by
  rw [← hadjInsertBasis_apply x, counitInsertLinear, Module.Basis.constr_basis]

private lemma map_scaledDualEquiv_comulInsertLinear :
    _root_.TensorProduct.map scaledDualEquiv.toLinearMap scaledDualEquiv.toLinearMap ∘ₗ
        comulInsertLinear =
      Coalgebra.comul (R := ℂ) (A := HAdjDual) ∘ₗ scaledDualEquiv.toLinearMap := by
  apply hadjInsert_linearMap_ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    prop_4_3_scaledDualEquiv_single, map_smul, prop_4_1_comul_dualBasis,
    comulInsertLinear_single, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [map_nsmul, _root_.TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply, prop_4_3_scaledDualEquiv_single, prop_4_3_scaledDualEquiv_single,
    _root_.TensorProduct.smul_tmul_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have hwt := choose_prod_mul_autCard_eq hp
  dsimp only [comulWeight]
  exact_mod_cast hwt

private lemma counit_comp_scaledDualEquiv :
    Coalgebra.counit (R := ℂ) (A := HAdjDual) ∘ₗ scaledDualEquiv.toLinearMap =
      counitInsertLinear := by
  classical
  apply hadjInsert_linearMap_ext
  intro x
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, prop_4_3_scaledDualEquiv_single,
    map_smul, hadjDual_counit_dualBasis, counitInsertLinear_single]
  by_cases hx : x = 1
  · subst hx; simp [AdjClass.autCard_one]
  · simp [hx]

private lemma scaledDualTensorInj :
    Function.Injective
      (Algebra.TensorProduct.map scaledDualEquiv.toAlgHom scaledDualEquiv.toAlgHom) :=
  (Algebra.TensorProduct.congr scaledDualEquiv scaledDualEquiv).injective

private lemma comulInsertLinear_one : comulInsertLinear (1 : HAdjInsert) = 1 := by
  apply scaledDualTensorInj
  have h := LinearMap.congr_fun map_scaledDualEquiv_comulInsertLinear (1 : HAdjInsert)
  have hmap : Algebra.TensorProduct.map scaledDualEquiv.toAlgHom scaledDualEquiv.toAlgHom
      (comulInsertLinear (1 : HAdjInsert)) =
      (_root_.TensorProduct.map scaledDualEquiv.toLinearMap scaledDualEquiv.toLinearMap ∘ₗ
        comulInsertLinear) 1 := rfl
  rw [hmap, h, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one, Bialgebra.comul_one,
    map_one]

private lemma comulInsertLinear_mul (a b : HAdjInsert) :
    comulInsertLinear (a * b) = comulInsertLinear a * comulInsertLinear b := by
  apply scaledDualTensorInj
  have hL := LinearMap.congr_fun map_scaledDualEquiv_comulInsertLinear (a * b)
  have ha := LinearMap.congr_fun map_scaledDualEquiv_comulInsertLinear a
  have hb := LinearMap.congr_fun map_scaledDualEquiv_comulInsertLinear b
  have hmap (z : HAdjInsert ⊗[ℂ] HAdjInsert) :
      Algebra.TensorProduct.map scaledDualEquiv.toAlgHom scaledDualEquiv.toAlgHom z =
        _root_.TensorProduct.map scaledDualEquiv.toLinearMap scaledDualEquiv.toLinearMap z := rfl
  rw [map_mul (Algebra.TensorProduct.map scaledDualEquiv.toAlgHom scaledDualEquiv.toAlgHom),
    hmap, hmap, hmap, ← LinearMap.comp_apply (g := comulInsertLinear), hL,
    ← LinearMap.comp_apply (g := comulInsertLinear), ha,
    ← LinearMap.comp_apply (g := comulInsertLinear), hb, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
    map_mul scaledDualEquiv, Bialgebra.comul_mul]

private lemma counitInsertLinear_one : counitInsertLinear (1 : HAdjInsert) = 1 := by
  rw [← HAdjInsert.single_one_one, counitInsertLinear_single]
  simp

private lemma counitInsertLinear_mul (a b : HAdjInsert) :
    counitInsertLinear (a * b) = counitInsertLinear a * counitInsertLinear b := by
  have h := LinearMap.congr_fun counit_comp_scaledDualEquiv
  have h1 := h (a * b)
  have ha := h a
  have hb := h b
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] at h1 ha hb
  rw [← h1, ← ha, ← hb, map_mul, Bialgebra.counit_mul]

/-- Comultiplication `ℂ`-algebra homomorphism `Δ₁ : HAdjInsert →ₐ[ℂ] HAdjInsert ⊗[ℂ] HAdjInsert`
(`main.tex` Def. 4.2, Eq. (4.9) & Thm. 4.4, Eq. (4.11)). -/
noncomputable def comulInsertAlgHom : HAdjInsert →ₐ[ℂ] HAdjInsert ⊗[ℂ] HAdjInsert :=
  AlgHom.ofLinearMap comulInsertLinear comulInsertLinear_one comulInsertLinear_mul

/-- Counit `ℂ`-algebra homomorphism `η : HAdjInsert →ₐ[ℂ] ℂ`. -/
noncomputable def counitInsertAlgHom : HAdjInsert →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap counitInsertLinear counitInsertLinear_one counitInsertLinear_mul

lemma comulInsertAlgHom_coassoc :
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdjInsert HAdjInsert HAdjInsert).toAlgHom.comp
        ((Algebra.TensorProduct.map comulInsertAlgHom (.id ℂ HAdjInsert)).comp
          comulInsertAlgHom) =
      (Algebra.TensorProduct.map (.id ℂ HAdjInsert) comulInsertAlgHom).comp
        comulInsertAlgHom := by
  apply AlgHom.toLinearMap_injective
  let S₃ : (HAdjInsert ⊗[ℂ] (HAdjInsert ⊗[ℂ] HAdjInsert)) →ₗ[ℂ]
      (HAdjDual ⊗[ℂ] (HAdjDual ⊗[ℂ] HAdjDual)) :=
    _root_.TensorProduct.map scaledDualEquiv.toLinearMap
      (_root_.TensorProduct.map scaledDualEquiv.toLinearMap scaledDualEquiv.toLinearMap)
  have hInj : Function.Injective S₃ :=
    (Algebra.TensorProduct.congr scaledDualEquiv
      (Algebra.TensorProduct.congr scaledDualEquiv scaledDualEquiv)).injective
  refine LinearMap.ext fun a ↦ hInj ?_
  let lhsAlg := (Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdjInsert HAdjInsert HAdjInsert).toAlgHom.comp
    ((Algebra.TensorProduct.map comulInsertAlgHom (.id ℂ HAdjInsert)).comp comulInsertAlgHom)
  let rhsAlg := (Algebra.TensorProduct.map (.id ℂ HAdjInsert) comulInsertAlgHom).comp
    comulInsertAlgHom
  have hS : (S₃ ∘ₗ lhsAlg.toLinearMap) a = (S₃ ∘ₗ rhsAlg.toLinearMap) a := by
    let e := scaledDualEquiv.toLinearMap
    have h₁ : S₃ ∘ₗ (_root_.TensorProduct.assoc ℂ HAdjInsert HAdjInsert HAdjInsert).toLinearMap =
        (_root_.TensorProduct.assoc ℂ HAdjDual HAdjDual HAdjDual).toLinearMap ∘ₗ
          _root_.TensorProduct.map (_root_.TensorProduct.map e e) e := by
      apply _root_.TensorProduct.ext_threefold; intro u v w; rfl
    have h₂ : _root_.TensorProduct.map (_root_.TensorProduct.map e e) e ∘ₗ
        _root_.TensorProduct.map comulInsertLinear LinearMap.id =
        _root_.TensorProduct.map (Coalgebra.comul (R := ℂ) (A := HAdjDual)) LinearMap.id ∘ₗ
          _root_.TensorProduct.map e e := by
      rw [← _root_.TensorProduct.map_comp, ← _root_.TensorProduct.map_comp, LinearMap.id_comp,
        LinearMap.comp_id]
      congr 1
      exact map_scaledDualEquiv_comulInsertLinear
    have h₃ : S₃ ∘ₗ _root_.TensorProduct.map LinearMap.id comulInsertLinear =
        _root_.TensorProduct.map LinearMap.id (Coalgebra.comul (R := ℂ) (A := HAdjDual)) ∘ₗ
          _root_.TensorProduct.map e e := by
      dsimp only [S₃]
      rw [← _root_.TensorProduct.map_comp, ← _root_.TensorProduct.map_comp, LinearMap.comp_id,
        LinearMap.id_comp]
      congr 1
      exact map_scaledDualEquiv_comulInsertLinear
    have hcom : _root_.TensorProduct.map e e ∘ₗ comulInsertLinear =
        Coalgebra.comul (R := ℂ) (A := HAdjDual) ∘ₗ e :=
      map_scaledDualEquiv_comulInsertLinear
    have hco : (_root_.TensorProduct.assoc ℂ HAdjDual HAdjDual HAdjDual).toLinearMap ∘ₗ
        _root_.TensorProduct.map (Coalgebra.comul (R := ℂ) (A := HAdjDual)) LinearMap.id ∘ₗ
          Coalgebra.comul (R := ℂ) (A := HAdjDual) =
        _root_.TensorProduct.map LinearMap.id (Coalgebra.comul (R := ℂ) (A := HAdjDual)) ∘ₗ
          Coalgebra.comul (R := ℂ) (A := HAdjDual) := by
      simpa only [LinearMap.rTensor_def, LinearMap.lTensor_def] using
        (Coalgebra.coassoc (R := ℂ) (A := HAdjDual))
    change S₃ ((_root_.TensorProduct.assoc ℂ HAdjInsert HAdjInsert HAdjInsert).toLinearMap
        ((_root_.TensorProduct.map comulInsertLinear LinearMap.id) (comulInsertLinear a))) =
      S₃ ((_root_.TensorProduct.map LinearMap.id comulInsertLinear) (comulInsertLinear a))
    calc
      S₃ ((_root_.TensorProduct.assoc ℂ HAdjInsert HAdjInsert HAdjInsert).toLinearMap
          ((_root_.TensorProduct.map comulInsertLinear LinearMap.id) (comulInsertLinear a)))
          = ((_root_.TensorProduct.assoc ℂ HAdjDual HAdjDual HAdjDual).toLinearMap ∘ₗ
              _root_.TensorProduct.map (_root_.TensorProduct.map e e) e)
              ((_root_.TensorProduct.map comulInsertLinear LinearMap.id)
                (comulInsertLinear a)) := by
            rw [← LinearMap.comp_apply, h₁]
      _ = (_root_.TensorProduct.assoc ℂ HAdjDual HAdjDual HAdjDual).toLinearMap
            ((_root_.TensorProduct.map (_root_.TensorProduct.map e e) e ∘ₗ
              _root_.TensorProduct.map comulInsertLinear LinearMap.id)
              (comulInsertLinear a)) := rfl
      _ = (_root_.TensorProduct.assoc ℂ HAdjDual HAdjDual HAdjDual).toLinearMap
            ((_root_.TensorProduct.map (Coalgebra.comul (R := ℂ) (A := HAdjDual)) LinearMap.id)
              ((_root_.TensorProduct.map e e ∘ₗ comulInsertLinear) a)) := by
            rw [h₂]; rfl
      _ = ((_root_.TensorProduct.assoc ℂ HAdjDual HAdjDual HAdjDual).toLinearMap ∘ₗ
            _root_.TensorProduct.map (Coalgebra.comul (R := ℂ) (A := HAdjDual)) LinearMap.id ∘ₗ
              Coalgebra.comul (R := ℂ) (A := HAdjDual)) (e a) := by
            rw [hcom]; rfl
      _ = (_root_.TensorProduct.map LinearMap.id (Coalgebra.comul (R := ℂ) (A := HAdjDual)) ∘ₗ
            Coalgebra.comul (R := ℂ) (A := HAdjDual)) (e a) := by
            rw [hco]
      _ = (_root_.TensorProduct.map LinearMap.id (Coalgebra.comul (R := ℂ) (A := HAdjDual)))
            ((_root_.TensorProduct.map e e ∘ₗ comulInsertLinear) a) := by
            rw [hcom]; rfl
      _ = (S₃ ∘ₗ _root_.TensorProduct.map LinearMap.id comulInsertLinear)
            (comulInsertLinear a) := by
            rw [h₃]; rfl
      _ = S₃ ((_root_.TensorProduct.map LinearMap.id comulInsertLinear)
            (comulInsertLinear a)) := rfl
  exact hS

lemma comulInsertAlgHom_rTensor_counit :
    (Algebra.TensorProduct.map counitInsertAlgHom (.id ℂ HAdjInsert)).comp comulInsertAlgHom =
      (Algebra.TensorProduct.lid ℂ HAdjInsert).symm := by
  apply AlgHom.toLinearMap_injective
  let e := scaledDualEquiv.toLinearMap
  have hInj : Function.Injective (_root_.TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) e) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ) scaledDualEquiv).injective
  refine LinearMap.ext fun a ↦ hInj ?_
  have hL : (_root_.TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) e ∘ₗ
      _root_.TensorProduct.map counitInsertLinear LinearMap.id ∘ₗ comulInsertLinear) a =
      ((_root_.TensorProduct.map (Coalgebra.counit (R := ℂ) (A := HAdjDual)) LinearMap.id) ∘ₗ
        Coalgebra.comul (R := ℂ) (A := HAdjDual)) (e a) := by
    have hm : _root_.TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) e ∘ₗ
        _root_.TensorProduct.map counitInsertLinear LinearMap.id =
        _root_.TensorProduct.map (Coalgebra.counit (R := ℂ) (A := HAdjDual)) LinearMap.id ∘ₗ
          _root_.TensorProduct.map e e := by
      apply _root_.TensorProduct.ext'; intro u v
      have hu : counitInsertLinear u = Coalgebra.counit (R := ℂ) (e u) :=
        (LinearMap.congr_fun counit_comp_scaledDualEquiv u).symm
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.id_apply, hu]
    change (_root_.TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) e ∘ₗ
        _root_.TensorProduct.map counitInsertLinear LinearMap.id) (comulInsertLinear a) = _
    rw [hm, LinearMap.comp_apply, ← LinearMap.comp_apply (g := comulInsertLinear),
      map_scaledDualEquiv_comulInsertLinear]
    rfl
  have hco := Coalgebra.rTensor_counit_comul (R := ℂ) (e a)
  rw [LinearMap.rTensor_def] at hco
  change _root_.TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) e
      ((_root_.TensorProduct.map counitInsertLinear LinearMap.id) (comulInsertLinear a)) =
    _root_.TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) e
      ((Algebra.TensorProduct.lid ℂ HAdjInsert).symm a)
  change (_root_.TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) e ∘ₗ
      _root_.TensorProduct.map counitInsertLinear LinearMap.id ∘ₗ comulInsertLinear) a = _
  rw [hL, LinearMap.comp_apply, hco]
  change (1 : ℂ) ⊗ₜ[ℂ] e a = _root_.TensorProduct.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) e (1 ⊗ₜ[ℂ] a)
  rw [_root_.TensorProduct.map_tmul, LinearMap.id_apply]

lemma comulInsertAlgHom_lTensor_counit :
    (Algebra.TensorProduct.map (.id ℂ HAdjInsert) counitInsertAlgHom).comp comulInsertAlgHom =
      (Algebra.TensorProduct.rid ℂ ℂ HAdjInsert).symm := by
  apply AlgHom.toLinearMap_injective
  let e := scaledDualEquiv.toLinearMap
  have hInj : Function.Injective (_root_.TensorProduct.map e (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) :=
    (Algebra.TensorProduct.congr scaledDualEquiv (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ)).injective
  refine LinearMap.ext fun a ↦ hInj ?_
  have hL : (_root_.TensorProduct.map e (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∘ₗ
      _root_.TensorProduct.map LinearMap.id counitInsertLinear ∘ₗ comulInsertLinear) a =
      ((_root_.TensorProduct.map LinearMap.id (Coalgebra.counit (R := ℂ) (A := HAdjDual))) ∘ₗ
        Coalgebra.comul (R := ℂ) (A := HAdjDual)) (e a) := by
    have hm : _root_.TensorProduct.map e (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∘ₗ
        _root_.TensorProduct.map LinearMap.id counitInsertLinear =
        _root_.TensorProduct.map LinearMap.id (Coalgebra.counit (R := ℂ) (A := HAdjDual)) ∘ₗ
          _root_.TensorProduct.map e e := by
      apply _root_.TensorProduct.ext'; intro u v
      have hv : counitInsertLinear v = Coalgebra.counit (R := ℂ) (e v) :=
        (LinearMap.congr_fun counit_comp_scaledDualEquiv v).symm
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.id_apply, hv]
    change (_root_.TensorProduct.map e (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∘ₗ
        _root_.TensorProduct.map LinearMap.id counitInsertLinear) (comulInsertLinear a) = _
    rw [hm, LinearMap.comp_apply, ← LinearMap.comp_apply (g := comulInsertLinear),
      map_scaledDualEquiv_comulInsertLinear]
    rfl
  have hco := Coalgebra.lTensor_counit_comul (R := ℂ) (e a)
  rw [LinearMap.lTensor_def] at hco
  change _root_.TensorProduct.map e (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      ((_root_.TensorProduct.map LinearMap.id counitInsertLinear) (comulInsertLinear a)) =
    _root_.TensorProduct.map e (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      ((Algebra.TensorProduct.rid ℂ ℂ HAdjInsert).symm a)
  change (_root_.TensorProduct.map e (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∘ₗ
      _root_.TensorProduct.map LinearMap.id counitInsertLinear ∘ₗ comulInsertLinear) a = _
  rw [hL, LinearMap.comp_apply, hco]
  change e a ⊗ₜ[ℂ] (1 : ℂ) = _root_.TensorProduct.map e (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (a ⊗ₜ[ℂ] 1)
  rw [_root_.TensorProduct.map_tmul, LinearMap.id_apply]

/-- Cocommutative `ℂ`-bialgebra structure `(HAdjInsert, •, {0}, Δ₁, η)` (`main.tex` line 4222). -/
noncomputable instance instBialgebraHAdjInsert : Bialgebra ℂ HAdjInsert :=
  Bialgebra.ofAlgHom comulInsertAlgHom counitInsertAlgHom
    comulInsertAlgHom_coassoc comulInsertAlgHom_rTensor_counit comulInsertAlgHom_lTensor_counit

theorem hadjInsert_comul_def :
    Coalgebra.comul (R := ℂ) (A := HAdjInsert) = comulInsertLinear := by rfl

theorem hadjInsert_counit_def :
    Coalgebra.counit (R := ℂ) (A := HAdjInsert) = counitInsertLinear := by rfl

@[simp]
theorem hadjInsert_comul_single (x : AdjClass) :
    Coalgebra.comul (R := ℂ) (HAdjInsert.single x 1) =
      ∑ p ∈ x.factorPairs, comulWeight x p •
        (HAdjInsert.single p.1 1 ⊗ₜ[ℂ] HAdjInsert.single p.2 1) :=
  comulInsertLinear_single x

@[simp]
theorem hadjInsert_counit_single (x : AdjClass) :
    Coalgebra.counit (R := ℂ) (HAdjInsert.single x 1) =
      @ite ℂ (x = 1) (Classical.propDecidable _) 1 0 :=
  counitInsertLinear_single x

theorem hadjInsert_counit_apply (a : HAdjInsert) :
    Coalgebra.counit (R := ℂ) a = a.toHAdj.coeff 1 := by
  classical
  have h : Coalgebra.counit (R := ℂ) (A := HAdjInsert) =
      (Finsupp.lapply (1 : AdjClass) ∘ₗ HAdj.coeffLinearEquiv.toLinearMap) ∘ₗ
        HAdjInsert.linearEquivHAdj.toLinearMap := by
    apply hadjInsert_linearMap_ext
    intro x
    rw [hadjInsert_counit_single, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap]
    change _ = (Finsupp.lapply 1) (HAdj.coeffLinearEquiv (HAdjInsert.single x 1).toHAdj)
    rw [HAdjInsert.toHAdj_single, HAdj.coeffLinearEquiv_apply, HAdj.coeff_single,
      Finsupp.lapply_apply, Finsupp.single_apply]
    by_cases hx : x = 1 <;> simp [hx]
  exact LinearMap.congr_fun h a

/-- Repaired full bialgebra isomorphism `HAdjInsert ≃ₐc[ℂ] HAdjDual` (`main.tex` Prop. 4.3,
lines 3977–3981 & 3995–4014). -/
noncomputable def scaledDualBialgEquiv : HAdjInsert ≃ₐc[ℂ] HAdjDual :=
  BialgEquiv.ofAlgEquiv scaledDualEquiv
    (AlgHom.toLinearMap_injective counit_comp_scaledDualEquiv)
    (AlgHom.toLinearMap_injective map_scaledDualEquiv_comulInsertLinear)

@[simp]
theorem scaledDualBialgEquiv_apply (a : HAdjInsert) :
    scaledDualBialgEquiv a = scaledDualEquiv a := by
  simp [scaledDualBialgEquiv]

/-- Cocommutativity of `(HAdjInsert, •, {0}, Δ₁, η)` (`main.tex` lines 4031–4032). -/
instance instIsCocommHAdjInsert : Coalgebra.IsCocomm ℂ HAdjInsert where
  comm_comp_comul := LinearMap.ext fun a ↦ scaledDualTensorInj <| by
    have hnat : _root_.TensorProduct.map scaledDualEquiv.toLinearMap
          scaledDualEquiv.toLinearMap ∘ₗ
        (_root_.TensorProduct.comm ℂ HAdjInsert HAdjInsert).toLinearMap =
        (_root_.TensorProduct.comm ℂ HAdjDual HAdjDual).toLinearMap ∘ₗ
          _root_.TensorProduct.map scaledDualEquiv.toLinearMap scaledDualEquiv.toLinearMap := by
      apply _root_.TensorProduct.ext'; intro u v; rfl
    change (_root_.TensorProduct.map scaledDualEquiv.toLinearMap scaledDualEquiv.toLinearMap)
        ((_root_.TensorProduct.comm ℂ HAdjInsert HAdjInsert).toLinearMap
          (Coalgebra.comul (R := ℂ) a)) =
      (_root_.TensorProduct.map scaledDualEquiv.toLinearMap scaledDualEquiv.toLinearMap)
        (Coalgebra.comul (R := ℂ) a)
    rw [hadjInsert_comul_def, ← LinearMap.comp_apply, hnat, LinearMap.comp_apply,
      ← LinearMap.comp_apply (g := comulInsertLinear), map_scaledDualEquiv_comulInsertLinear]
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    exact LinearMap.congr_fun (Coalgebra.IsCocomm.comm_comp_comul (R := ℂ) (A := HAdjDual))
      (scaledDualEquiv a)

private noncomputable def dualToInsertLinear : HAdjDual →ₗ[ℂ] HAdjInsert :=
  hadjDualBasis.constr ℂ fun x ↦ HAdjInsert.single x 1

private lemma dualToInsertLinear_dualBasis (x : AdjClass) :
    dualToInsertLinear (dualBasis x) = HAdjInsert.single x 1 := by
  rw [← hadjDualBasis_apply x, dualToInsertLinear, Module.Basis.constr_basis]

/-- Definition 4.2 (`main.tex` lines 3998–4014, Eq. (4.9)): for any finite family of connected
components `c : Fin k → ConnClass`,
`Δ₁(∏ c_i) = ∑_{I ⊆ [k]} {∏_{i ∈ I} c_i} ⊗ {∏_{i ∈ Iᶜ} c_i}`. -/
theorem def_4_2_eq_4_9 {k : ℕ} (c : Fin k → ConnClass) :
    Coalgebra.comul (R := ℂ) (HAdjInsert.single (∏ i : Fin k, (c i).1) 1) =
      ∑ I : Finset (Fin k),
        HAdjInsert.single (∏ i ∈ I, (c i).1) 1 ⊗ₜ[ℂ]
          HAdjInsert.single (∏ i ∈ Iᶜ, (c i).1) 1 := by
  have h := congrArg (_root_.TensorProduct.map dualToInsertLinear dualToInsertLinear)
    (prop_4_1_subset_sum_weighted c)
  simp only [map_sum, _root_.TensorProduct.map_tmul, dualToInsertLinear_dualBasis,
    map_nsmul] at h
  rw [hadjInsert_comul_single]
  exact h.symm

/-- Proper-subset split form of Definition 4.2 / Equation (4.9) (`main.tex`:4005–4010) for `1 ≤ k`,
separating `{M} ⊗ {0} + {0} ⊗ {M}` from proper nonempty subsets `I ⊂ [k], Iᶜ ≠ ∅`. -/
theorem def_4_2_eq_4_9_split {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ConnClass) :
    let x : AdjClass := ∏ i : Fin k, (c i).1
    Coalgebra.comul (R := ℂ) (HAdjInsert.single x 1) =
      HAdjInsert.single x 1 ⊗ₜ[ℂ] (1 : HAdjInsert) +
        (1 : HAdjInsert) ⊗ₜ[ℂ] HAdjInsert.single x 1 +
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).filter
            (fun I ↦ I ≠ ∅ ∧ I ≠ (Finset.univ : Finset (Fin k))),
          HAdjInsert.single (∏ i ∈ I, (c i).1) 1 ⊗ₜ[ℂ]
            HAdjInsert.single (∏ i ∈ Iᶜ, (c i).1) 1 := by
  classical
  intro x
  have h := congrArg (_root_.TensorProduct.map dualToInsertLinear dualToInsertLinear)
    (prop_4_1_subset_sum_proper_weighted hk c)
  simp only [map_sum, _root_.TensorProduct.map_tmul, dualToInsertLinear_dualBasis,
    map_nsmul] at h
  rw [hadjInsert_comul_single]
  dsimp only [comulWeight]
  have hx1 : x ≠ 1 := fun hx1 ↦ by
    have hd := congrArg AdjClass.degree hx1
    rw [AdjClass.degree_one, AdjClass.degree_prod] at hd
    have hpos := Finset.sum_pos (fun i (_ : i ∈ Finset.univ) ↦ (c i).2.degree_pos)
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    omega
  let S := @Finset.filter _ (fun p : AdjClass × AdjClass ↦ p.1 ≠ 1 ∧ p.2 ≠ 1)
    (Classical.decPred _) x.factorPairs
  have hne : (x, (1 : AdjClass)) ≠ (1, x) := fun hpair ↦ hx1 (congrArg Prod.fst hpair)
  have hcov : x.factorPairs = insert (x, 1) (insert (1, x) S) := by
    ext p
    simp only [Finset.mem_insert, S, @Finset.mem_filter _ _ (Classical.decPred _),
      AdjClass.mem_factorPairs_iff]
    constructor
    · intro hp
      by_cases hp1 : p.1 = 1
      · right; left; exact Prod.ext hp1 (by rwa [hp1, one_mul] at hp)
      · by_cases hp2 : p.2 = 1
        · left; exact Prod.ext (by rwa [hp2, mul_one] at hp) hp2
        · right; right; exact ⟨hp, hp1, hp2⟩
    · rintro (rfl | rfl | ⟨hp, _, _⟩); exacts [mul_one x, one_mul x, hp]
  have hnot1 : (x, (1 : AdjClass)) ∉ insert (1, x) S := by
    simp only [Finset.mem_insert, S, @Finset.mem_filter _ _ (Classical.decPred _)]
    rintro (hpair | ⟨_, _, hne1⟩)
    · exact hne hpair
    · exact hne1 rfl
  have hnot2 : ((1 : AdjClass), x) ∉ S := by
    simp only [S, @Finset.mem_filter _ _ (Classical.decPred _)]
    rintro ⟨_, hne1, _⟩
    exact hne1 rfl
  rw [hcov, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
  have hw1 : (∏ a ∈ (Multiplicative.toAdd (AdjClass.decompMulEquiv x)).support,
      ((Multiplicative.toAdd (AdjClass.decompMulEquiv x)) a).choose
        ((Multiplicative.toAdd (AdjClass.decompMulEquiv x)) a)) = 1 :=
    Finset.prod_eq_one fun a _ ↦ Nat.choose_self _
  have hw2 : (∏ a ∈ (Multiplicative.toAdd (AdjClass.decompMulEquiv x)).support,
      ((Multiplicative.toAdd (AdjClass.decompMulEquiv x)) a).choose
        ((Multiplicative.toAdd (AdjClass.decompMulEquiv (1 : AdjClass))) a)) = 1 :=
    Finset.prod_eq_one fun a _ ↦ by simp
  rw [hw1, hw2, one_nsmul, one_nsmul, HAdjInsert.single_one_one, ← h, add_assoc]

/-- Theorem 4.3 (`main.tex` lines 4035–4042, Eq. (4.10)): coassociativity of `Δ₁`. -/
theorem thm_4_3_comulInsert_coassoc :
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdjInsert HAdjInsert HAdjInsert).toAlgHom.comp
        ((Algebra.TensorProduct.map comulInsertAlgHom (.id ℂ HAdjInsert)).comp
          comulInsertAlgHom) =
      (Algebra.TensorProduct.map (.id ℂ HAdjInsert) comulInsertAlgHom).comp
        comulInsertAlgHom :=
  comulInsertAlgHom_coassoc

/-- Ordered 3-part disjoint decompositions `(I₁, I₂, I₃)` of `Fin k` (`main.tex` lines
4055–4062). -/
abbrev OrderedThreePart (k : ℕ) : Type :=
  {T : Finset (Fin k) × Finset (Fin k) × Finset (Fin k) //
    T.1 ∪ T.2.1 ∪ T.2.2 = Finset.univ ∧
    Disjoint T.1 T.2.1 ∧ Disjoint T.1 T.2.2 ∧ Disjoint T.2.1 T.2.2}

/-- Explicit 3-part partition expansion from the proof of Theorem 4.3 (`main.tex` lines
4052–4063): `(1 ⊗ Δ₁) Δ₁ {M} = ∑_{I₁ ⊔ I₂ ⊔ I₃ = [k]} {M_{I₁}} ⊗ {M_{I₂}} ⊗ {M_{I₃}}`. -/
theorem thm_4_3_comulInsert_threePart {k : ℕ} (c : Fin k → ConnClass) :
    let x : AdjClass := ∏ i : Fin k, (c i).1
    (_root_.TensorProduct.map LinearMap.id (Coalgebra.comul (R := ℂ) (A := HAdjInsert)))
        (Coalgebra.comul (R := ℂ) (HAdjInsert.single x 1)) =
      ∑ T : OrderedThreePart k,
        HAdjInsert.single (∏ i ∈ T.1.1, (c i).1) 1 ⊗ₜ[ℂ]
          (HAdjInsert.single (∏ i ∈ T.1.2.1, (c i).1) 1 ⊗ₜ[ℂ]
            HAdjInsert.single (∏ i ∈ T.1.2.2, (c i).1) 1) := by
  classical
  intro x
  rw [def_4_2_eq_4_9 c, map_sum]
  have hRHS : ∀ I : Finset (Fin k),
      (_root_.TensorProduct.map (LinearMap.id : HAdjInsert →ₗ[ℂ] HAdjInsert)
          (Coalgebra.comul (R := ℂ) (A := HAdjInsert)))
        (HAdjInsert.single (∏ i ∈ I, (c i).1) 1 ⊗ₜ[ℂ]
          HAdjInsert.single (∏ i ∈ Iᶜ, (c i).1) 1) =
      ∑ J : Finset (↥Iᶜ),
        HAdjInsert.single (∏ i ∈ I, (c i).1) 1 ⊗ₜ[ℂ]
          (HAdjInsert.single (∏ j ∈ J, (c j.1).1) 1 ⊗ₜ[ℂ]
            HAdjInsert.single (∏ j ∈ Jᶜ, (c j.1).1) 1) := by
    intro I
    let eI : ↥Iᶜ ≃ Fin (Fintype.card ↥Iᶜ) := Fintype.equivFin ↥Iᶜ
    have hProd : ∏ i ∈ Iᶜ, (c i).1 = ∏ m : Fin (Fintype.card ↥Iᶜ), (c (eI.symm m).1).1 := by
      rw [← Finset.prod_coe_sort Iᶜ]
      exact (Fintype.prod_equiv eI.symm _ _ fun _ ↦ rfl).symm
    rw [_root_.TensorProduct.map_tmul, LinearMap.id_apply, hProd,
      def_4_2_eq_4_9 (fun m ↦ c (eI.symm m).1), _root_.TensorProduct.tmul_sum]
    refine Fintype.sum_equiv (Equiv.finsetCongr eI.symm) _ _ fun K ↦ ?_
    congr 2
    · congr 1
      change ∏ i ∈ K, (c (eI.symm i).1).1 = ∏ j ∈ K.map eI.symm.toEmbedding, (c j.1).1
      rw [Finset.prod_map]; rfl
    · congr 1
      have hmap : (Equiv.finsetCongr eI.symm K)ᶜ = Kᶜ.map eI.symm.toEmbedding := by
        ext z
        simp only [Finset.mem_compl, Equiv.finsetCongr_apply, Finset.mem_map,
          Equiv.toEmbedding_apply]
        constructor
        · intro hz
          exact ⟨eI z, fun hm ↦ hz ⟨eI z, hm, eI.symm_apply_apply z⟩, eI.symm_apply_apply z⟩
        · rintro ⟨m, hm, rfl⟩ ⟨m', hm', hmm⟩
          exact hm (eI.symm.injective hmm ▸ hm')
      rw [hmap, Finset.prod_map]
      rfl
  simp_rw [hRHS]
  rw [← Fintype.sum_sigma (f := fun p : (Σ I : Finset (Fin k), Finset ↥Iᶜ) ↦
    HAdjInsert.single (∏ i ∈ p.1, (c i).1) 1 ⊗ₜ[ℂ]
      (HAdjInsert.single (∏ j ∈ p.2, (c j.1).1) 1 ⊗ₜ[ℂ]
        HAdjInsert.single (∏ j ∈ p.2ᶜ, (c j.1).1) 1))]
  let eqv : (Σ I : Finset (Fin k), Finset ↥Iᶜ) ≃ OrderedThreePart k :=
    { toFun := fun ⟨I, J⟩ ↦
        ⟨(I, J.map ⟨Subtype.val, Subtype.val_injective⟩,
            Jᶜ.map ⟨Subtype.val, Subtype.val_injective⟩),
          by
            ext i; simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
              Finset.mem_univ, iff_true]
            by_cases hi : i ∈ I
            · left; left; exact hi
            · by_cases hij : ⟨i, Finset.mem_compl.mpr hi⟩ ∈ J
              · left; right; exact ⟨⟨i, Finset.mem_compl.mpr hi⟩, hij, rfl⟩
              · right; exact ⟨⟨i, Finset.mem_compl.mpr hi⟩, Finset.mem_compl.mpr hij, rfl⟩,
          Finset.disjoint_left.mpr fun i hi hj ↦ by
            obtain ⟨⟨i', hi'⟩, _, rfl⟩ := Finset.mem_map.mp hj
            exact (Finset.mem_compl.mp hi') hi,
          Finset.disjoint_left.mpr fun i hi hj ↦ by
            obtain ⟨⟨i', hi'⟩, _, rfl⟩ := Finset.mem_map.mp hj
            exact (Finset.mem_compl.mp hi') hi,
          Finset.disjoint_left.mpr fun i hj₁ hj₂ ↦ by
            obtain ⟨a, haJ, haeq⟩ := Finset.mem_map.mp hj₁
            obtain ⟨b, hbJ, hbeq⟩ := Finset.mem_map.mp hj₂
            have hab : a = b := Subtype.ext (haeq.trans hbeq.symm)
            subst hab; exact (Finset.mem_compl.mp hbJ) haJ⟩
      invFun := fun T ↦
        ⟨T.1.1, T.1.2.1.subtype (· ∈ T.1.1ᶜ)⟩
      left_inv := fun ⟨I, J⟩ ↦ by
        ext1
        · rfl
        · refine heq_of_eq (Finset.ext fun ⟨i, hi⟩ ↦ ?_)
          rw [Finset.mem_subtype, Finset.mem_map]
          exact ⟨fun ⟨⟨x, hx⟩, hxJ, hxEq⟩ ↦
              (Subtype.ext hxEq : (⟨x, hx⟩ : ↥Iᶜ) = ⟨i, hi⟩) ▸ hxJ,
            fun h ↦ ⟨⟨i, hi⟩, h, rfl⟩⟩
      right_inv := fun ⟨⟨I₁, I₂, I₃⟩, hcov, h12, h13, h23⟩ ↦ Subtype.ext <| by
        ext1
        · rfl
        · ext1
          · ext i; rw [Finset.mem_map]
            refine ⟨fun ⟨⟨x, _⟩, hxm, hxeq⟩ ↦ hxeq ▸ (Finset.mem_subtype.mp hxm), fun hi₂ ↦ ?_⟩
            exact ⟨⟨i, Finset.mem_compl.mpr fun hi₁ ↦ Finset.disjoint_left.mp h12 hi₁ hi₂⟩,
              Finset.mem_subtype.mpr hi₂, rfl⟩
          · ext i; rw [Finset.mem_map]
            constructor
            · rintro ⟨⟨x, hx⟩, hxc, rfl⟩
              rw [Finset.mem_compl, Finset.mem_subtype] at hxc
              have hx₁ := Finset.mem_compl.mp hx
              have hu : x ∈ I₁ ∪ I₂ ∪ I₃ := hcov.symm ▸ Finset.mem_univ x
              simp only [Finset.mem_union] at hu
              rcases hu with (h1 | h2) | h3
              exacts [absurd h1 hx₁, absurd h2 hxc, h3]
            · intro hi₃
              refine ⟨⟨i, Finset.mem_compl.mpr fun hi₁ ↦ Finset.disjoint_left.mp h13 hi₁ hi₃⟩,
                ?_, rfl⟩
              rw [Finset.mem_compl, Finset.mem_subtype]
              exact fun hi₂ ↦ Finset.disjoint_left.mp h23 hi₂ hi₃ }
  refine Fintype.sum_equiv eqv _ _ fun ⟨I, J⟩ ↦ ?_
  dsimp only [eqv, Equiv.coe_fn_mk]
  congr 2
  · congr 1
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun _ _ ↦ rfl
  · congr 1
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun _ _ ↦ rfl

/-- Theorem 4.4 (`main.tex` lines 4069–4081, Eq. (4.11)): `Δ₁` is a `ℂ`-algebra homomorphism on
`HAdjInsert`, i.e. `Δ₁(a * b) = Δ₁(a) * Δ₁(b)`. -/
theorem thm_4_4_comulInsert_mul (a b : HAdjInsert) :
    Coalgebra.comul (R := ℂ) (a * b) = Coalgebra.comul (R := ℂ) a * Coalgebra.comul (R := ℂ) b :=
  Bialgebra.comul_mul a b

/-- Theorem 4.4 (`main.tex` Eq. (4.11)) in the paper's connected-product form:
`Δ₁({N_{[n]}} • {M_{[m]}}) = (∑_{Λ ⊆ [n], Γ ⊆ [m]} ({N_Λ} • {M_Γ}) ⊗ ({N_{Λᶜ}} • {M_{Γᶜ}}))`. -/
theorem thm_4_4_comulInsert_eq_4_11 {m n : ℕ} (M : Fin m → ConnClass) (N : Fin n → ConnClass) :
    Coalgebra.comul (R := ℂ)
        (HAdjInsert.single (∏ j : Fin n, (N j).1) 1 *
          HAdjInsert.single (∏ i : Fin m, (M i).1) 1) =
      ∑ Λ : Finset (Fin n), ∑ Γ : Finset (Fin m),
        (HAdjInsert.single (∏ j ∈ Λ, (N j).1) 1 *
          HAdjInsert.single (∏ i ∈ Γ, (M i).1) 1) ⊗ₜ[ℂ]
        (HAdjInsert.single (∏ j ∈ Λᶜ, (N j).1) 1 *
          HAdjInsert.single (∏ i ∈ Γᶜ, (M i).1) 1) := by
  rw [thm_4_4_comulInsert_mul, def_4_2_eq_4_9 N, def_4_2_eq_4_9 M, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun Λ _ ↦ Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul]

/-! ### Connected edge-degree grading, Proposition 4.4, and Takeuchi `HopfAlgebra` structure -/

/-- The degree-`n` homogeneous component `Span_ℂ { {M} | deg {M} = n }` of `HAdjInsert`. -/
noncomputable def hadjInsertGrade (n : ℕ) : Submodule ℂ HAdjInsert :=
  Submodule.span ℂ ((fun x : AdjClass ↦ HAdjInsert.single x 1) '' {x | x.degree = n})

private lemma mem_support_of_scaledDualEquiv_mem_grade {n : ℕ} {b : HAdjInsert}
    (hb : scaledDualEquiv b ∈ hadjDualGrade n) :
    ∀ x ∈ b.toHAdj.support, x.degree = n := by
  classical
  rw [mem_hadjDualGrade_iff] at hb
  intro x hx
  apply hb x
  rw [HAdjDual.mem_support_iff, prop_4_3_scaledDualEquiv_eq_toHAdj, ← b.toHAdj.sum_single,
    map_sum, HAdjDual.coeff_sum]
  have hsing : ∀ y : AdjClass,
      (scaledDualEquivLinear (b.toHAdj.coeff y • HAdj.single y 1)).coeff x =
        if y = x then b.toHAdj.coeff y * (y.autCard : ℂ) else 0 := fun y ↦ by
    rw [map_smul, scaledDualEquivLinear_single, one_mul, HAdjDual.coeff_smul,
      HAdjDual.coeff_smul, HAdjDual.coeff_dualBasis]
    by_cases hxy : y = x
    · subst hxy; simp [mul_comm]
    · simp [hxy]
  rw [Finset.sum_congr rfl fun y _ ↦ hsing y, Finset.sum_ite_eq']
  simp only [hx, ↓reduceIte]
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hx) (Nat.cast_ne_zero.mpr x.autCard_pos.ne')

theorem mem_hadjInsertGrade_iff {n : ℕ} {a : HAdjInsert} :
    a ∈ hadjInsertGrade n ↔ scaledDualEquiv a ∈ hadjDualGrade n := by
  have hmap : hadjInsertGrade n = (hadjDualGrade n).comap scaledDualEquiv.toLinearMap := by
    refine le_antisymm ?_ ?_
    · rw [hadjInsertGrade, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgEquiv.toLinearMap_apply,
        prop_4_3_scaledDualEquiv_single]
      exact Submodule.smul_mem _ _ (hx ▸ dualBasis_mem_hadjDualGrade x)
    · intro b hb
      rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply] at hb
      have hsupp := mem_support_of_scaledDualEquiv_mem_grade hb
      rw [← b.sum_single]
      exact sum_mem fun x hx ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hsupp x hx, rfl⟩)
  rw [hmap, Submodule.mem_comap, AlgEquiv.toLinearMap_apply]

theorem single_mem_hadjInsertGrade (x : AdjClass) :
    HAdjInsert.single x 1 ∈ hadjInsertGrade x.degree :=
  Submodule.subset_span ⟨x, rfl, rfl⟩

/-- `hadjInsertGrade` pulls back `hadjDualGrade` across `scaledDualEquiv`, giving a graded
`ℂ`-algebra structure on `HAdjInsert`. -/
noncomputable instance instGradedMonoidHAdjInsertGrade : SetLike.GradedMonoid hadjInsertGrade where
  one_mem := by
    rw [mem_hadjInsertGrade_iff, map_one]
    exact SetLike.GradedOne.one_mem
  mul_mem {p q a b} ha hb := by
    rw [mem_hadjInsertGrade_iff] at ha hb ⊢
    rw [map_mul]
    exact SetLike.GradedMul.mul_mem ha hb

private lemma directSum_of_eq_insert {m n : ℕ} (h : m = n) (u : hadjInsertGrade m)
    (v : hadjInsertGrade n) (huv : u.1 = v.1) :
    DirectSum.of (fun k ↦ hadjInsertGrade k) m u =
      DirectSum.of (fun k ↦ hadjInsertGrade k) n v := by
  subst h; congr 1; exact Subtype.ext huv

private noncomputable def hadjInsertDecomposeLinear :
    HAdjInsert →ₗ[ℂ] ⨁ n : ℕ, hadjInsertGrade n :=
  hadjInsertBasis.constr ℂ fun x ↦
    DirectSum.of (fun n ↦ hadjInsertGrade n) x.degree
      ⟨HAdjInsert.single x 1, single_mem_hadjInsertGrade x⟩

private lemma hadjInsertDecomposeLinear_single (x : AdjClass) :
    hadjInsertDecomposeLinear (HAdjInsert.single x 1) =
      DirectSum.of (fun n ↦ hadjInsertGrade n) x.degree
        ⟨HAdjInsert.single x 1, single_mem_hadjInsertGrade x⟩ := by
  conv_lhs => rw [← hadjInsertBasis_apply x, hadjInsertDecomposeLinear, Module.Basis.constr_basis]

private lemma hadjInsertDecomposeLinear_of_mem {n : ℕ} {a : HAdjInsert}
    (ha : a ∈ hadjInsertGrade n) :
    hadjInsertDecomposeLinear a = DirectSum.of (fun m ↦ hadjInsertGrade m) n ⟨a, ha⟩ := by
  have hsupp := mem_support_of_scaledDualEquiv_mem_grade (mem_hadjInsertGrade_iff.mp ha)
  have hdecomp : hadjInsertDecomposeLinear a =
      ∑ x ∈ a.toHAdj.support.attach,
        DirectSum.lof ℂ ℕ (fun m ↦ hadjInsertGrade m) n
          (a.toHAdj.coeff x.1 •
            ⟨HAdjInsert.single x.1 1, hsupp x.1 x.2 ▸ single_mem_hadjInsertGrade x.1⟩) := by
    conv_lhs => rw [← a.sum_single, map_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, map_smul, hadjInsertDecomposeLinear_single]
    congr 1
    exact directSum_of_eq_insert (hsupp x.1 x.2) _ _ rfl
  rw [hdecomp, ← map_sum, DirectSum.lof_eq_of]
  congr 1; apply Subtype.ext; push_cast
  rw [Finset.sum_attach (s := a.toHAdj.support)
      (f := fun x ↦ a.toHAdj.coeff x • HAdjInsert.single x 1), a.sum_single]

/-- Direct-sum grading decomposition `HAdjInsert →ₐ[ℂ] ⨁ n, hadjInsertGrade n`. -/
noncomputable def hadjInsertDecomposeAlgHom :
    HAdjInsert →ₐ[ℂ] ⨁ n : ℕ, hadjInsertGrade n where
  toFun := hadjInsertDecomposeLinear
  map_one' := by
    rw [hadjInsertDecomposeLinear_of_mem SetLike.GradedOne.one_mem]; rfl
  map_mul' a b := by
    let Φ := (LinearMap.mul ℂ HAdjInsert).compr₂ hadjInsertDecomposeLinear
    let Ψ := (LinearMap.mul ℂ (⨁ n : ℕ, hadjInsertGrade n)).compl₁₂
      hadjInsertDecomposeLinear hadjInsertDecomposeLinear
    have hEq : Φ = Ψ := hadjInsert_linearMap_ext fun x ↦ hadjInsert_linearMap_ext fun y ↦ by
      change hadjInsertDecomposeLinear (HAdjInsert.single x 1 * HAdjInsert.single y 1) =
        hadjInsertDecomposeLinear (HAdjInsert.single x 1) *
          hadjInsertDecomposeLinear (HAdjInsert.single y 1)
      rw [hadjInsertDecomposeLinear_of_mem (SetLike.GradedMul.mul_mem
            (single_mem_hadjInsertGrade x) (single_mem_hadjInsertGrade y)),
        hadjInsertDecomposeLinear_of_mem (single_mem_hadjInsertGrade x),
        hadjInsertDecomposeLinear_of_mem (single_mem_hadjInsertGrade y), DirectSum.of_mul_of]
      rfl
    exact LinearMap.congr_fun (LinearMap.congr_fun hEq a) b
  map_zero' := hadjInsertDecomposeLinear.map_zero
  map_add' := hadjInsertDecomposeLinear.map_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul,
      hadjInsertDecomposeLinear_of_mem SetLike.GradedOne.one_mem,
      Algebra.algebraMap_eq_smul_one]
    rfl

theorem hadjInsertDecomposeAlgHom_apply_of_mem {n : ℕ} {a : HAdjInsert}
    (ha : a ∈ hadjInsertGrade n) :
    hadjInsertDecomposeAlgHom a = DirectSum.of (fun m ↦ hadjInsertGrade m) n ⟨a, ha⟩ :=
  hadjInsertDecomposeLinear_of_mem ha

/-- Graded `ℂ`-algebra structure on `HAdjInsert` by edge degree `hadjInsertGrade`. -/
noncomputable instance instGradedAlgebraHAdjInsert : GradedAlgebra hadjInsertGrade :=
  GradedAlgebra.ofAlgHom hadjInsertGrade hadjInsertDecomposeAlgHom
    (AlgHom.toLinearMap_injective <| hadjInsert_linearMap_ext fun x ↦ by
      change DirectSum.coeAlgHom hadjInsertGrade
          (hadjInsertDecomposeAlgHom (HAdjInsert.single x 1)) =
        HAdjInsert.single x 1
      rw [hadjInsertDecomposeAlgHom_apply_of_mem (single_mem_hadjInsertGrade x),
        DirectSum.coeAlgHom_of])
    (fun _ v ↦ hadjInsertDecomposeAlgHom_apply_of_mem v.2)

/-- `HAdjInsert` graded by `hadjInsertGrade` is a connected `ℕ`-graded `ℂ`-bialgebra. -/
instance instIsConnectedGradedHAdjInsert : Bialgebra.IsConnectedGraded ℂ hadjInsertGrade where
  grade_zero_le_range {a} ha := by
    obtain ⟨r, hr⟩ := Bialgebra.IsConnectedGraded.grade_zero_le_range (R := ℂ) (ℬ := hadjDualGrade)
      (mem_hadjInsertGrade_iff.mp ha)
    refine ⟨r, scaledDualEquiv.injective ?_⟩
    simpa [Algebra.algebraMap_eq_smul_one] using hr
  counit_eq_zero_of_mem_pos {n} hn {a} ha := by
    have h := Bialgebra.IsConnectedGraded.counit_eq_zero_of_mem_pos (R := ℂ) (ℬ := hadjDualGrade)
      hn (mem_hadjInsertGrade_iff.mp ha)
    rw [← CoalgHomClass.counit_comp_apply scaledDualBialgEquiv a, scaledDualBialgEquiv_apply, h]
  comul_mem_antidiagonal {n a} ha := by
    classical
    have hd : ∀ x : AdjClass, x.degree = n →
        Coalgebra.comul (R := ℂ) (HAdjInsert.single x 1) ∈
          ∑ ij ∈ Finset.antidiagonal n, LinearMap.range
            (_root_.TensorProduct.map (hadjInsertGrade ij.1).subtype
              (hadjInsertGrade ij.2).subtype) :=
      fun x hx ↦ by
        rw [hadjInsert_comul_single]
        refine sum_mem fun p hp ↦ nsmul_mem ?_ _
        have hpdeg : p.1.degree + p.2.degree = n := by
          rw [← AdjClass.degree_mul, AdjClass.mem_factorPairs_iff.mp hp, hx]
        have hmem : (p.1.degree, p.2.degree) ∈ Finset.antidiagonal n :=
          Finset.mem_antidiagonal.mpr hpdeg
        refine Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦ LinearMap.range
            (_root_.TensorProduct.map (hadjInsertGrade ij.1).subtype
              (hadjInsertGrade ij.2).subtype))
          (fun _ _ ↦ bot_le) hmem ?_
        exact ⟨⟨HAdjInsert.single p.1 1, single_mem_hadjInsertGrade p.1⟩ ⊗ₜ[ℂ]
          ⟨HAdjInsert.single p.2 1, single_mem_hadjInsertGrade p.2⟩, rfl⟩
    have ha_supp := mem_support_of_scaledDualEquiv_mem_grade (mem_hadjInsertGrade_iff.mp ha)
    rw [← a.sum_single, map_sum]
    exact sum_mem fun x hx ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ _ (hd x (ha_supp x hx))

/-- Takeuchi conilpotence of `HAdjInsert`. -/
instance instTakeuchiConilpotentHAdjInsert : Bialgebra.IsTakeuchiConilpotent ℂ HAdjInsert :=
  Bialgebra.IsConnectedGraded.isTakeuchiConilpotent hadjInsertGrade

/-- Canonical Takeuchi `HopfAlgebra ℂ HAdjInsert` structure (`main.tex` line 4259). -/
noncomputable instance instHopfAlgebraHAdjInsert : HopfAlgebra ℂ HAdjInsert :=
  Bialgebra.hopfAlgebraOfConnectedGraded hadjInsertGrade

/-- `scaledDualBialgEquiv` preserves the Hopf antipode:
`scaledDualBialgEquiv (S₁ a) = S (scaledDualBialgEquiv a)`. -/
theorem scaledDualBialgEquiv_antipode (a : HAdjInsert) :
    scaledDualBialgEquiv (HopfAlgebra.antipode ℂ a) =
      HopfAlgebra.antipode ℂ (scaledDualBialgEquiv a) :=
  BialgHom.map_antipode scaledDualBialgEquiv.toBialgHom a

/-- Bundled `(n + 1)`-fold tensor product `HAdjInsert^{⊗ (n + 1)}` over `ℂ`. -/
@[expose]
noncomputable def iterTensorInsertPack :
    ℕ → Σ (T : Type) (_ : AddCommMonoid T), Module ℂ T
  | 0 => ⟨HAdjInsert, inferInstance, inferInstance⟩
  | n + 1 =>
    let ih := iterTensorInsertPack n
    let : AddCommMonoid ih.1 := ih.2.1
    let : Module ℂ ih.1 := ih.2.2
    ⟨HAdjInsert ⊗[ℂ] ih.1, inferInstance, inferInstance⟩

/-- Iterated `(n + 1)`-fold tensor product `HAdjInsert^{⊗ (n + 1)}`. -/
abbrev IterTensorInsert (n : ℕ) : Type := (iterTensorInsertPack n).1

noncomputable instance instAddCommMonoidIterTensorInsert (n : ℕ) :
    AddCommMonoid (IterTensorInsert n) :=
  (iterTensorInsertPack n).2.1

noncomputable instance instModuleIterTensorInsert (n : ℕ) : Module ℂ (IterTensorInsert n) :=
  (iterTensorInsertPack n).2.2

/-- Reduced coproduct `Δ̄₁ = (Φ ⊗ Φ) ∘ Δ₁ : HAdjInsert →ₗ[ℂ] HAdjInsert ⊗[ℂ] HAdjInsert`
(`main.tex` lines 4224–4230). -/
@[expose]
noncomputable def reducedComulInsert : HAdjInsert →ₗ[ℂ] HAdjInsert ⊗[ℂ] HAdjInsert :=
  _root_.TensorProduct.map (Bialgebra.augEnd ℂ HAdjInsert) (Bialgebra.augEnd ℂ HAdjInsert) ∘ₗ
    Coalgebra.comul (R := ℂ) (A := HAdjInsert)

lemma reducedComulInsert_apply_of_counit_eq_zero {a : HAdjInsert}
    (ha : Coalgebra.counit (R := ℂ) a = 0) :
    reducedComulInsert a =
      Coalgebra.comul (R := ℂ) a - a ⊗ₜ[ℂ] (1 : HAdjInsert) - (1 : HAdjInsert) ⊗ₜ[ℂ] a := by
  have h := Bialgebra.comul_eq_tmul_one_add_one_tmul_add_map_augEnd_of_counit_eq_zero ha
  rw [reducedComulInsert, LinearMap.comp_apply]
  conv_rhs => rw [h]
  abel

@[simp]
lemma reducedComulInsert_one : reducedComulInsert (1 : HAdjInsert) = 0 := by
  rw [reducedComulInsert, LinearMap.comp_apply, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, _root_.TensorProduct.map_tmul]
  simp

private lemma reducedComulInsert_comp_augEnd :
    reducedComulInsert ∘ₗ Bialgebra.augEnd ℂ HAdjInsert = reducedComulInsert := by
  apply hadjInsert_linearMap_ext
  intro x
  have hsplit := Bialgebra.eq_algebraMap_counit_add_augEnd (R := ℂ) (HAdjInsert.single x 1)
  conv_rhs => rw [hsplit]
  rw [LinearMap.comp_apply, map_add, Algebra.algebraMap_eq_smul_one, map_smul,
    reducedComulInsert_one, smul_zero, zero_add]

private lemma reducedComulInsert_coassoc :
    (_root_.TensorProduct.assoc ℂ HAdjInsert HAdjInsert HAdjInsert).toLinearMap ∘ₗ
        (_root_.TensorProduct.map reducedComulInsert LinearMap.id) ∘ₗ reducedComulInsert =
      (_root_.TensorProduct.map LinearMap.id reducedComulInsert) ∘ₗ reducedComulInsert := by
  let Φ := Bialgebra.augEnd ℂ HAdjInsert
  have hL : (_root_.TensorProduct.map reducedComulInsert LinearMap.id) ∘ₗ reducedComulInsert =
      (_root_.TensorProduct.map (_root_.TensorProduct.map Φ Φ) Φ) ∘ₗ
        (_root_.TensorProduct.map (Coalgebra.comul (R := ℂ) (A := HAdjInsert)) LinearMap.id) ∘ₗ
          Coalgebra.comul (R := ℂ) (A := HAdjInsert) := by
    change (_root_.TensorProduct.map reducedComulInsert LinearMap.id) ∘ₗ
        ((_root_.TensorProduct.map Φ Φ) ∘ₗ Coalgebra.comul (R := ℂ)) = _
    rw [← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp, LinearMap.id_comp,
      reducedComulInsert_comp_augEnd]
    change (_root_.TensorProduct.map ((_root_.TensorProduct.map Φ Φ) ∘ₗ Coalgebra.comul (R := ℂ))
        (Φ ∘ₗ LinearMap.id)) ∘ₗ Coalgebra.comul (R := ℂ) = _
    rw [_root_.TensorProduct.map_comp, LinearMap.comp_assoc]
  have hR : (_root_.TensorProduct.map LinearMap.id reducedComulInsert) ∘ₗ reducedComulInsert =
      (_root_.TensorProduct.map Φ (_root_.TensorProduct.map Φ Φ)) ∘ₗ
        (_root_.TensorProduct.map LinearMap.id (Coalgebra.comul (R := ℂ) (A := HAdjInsert))) ∘ₗ
          Coalgebra.comul (R := ℂ) (A := HAdjInsert) := by
    change (_root_.TensorProduct.map LinearMap.id reducedComulInsert) ∘ₗ
        ((_root_.TensorProduct.map Φ Φ) ∘ₗ Coalgebra.comul (R := ℂ)) = _
    rw [← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp, LinearMap.id_comp,
      reducedComulInsert_comp_augEnd]
    change (_root_.TensorProduct.map (Φ ∘ₗ LinearMap.id)
        ((_root_.TensorProduct.map Φ Φ) ∘ₗ Coalgebra.comul (R := ℂ))) ∘ₗ
        Coalgebra.comul (R := ℂ) = _
    rw [_root_.TensorProduct.map_comp, LinearMap.comp_assoc]
  have hassoc_nat : (_root_.TensorProduct.assoc ℂ HAdjInsert HAdjInsert HAdjInsert).toLinearMap ∘ₗ
      (_root_.TensorProduct.map (_root_.TensorProduct.map Φ Φ) Φ) =
      (_root_.TensorProduct.map Φ (_root_.TensorProduct.map Φ Φ)) ∘ₗ
        (_root_.TensorProduct.assoc ℂ HAdjInsert HAdjInsert HAdjInsert).toLinearMap := by
    apply _root_.TensorProduct.ext_threefold; intro a b c; rfl
  rw [hL, hR, ← LinearMap.comp_assoc, hassoc_nat, LinearMap.comp_assoc]
  congr 1
  rw [← LinearMap.rTensor_def, ← LinearMap.lTensor_def]
  exact Coalgebra.coassoc (R := ℂ) (A := HAdjInsert)

/-- Left tensor step `Δ̄₁ ⊗ id^{⊗ n}` for `iterReducedComulInsert`. -/
@[expose]
noncomputable def stepLeftIterInsert :
    (n : ℕ) → IterTensorInsert n →ₗ[ℂ] IterTensorInsert (n + 1)
  | 0 => reducedComulInsert
  | n + 1 =>
    (_root_.TensorProduct.assoc ℂ HAdjInsert HAdjInsert (IterTensorInsert n)).toLinearMap ∘ₗ
      _root_.TensorProduct.map reducedComulInsert LinearMap.id

/-- Iterated reduced coproduct `Δ̄₁^n : HAdjInsert →ₗ[ℂ] IterTensorInsert n` (`main.tex` lines
4245–4253), where `iterReducedComulInsert 0 = id` and
`iterReducedComulInsert (n + 1) = (Δ̄₁ ⊗ 1^{⊗ n}) ∘ Δ̄₁^n`. -/
@[expose]
noncomputable def iterReducedComulInsert : (n : ℕ) → HAdjInsert →ₗ[ℂ] IterTensorInsert n
  | 0 => LinearMap.id
  | n + 1 => stepLeftIterInsert n ∘ₗ iterReducedComulInsert n

lemma iterReducedComulInsert_zero_apply (a : HAdjInsert) : iterReducedComulInsert 0 a = a := rfl

lemma iterReducedComulInsert_one : iterReducedComulInsert 1 = reducedComulInsert := by
  ext a; rfl

lemma iterReducedComulInsert_succ_apply (n : ℕ) (a : HAdjInsert) :
    iterReducedComulInsert (n + 1) a =
      (_root_.TensorProduct.map LinearMap.id (iterReducedComulInsert n))
        (reducedComulInsert a) := by
  induction n generalizing a with
  | zero =>
    change reducedComulInsert a =
      (_root_.TensorProduct.map (LinearMap.id : HAdjInsert →ₗ[ℂ] HAdjInsert)
        (LinearMap.id : HAdjInsert →ₗ[ℂ] HAdjInsert)) (reducedComulInsert a)
    rw [_root_.TensorProduct.map_id, LinearMap.id_apply]
  | succ n ih =>
    have hstep : ∀ t : HAdjInsert ⊗[ℂ] HAdjInsert,
        stepLeftIterInsert (n + 1)
            ((_root_.TensorProduct.map LinearMap.id (iterReducedComulInsert n)) t) =
          (_root_.TensorProduct.map LinearMap.id
            (_root_.TensorProduct.map LinearMap.id (iterReducedComulInsert n)))
            ((_root_.TensorProduct.assoc ℂ HAdjInsert HAdjInsert HAdjInsert)
              ((_root_.TensorProduct.map reducedComulInsert LinearMap.id) t)) := by
      intro t
      induction t using _root_.TensorProduct.inductionOn with
      | tmul u v =>
        change ((_root_.TensorProduct.assoc ℂ HAdjInsert HAdjInsert
            (IterTensorInsert n)).toLinearMap ∘ₗ
          _root_.TensorProduct.map reducedComulInsert LinearMap.id)
          ((_root_.TensorProduct.map LinearMap.id (iterReducedComulInsert n)) (u ⊗ₜ[ℂ] v)) = _
        rw [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, _root_.TensorProduct.map_tmul,
          LinearMap.id_apply, _root_.TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
        generalize reducedComulInsert u = w
        induction w using _root_.TensorProduct.inductionOn with
        | tmul u₁ u₂ => rfl
        | add x y hx hy => simp only [_root_.TensorProduct.add_tmul, map_add, hx, hy]
      | add x y hx hy =>
        rw [map_add]
        exact (map_add (stepLeftIterInsert (n + 1)) _ _).trans
          (by rw [hx, hy]; simp only [map_add]; rfl)
    have hcomp2 : ∀ t : HAdjInsert ⊗[ℂ] HAdjInsert,
        (_root_.TensorProduct.map (LinearMap.id : HAdjInsert →ₗ[ℂ] HAdjInsert)
          (_root_.TensorProduct.map LinearMap.id (iterReducedComulInsert n)))
          ((_root_.TensorProduct.map LinearMap.id reducedComulInsert) t) =
        (_root_.TensorProduct.map LinearMap.id (iterReducedComulInsert (n + 1))) t := by
      intro t
      induction t using _root_.TensorProduct.inductionOn with
      | tmul u v =>
        simp only [_root_.TensorProduct.map_tmul, LinearMap.id_apply]
        congr 1; exact (ih v).symm
      | add x y hx hy => simp only [map_add, hx, hy]; rfl
    have h0 : iterReducedComulInsert (n + 1 + 1) a =
        stepLeftIterInsert (n + 1) (iterReducedComulInsert (n + 1) a) := rfl
    have hco : (_root_.TensorProduct.assoc ℂ HAdjInsert HAdjInsert HAdjInsert)
        ((_root_.TensorProduct.map reducedComulInsert LinearMap.id) (reducedComulInsert a)) =
        (_root_.TensorProduct.map LinearMap.id reducedComulInsert) (reducedComulInsert a) :=
      LinearMap.congr_fun reducedComulInsert_coassoc a
    rw [h0, ih a, hstep (reducedComulInsert a), hco, hcomp2 (reducedComulInsert a)]

/-- Cumulative edge-degree filtration `∑_{i ≤ n} hadjInsertGrade i` on `HAdjInsert`. -/
noncomputable def hadjInsertFiltration (n : ℕ) : Submodule ℂ HAdjInsert :=
  ∑ i ∈ Finset.range (n + 1), hadjInsertGrade i

private lemma isConnectedFiltration_hadjInsertFiltration :
    Bialgebra.IsConnectedFiltration ℂ hadjInsertFiltration :=
  Bialgebra.IsConnectedGraded.isConnectedFiltration hadjInsertGrade

private lemma sum_submod_le {ι R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {s : Finset ι} {F : ι → Submodule R M} {K : Submodule R M} :
    (∑ i ∈ s, F i ≤ K) ↔ ∀ i ∈ s, F i ≤ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup, sup_le_iff, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

theorem iterReducedComulInsert_eq_zero_of_mem_augFiltration :
    ∀ (n : ℕ) {a : HAdjInsert},
      a ∈ Bialgebra.augFiltration ℂ hadjInsertFiltration (n + 1) →
      iterReducedComulInsert (n + 1) a = 0 := by
  have : Bialgebra.IsConnectedFiltration ℂ hadjInsertFiltration :=
    isConnectedFiltration_hadjInsertFiltration
  intro n
  induction n with
  | zero =>
    intro a ha
    rw [Bialgebra.mem_augFiltration_iff] at ha
    have hmem := Bialgebra.map_augEnd_comul_mem_augFiltration hadjInsertFiltration ha.1
    have hempty : (Finset.antidiagonal 1).filter
        (fun pq : ℕ × ℕ ↦ 1 ≤ pq.1 ∧ 1 ≤ pq.2) = ∅ := by
      ext ⟨p, q⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.notMem_empty,
        iff_false]; omega
    have hbot : (0 : Submodule ℂ (HAdjInsert ⊗[ℂ] HAdjInsert)) = ⊥ := rfl
    rw [hempty, Finset.sum_empty, hbot, Submodule.mem_bot] at hmem
    exact hmem
  | succ n ih =>
    intro a ha
    rw [Bialgebra.mem_augFiltration_iff] at ha
    have hmem := Bialgebra.map_augEnd_comul_mem_augFiltration hadjInsertFiltration ha.1
    rw [iterReducedComulInsert_succ_apply]
    change (_root_.TensorProduct.map LinearMap.id (iterReducedComulInsert (n + 1)))
      (reducedComulInsert a) = 0
    rw [← LinearMap.mem_ker]
    have hle : ∑ pq ∈ (Finset.antidiagonal (n + 1 + 1)).filter
        (fun pq : ℕ × ℕ ↦ 1 ≤ pq.1 ∧ 1 ≤ pq.2),
        LinearMap.range (_root_.TensorProduct.map
          (Bialgebra.augFiltration ℂ hadjInsertFiltration pq.1).subtype
          (Bialgebra.augFiltration ℂ hadjInsertFiltration pq.2).subtype) ≤
        LinearMap.ker (_root_.TensorProduct.map (LinearMap.id : HAdjInsert →ₗ[ℂ] HAdjInsert)
          (iterReducedComulInsert (n + 1))) := by
      refine sum_submod_le.mpr fun pq hpq ↦ ?_
      rintro _ ⟨t, rfl⟩
      rw [LinearMap.mem_ker]
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hpq
      induction t using _root_.TensorProduct.inductionOn with
      | tmul u v =>
        simp only [_root_.TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply]
        have hv : v.1 ∈ Bialgebra.augFiltration ℂ hadjInsertFiltration (n + 1) :=
          Bialgebra.augFiltration_mono
            (Bialgebra.IsConnectedFiltration.mono (R := ℂ) (F := hadjInsertFiltration))
            (by omega) v.2
        rw [ih hv, _root_.TensorProduct.tmul_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    exact hle hmem

/-- Proposition 4.4 (`main.tex` lines 4235–4254) for connected-component generators `{M} ≠ {0}`:
`1 ≤ deg {M}` and `Δ̄₁^{deg {M}}({M}) = 0`. -/
theorem prop_4_4_iterReducedComul_single_eq_zero {x : AdjClass} (hx : x ≠ 1) :
    1 ≤ x.degree ∧ iterReducedComulInsert x.degree (HAdjInsert.single x 1) = 0 := by
  have hpos : 1 ≤ x.degree := Nat.pos_of_ne_zero (mt AdjClass.degree_eq_zero_iff.mp hx)
  refine ⟨hpos, ?_⟩
  have : Bialgebra.IsConnectedFiltration ℂ hadjInsertFiltration :=
    isConnectedFiltration_hadjInsertFiltration
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x.degree ≠ 0)
  rw [hk]
  refine iterReducedComulInsert_eq_zero_of_mem_augFiltration k ?_
  rw [Bialgebra.mem_augFiltration_iff]
  refine ⟨?_, ?_⟩
  · refine Finset.single_le_sum (f := hadjInsertGrade) (fun _ _ ↦ bot_le)
      (Finset.mem_range.mpr (by omega : x.degree < k + 1 + 1)) ?_
    exact single_mem_hadjInsertGrade x
  · rw [hadjInsert_counit_single]; simp [hx]

/-- Proposition 4.4 (`main.tex` lines 4235–4254): `Δ̄₁` is conilpotent on `ker η`, i.e. for every
element `a ∈ ker η` there exists `k ≥ 1` such that `iterReducedComulInsert k a = 0`. -/
theorem prop_4_4_conilpotent :
    ∀ a ∈ LinearMap.ker (Coalgebra.counit (R := ℂ) (A := HAdjInsert)),
      ∃ k : ℕ, 1 ≤ k ∧ iterReducedComulInsert k a = 0 := by
  have : Bialgebra.IsConnectedFiltration ℂ hadjInsertFiltration :=
    isConnectedFiltration_hadjInsertFiltration
  intro a ha
  obtain ⟨n, hn⟩ :=
    Bialgebra.IsConnectedFiltration.exhaustive (R := ℂ) (F := hadjInsertFiltration) a
  have hmem : a ∈ Bialgebra.augFiltration ℂ hadjInsertFiltration (n + 1) := by
    rw [Bialgebra.mem_augFiltration_iff]
    exact ⟨Bialgebra.IsConnectedFiltration.mono (R := ℂ) (F := hadjInsertFiltration)
        (Nat.le_succ n) hn,
      LinearMap.mem_ker.mp ha⟩
  exact ⟨n + 1, Nat.le_add_left 1 n, iterReducedComulInsert_eq_zero_of_mem_augFiltration n hmem⟩

end Papers.arxiv_2309_05009
