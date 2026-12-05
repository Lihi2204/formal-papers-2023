module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, James Walsh, "A theory
   satisfying a strong version of Tennenbaum's theorem", arXiv:2309.11598v1,
   https://arxiv.org/abs/2309.11598v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11598.Indiscernibility
public import PaperLib.Computability.AlgorithmicRandomness.Guessability
public import PaperLib.ModelTheory.Stability.MutualAlgebraicity.ExistentialQE

import TauCeti.Computability.RecursiveIn
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# The Satisfaction Algorithm and Satisfaction Radius

This module formalizes Section 4.3 (`\label{prop:satisfaction1}`,
lines 546--652) of Patrick Lutz and James Walsh, *"A theory satisfying a strong version of
Tennenbaum's theorem"* (`arXiv:2309.11598v1`), under standard Lean axioms:

1. **Computability combinators and bounded tuple enumeration**: `computableIn_finTuple`,
   `computableIn_termRealize`, `computablePredIn_realize_of_isQF`, `computableIn_listAny`, and
   `allTuples` for evaluating quantifier-free `L'[[M]]`-formulas and enumerating finite tuples
   over `M` relative to `Computability.structureOracleSet L' M`.
2. **Satisfaction algorithm for existential formulas**:
   `exFormulaRadius` and `exists_satisfactionAlg_existential`, showing that for any parameter-free
   existential `L'`-formula `θ.iExs (Fin m)` of radius `r`, there is a `(structureOracleSet L' M)`-
   computable algorithm `alg (a, U)` with no false positives that agrees with satisfaction
   whenever `U` contains the `r`-neighborhood of every coordinate of `a`.
3. **Satisfaction algorithm for arbitrary formulas and satisfaction radius**:
   `abstractFormulaConsts`, `exists_satisfactionAlg_withConsts`,
   `exists_satisfactionAlg`, `satisfactionRadius`, `satisfactionRadius_spec`, and
   `satisfactionAlg_mono`, combining `isMutuallyAlgebraic_model` and
   `Structure.exists_isBCExistentialQFMA` with hard-coded parameter neighborhoods.

## Source correspondence

- `\label{prop:satisfaction1}` (`main.tex` lines 552--621): `exFormulaRadius`,
  `exists_satisfactionAlg_existential`.
- `\label{prop:satisfaction}` (`main.tex` lines 625--649): `abstractFormulaConsts`,
  `exists_satisfactionAlg_withConsts`, `exists_satisfactionAlg`.
- Definition of satisfaction radius (`main.tex` lines 635--637): `satisfactionRadius`,
  `satisfactionRadius_spec`.
-/

public section

namespace Papers.arxiv_2309_11598

open FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language PaperLib.Computability
open scoped FirstOrder

universe u₁ v₁ u₂ v₂

/-! ### 1. Computability Combinators and Tuple Enumeration -/

section ComputabilityCombinators

private lemma primrec₂_finCons {β : Type*} [Primcodable β] (k : ℕ) :
    Primrec₂ (fun (x : β) (v : Fin k → β) ↦ Fin.cons x v) := by
  have hcons : (fun p : β × (Fin k → β) ↦ Fin.cons p.1 p.2) =
      fun p ↦ (List.Vector.cons p.1 (List.Vector.ofFn p.2)).get := by
    ext ⟨x, v⟩ i
    refine Fin.cases rfl (fun j ↦ ?_) i
    simp [List.Vector.get_cons_succ, List.Vector.get_ofFn]
  rw [Primrec₂, hcons]
  exact Primrec.vector_get'.comp
    (Primrec.vector_cons.comp Primrec.fst (Primrec.vector_ofFn'.comp Primrec.snd))

/-- Forming a `Fin k`-indexed tuple of `G`-computable maps is `G`-computable. -/
theorem computableIn_finTuple {G : Set (ℕ →. ℕ)} {α β : Type*} [Primcodable α] [Primcodable β]
    (k : ℕ) {f : Fin k → α → β} (hf : ∀ i : Fin k, ComputableIn G (f i)) :
    ComputableIn G (fun a i ↦ f i a) := by
  induction k with
  | zero =>
    refine (ComputableIn.const (Fin.elim0 : Fin 0 → β)).of_eq fun a ↦ congrArg Part.some ?_
    ext i; exact i.elim0
  | succ k ih =>
    have ih' := ih fun i : Fin k ↦ hf i.succ
    have hpair := (primrec₂_finCons k).computableIn.comp ((hf 0).pair ih')
    refine hpair.of_eq fun a ↦ congrArg Part.some ?_
    ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma computablePredIn_eq_of_computableIn {G : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] {f g : α → β} (hf : ComputableIn G f)
    (hg : ComputableIn G g) : ComputablePredIn G (fun a ↦ f a = g a) :=
  computablePredIn_iff.mpr ⟨fun a ↦ Encodable.encode (f a) == Encodable.encode (g a),
    Primrec.beq.computableIn.comp
      ((Primrec.encode.computableIn.comp hf).pair (Primrec.encode.computableIn.comp hg)),
    fun _ ↦ by simp [beq_iff_eq, Encodable.encode_injective.eq_iff]⟩

/-- Evaluation of any fixed `L'[[M]]`-term over `Fin N` is computable relative to
`Computability.structureOracleSet L' M`. -/
theorem computableIn_termRealize {L' : Language.{u₁, v₁}} {M : Type*} [Primcodable M]
    [L'.Structure M] {N : ℕ} (t : L'[[M]].Term (Fin N)) :
    ComputableIn (Computability.structureOracleSet L' M) (fun v : Fin N → M ↦ t.realize v) := by
  induction t with
  | var i =>
    exact (Primrec.fin_app.comp Primrec.id (Primrec.const i)).computableIn
  | @func k f ts ih =>
    rcases f with fL | fM
    · have hargs : ComputableIn (Computability.structureOracleSet L' M)
          (fun v : Fin N → M ↦ fun i : Fin k ↦ (ts i).realize v) :=
        computableIn_finTuple k ih
      have hfun := (Computability.computableIn_funMap_structureOracleSet L' M fL).comp hargs
      refine hfun.of_eq fun v ↦ congrArg Part.some ?_
      change Structure.funMap fL (fun i ↦ Term.realize v (ts i)) =
        @Structure.funMap L'[[M]] M _ k (Sum.inl fL) (fun i ↦ Term.realize v (ts i))
      exact (Language.withConstants_funMap_sumInl (L := L') (α := M) (f := fL)).symm
    · cases k with
      | zero =>
        let c : M := fM
        refine (ComputableIn.const c).of_eq fun v ↦ congrArg Part.some ?_
        rfl
      | succ _ => exact PEmpty.elim fM

private def dropFin0Term {L : Language.{u₁, v₁}} {α : Type*} (t : L.Term (α ⊕ Fin 0)) : L.Term α :=
  t.relabel (Sum.elim _root_.id Fin.elim0)

private lemma realize_dropFin0Term {L : Language.{u₁, v₁}} {M : Type*} [L.Structure M]
    {α : Type*} (t : L.Term (α ⊕ Fin 0)) (v : α → M) :
    (dropFin0Term t).realize v = t.realize (Sum.elim v default) := by
  rw [dropFin0Term, Term.realize_relabel]
  have hcomp : v ∘ Sum.elim _root_.id Fin.elim0 = Sum.elim v (default : Fin 0 → M) := by
    ext x; rcases x with _ | j <;> [rfl; exact j.elim0]
  rw [hcomp]

/-- Satisfaction of any fixed quantifier-free `L'[[M]]`-formula over `Fin N` is a computable
predicate relative to `Computability.structureOracleSet L' M`. -/
theorem computablePredIn_realize_of_isQF {L' : Language.{u₁, v₁}} {M : Type*} [Primcodable M]
    [L'.Structure M] {N : ℕ} {θ : L'[[M]].Formula (Fin N)} (hθ : θ.IsQF) :
    ComputablePredIn (Computability.structureOracleSet L' M)
      (fun v : Fin N → M ↦ θ.Realize v) := by
  induction hθ with
  | falsum =>
    exact (computablePredIn_const_false (Computability.structureOracleSet L' M)).of_eq fun v ↦ by
      simp [Formula.Realize, BoundedFormula.Realize]
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      have ht₁ := computableIn_termRealize (L' := L') (M := M) (dropFin0Term t₁)
      have ht₂ := computableIn_termRealize (L' := L') (M := M) (dropFin0Term t₂)
      refine (computablePredIn_eq_of_computableIn ht₁ ht₂).of_eq fun v ↦ ?_
      rw [Formula.Realize, BoundedFormula.realize_bdEqual, realize_dropFin0Term,
        realize_dropFin0Term]
    | rel R ts =>
      rcases R with RL | RM
      · have hargs := computableIn_finTuple _ fun i ↦
          computableIn_termRealize (L' := L') (M := M) (dropFin0Term (ts i))
        have hrel := (Computability.computablePredIn_relMap_structureOracleSet L' M RL).preimage
          hargs
        refine hrel.of_eq fun v ↦ ?_
        have hts : (fun i ↦ (dropFin0Term (ts i)).realize v) =
            fun i ↦ (ts i).realize (Sum.elim v default) :=
          funext fun i ↦ realize_dropFin0Term (ts i) v
        change Structure.RelMap RL (fun i ↦ (dropFin0Term (ts i)).realize v) ↔
          @Structure.RelMap L'[[M]] M _ _ (Sum.inl RL)
            (fun i ↦ (ts i).realize (Sum.elim v default))
        rw [hts]
        exact (Language.withConstants_relMap_sumInl (L := L') (α := M) (R := RL)).symm.to_iff
      · exact Empty.elim RM
  | imp _ _ ih₁ ih₂ =>
    refine (ih₁.not.or ih₂).of_eq fun v ↦ ?_
    simp [Formula.Realize, BoundedFormula.realize_imp, imp_iff_not_or]

/-- Checking `List.any` along a `G`-computable list and `G`-computable Boolean predicate is
`G`-computable. -/
theorem computableIn_listAny {G : Set (ℕ →. ℕ)} {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α × β → Bool} (hp : ComputableIn G p) {ls : α → List β} (hls : ComputableIn G ls) :
    ComputableIn G (fun a ↦ (ls a).any (fun b ↦ p (a, b))) := by
  rcases isEmpty_or_nonempty β with hemp | hne
  · refine (ComputableIn.const false).of_eq fun a ↦ congrArg Part.some ?_
    cases hls_eq : ls a with
    | nil => simp
    | cons b _ => exact hemp.elim b
  · obtain ⟨b₀⟩ := hne
    let elem (a : α) (i : ℕ) : β := ((ls a)[i]?).getD b₀
    have helem : ComputableIn G (fun q : α × ℕ ↦ elem q.1 q.2) :=
      (Primrec.option_getD.comp Primrec.fst (Primrec.const b₀)).computableIn.comp
        ((Primrec.list_getElem?.computableIn.comp ((hls.comp ComputableIn.fst).pair
          ComputableIn.snd)).pair (ComputableIn.const ()))
      |>.of_eq fun q ↦ rfl
    have hstep : ComputableIn₂ G (fun (a : α) (q : ℕ × Bool) ↦ q.2 || p (a, elem a q.1)) :=
      Primrec.or.computableIn.comp ((ComputableIn.snd.comp ComputableIn.snd).pair
        (hp.comp (ComputableIn.fst.pair
          (helem.comp (ComputableIn.fst.pair (ComputableIn.fst.comp ComputableIn.snd))))))
    have hrec := ComputableIn.nat_rec (Primrec.list_length.computableIn.comp hls)
      (ComputableIn.const false) hstep
    refine hrec.of_eq fun a ↦ congrArg Part.some ?_
    have htake : ∀ n ≤ (ls a).length,
        Nat.rec (motive := fun _ ↦ Bool) false (fun i acc ↦ acc || p (a, elem a i)) n =
          ((ls a).take n).any (fun b ↦ p (a, b)) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hlt : n < (ls a).length := hn
        have htake_succ : (ls a).take (n + 1) = (ls a).take n ++ [((ls a)[n])] :=
          List.take_add_one.trans (by simp [hlt])
        have helem_eq : elem a n = (ls a)[n] := by
          simp [elem, List.getElem?_eq_getElem hlt]
        change (Nat.rec (motive := fun _ ↦ Bool) false _ n || p (a, elem a n)) = _
        rw [ih (Nat.le_of_lt hlt), htake_succ, List.any_append, helem_eq]
        simp
    simpa [List.take_length] using htake (ls a).length le_rfl

/-- All length-`m` tuples with entries drawn from `L : List M`. -/
def allTuples {M : Type*} : (m : ℕ) → List M → List (Fin m → M)
  | 0, _ => [Fin.elim0]
  | m + 1, L => L.flatMap fun x ↦ (allTuples m L).map (Fin.cons x)

theorem allTuples_def {M : Type*} (m : ℕ) (L : List M) :
    allTuples m L = match m with
      | 0 => [Fin.elim0]
      | m' + 1 => L.flatMap fun x ↦ (allTuples m' L).map (Fin.cons x) := by
  cases m <;> rfl

/-- Membership characterization for `allTuples`. -/
@[simp, grind =] theorem mem_allTuples_iff {M : Type*} {m : ℕ} {L : List M} {b : Fin m → M} :
    b ∈ allTuples m L ↔ ∀ i : Fin m, b i ∈ L := by
  induction m with
  | zero =>
    rw [allTuples_def, List.mem_singleton]
    exact ⟨fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim b Fin.elim0⟩
  | succ m ih =>
    rw [allTuples_def, List.mem_flatMap]
    simp only [List.mem_map, ih]
    constructor
    · rintro ⟨x, hxL, c, hc, rfl⟩ i
      exact Fin.cases hxL hc i
    · intro hb
      refine ⟨b 0, hb 0, fun i ↦ b i.succ, fun i ↦ hb i.succ, ?_⟩
      ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

/-- For each fixed length `m`, enumerating `allTuples m L` is primitive recursive in `L`. -/
theorem primrec_allTuples {M : Type*} [Primcodable M] (m : ℕ) :
    Primrec (allTuples m : List M → List (Fin m → M)) := by
  induction m with
  | zero =>
    simpa [allTuples] using (Primrec.const ([Fin.elim0] : List (Fin 0 → M)))
  | succ m ih =>
    have hinner : Primrec₂ (fun (L : List M) (x : M) ↦ (allTuples m L).map (Fin.cons x)) :=
      Primrec.list_map (ih.comp Primrec.fst)
        ((primrec₂_finCons m).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
    exact Primrec.list_flatMap Primrec.id hinner

end ComputabilityCombinators

/-! ### 2. Satisfaction Algorithm for Existential Formulas (`prop:satisfaction1`) -/

section ExistentialSatisfaction

variable {L' : Language.{u₁, v₁}} {L'' : Language.{u₂, v₂}}
variable {ι₁ : counterexampleLang →ᴸ L''} {ι₂ : L' →ᴸ L''}
variable {T' : L'.Theory} {T'' : L''.Theory}
variable (h₁ : Theory.IsDefinitionalExtension ι₁ counterexampleTheory T'')
variable (h₂ : Theory.IsDefinitionalExtension ι₂ T' T'')

/-- Radius $\mathrm{rad}(\exists \bar{y}\, \theta)$ of a parameter-free existential `L'`-formula
given via quantifier-free `θ : L'.Formula (Fin n ⊕ Fin m)`. -/
noncomputable def exFormulaRadius {n m : ℕ} (θ : L'.Formula (Fin n ⊕ Fin m)) : ℕ :=
  prenexRadiusL' h₁ h₂
    ((BoundedFormula.relabel (_root_.id : Fin n ⊕ Fin m → Fin n ⊕ Fin m) θ :
      L'.BoundedFormula (Fin n) m).exs)

theorem exFormulaRadius_def {n m : ℕ} (θ : L'.Formula (Fin n ⊕ Fin m)) :
    exFormulaRadius h₁ h₂ θ = prenexRadiusL' h₁ h₂
      ((BoundedFormula.relabel (_root_.id : Fin n ⊕ Fin m → Fin n ⊕ Fin m) θ :
        L'.BoundedFormula (Fin n) m).exs) := by rfl

theorem exFormulaRadius_eq {n m : ℕ} (θ : L'.Formula (Fin n ⊕ Fin m)) :
    exFormulaRadius h₁ h₂ θ = 2 ^ m * prenexRadiusL' h₁ h₂
      (BoundedFormula.relabel (_root_.id : Fin n ⊕ Fin m → Fin n ⊕ Fin m) θ :
        L'.BoundedFormula (Fin n) m) := by
  rw [exFormulaRadius_def]
  simpa only [Nat.add_zero] using stripExRadius h₁ h₂
    (BoundedFormula.relabel (_root_.id : Fin n ⊕ Fin m → Fin n ⊕ Fin m) θ :
      L'.BoundedFormula (Fin n) m)

private def prefixEx {L : Language.{u₁, v₁}} {α : Type*} {m : ℕ}
    (ψ : L.BoundedFormula α m) (j : ℕ) (hj : j ≤ m) : L.BoundedFormula α j :=
  if h : j = m then h ▸ ψ else (prefixEx ψ (j + 1) (by omega)).ex
termination_by m - j

private lemma prefixEx_self {L : Language.{u₁, v₁}} {α : Type*} {m : ℕ}
    (ψ : L.BoundedFormula α m) (hm : m ≤ m) : prefixEx ψ m hm = ψ := by
  rw [prefixEx, dite_eq_left rfl]

private lemma prefixEx_lt {L : Language.{u₁, v₁}} {α : Type*} {m j : ℕ}
    (ψ : L.BoundedFormula α m) (hj : j < m) :
    prefixEx ψ j hj.le = (prefixEx ψ (j + 1) hj).ex := by rw [prefixEx, dite_eq_right hj.ne]

private lemma prefixEx_exs {L : Language.{u₁, v₁}} {α : Type*} {m : ℕ}
    (ψ : L.BoundedFormula α m) (j : ℕ) (hj : j ≤ m) : (prefixEx ψ j hj).exs = ψ.exs := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · rw [prefixEx_self]
  · rw [prefixEx_lt ψ hlt]; exact prefixEx_exs ψ (j + 1) hlt
termination_by m - j

private lemma prefixEx_zero {L : Language.{u₁, v₁}} {α : Type*} {m : ℕ}
    (ψ : L.BoundedFormula α m) : prefixEx ψ 0 (Nat.zero_le m) = ψ.exs := by
  simpa [BoundedFormula.exs] using prefixEx_exs ψ 0 (Nat.zero_le m)

private lemma isPrenex_prefixEx {L : Language.{u₁, v₁}} {α : Type*} {m : ℕ}
    {ψ : L.BoundedFormula α m} (hψ : ψ.IsPrenex) (j : ℕ) (hj : j ≤ m) :
    (prefixEx ψ j hj).IsPrenex := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · rw [prefixEx_self]; exact hψ
  · rw [prefixEx_lt ψ hlt]; exact (isPrenex_prefixEx hψ (j + 1) hlt).ex
termination_by m - j

private lemma prenexRadiusL'_prefixEx {α : Type*} {m : ℕ} (ψ : L'.BoundedFormula α m)
    (j : ℕ) (hj : j ≤ m) :
    prenexRadiusL' h₁ h₂ (prefixEx ψ j hj) = 2 ^ (m - j) * prenexRadiusL' h₁ h₂ ψ := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · rw [prefixEx_self, Nat.sub_self, pow_zero, one_mul]
  · rw [prefixEx_lt ψ hlt, prenexRadiusL'_ex, prenexRadiusL'_prefixEx ψ (j + 1) hlt,
      show m - j = (m - (j + 1)) + 1 by omega, pow_succ]; ring
termination_by m - j

private lemma sameRType_snoc_of_far {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {r n i : ℕ} {a : Fin n → M} {b : Fin i → M} {c d : M}
    (hc : ∀ u₀ : Option (Fin n ⊕ Fin i),
      (r : ℕ∞) < chainDist M (anchorVal M (Sum.elim a b) u₀) c)
    (hd : ∀ u₀ : Option (Fin n ⊕ Fin i),
      (r : ℕ∞) < chainDist M (anchorVal M (Sum.elim a b) u₀) d)
    (hnhd : rNhdType M r c = rNhdType M r d) :
    SameRType M r (Sum.elim a (Fin.snoc b c)) (Sum.elim a (Fin.snoc b d)) := by
  have hs := sameRType_optionElim_of_far (SameRType.refl r (Sum.elim a b)) hc hd hnhd
  let f : Fin n ⊕ Fin (i + 1) → Option (Fin n ⊕ Fin i) :=
    Sum.elim (fun x ↦ some (Sum.inl x)) (Fin.lastCases none fun k ↦ some (Sum.inr k))
  have hf (z : M) : Option.elim' z (Sum.elim a b) ∘ f = Sum.elim a (Fin.snoc b z) := by
    ext u; rcases u with _ | k
    · rfl
    · exact Fin.lastCases (by simp [f]) (fun _ ↦ by simp [f]) k
  rw [← hf c, ← hf d]
  exact hs.comp f

private lemma isQF_onFormula {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} (ι : L₁ →ᴸ L₂)
    {α : Type*} {φ : L₁.Formula α} (hφ : φ.IsQF) : (ι.onFormula φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- **Satisfaction algorithm for existential formulas**: for any
parameter-free existential `L'`-formula `θ.iExs (Fin m)` of radius `r := exFormulaRadius h₁ h₂ θ`,
there is a `(structureOracleSet L' M)`-computable decision procedure `alg (a, U)` that never
produces false positives and agrees with satisfaction whenever `U` contains the `r`-neighborhood of
every coordinate of `a`. -/
theorem exists_satisfactionAlg_existential
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] [Primcodable M]
    {n m : ℕ} {θ : L'.Formula (Fin n ⊕ Fin m)} (hθ : θ.IsQF) :
    ∃ alg : (Fin n → M) × List M → Bool,
      ComputableIn (Computability.structureOracleSet L' M) alg ∧
      (∀ (a : Fin n → M) (U : List M),
        alg (a, U) = true → (θ.iExs (Fin m)).Realize a) ∧
      (∀ (a : Fin n → M) (U : List M),
        (∀ j : Fin n,
          ∀ x ∈ @nhd M (unprimeStructure h₁ h₂ M) (exFormulaRadius h₁ h₂ θ) (a j), x ∈ U) →
        (alg (a, U) = true ↔ (θ.iExs (Fin m)).Realize a)) := by
  classical
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  have _ : M ⊨ counterexampleTheory := unprimeStructure_models h₁ h₂ M
  let θ_bf : L'.BoundedFormula (Fin n) m :=
    BoundedFormula.relabel (_root_.id : Fin n ⊕ Fin m → Fin n ⊕ Fin m) θ
  let r : ℕ := exFormulaRadius h₁ h₂ θ
  let N : ℕ := (2 * r + 1) * (n + m + 1)
  have hex_Vp : ∀ p : Fin (2 * r + 1) → Bool, ∃ Vp : Finset M,
      (∀ x ∈ Vp, rNhdType M r x = p) ∧
      (Vp.card = N ∨ ∀ x : M, rNhdType M r x = p → x ∈ Vp) := by
    intro p
    by_cases hfin : {x : M | rNhdType M r x = p}.Finite
    · by_cases hlt : hfin.toFinset.card < N
      · exact ⟨hfin.toFinset, fun x hx ↦ hfin.mem_toFinset.mp hx,
          Or.inr fun x hx ↦ hfin.mem_toFinset.mpr hx⟩
      · obtain ⟨Vp, hsub, hcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_lt hlt)
        exact ⟨Vp, fun x hx ↦ hfin.mem_toFinset.mp (hsub hx), Or.inl hcard⟩
    · obtain ⟨Vp, hsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hfin N
      exact ⟨Vp, fun x hx ↦ hsub hx, Or.inl hcard⟩
  choose Vp hVp_type hVp_card using hex_Vp
  let V : Finset M := insert (zeroElem M) (Finset.univ.biUnion Vp)
  let V' : Finset M := V.biUnion (nhd M r)
  let VList : List M := V'.toList
  let θ' : L'[[M]].Formula (Fin (n + m)) :=
    (L'.lhomWithConstants M).onFormula (θ.relabel ⇑finSumFinEquiv)
  have hθ'_qf : θ'.IsQF :=
    isQF_onFormula _ (Formula.IsBCQFMA.isQF_formula_relabel (⇑finSumFinEquiv) hθ)
  obtain ⟨dec, hdec_comp, hdec_iff⟩ := computablePredIn_iff.mp
    (computablePredIn_realize_of_isQF (L' := L') (M := M) hθ'_qf)
  have hθ'_real (a : Fin n → M) (b : Fin m → M) :
      dec (Sum.elim a b ∘ ⇑finSumFinEquiv.symm) = true ↔ θ.Realize (Sum.elim a b) := by
    rw [← hdec_iff]
    dsimp only [θ']
    rw [LHom.realize_onFormula, Formula.realize_relabel]
    have hcomp : (Sum.elim a b ∘ ⇑finSumFinEquiv.symm) ∘ ⇑finSumFinEquiv = Sum.elim a b := by
      ext u; simp
    rw [hcomp]
  let pBool : ((Fin n → M) × List M) × (Fin m → M) → Bool :=
    fun q ↦ dec (Sum.elim q.1.1 q.2 ∘ ⇑finSumFinEquiv.symm)
  let alg : (Fin n → M) × List M → Bool :=
    fun p ↦ (allTuples m (p.2 ++ VList)).any (fun b ↦ pBool (p, b))
  have harg_comp : ComputableIn (Computability.structureOracleSet L' M)
      (fun (q : ((Fin n → M) × List M) × (Fin m → M)) ↦
        Sum.elim q.1.1 q.2 ∘ ⇑finSumFinEquiv.symm) := by
    refine computableIn_finTuple (n + m) fun idx ↦ ?_
    rcases hsymm : finSumFinEquiv.symm idx with i | j
    · exact (Primrec.fin_app.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.const i)).computableIn.of_eq fun q ↦ congrArg Part.some (by simp [hsymm])
    · exact (Primrec.fin_app.comp Primrec.snd (Primrec.const j)).computableIn.of_eq
        fun q ↦ congrArg Part.some (by simp [hsymm])
  have hp_comp : ComputableIn (Computability.structureOracleSet L' M) pBool :=
    hdec_comp.comp harg_comp
  have hls_comp : ComputableIn (Computability.structureOracleSet L' M)
      (fun p : (Fin n → M) × List M ↦ allTuples m (p.2 ++ VList)) :=
    ((primrec_allTuples m).comp
      (Primrec.list_append.comp Primrec.snd (Primrec.const VList))).computableIn
  have halg_comp : ComputableIn (Computability.structureOracleSet L' M) alg :=
    computableIn_listAny hp_comp hls_comp
  have hsound : ∀ (a : Fin n → M) (U : List M),
      alg (a, U) = true → (θ.iExs (Fin m)).Realize a := by
    intro a U halg
    rw [List.any_eq_true] at halg
    obtain ⟨b, _, hb⟩ := halg
    exact Formula.realize_iExs.mpr ⟨b, (hθ'_real a b).mp hb⟩
  refine ⟨alg, halg_comp, hsound, fun a U hU ↦ ⟨hsound a U, fun hsat ↦ ?_⟩⟩
  have hsat_bf : θ_bf.exs.Realize a := (realize_relabel_id_exs θ a).mpr
    (Formula.realize_iExs.mp hsat)
  let W₀ : Set M := Set.range a ∪ (V : Set M)
  have hzero_V : zeroElem M ∈ V := Finset.mem_insert_self _ _
  have hVp_V : ∀ p x, x ∈ Vp p → x ∈ V := fun p x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hx⟩)
  have hchain : ∀ i (hi : i ≤ m), ∃ b : Fin i → M,
      (prefixEx θ_bf i hi).Realize a b ∧
      ∀ k : Fin i, ∃ w ∈ W₀,
        chainDist M w (b k) ≤ ((r - prenexRadiusL' h₁ h₂ (prefixEx θ_bf i hi) : ℕ) : ℕ∞) := by
    intro i hi
    induction i with
    | zero => exact ⟨Fin.elim0, by rw [prefixEx_zero]; exact hsat_bf, fun k ↦ k.elim0⟩
    | succ i ih =>
      obtain ⟨b, hb_real, hb_W⟩ := ih (Nat.le_of_lt hi)
      rw [prefixEx_lt θ_bf hi, BoundedFormula.realize_ex] at hb_real
      obtain ⟨c, hc⟩ := hb_real
      let sᵢ : ℕ := prenexRadiusL' h₁ h₂ (prefixEx θ_bf i (Nat.le_of_lt hi))
      let sNext : ℕ := prenexRadiusL' h₁ h₂ (prefixEx θ_bf (i + 1) hi)
      have hsᵢ_eq : sᵢ = 2 ^ (m - i) * prenexRadiusL' h₁ h₂ θ_bf :=
        prenexRadiusL'_prefixEx h₁ h₂ θ_bf i (Nat.le_of_lt hi)
      have hsNext_eq : sNext = 2 ^ (m - (i + 1)) * prenexRadiusL' h₁ h₂ θ_bf :=
        prenexRadiusL'_prefixEx h₁ h₂ θ_bf (i + 1) hi
      have hr_eq : r = 2 ^ m * prenexRadiusL' h₁ h₂ θ_bf := exFormulaRadius_eq h₁ h₂ θ
      have hs_two : sᵢ = 2 * sNext := by
        rw [hsᵢ_eq, hsNext_eq, show m - i = (m - (i + 1)) + 1 by omega, pow_succ]; ring
      have hsᵢ_le_r : sᵢ ≤ r := by
        rw [hsᵢ_eq, hr_eq]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      have hsNext_le_r : sNext ≤ r := by omega
      have hu_W : ∀ u₀ : Option (Fin n ⊕ Fin i),
          ∃ w ∈ W₀, chainDist M w (anchorVal M (Sum.elim a b) u₀) ≤ ((r - sᵢ : ℕ) : ℕ∞) := by
        intro u₀
        rcases u₀ with _ | (j | k)
        · exact ⟨zeroElem M, Or.inr hzero_V, by simp⟩
        · exact ⟨a j, Or.inl ⟨j, rfl⟩, by simp⟩
        · simpa only [anchorVal_some, Sum.elim_inr] using hb_W k
      have hex_d : ∃ d : M, (prefixEx θ_bf (i + 1) hi).Realize a (Fin.snoc b d) ∧
          ∃ w ∈ W₀, chainDist M w d ≤ ((r - sNext : ℕ) : ℕ∞) := by
        by_cases hnear : ∃ u₀ : Option (Fin n ⊕ Fin i),
            chainDist M (anchorVal M (Sum.elim a b) u₀) c ≤ (sNext : ℕ∞)
        · obtain ⟨u₀, hu₀⟩ := hnear; obtain ⟨w, hw, hwu⟩ := hu_W u₀
          refine ⟨c, hc, w, hw,
            (chainDist_triangle w (anchorVal M (Sum.elim a b) u₀) c).trans ?_⟩
          refine (add_le_add hwu hu₀).trans ?_
          rw [← Nat.cast_add, Nat.cast_le]; omega
        · push Not at hnear
          let p := rNhdType M r c
          have hex_wit : ∃ d : M, d ∈ V ∧ rNhdType M r d = p ∧
              ∀ u₀ : Option (Fin n ⊕ Fin i),
                (sNext : ℕ∞) < chainDist M (anchorVal M (Sum.elim a b) u₀) d := by
            rcases hVp_card p with hcard_eq | hall_in
            · let B : Finset M := Finset.univ.biUnion fun u₀ : Option (Fin n ⊕ Fin i) ↦
                nhd M sNext (anchorVal M (Sum.elim a b) u₀)
              have hB_le : B.card ≤ (n + m) * (2 * r + 1) := by
                have hsum : B.card ≤ ∑ _u₀ : Option (Fin n ⊕ Fin i), (2 * sNext + 1) :=
                  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u₀ _ ↦
                    (card_nhd sNext _).le)
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_option,
                  Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hsum
                exact hsum.trans (Nat.mul_le_mul (by omega) (by omega))
              have hlt_card : B.card < (Vp p).card := by
                rw [hcard_eq, show N = (n + m + 1) * (2 * r + 1) from Nat.mul_comm _ _]
                exact hB_le.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos _))
              obtain ⟨d, hdVp, hdB⟩ := Finset.not_subset.mp fun hsub ↦
                (Finset.card_le_card hsub).not_gt hlt_card
              refine ⟨d, hVp_V p d hdVp, hVp_type p d hdVp, fun u₀ ↦ ?_⟩
              rw [← not_le, ← mem_nhd_iff]
              exact fun hmem ↦ hdB (Finset.mem_biUnion.mpr ⟨u₀, Finset.mem_univ u₀, hmem⟩)
            · exact ⟨c, hVp_V p c (hall_in c rfl), rfl, hnear⟩
          obtain ⟨d, hdV, hd_type, hd_far⟩ := hex_wit
          have hSame : SameRType M sNext
              (Sum.elim a (Fin.snoc b c)) (Sum.elim a (Fin.snoc b d)) :=
            sameRType_snoc_of_far hnear hd_far (rNhdType_mono hsNext_le_r hd_type.symm)
          have hpre : (prefixEx θ_bf (i + 1) hi).IsPrenex :=
            isPrenex_prefixEx (isQF_relabel_id hθ).isPrenex (i + 1) hi
          exact ⟨d, (indiscernibility_L' h₁ h₂ hpre hSame).mp hc, d, Or.inr hdV, by simp⟩
      obtain ⟨d, hd_real, wd, hwd_W, hwd_dist⟩ := hex_d
      refine ⟨Fin.snoc b d, hd_real,
        Fin.lastCases (by rw [Fin.snoc_last]; exact ⟨wd, hwd_W, hwd_dist⟩) fun k' ↦ ?_⟩
      rw [Fin.snoc_castSucc]; obtain ⟨w, hw, hwk⟩ := hb_W k'
      exact ⟨w, hw, hwk.trans (Nat.cast_le.mpr (by change r - sᵢ ≤ r - sNext; omega))⟩
  obtain ⟨b, hb_real, hb_W⟩ := hchain m (le_refl m)
  rw [prefixEx_self] at hb_real
  have hb_θ : θ.Realize (Sum.elim a b) := by
    dsimp only [θ_bf] at hb_real; rw [BoundedFormula.realize_relabel] at hb_real
    have h1 : Sum.elim a (b ∘ Fin.castAdd 0) ∘ _root_.id = Sum.elim a b :=
      funext fun x ↦ by rcases x with _ | _ <;> rfl
    rwa [h1, Subsingleton.elim (b ∘ Fin.natAdd m) (default : Fin 0 → M)] at hb_real
  have hb_mem : ∀ k : Fin m, b k ∈ U ++ VList := by
    intro k; obtain ⟨w, hw, hwk⟩ := hb_W k
    have hmem_nhd : b k ∈ nhd M r w :=
      mem_nhd_iff.mpr (hwk.trans (Nat.cast_le.mpr (Nat.sub_le _ _)))
    rw [List.mem_append]; rcases hw with ⟨j, rfl⟩ | hwV
    · exact Or.inl (hU j (b k) hmem_nhd)
    · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_biUnion.mpr ⟨w, hwV, hmem_nhd⟩))
  rw [List.any_eq_true]
  exact ⟨b, mem_allTuples_iff.mpr hb_mem, (hθ'_real a b).mpr hb_θ⟩

end ExistentialSatisfaction

/-! ### 3. Satisfaction Algorithm for Arbitrary Formulas (`prop:satisfaction`) -/

section ConstsAbstraction

private def constsInTerm {L' : Language.{u₁, v₁}} {M : Type*} {α : Type*} :
    L'[[M]].Term α → List M
  | .var _ => []
  | .func (l := l) f ts =>
    match l, f with
    | 0, Sum.inl _ => []
    | 0, Sum.inr c => [c]
    | _ + 1, Sum.inl _ => (List.finRange _).flatMap fun i ↦ constsInTerm (ts i)
    | _ + 1, Sum.inr c => PEmpty.elim c

private def constsInBoundedFormula {L' : Language.{u₁, v₁}} {M : Type*} {α : Type*} :
    ∀ {k : ℕ}, L'[[M]].BoundedFormula α k → List M
  | _, .falsum => []
  | _, .equal t₁ t₂ => constsInTerm t₁ ++ constsInTerm t₂
  | _, .rel (l := n) _ ts => (List.finRange n).flatMap fun i ↦ constsInTerm (ts i)
  | _, .imp φ₁ φ₂ => constsInBoundedFormula φ₁ ++ constsInBoundedFormula φ₂
  | _, .all ψ => constsInBoundedFormula ψ

private def stripConstsTerm {L' : Language.{u₁, v₁}} {M : Type*} [DecidableEq M] (cs : List M)
    {α : Type*} {k : ℕ} : (t : L'[[M]].Term (α ⊕ Fin k)) →
      (∀ c ∈ constsInTerm t, c ∈ cs) → L'.Term ((α ⊕ Fin cs.length) ⊕ Fin k)
  | .var (Sum.inl a), _ => .var (Sum.inl (Sum.inl a))
  | .var (Sum.inr i), _ => .var (Sum.inr i)
  | .func (l := l) f ts, hsub =>
    match l, f, ts, hsub with
    | 0, Sum.inl fL, _, _ => .func fL fun i ↦ i.elim0
    | 0, Sum.inr c, _, hsub =>
      let c' : M := c
      have hc : c' ∈ cs := hsub c' (by change c' ∈ [c']; exact List.mem_singleton_self _)
      .var (Sum.inl (Sum.inr ⟨cs.idxOf c', List.idxOf_lt_length_of_mem hc⟩))
    | _ + 1, Sum.inl fL, ts, hsub =>
      .func fL fun i ↦ stripConstsTerm cs (ts i) fun c hc ↦
        hsub c (by simp only [constsInTerm, List.mem_flatMap]; exact ⟨i, List.mem_finRange i, hc⟩)
    | _ + 1, Sum.inr c, _, _ => PEmpty.elim c

private lemma realize_stripConstsTerm {L' : Language.{u₁, v₁}} {M : Type*} [DecidableEq M]
    [L'.Structure M] (cs : List M) {α : Type*} {k : ℕ} (t : L'[[M]].Term (α ⊕ Fin k))
    (hsub : ∀ c ∈ constsInTerm t, c ∈ cs) (v : α → M) (xs : Fin k → M) :
    (stripConstsTerm cs t hsub).realize (Sum.elim (Sum.elim v fun i ↦ cs[i]) xs) =
      t.realize (Sum.elim v xs) := by
  induction t with
  | var x => cases x <;> rfl
  | @func n f ts ih =>
    rcases f with fL | fM
    · cases n with
      | zero =>
        change Structure.funMap fL (fun i : Fin 0 ↦ _) =
          @Structure.funMap L'[[M]] M _ 0 (Sum.inl fL) (fun i ↦ (ts i).realize (Sum.elim v xs))
        rw [Language.withConstants_funMap_sumInl]
        exact congrArg (Structure.funMap fL) (Subsingleton.elim _ _)
      | succ n =>
        change Structure.funMap fL (fun i : Fin (n + 1) ↦ _) =
          @Structure.funMap L'[[M]] M _ (n + 1) (Sum.inl fL)
            (fun i ↦ (ts i).realize (Sum.elim v xs))
        rw [Language.withConstants_funMap_sumInl]
        exact congrArg (Structure.funMap fL) (funext fun i ↦ ih i _)
    · cases n with
      | zero =>
        let cM : M := fM
        have hc : cM ∈ cs := hsub cM (by change cM ∈ [cM]; exact List.mem_singleton_self _)
        have hidx : cs.idxOf cM < cs.length := List.idxOf_lt_length_of_mem hc
        change cs[cs.idxOf cM]'hidx = cM
        exact List.getElem_idxOf hidx
      | succ _ => exact PEmpty.elim fM

private def stripConstsBoundedFormula {L' : Language.{u₁, v₁}} {M : Type*} [DecidableEq M]
    (cs : List M) {α : Type*} :
    ∀ {k : ℕ} (φ : L'[[M]].BoundedFormula α k),
      (∀ c ∈ constsInBoundedFormula φ, c ∈ cs) → L'.BoundedFormula (α ⊕ Fin cs.length) k
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, hsub =>
    .equal
      (stripConstsTerm cs t₁ fun c hc ↦ hsub c (List.mem_append_left _ hc))
      (stripConstsTerm cs t₂ fun c hc ↦ hsub c (List.mem_append_right _ hc))
  | _, .rel R ts, hsub =>
    match R, ts, hsub with
    | Sum.inl R', ts, hsub =>
      .rel R' fun i ↦ stripConstsTerm cs (ts i) fun c hc ↦
        hsub c (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩)
    | Sum.inr R', _, _ => Empty.elim R'
  | _, .imp φ₁ φ₂, hsub =>
    .imp
      (stripConstsBoundedFormula cs φ₁ fun c hc ↦ hsub c (List.mem_append_left _ hc))
      (stripConstsBoundedFormula cs φ₂ fun c hc ↦ hsub c (List.mem_append_right _ hc))
  | _, .all ψ, hsub =>
    .all (stripConstsBoundedFormula cs ψ hsub)

private lemma isQF_stripConstsBoundedFormula {L' : Language.{u₁, v₁}} {M : Type*} [DecidableEq M]
    (cs : List M) {α : Type*} {k : ℕ} {φ : L'[[M]].BoundedFormula α k}
    (hφ : φ.IsQF) (hsub : ∀ c ∈ constsInBoundedFormula φ, c ∈ cs) :
    (stripConstsBoundedFormula cs φ hsub).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R _ =>
      rcases R with RL | RM
      · exact (BoundedFormula.IsAtomic.rel _ _).isQF
      · exact Empty.elim RM
  | imp _ _ ih₁ ih₂ => exact (ih₁ _).imp (ih₂ _)

private lemma realize_stripConstsBoundedFormula {L' : Language.{u₁, v₁}} {M : Type*} [DecidableEq M]
    [L'.Structure M] (cs : List M) {α : Type*} :
    ∀ {k : ℕ} (φ : L'[[M]].BoundedFormula α k) (hsub : ∀ c ∈ constsInBoundedFormula φ, c ∈ cs)
      (v : α → M) (xs : Fin k → M),
      (stripConstsBoundedFormula cs φ hsub).Realize (Sum.elim v fun i ↦ cs[i]) xs ↔
        φ.Realize v xs
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, hsub, v, xs => by
    dsimp only [stripConstsBoundedFormula]
    change (stripConstsTerm cs t₁ _).realize (Sum.elim (Sum.elim v fun i ↦ cs[i]) xs) =
        (stripConstsTerm cs t₂ _).realize (Sum.elim (Sum.elim v fun i ↦ cs[i]) xs) ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
    rw [realize_stripConstsTerm, realize_stripConstsTerm]
  | _, .rel R ts, hsub, v, xs => by
    rcases R with RL | RM
    · dsimp only [stripConstsBoundedFormula]
      let hsub_ts (i) : ∀ c ∈ constsInTerm (ts i), c ∈ cs :=
        fun c hc ↦ hsub c (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩)
      have hts : (fun i ↦ (stripConstsTerm cs (ts i) (hsub_ts i)).realize
            (Sum.elim (Sum.elim v fun i ↦ cs[i]) xs)) =
          fun i ↦ (ts i).realize (Sum.elim v xs) :=
        funext fun i ↦ realize_stripConstsTerm cs (ts i) (hsub_ts i) v xs
      change Structure.RelMap RL _ ↔
        @Structure.RelMap L'[[M]] M _ _ (Sum.inl RL) (fun i ↦ (ts i).realize (Sum.elim v xs))
      rw [hts]
      exact (Language.withConstants_relMap_sumInl (L := L') (α := M) (R := RL)).symm.to_iff
    · exact Empty.elim RM
  | _, .imp φ₁ φ₂, hsub, v, xs => by
    change BoundedFormula.Realize (.imp _ _) _ _ ↔ _
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp,
      realize_stripConstsBoundedFormula cs φ₁ _ v xs,
      realize_stripConstsBoundedFormula cs φ₂ _ v xs]
  | _, .all ψ, hsub, v, xs => by
    change BoundedFormula.Realize (.all _) _ _ ↔ _
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    exact forall_congr' fun x ↦ realize_stripConstsBoundedFormula cs ψ hsub v (Fin.snoc xs x)

/-- Abstract all `M`-constants occurring in an `L'[[M]]`-formula `φ : L'[[M]].Formula α` into a
tuple `c : Fin p → M` and a parameter-free formula `φ' : L'.Formula (α ⊕ Fin p)`. -/
noncomputable def abstractFormulaConsts {L' : Language.{u₁, v₁}} {M : Type*} {α : Type*}
    (φ : L'[[M]].Formula α) : Σ p : ℕ, (Fin p → M) × L'.Formula (α ⊕ Fin p) :=
  let _ := Classical.decEq M
  let cs := constsInBoundedFormula φ
  ⟨cs.length, (fun i ↦ cs[i]), stripConstsBoundedFormula cs φ fun _ h ↦ h⟩

/-- Quantifier-freeness is preserved by `abstractFormulaConsts`. -/
theorem abstractFormulaConsts_isQF {L' : Language.{u₁, v₁}} {M : Type*} {α : Type*}
    {φ : L'[[M]].Formula α} (hφ : φ.IsQF) : (abstractFormulaConsts φ).2.2.IsQF := by
  let _ := Classical.decEq M
  exact isQF_stripConstsBoundedFormula _ hφ _

/-- Realization of `(abstractFormulaConsts φ).2.2` at `Sum.elim a (abstractFormulaConsts φ).2.1`
coincides with realization of `φ` at `a`. -/
theorem realize_abstractFormulaConsts_iff {L' : Language.{u₁, v₁}} {M : Type*} [L'.Structure M]
    {α : Type*} (φ : L'[[M]].Formula α) (a : α → M) :
    (abstractFormulaConsts φ).2.2.Realize (Sum.elim a (abstractFormulaConsts φ).2.1) ↔
      φ.Realize a := by
  let _ := Classical.decEq M
  exact realize_stripConstsBoundedFormula _ φ _ a default

end ConstsAbstraction

section ArbitrarySatisfaction

variable {L' : Language.{u₁, v₁}} {L'' : Language.{u₂, v₂}}
variable {ι₁ : counterexampleLang →ᴸ L''} {ι₂ : L' →ᴸ L''}
variable {T' : L'.Theory} {T'' : L''.Theory}
variable (h₁ : Theory.IsDefinitionalExtension ι₁ counterexampleTheory T'')
variable (h₂ : Theory.IsDefinitionalExtension ι₂ T' T'')

/-- Monotonicity of satisfaction algorithms in the radius `r`: any algorithm correct on
`r₁`-neighborhoods remains correct on `r₂`-neighborhoods for `r₁ ≤ r₂`. -/
theorem satisfactionAlg_mono
    {M : Type*} [L'.Structure M] [M ⊨ T'] [Nonempty M] {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {φ : L'.Formula (Fin n)} {alg : (Fin n → M) × List M → Bool}
    (halg : ∀ (a : Fin n → M) (U : List M),
      (∀ j : Fin n, ∀ x ∈ @nhd M (unprimeStructure h₁ h₂ M) r₁ (a j), x ∈ U) →
      (alg (a, U) = true ↔ φ.Realize a))
    (a : Fin n → M) (U : List M)
    (hU : ∀ j : Fin n, ∀ x ∈ @nhd M (unprimeStructure h₁ h₂ M) r₂ (a j), x ∈ U) :
    alg (a, U) = true ↔ φ.Realize a :=
  halg a U fun j x hx ↦ hU j x ((@nhd_mono M (unprimeStructure h₁ h₂ M) _ _ hr (a j)) hx)

private lemma exists_satisfactionAlg_of_isBCExistentialQFMA
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] [Primcodable M]
    {n : ℕ} {ψ : L'[[M]].Formula (Fin n)} (hψ : Formula.IsBCExistentialQFMA M ψ) :
    ∃ (r : ℕ) (alg : (Fin n → M) × List M → Bool),
      ComputableIn (Computability.structureOracleSet L' M) alg ∧
      ∀ (a : Fin n → M) (U : List M),
        (∀ j : Fin n, ∀ x ∈ @nhd M (unprimeStructure h₁ h₂ M) r (a j), x ∈ U) →
        (alg (a, U) = true ↔ ψ.Realize a) := by
  classical
  induction hψ with
  | @of_relabel m k n θ hqf _ ι =>
    let ab := abstractFormulaConsts θ
    let p := ab.1; let cbar : Fin p → M := ab.2.1
    let θ₀ : L'.Formula ((Fin m ⊕ Fin k) ⊕ Fin p) := ab.2.2
    let e : (Fin m ⊕ Fin k) ⊕ Fin p ≃ Fin (m + p) ⊕ Fin k :=
      (Equiv.sumAssoc (Fin m) (Fin k) (Fin p)).trans
        ((Equiv.sumCongr (_root_.Equiv.refl _) (Equiv.sumComm _ _)).trans
          ((Equiv.sumAssoc _ _ _).symm.trans
            (Equiv.sumCongr (finSumFinEquiv : Fin m ⊕ Fin p ≃ Fin (m + p)) (_root_.Equiv.refl _))))
    let θ' : L'.Formula (Fin (m + p) ⊕ Fin k) := θ₀.relabel e
    have hθ'_qf : θ'.IsQF :=
      Formula.IsBCQFMA.isQF_formula_relabel (⇑e) (abstractFormulaConsts_isQF hqf)
    obtain ⟨alg₀, halg₀_comp, _, halg₀_iff⟩ := exists_satisfactionAlg_existential h₁ h₂ M hθ'_qf
    let r := exFormulaRadius h₁ h₂ θ'
    let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
    let Vc : List M := ((Finset.univ : Finset (Fin p)).biUnion fun q ↦ nhd M r (cbar q)).toList
    let alg : (Fin n → M) × List M → Bool :=
      fun q ↦ alg₀ (Sum.elim (q.1 ∘ ⇑ι) cbar ∘ ⇑finSumFinEquiv.symm, q.2 ++ Vc)
    have harg_comp : ComputableIn (Computability.structureOracleSet L' M)
        (fun (a : Fin n → M) ↦ Sum.elim (a ∘ ⇑ι) cbar ∘ ⇑finSumFinEquiv.symm) := by
      refine computableIn_finTuple (m + p) fun idx ↦ ?_
      rcases hsymm : finSumFinEquiv.symm idx with i | q
      · exact (Primrec.fin_app.comp Primrec.id (Primrec.const (ι i))).computableIn.of_eq
          fun a ↦ congrArg Part.some (by simp [hsymm])
      · exact (ComputableIn.const (cbar q)).of_eq fun a ↦ congrArg Part.some (by simp [hsymm])
    have halg_comp : ComputableIn (Computability.structureOracleSet L' M) alg :=
      halg₀_comp.comp ((harg_comp.comp ComputableIn.fst).pair
        (Primrec.list_append.computableIn.comp (ComputableIn.snd.pair (ComputableIn.const Vc))))
    refine ⟨r, alg, halg_comp, fun a U hU ↦ ?_⟩
    have hUVc : ∀ j : Fin (m + p),
        ∀ x ∈ nhd M r ((Sum.elim (a ∘ ⇑ι) cbar ∘ ⇑finSumFinEquiv.symm) j), x ∈ U ++ Vc := by
      intro j x hx; rw [List.mem_append]
      rcases hsymm : finSumFinEquiv.symm j with i | q
      · have hval : (Sum.elim (a ∘ ⇑ι) cbar ∘ ⇑finSumFinEquiv.symm) j = a (ι i) := by simp [hsymm]
        rw [hval] at hx; exact Or.inl (hU (ι i) x hx)
      · have hval : (Sum.elim (a ∘ ⇑ι) cbar ∘ ⇑finSumFinEquiv.symm) j = cbar q := by simp [hsymm]
        rw [hval] at hx
        exact Or.inr (Finset.mem_toList.mpr (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hx⟩))
    refine (halg₀_iff (Sum.elim (a ∘ ⇑ι) cbar ∘ ⇑finSumFinEquiv.symm) (U ++ Vc) hUVc).trans ?_
    rw [Formula.realize_relabel, Formula.realize_iExs, Formula.realize_iExs]
    refine exists_congr fun zs ↦ ?_
    dsimp only [θ']; rw [Formula.realize_relabel]
    have hvec : Sum.elim (Sum.elim (a ∘ ⇑ι) cbar ∘ ⇑finSumFinEquiv.symm) zs ∘ ⇑e =
        Sum.elim (Sum.elim (a ∘ ⇑ι) zs) cbar := by
      ext x; rcases x with (i | j) | q <;> simp [e]
    rw [hvec]; exact realize_abstractFormulaConsts_iff θ (Sum.elim (a ∘ ⇑ι) zs)
  | @bot n =>
    refine ⟨0, fun _ ↦ false, ComputableIn.const false, fun _ _ _ ↦ by simp [Formula.Realize]⟩
  | @imp n ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    obtain ⟨r₁, alg₁, hcomp₁, hiff₁⟩ := ih₁
    obtain ⟨r₂, alg₂, hcomp₂, hiff₂⟩ := ih₂
    let alg : (Fin n → M) × List M → Bool := fun p ↦ !(alg₁ p) || alg₂ p
    have halg_comp : ComputableIn (Computability.structureOracleSet L' M) alg :=
      (Primrec.or.comp (Primrec.not.comp Primrec.fst) Primrec.snd).computableIn.comp
        (hcomp₁.pair hcomp₂)
    refine ⟨max r₁ r₂, alg, halg_comp, fun a U hU ↦ ?_⟩
    have h₁' := hiff₁ a U fun j x hx ↦
      hU j x ((@nhd_mono M (unprimeStructure h₁ h₂ M) _ _ (le_max_left r₁ r₂) (a j)) hx)
    have h₂' := hiff₂ a U fun j x hx ↦
      hU j x ((@nhd_mono M (unprimeStructure h₁ h₂ M) _ _ (le_max_right r₁ r₂) (a j)) hx)
    dsimp only [alg]
    rw [Bool.or_eq_true_iff, Bool.not_eq_true', Bool.eq_false_iff, Formula.Realize,
      BoundedFormula.realize_imp, ← Formula.Realize, ← Formula.Realize, imp_iff_not_or]
    exact or_congr (not_congr h₁') h₂'

/-- Satisfaction algorithm for arbitrary `L'[[M]]`-formulas over `M`. -/
theorem exists_satisfactionAlg_withConsts
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] [Primcodable M]
    {n : ℕ} (φ : L'[[M]].Formula (Fin n)) :
    ∃ (r : ℕ) (alg : (Fin n → M) × List M → Bool),
      ComputableIn (Computability.structureOracleSet L' M) alg ∧
      ∀ (a : Fin n → M) (U : List M),
        (∀ j : Fin n, ∀ x ∈ @nhd M (unprimeStructure h₁ h₂ M) r (a j), x ∈ U) →
        (alg (a, U) = true ↔ φ.Realize a) := by
  obtain ⟨ψ, hψ_eq, hψ_bc⟩ :=
    Structure.exists_isBCExistentialQFMA (isMutuallyAlgebraic_model h₁ h₂ M) φ
  obtain ⟨r, alg, halg_comp, halg_iff⟩ :=
    exists_satisfactionAlg_of_isBCExistentialQFMA h₁ h₂ M hψ_bc
  exact ⟨r, alg, halg_comp, fun a U hU ↦ (halg_iff a U hU).trans (hψ_eq a).symm⟩

/-- **Satisfaction algorithm for arbitrary formulas**: for any
`L'`-formula `φ : L'.Formula (Fin n)`, there exist a radius `r : ℕ` and a
`(structureOracleSet L' M)`-computable algorithm `alg (a, U)` that agrees with `φ.Realize a`
whenever `U` contains the `r`-neighborhood of every coordinate of `a`. -/
theorem exists_satisfactionAlg
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] [Primcodable M]
    {n : ℕ} (φ : L'.Formula (Fin n)) :
    ∃ (r : ℕ) (alg : (Fin n → M) × List M → Bool),
      ComputableIn (Computability.structureOracleSet L' M) alg ∧
      ∀ (a : Fin n → M) (U : List M),
        (∀ j : Fin n, ∀ x ∈ @nhd M (unprimeStructure h₁ h₂ M) r (a j), x ∈ U) →
        (alg (a, U) = true ↔ φ.Realize a) := by
  obtain ⟨r, alg, halg_comp, halg_iff⟩ :=
    exists_satisfactionAlg_withConsts h₁ h₂ M ((L'.lhomWithConstants M).onFormula φ)
  exact ⟨r, alg, halg_comp, fun a U hU ↦ (halg_iff a U hU).trans (LHom.realize_onFormula _ _)⟩

/-- The satisfaction radius of an `L'`-formula `φ` over `M` (chosen as the least radius witnessing
`exists_satisfactionAlg`). -/
noncomputable def satisfactionRadius
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] [Primcodable M]
    {n : ℕ} (φ : L'.Formula (Fin n)) : ℕ :=
  @Nat.find (fun r ↦ ∃ alg : (Fin n → M) × List M → Bool,
      ComputableIn (Computability.structureOracleSet L' M) alg ∧
      ∀ (a : Fin n → M) (U : List M),
        (∀ j : Fin n, ∀ x ∈ @nhd M (unprimeStructure h₁ h₂ M) r (a j), x ∈ U) →
        (alg (a, U) = true ↔ φ.Realize a))
    (Classical.decPred _) (exists_satisfactionAlg h₁ h₂ M φ)

theorem satisfactionRadius_def
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] [Primcodable M]
    {n : ℕ} (φ : L'.Formula (Fin n)) :
    satisfactionRadius h₁ h₂ M φ =
      @Nat.find (fun r ↦ ∃ alg : (Fin n → M) × List M → Bool,
          ComputableIn (Computability.structureOracleSet L' M) alg ∧
          ∀ (a : Fin n → M) (U : List M),
            (∀ j : Fin n, ∀ x ∈ @nhd M (unprimeStructure h₁ h₂ M) r (a j), x ∈ U) →
            (alg (a, U) = true ↔ φ.Realize a))
        (Classical.decPred _) (exists_satisfactionAlg h₁ h₂ M φ) := by rfl

/-- Specification of `satisfactionRadius`: there exists a `(structureOracleSet L' M)`-computable
satisfaction algorithm for `φ` that is correct whenever `U` contains the `satisfactionRadius`-
neighborhood of every coordinate of `a`. -/
theorem satisfactionRadius_spec
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] [Primcodable M]
    {n : ℕ} (φ : L'.Formula (Fin n)) :
    ∃ alg : (Fin n → M) × List M → Bool,
      ComputableIn (Computability.structureOracleSet L' M) alg ∧
      ∀ (a : Fin n → M) (U : List M),
        (∀ j : Fin n, ∀ x ∈ @nhd M (unprimeStructure h₁ h₂ M)
          (satisfactionRadius h₁ h₂ M φ) (a j), x ∈ U) →
        (alg (a, U) = true ↔ φ.Realize a) := by
  classical
  exact @Nat.find_spec _ (Classical.decPred _) (exists_satisfactionAlg h₁ h₂ M φ)

end ArbitrarySatisfaction

end Papers.arxiv_2309_11598
