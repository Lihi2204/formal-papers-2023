module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, Nicolás Ciancaglini,
   Guido Bellomo, Santiago Figueira, Ariel Bendersky, "Towards exact algorithmic proofs of
   maximal mutually unbiased bases sets in arbitrary integer dimension", arXiv:2309.12399,
   https://arxiv.org/abs/2309.12399. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12399.MUBFormula
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Formula
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
import TauCeti.ModelTheory.Algebra.Ring.MvPolynomial

/-!
# Heuristic Quantifier-Elimination Refutation Procedure and Dimension-2 Proof of Concept

This module formalizes Section 5 (`main.tex:191-238`) and the Appendix
(`main.tex:281-306`) of `arXiv:2309.12399`:

- Conjunctive satisfiability of finite sets of `LOr`-formulas over `Fin n`.
- Subset monotonicity: if any subset `S ⊆ Ψ` is unsatisfiable, then `Ψ` is unsatisfiable
  (`main.tex:206-210`).
- **Creation steps** (`IsCreationStep`): selecting `S ⊆ Ψ` and a variable subset `V ⊆ Fin n`,
  eliminating `{x_j}_{j ∈ V}` from `∃ {x_j}_{j ∈ V} ⋀_{φ ∈ S} φ` to obtain an equivalent
  quantifier-free formula `Φ'` not depending on `V`, whose solution set is semialgebraic
  (`TauCeti.IsSemialgebraic`, `main.tex:212-214`).
- **Resolution steps** (`IsResolutionStep`): the special case `V = Finset.univ` quantifying all
  variables of `S` (`main.tex:224`).
- Iterative trace (`HeuristicReachable`), equisatisfiability invariance (`main.tex:216`),
  refutation soundness (`main.tex:214,216`), and non-halting on satisfiable systems
  (`main.tex:218`).
- Proof-of-concept dimension-2 refutation (`main.tex:226-235,274`) and verification of the
  symmetry-reduced Appendix equations (`main.tex:283-305`).

## Main definitions

- `Papers.arxiv_2309_12399.ConjSatisfiable`: satisfiability of a finite conjunction of
  `LOr`-formulas over `R^n`.
- `Papers.arxiv_2309_12399.IsCreationStep`: one quantifier-elimination creation step.
- `Papers.arxiv_2309_12399.IsResolutionStep`: one full-variable resolution step.
- `Papers.arxiv_2309_12399.HeuristicReachable`: multi-step deductive closure of the heuristic.
- `Papers.arxiv_2309_12399.mubFormulaSet`: initial finite formula set `Ψ₀` for `k` MUBs in
  dimension `d`.

## Main results

- `Papers.arxiv_2309_12399.exists_creationStep_of_isRealClosed`: every creation step `(S, V)`
  admits a quantifier-free `LOr`-formula `Φ'` (uniformly in every ordered real closed field `R`)
  defining a semialgebraic set.
- `Papers.arxiv_2309_12399.conjSatisfiable_insert_iff_of_isCreationStep`: equisatisfiability
  invariance of adding `Φ'`.
- `Papers.arxiv_2309_12399.not_existsMUB_of_heuristicReachable_bot`: refutation soundness for
  the MUB system.
- `Papers.arxiv_2309_12399.not_heuristicReachable_bot_of_existsMUB`: non-halting when `k` MUBs
  exist.
- `Papers.arxiv_2309_12399.heuristicRefutation_two_four`: concrete finite heuristic refutation
  witnessing `¬ ExistsMUB 2 4`.
- `Papers.arxiv_2309_12399.appendix_dim2_equations_valid`: exact verification of the Appendix
  symmetry-reduced equations (`lst:resol_step`, `main.tex:296-305`).
-/

public section

namespace Papers.arxiv_2309_12399

open FirstOrder FirstOrder.Language MvPolynomial TauCeti
open scoped BigOperators

section HeuristicCore

variable {n : ℕ}

/-- A finite set `Ψ` of `LOr`-formulas in `n` free variables is conjunctively satisfiable over
`R` if there exists an assignment `x : Fin n → R` satisfying every `φ ∈ Ψ` (`main.tex:196`). -/
@[expose] def ConjSatisfiable (R : Type*) [LOr.Structure R]
    (Ψ : Finset (LOr.Formula (Fin n))) : Prop :=
  ∃ x : Fin n → R, ∀ φ ∈ Ψ, φ.Realize x

/-- **Subset monotonicity** (`main.tex:206-210`): if a conjunction `Ψ` is satisfiable, every
subset `S ⊆ Ψ` is satisfiable. -/
theorem conjSatisfiable_of_subset {R : Type*} [LOr.Structure R]
    {S Ψ : Finset (LOr.Formula (Fin n))} (hS : S ⊆ Ψ) (hΨ : ConjSatisfiable R Ψ) :
    ConjSatisfiable R S :=
  let ⟨x, hx⟩ := hΨ
  ⟨x, fun φ hφ => hx φ (hS hφ)⟩

/-- Contrapositive subset refutation (`main.tex:210`): if any subset `S ⊆ Ψ` is unsatisfiable,
then `Ψ` is unsatisfiable. -/
theorem not_conjSatisfiable_of_subset {R : Type*} [LOr.Structure R]
    {S Ψ : Finset (LOr.Formula (Fin n))} (hS : S ⊆ Ψ) (hunsat : ¬ ConjSatisfiable R S) :
    ¬ ConjSatisfiable R Ψ :=
  fun hΨ => hunsat (conjSatisfiable_of_subset hS hΨ)

/-- A **creation step** (`main.tex:212-214`) picks a subset `S ⊆ Ψ` of formulas and a subset
`V ⊆ Fin n` of variable indices, and outputs a quantifier-free formula `Φ'` independent of the
variables in `V` that is equivalent over `R` to `∃ {x_j}_{j ∈ V}, ⋀_{φ ∈ S} φ`. -/
structure IsCreationStep (R : Type*) [LOr.Structure R]
    (Ψ S : Finset (LOr.Formula (Fin n))) (V : Finset (Fin n))
    (Φ' : LOr.Formula (Fin n)) : Prop where
  /-- The chosen subsystem `S` is a subset of the current formula set `Ψ`. -/
  subset : S ⊆ Ψ
  /-- The produced formula `Φ'` is quantifier-free. -/
  isQF : Φ'.IsQF
  /-- `Φ'` does not depend on the eliminated variables `V`. -/
  indep_of_elim : ∀ x y : Fin n → R, (∀ j ∉ V, x j = y j) → (Φ'.Realize x ↔ Φ'.Realize y)
  /-- `Φ'` is semantically equivalent over `R` to existentially quantifying `V` over `⋀ S`. -/
  realize_iff : ∀ x : Fin n → R,
    Φ'.Realize x ↔ ∃ y : Fin n → R, (∀ j ∉ V, y j = x j) ∧ ∀ φ ∈ S, φ.Realize y

/-- A **resolution step** (`main.tex:224`) is a creation step quantifying all variables
(`V = Finset.univ`). -/
abbrev IsResolutionStep (R : Type*) [LOr.Structure R]
    (Ψ S : Finset (LOr.Formula (Fin n))) (Φ' : LOr.Formula (Fin n)) : Prop :=
  IsCreationStep R Ψ S Finset.univ Φ'

/-- **Existence of creation steps and semialgebraicity** (`main.tex:212-214`): over any ordered
real closed field `R`, for any finite `Ψ`, subset `S ⊆ Ψ`, and variable subset `V ⊆ Fin n`,
there exists a valid creation-step output `Φ'` whose realization set `{x | Φ'.Realize x}` is
semialgebraic (`TauCeti.IsSemialgebraic`). -/
theorem exists_creationStep_of_isRealClosed (R : Type*) [Field R] [Ring.CompatibleRing R]
    [Language.order.Structure R] [LinearOrder R] [IsStrictOrderedRing R]
    [LOr.OrderedStructure R] [IsRealClosed R]
    (Ψ S : Finset (LOr.Formula (Fin n))) (hS : S ⊆ Ψ) (V : Finset (Fin n)) :
    ∃ Φ' : LOr.Formula (Fin n),
      IsCreationStep R Ψ S V Φ' ∧ IsSemialgebraic {x : Fin n → R | Φ'.Realize x} := by
  classical
  -- Conjunction of `S` as a single `LOr.Formula (Fin n)`.
  let conjList : List (LOr.Formula (Fin n)) → LOr.Formula (Fin n) :=
    List.foldr (· ⊓ ·) ⊤
  have hconjList : ∀ (l : List (LOr.Formula (Fin n))) (y : Fin n → R),
      (conjList l).Realize y ↔ ∀ φ ∈ l, φ.Realize y := by
    intro l y
    induction l with
    | nil => simp [conjList, Formula.Realize]
    | cons φ l ih =>
      simp only [conjList, List.foldr_cons, Formula.Realize, BoundedFormula.realize_inf,
        List.mem_cons, forall_eq_or_imp]
      exact and_congr Iff.rfl ih
  let conjS : LOr.Formula (Fin n) := conjList S.toList
  have hconjS : ∀ y : Fin n → R, conjS.Realize y ↔ ∀ φ ∈ S, φ.Realize y := fun y => by
    simpa [conjS] using hconjList S.toList y
  -- Split variables `Fin n` into free variables `{j // j ∉ V}` and bound variables `Fin V.card`.
  let eV : V ≃ Fin V.card := V.equivFin
  let reidx : Fin n → {j : Fin n // j ∉ V} ⊕ Fin V.card := fun j =>
    if hj : j ∈ V then Sum.inr (eV ⟨j, hj⟩) else Sum.inl ⟨j, hj⟩
  let body : LOr.BoundedFormula {j : Fin n // j ∉ V} V.card :=
    BoundedFormula.relabel reidx conjS
  let exForm : LOr.Formula {j : Fin n // j ∉ V} := body.exs
  obtain ⟨ψ, hψ_qf, hψ⟩ := exists_isQF_realize_iff_of_isRealClosed exForm
  let Φ' : LOr.Formula (Fin n) := Formula.relabel Subtype.val ψ
  have hΦ'_qf : Φ'.IsQF := hψ_qf.relabel _
  have hΦ'_real : ∀ x : Fin n → R,
      Φ'.Realize x ↔ ∃ y : Fin n → R, (∀ j ∉ V, y j = x j) ∧ ∀ φ ∈ S, φ.Realize y := by
    intro x
    rw [Formula.realize_relabel, Formula.Realize, ← hψ R (x ∘ Subtype.val) default]
    change exForm.Realize (x ∘ Subtype.val) ↔ _
    rw [BoundedFormula.realize_exs]
    constructor
    · rintro ⟨ys, hys⟩
      let y : Fin n → R := fun j =>
        if hj : j ∈ V then ys (eV ⟨j, hj⟩) else x j
      refine ⟨y, fun j hj => by simp [y, hj], (hconjS y).mp ?_⟩
      have hcomp : Sum.elim (x ∘ Subtype.val) ys ∘ reidx = y := by
        ext j
        by_cases hj : j ∈ V <;> simp [reidx, y, hj]
      have hrel : (BoundedFormula.relabel reidx conjS).Realize (x ∘ Subtype.val) ys ↔
          conjS.Realize (Sum.elim (x ∘ Subtype.val) ys ∘ reidx) := by
        rw [BoundedFormula.realize_relabel, Formula.Realize]
        exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
      rw [hcomp] at hrel
      exact hrel.mp hys
    · rintro ⟨y, hy_eq, hyS⟩
      let ys : Fin V.card → R := fun k => y (eV.symm k).1
      refine ⟨ys, ?_⟩
      have hcomp : Sum.elim (x ∘ Subtype.val) ys ∘ reidx = y := by
        ext j
        by_cases hj : j ∈ V
        · simp [reidx, ys, hj]
        · simp [reidx, hj, hy_eq j hj]
      have hrel : (BoundedFormula.relabel reidx conjS).Realize (x ∘ Subtype.val) ys ↔
          conjS.Realize (Sum.elim (x ∘ Subtype.val) ys ∘ reidx) := by
        rw [BoundedFormula.realize_relabel, Formula.Realize]
        exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
      rw [hcomp] at hrel
      exact hrel.mpr ((hconjS y).mpr hyS)
  refine ⟨Φ', ⟨hS, hΦ'_qf, fun x y hxy => ?_, hΦ'_real⟩,
    hΦ'_qf.isSemialgebraic_setOf_formula_realize⟩
  rw [hΦ'_real x, hΦ'_real y]
  refine exists_congr fun z => and_congr_left fun _ => ?_
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [hxy j hj]

/-- **Equisatisfiability invariant of a single creation step** (`main.tex:216`):
adding `Φ'` to `Ψ` preserves conjunctive satisfiability. -/
theorem conjSatisfiable_insert_iff_of_isCreationStep (R : Type*) [LOr.Structure R]
    [DecidableEq (LOr.Formula (Fin n))]
    {Ψ S : Finset (LOr.Formula (Fin n))} {V : Finset (Fin n)} {Φ' : LOr.Formula (Fin n)}
    (hstep : IsCreationStep R Ψ S V Φ') :
    ConjSatisfiable R (insert Φ' Ψ) ↔ ConjSatisfiable R Ψ := by
  constructor
  · exact conjSatisfiable_of_subset (Finset.subset_insert Φ' Ψ)
  · rintro ⟨x, hx⟩
    refine ⟨x, fun φ hφ => ?_⟩
    rcases Finset.mem_insert.mp hφ with rfl | hφΨ
    · exact (hstep.realize_iff x).mpr ⟨x, fun _ _ => rfl, fun ψ hψ => hx ψ (hstep.subset hψ)⟩
    · exact hx φ hφΨ

/-- Multi-step deductive closure of the Section 5 heuristic (`main.tex:216`):
`Ψ` is reachable from `Ψ₀` by finitely many creation steps (which include resolution steps as the
special case `V = Finset.univ`). -/
inductive HeuristicReachable (R : Type*) [LOr.Structure R] :
    Finset (LOr.Formula (Fin n)) → Finset (LOr.Formula (Fin n)) → Prop
  | refl (Ψ : Finset (LOr.Formula (Fin n))) : HeuristicReachable R Ψ Ψ
  | step {Ψ₀ Ψ Ψ' S : Finset (LOr.Formula (Fin n))} {V : Finset (Fin n)}
      {Φ' : LOr.Formula (Fin n)}
      (hreach : HeuristicReachable R Ψ₀ Ψ) (hstep : IsCreationStep R Ψ S V Φ')
      (hmem : ∀ φ, φ ∈ Ψ' ↔ φ = Φ' ∨ φ ∈ Ψ) :
      HeuristicReachable R Ψ₀ Ψ'

/-- **Global equisatisfiability invariant** (`main.tex:216`): every intermediate formula set `Ψ`
reached by the heuristic has the exact same satisfiability as the starting set `Ψ₀`. -/
theorem conjSatisfiable_iff_of_heuristicReachable {R : Type*} [LOr.Structure R]
    {Ψ₀ Ψ : Finset (LOr.Formula (Fin n))} (h : HeuristicReachable R Ψ₀ Ψ) :
    ConjSatisfiable R Ψ ↔ ConjSatisfiable R Ψ₀ := by
  induction h with
  | refl => exact Iff.rfl
  | step _ hstep hmem ih =>
    refine Iff.trans ?_ ih
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun φ hφ => hx φ ((hmem φ).mpr (Or.inr hφ))⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, fun φ hφ => ?_⟩
      rcases (hmem φ).mp hφ with rfl | hφ'
      · exact (hstep.realize_iff x).mpr ⟨x, fun _ _ => rfl, fun ψ hψ => hx ψ (hstep.subset hψ)⟩
      · exact hx φ hφ'

/-- **Refutation soundness** (`main.tex:214,216`): if the heuristic reaches a formula set `Ψ`
containing `⊥` (the false atom), then the starting system `Ψ₀` is unsatisfiable. -/
theorem not_conjSatisfiable_of_heuristicReachable_bot {R : Type*} [LOr.Structure R]
    {Ψ₀ Ψ : Finset (LOr.Formula (Fin n))} (h : HeuristicReachable R Ψ₀ Ψ)
    (hbot : (⊥ : LOr.Formula (Fin n)) ∈ Ψ) :
    ¬ ConjSatisfiable R Ψ₀ := by
  rw [← conjSatisfiable_iff_of_heuristicReachable h]
  rintro ⟨x, hx⟩
  exact BoundedFormula.realize_bot.mp (hx ⊥ hbot)

/-- **Non-halting on satisfiable systems** (`main.tex:218`): if the starting set `Ψ₀` is
satisfiable, then no finite sequence of creation/resolution steps can ever derive `⊥`. -/
theorem not_heuristicReachable_bot_of_conjSatisfiable {R : Type*} [LOr.Structure R]
    {Ψ₀ Ψ : Finset (LOr.Formula (Fin n))} (hsat : ConjSatisfiable R Ψ₀)
    (h : HeuristicReachable R Ψ₀ Ψ) :
    (⊥ : LOr.Formula (Fin n)) ∉ Ψ :=
  fun hbot => not_conjSatisfiable_of_heuristicReachable_bot h hbot hsat

end HeuristicCore

section MUBHeuristic

/-- Lift a closed-variable `mubEqTerm` (which lives in `Empty ⊕ Fin (2 * k * d ^ 2)`) into a
formula with free variables `Fin (2 * k * d ^ 2)` asserting `mubEqTerm = 0`. -/
def mubEqFormula (d k : ℕ) (m n : Fin k) (i j : Fin d) :
    LOr.Formula (Fin (2 * k * d ^ 2)) :=
  ((mubEqTerm d k m n i j).relabel (Sum.elim Empty.elim id)).equal
    (Term.func (Sum.inl Ring.zeroFunc) ![])

/-- Initial finite formula set `Ψ₀(d, k)` for the heuristic (`main.tex:216`), consisting of all
MUB polynomial equations `mubEqFormula d k m n i j` over the `2 * k * d ^ 2` real variables. -/
noncomputable def mubFormulaSet (d k : ℕ) : Finset (LOr.Formula (Fin (2 * k * d ^ 2))) :=
  let _ := Classical.decEq (LOr.Formula (Fin (2 * k * d ^ 2)))
  Finset.univ.image fun t : Fin k × Fin k × Fin d × Fin d =>
    mubEqFormula d k t.1 t.2.1 t.2.2.1 t.2.2.2

private theorem realize_mubEqFormula_iff (R : Type*) [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] {d k : ℕ} (x : Fin (2 * k * d ^ 2) → R)
    (m n : Fin k) (i j : Fin d) :
    (mubEqFormula d k m n i j).Realize x ↔
      MvPolynomial.aeval x (mubEqPoly d k m n i j) = 0 := by
  have ht : ((mubEqTerm d k m n i j).relabel (Sum.elim Empty.elim id)).realize x =
      MvPolynomial.aeval x (mubEqPoly d k m n i j) := by
    rw [Term.realize_relabel]
    have hcomp : x ∘ Sum.elim Empty.elim id = Sum.elim Empty.elim x := by
      ext (a | b)
      · exact Empty.elim a
      · rfl
    rw [hcomp]
    exact realize_mubEqTerm R Empty.elim x m n i j
  have h0 : (Term.func (Sum.inl Ring.zeroFunc) ![] :
      LOr.Term (Fin (2 * k * d ^ 2))).realize x = 0 := by
    simp [Term.realize_eq_aeval_toMvPolynomial]
  rw [mubEqFormula, Formula.realize_equal, ht, h0]

/-- Over any ordered ring `R` equipped with a compatible `LOr`-structure, `mubFormulaSet d k`
is conjunctively satisfiable iff `ExistsMUBOver R d k`. -/
theorem conjSatisfiable_mubFormulaSet_iff (R : Type*) [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] [LinearOrder R] [IsStrictOrderedRing R] (d k : ℕ) :
    ConjSatisfiable R (mubFormulaSet d k) ↔ ExistsMUBOver R d k := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨decodeMUBVec x, (isMUBFamilyOver_decodeMUBVec_iff_forall x).mpr fun m n i j => ?_⟩
    exact (realize_mubEqFormula_iff R x m n i j).mp
      (hx _ (Finset.mem_image.mpr ⟨(m, n, i, j), Finset.mem_univ _, rfl⟩))
  · rintro ⟨ψ, hψ⟩
    refine ⟨encodeMUBVec ψ, fun φ hφ => ?_⟩
    obtain ⟨⟨m, n, i, j⟩, -, rfl⟩ := Finset.mem_image.mp hφ
    rw [realize_mubEqFormula_iff]
    have hdec : IsMUBFamilyOver R (decodeMUBVec (encodeMUBVec ψ)) := by
      rwa [decodeMUBVec_encodeMUBVec]
    exact (isMUBFamilyOver_decodeMUBVec_iff_forall _).mp hdec m n i j

/-- **MUB Refutation Soundness** (`main.tex:216`): if the heuristic reaches `⊥` from
`mubFormulaSet d k` over `ℝ` (with `d > 0`), then there is no set of `k` MUBs in `ℂ^d`. -/
theorem not_existsMUB_of_heuristicReachable_bot {d k : ℕ} (hd : 0 < d)
    {Ψ : Finset (LOr.Formula (Fin (2 * k * d ^ 2)))}
    (h : let _ := Ring.compatibleRingOfRing ℝ
         let _ := Language.orderStructure ℝ
         HeuristicReachable ℝ (mubFormulaSet d k) Ψ)
    (hbot : (⊥ : LOr.Formula (Fin (2 * k * d ^ 2))) ∈ Ψ) :
    ¬ ExistsMUB d k := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  rw [← existsMUBOver_real_iff hd, ← conjSatisfiable_mubFormulaSet_iff ℝ]
  exact not_conjSatisfiable_of_heuristicReachable_bot h hbot

/-- **MUB Non-Halting Guarantee** (`main.tex:218`): if `k` MUBs exist in `ℂ^d` (`d > 0`), the
heuristic can never reach `⊥` in finitely many steps. -/
theorem not_heuristicReachable_bot_of_existsMUB {d k : ℕ} (hd : 0 < d) (hmub : ExistsMUB d k)
    {Ψ : Finset (LOr.Formula (Fin (2 * k * d ^ 2)))}
    (h : let _ := Ring.compatibleRingOfRing ℝ
         let _ := Language.orderStructure ℝ
         HeuristicReachable ℝ (mubFormulaSet d k) Ψ) :
    (⊥ : LOr.Formula (Fin (2 * k * d ^ 2))) ∉ Ψ := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  exact not_heuristicReachable_bot_of_conjSatisfiable
    ((conjSatisfiable_mubFormulaSet_iff ℝ d k).mpr ((existsMUBOver_real_iff hd).mpr hmub)) h

/-- Proper `≤ 10`-equation subsystem of `mubFormulaSet 2 4` consisting of the normality equations
`(m, m, 0, 0)` and cross-basis unbiasedness equations `(m, n, 0, 0)` (`m < n`) for the first
vector of each of the 4 bases. -/
noncomputable def twoFourBlochSubset :
    Finset (LOr.Formula (Fin (2 * 4 * 2 ^ 2))) :=
  let _ := Classical.decEq (LOr.Formula (Fin (2 * 4 * 2 ^ 2)))
  (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≤ p.2).image fun p =>
    mubEqFormula 2 4 p.1 p.2 0 0

/-- `twoFourBlochSubset` is a subsystem of `mubFormulaSet 2 4`. -/
theorem twoFourBlochSubset_subset : twoFourBlochSubset ⊆ mubFormulaSet 2 4 := by
  classical
  intro φ hφ
  obtain ⟨⟨m, n⟩, _, rfl⟩ := Finset.mem_image.mp hφ
  exact Finset.mem_image.mpr ⟨(m, n, 0, 0), Finset.mem_univ _, rfl⟩

/-- `twoFourBlochSubset` contains at most `10` equations (out of `36` in `MUBSystemIdx 2 4`). -/
theorem twoFourBlochSubset_card_le : twoFourBlochSubset.card ≤ 10 := by
  classical
  calc twoFourBlochSubset.card
    _ ≤ (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≤ p.2).card :=
      Finset.card_image_le
    _ = 10 := by decide

/-- Direct algebraic unsatisfiability of `twoFourBlochSubset` over `ℝ` (via Bloch-vector
orthonormality in `ℝ^3`), independent of the general Wootters–Fields bound. -/
theorem not_conjSatisfiable_twoFourBlochSubset :
    let _ := Ring.compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ¬ ConjSatisfiable ℝ twoFourBlochSubset := by
  classical
  intro inst1 inst2
  rintro ⟨y, hy⟩
  let v : Fin 4 → Fin 2 → QuadraticAlgebra ℝ (-1) 0 := fun m r => decodeMUBVec y m 0 r
  have heq_of_le : ∀ {m n : Fin 4}, m ≤ n →
      MvPolynomial.aeval y (mubEqPoly 2 4 m n 0 0) = 0 := fun {m n} hmn => by
    have hmem : mubEqFormula 2 4 m n 0 0 ∈ twoFourBlochSubset :=
      Finset.mem_image.mpr ⟨(m, n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmn⟩, rfl⟩
    exact (realize_mubEqFormula_iff ℝ y m n 0 0).mp (hy _ hmem)
  have hnorm : ∀ m : Fin 4, (hermInner (v m) (v m)).re = 1 := fun m => by
    have h0 := heq_of_le (le_refl m)
    rw [aeval_mubEqPoly] at h0
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h0
    have him : (hermInner (v m) (v m)).im = 0 := hermInner_self_im (v m)
    have hnsq : (hermInner (v m) (v m)).norm = (hermInner (v m) (v m)).re ^ 2 := by
      rw [norm_eq_re_sq_add_im_sq, him]; ring
    have hre_nonneg : 0 ≤ (hermInner (v m) (v m)).re := by
      rw [hermInner_self_re]
      exact Finset.sum_nonneg fun r _ => by positivity
    have hsq1 : (hermInner (v m) (v m)).re ^ 2 = 1 := by
      change (hermInner (v m) (v m)).norm - 1 = 0 at h0
      linarith
    nlinarith
  have hunb : ∀ {m n : Fin 4}, m ≠ n → 2 * (hermInner (v m) (v n)).norm = 1 := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · have h0 := heq_of_le hlt.le
      rw [aeval_mubEqPoly] at h0
      simp only [hmn, ne_eq, not_false_eq_true, ↓reduceIte] at h0
      change ((2 : ℕ) : ℝ) * (hermInner (v m) (v n)).norm - 1 = 0 at h0
      norm_num at h0
      linarith
    · have h0 := heq_of_le hlt.le
      rw [aeval_mubEqPoly] at h0
      simp only [hmn.symm, ne_eq, not_false_eq_true, ↓reduceIte] at h0
      change ((2 : ℕ) : ℝ) * (hermInner (v n) (v m)).norm - 1 = 0 at h0
      rw [norm_hermInner_symm] at h0
      norm_num at h0
      linarith
  -- Map each vector `v m` to its Bloch vector `(a m, b m, c m) ∈ ℝ^3`.
  let a : Fin 4 → ℝ := fun m =>
    ((v m 0).re ^ 2 + (v m 0).im ^ 2) - ((v m 1).re ^ 2 + (v m 1).im ^ 2)
  let b : Fin 4 → ℝ := fun m =>
    2 * ((v m 0).re * (v m 1).re + (v m 0).im * (v m 1).im)
  let c : Fin 4 → ℝ := fun m =>
    2 * ((v m 0).im * (v m 1).re - (v m 0).re * (v m 1).im)
  have hunit : ∀ m : Fin 4, a m ^ 2 + b m ^ 2 + c m ^ 2 = 1 := fun m => by
    have hre := hnorm m
    rw [hermInner_self_re, Fin.sum_univ_two] at hre
    have hid : a m ^ 2 + b m ^ 2 + c m ^ 2 =
        (((v m 0).re ^ 2 + (v m 0).im ^ 2) + ((v m 1).re ^ 2 + (v m 1).im ^ 2)) ^ 2 := by
      dsimp only [a, b, c]
      ring
    rw [hid, hre]
    ring
  have horth : ∀ {m n : Fin 4}, m ≠ n → a m * a n + b m * b n + c m * c n = 0 := by
    intro m n hmn
    have hid : a m * a n + b m * b n + c m * c n =
        2 * (hermInner (v m) (v n)).norm -
          (hermInner (v m) (v m)).re * (hermInner (v n) (v n)).re := by
      rw [norm_eq_re_sq_add_im_sq, re_hermInner, im_hermInner, hermInner_self_re,
        hermInner_self_re, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp only [a, b, c]
      ring
    rw [hid, hunb hmn, hnorm m, hnorm n]
    ring
  -- Bessel's inequality for `(a, b, c)` summed over `Fin 4`: `∑ a^2 ≤ 1`, `∑ b^2 ≤ 1`, `∑ c^2 ≤ 1`.
  have hbessel : ∀ x y z : Fin 4 → ℝ,
      (∀ m, x m ^ 2 + y m ^ 2 + z m ^ 2 = 1) →
      (∀ {m n}, m ≠ n → x m * x n + y m * y n + z m * z n = 0) →
      ∑ m : Fin 4, x m ^ 2 ≤ 1 := by
    intro x y z hu ho
    have h0 : 0 ≤ (1 - ∑ m : Fin 4, x m ^ 2) ^ 2 +
        (∑ m : Fin 4, x m * y m) ^ 2 + (∑ m : Fin 4, x m * z m) ^ 2 := by positivity
    have hzero : ∑ m : Fin 4, ∑ n : Fin 4,
        (if m = n then (0 : ℝ) else x m * x n * (x m * x n + y m * y n + z m * z n)) = 0 :=
      Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => by
        split_ifs with h
        · rfl
        · rw [ho h]; ring
    have hdiag : ∀ m : Fin 4,
        x m ^ 2 * (x m ^ 2 + y m ^ 2 + z m ^ 2) = x m ^ 2 := fun m => by
      rw [hu m, mul_one]
    have hrel : (1 - ∑ m : Fin 4, x m ^ 2) ^ 2 +
        (∑ m : Fin 4, x m * y m) ^ 2 + (∑ m : Fin 4, x m * z m) ^ 2 =
        1 - ∑ m : Fin 4, x m ^ 2 := by
      have hexp :
          (1 - ∑ m : Fin 4, x m ^ 2) ^ 2 +
            (∑ m : Fin 4, x m * y m) ^ 2 + (∑ m : Fin 4, x m * z m) ^ 2 =
          1 - 2 * (∑ m : Fin 4, x m ^ 2) +
            (∑ m : Fin 4, x m ^ 2 * (x m ^ 2 + y m ^ 2 + z m ^ 2)) +
            ∑ m : Fin 4, ∑ n : Fin 4,
              (if m = n then (0 : ℝ) else x m * x n * (x m * x n + y m * y n + z m * z n)) := by
        simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hexp, hzero]
      simp only [hdiag, add_zero]
      ring
    linarith
  have ha_le : ∑ m : Fin 4, a m ^ 2 ≤ 1 := hbessel a b c hunit horth
  have hb_le : ∑ m : Fin 4, b m ^ 2 ≤ 1 :=
    hbessel b a c (fun m => by linarith [hunit m]) (fun hmn => by linarith [horth hmn])
  have hc_le : ∑ m : Fin 4, c m ^ 2 ≤ 1 :=
    hbessel c a b (fun m => by linarith [hunit m]) (fun hmn => by linarith [horth hmn])
  have hsum4 : ∑ m : Fin 4, (a m ^ 2 + b m ^ 2 + c m ^ 2) = 4 := by
    simp only [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hsum_le : ∑ m : Fin 4, (a m ^ 2 + b m ^ 2 + c m ^ 2) ≤ 3 := by
    simp only [Finset.sum_add_distrib]
    linarith
  linarith

/-- **Proof-of-concept refutation of 4 MUBs in dimension 2** (`main.tex:226-235,274`):
there is a valid resolution step deriving `⊥` from the `≤ 10`-equation proper Bloch subsystem
`twoFourBlochSubset ⊆ mubFormulaSet 2 4` over `ℝ` (proved unsatisfiable directly from the
polynomial equations without invoking Wootters–Fields), witnessing a finite heuristic refutation
of `mubFormulaSet 2 4` and certifying `¬ ExistsMUB 2 4`. -/
theorem heuristicRefutation_two_four :
    let _ := Ring.compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    IsResolutionStep ℝ (mubFormulaSet 2 4) twoFourBlochSubset ⊥ ∧
    ∃ Ψ : Finset (LOr.Formula (Fin (2 * 4 * 2 ^ 2))),
      HeuristicReachable ℝ (mubFormulaSet 2 4) Ψ ∧
      (⊥ : LOr.Formula (Fin (2 * 4 * 2 ^ 2))) ∈ Ψ := by
  classical
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  have hres : IsResolutionStep ℝ (mubFormulaSet 2 4) twoFourBlochSubset ⊥ :=
    ⟨twoFourBlochSubset_subset, BoundedFormula.isQF_bot, fun _ _ _ => Iff.rfl, fun _ =>
      ⟨fun h => False.elim (BoundedFormula.realize_bot.mp h),
       fun ⟨y, _, hy⟩ =>
         False.elim (not_conjSatisfiable_twoFourBlochSubset ⟨y, hy⟩)⟩⟩
  exact ⟨hres, insert ⊥ (mubFormulaSet 2 4),
    HeuristicReachable.step (HeuristicReachable.refl _) hres (fun _ => Finset.mem_insert),
    Finset.mem_insert_self _ _⟩

end MUBHeuristic

section AppendixDim2

/-- Algebraic identity relating `hermInner` squared norm in dimension `2` to the Listing 2
symmetry-reduced polynomial form when both vectors have first coordinate `(1 / √2, 0)`. -/
theorem hermInner_norm_dim2_symm_eq {v w : Fin 2 → QuadraticAlgebra ℝ (-1) 0}
    (hv0 : v 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩) (hw0 : w 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩) :
    (hermInner v w).norm =
      ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ +
        (v 1).re * (w 1).re + (v 1).im * (w 1).im) ^ 2 +
      ((v 1).im * (w 1).re - (v 1).re * (w 1).im) ^ 2 := by
  rw [norm_eq_re_sq_add_im_sq, re_hermInner, im_hermInner, Fin.sum_univ_two, Fin.sum_univ_two,
    hv0, hw0]
  simp only [mul_zero, add_zero, zero_mul, sub_zero]
  ring

/-- **Verification of the Appendix equations (`lst:resol_step`, `main.tex:296-305`)**:
for any vectors `y1, z1, w0, w1 : Fin 2 → QuadraticAlgebra ℝ (-1) 0` whose first coordinates are
symmetry-reduced to `(1 / √2, 0)`, the three polynomial equations displayed in Listing 2 of the
Appendix — same-basis orthogonality of `(w0, w1)`, normality of `z1`, and cross-basis
unbiasedness of `(y1, z1)` — follow directly from `hermInner w0 w1 = 0`, `hermInner z1 z1 = 1`,
and `(hermInner y1 z1).norm = 1 / 2` (jointly witnessed by `exists_appendix_dim2_witness`). -/
theorem appendix_dim2_equations_valid
    {y1 z1 w0 w1 : Fin 2 → QuadraticAlgebra ℝ (-1) 0}
    (hy10 : y1 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩)
    (hz10 : z1 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩)
    (hw00 : w0 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩)
    (hw10 : w1 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩)
    (hw_orth : hermInner w0 w1 = 0)
    (hz_norm : hermInner z1 z1 = 1)
    (hyz_unb : (hermInner y1 z1).norm = 1 / 2) :
    let s := (Real.sqrt 2)⁻¹
    let y110 := (y1 1).re
    let y111 := (y1 1).im
    let z110 := (z1 1).re
    let z111 := (z1 1).im
    let w010 := (w0 1).re
    let w011 := (w0 1).im
    let w110 := (w1 1).re
    let w111 := (w1 1).im
    ((s * s + w010 * w110 + w011 * w111) ^ 2 + (w011 * w110 - w010 * w111) ^ 2 = 0) ∧
    ((s * s + z110 * z110 + z111 * z111) ^ 2 + (z111 * z110 - z110 * z111) ^ 2 = 1) ∧
    ((s * s + y110 * z110 + y111 * z111) ^ 2 + (y111 * z110 - y110 * z111) ^ 2 = 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hermInner_norm_dim2_symm_eq hw00 hw10, hw_orth]
    simp [QuadraticAlgebra.norm]
  · rw [← hermInner_norm_dim2_symm_eq hz10 hz10, hz_norm, map_one]
  · rw [← hermInner_norm_dim2_symm_eq hy10 hz10, hyz_unb]

/-- Non-vacuity witness for `appendix_dim2_equations_valid`: the symmetry-reduced local
orthogonality, normality, and unbiasedness hypotheses of Listing 2 are jointly satisfiable. -/
theorem exists_appendix_dim2_witness :
    ∃ y1 z1 w0 w1 : Fin 2 → QuadraticAlgebra ℝ (-1) 0,
      y1 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩ ∧
      z1 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩ ∧
      w0 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩ ∧
      w1 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩ ∧
      hermInner w0 w1 = 0 ∧
      hermInner z1 z1 = 1 ∧
      (hermInner y1 z1).norm = 1 / 2 := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s * s = 1 / 2 := by
    dsimp only [s]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨![⟨s, 0⟩, ⟨0, s⟩], ![⟨s, 0⟩, ⟨s, 0⟩], ![⟨s, 0⟩, ⟨s, 0⟩], ![⟨s, 0⟩, ⟨-s, 0⟩],
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · ext
    · simp only [re_hermInner, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      change s * s + 0 * 0 + (s * (-s) + 0 * 0) = 0
      ring
    · simp only [im_hermInner, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      change 0 * s - s * 0 + (0 * (-s) - s * 0) = 0
      ring
  · ext
    · simp only [re_hermInner, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      change s * s + 0 * 0 + (s * s + 0 * 0) = 1
      linarith
    · simp only [im_hermInner, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      change 0 * s - s * 0 + (0 * s - s * 0) = 0
      ring
  · rw [hermInner_norm_dim2_symm_eq rfl rfl]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith

/-- Explicit derivation of the three Appendix equation shapes (`lst:resol_step`, `main.tex:296-305`)
from any symmetry-reduced `k`-MUB family (`k ≥ 3`) in dimension `2` (non-vacuous intended-domain
theorem): when `y = ψ 1`, `z = ψ 2`, and `w = ψ 2`, the exact polynomial forms in Listing 2
evaluate identically to the orthogonality (`= 0`), normality (`= 1`), and unbiasedness (`= 1 / 2`)
conditions. -/
theorem appendix_dim2_equation_forms {k : ℕ} (hk : 3 ≤ k)
    {ψ : Fin k → Fin 2 → Fin 2 → QuadraticAlgebra ℝ (-1) 0}
    (hψ : IsSymmetryReducedMUB (by decide : 0 < 2) (by omega : 0 < k) ψ) :
    let s := (Real.sqrt 2)⁻¹
    let y110 := (ψ ⟨1, by omega⟩ 1 1).re
    let y111 := (ψ ⟨1, by omega⟩ 1 1).im
    let z110 := (ψ ⟨2, by omega⟩ 1 1).re
    let z111 := (ψ ⟨2, by omega⟩ 1 1).im
    let w010 := (ψ ⟨2, by omega⟩ 0 1).re
    let w011 := (ψ ⟨2, by omega⟩ 0 1).im
    let w110 := (ψ ⟨2, by omega⟩ 1 1).re
    let w111 := (ψ ⟨2, by omega⟩ 1 1).im
    ((s * s + w010 * w110 + w011 * w111) ^ 2 + (w011 * w110 - w010 * w111) ^ 2 = 0) ∧
    ((s * s + z110 * z110 + z111 * z111) ^ 2 + (z111 * z110 - z110 * z111) ^ 2 = 1) ∧
    ((s * s + y110 * z110 + y111 * z111) ^ 2 + (y111 * z110 - y110 * z111) ^ 2 = 1 / 2) := by
  have h10 : ψ ⟨1, by omega⟩ 1 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩ := by
    have h := hψ.2.2 ⟨1, by omega⟩ (by intro h; simp [Fin.ext_iff] at h) 1
    simpa [TauCeti.RealClosure.nonnegSqrt_real_eq_sqrt] using h
  have h20 : ψ ⟨2, by omega⟩ 0 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩ := by
    have h := hψ.2.2 ⟨2, by omega⟩ (by intro h; simp [Fin.ext_iff] at h) 0
    simpa [TauCeti.RealClosure.nonnegSqrt_real_eq_sqrt] using h
  have h21 : ψ ⟨2, by omega⟩ 1 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩ := by
    have h := hψ.2.2 ⟨2, by omega⟩ (by intro h; simp [Fin.ext_iff] at h) 1
    simpa [TauCeti.RealClosure.nonnegSqrt_real_eq_sqrt] using h
  have h_orth := (isMUBFamilyOver_iff_norm_eq ψ).mp hψ.1
  refine ⟨?_, ?_, ?_⟩
  · rw [← hermInner_norm_dim2_symm_eq h20 h21]
    exact h_orth.2.1 ⟨2, by omega⟩ 0 1 (by decide)
  · rw [← hermInner_norm_dim2_symm_eq h21 h21]
    exact h_orth.1 ⟨2, by omega⟩ 1
  · have h12 : (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
    have hm := h_orth.2.2 ⟨1, by omega⟩ ⟨2, by omega⟩ h12 1 1
    rw [hermInner_norm_dim2_symm_eq h10 h21] at hm
    linarith

/-- Non-vacuity witness for `appendix_dim2_equation_forms`: there exists a symmetry-reduced
`3`-MUB family in dimension `2` over `ℝ`. -/
theorem exists_isSymmetryReducedMUB_two_three :
    ∃ ψ : Fin 3 → Fin 2 → Fin 2 → QuadraticAlgebra ℝ (-1) 0,
      IsSymmetryReducedMUB (by decide : 0 < 2) (by decide : 0 < 3) ψ :=
  (existsMUBOver_iff_symmetryReduced (by decide : 0 < 2) (by decide : 0 < 3)).mp
    ((existsMUBOver_real_iff (by decide : 0 < 2)).mpr existsMUB_two_three)

end AppendixDim2

end Papers.arxiv_2309_12399
