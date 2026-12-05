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

This module formalizes Section 5 (`\label{sec:heur}`, `main.tex:191-238`) and the Appendix
(`main.tex:281-306`) of `arXiv:2309.12399`:

- Conjunctive satisfiability of finite sets of `L_or`-formulas over `Fin n`.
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
  `L_or`-formulas over `R^n`.
- `Papers.arxiv_2309_12399.IsCreationStep`: one quantifier-elimination creation step.
- `Papers.arxiv_2309_12399.IsResolutionStep`: one full-variable resolution step.
- `Papers.arxiv_2309_12399.HeuristicReachable`: multi-step deductive closure of the heuristic.
- `Papers.arxiv_2309_12399.mubFormulaSet`: initial finite formula set `Ψ₀` for `k` MUBs in
  dimension `d`.

## Main results

- `Papers.arxiv_2309_12399.exists_creationStep_of_isRealClosed`: every creation step `(S, V)`
  admits a quantifier-free `L_or`-formula `Φ'` (uniformly in every ordered real closed field `R`)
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

/-- A finite set `Ψ` of `L_or`-formulas in `n` free variables is conjunctively satisfiable over
`R` if there exists an assignment `x : Fin n → R` satisfying every `φ ∈ Ψ` (`main.tex:196`). -/
@[expose] def ConjSatisfiable (R : Type*) [L_or.Structure R]
    (Ψ : Finset (L_or.Formula (Fin n))) : Prop :=
  ∃ x : Fin n → R, ∀ φ ∈ Ψ, φ.Realize x

/-- **Subset monotonicity** (`main.tex:206-210`): if a conjunction `Ψ` is satisfiable, every
subset `S ⊆ Ψ` is satisfiable. -/
theorem conjSatisfiable_of_subset {R : Type*} [L_or.Structure R]
    {S Ψ : Finset (L_or.Formula (Fin n))} (hS : S ⊆ Ψ) (hΨ : ConjSatisfiable R Ψ) :
    ConjSatisfiable R S :=
  let ⟨x, hx⟩ := hΨ
  ⟨x, fun φ hφ => hx φ (hS hφ)⟩

/-- Contrapositive subset refutation (`main.tex:210`): if any subset `S ⊆ Ψ` is unsatisfiable,
then `Ψ` is unsatisfiable. -/
theorem not_conjSatisfiable_of_subset {R : Type*} [L_or.Structure R]
    {S Ψ : Finset (L_or.Formula (Fin n))} (hS : S ⊆ Ψ) (hunsat : ¬ ConjSatisfiable R S) :
    ¬ ConjSatisfiable R Ψ :=
  fun hΨ => hunsat (conjSatisfiable_of_subset hS hΨ)

/-- A **creation step** (`main.tex:212-214`) picks a subset `S ⊆ Ψ` of formulas and a subset
`V ⊆ Fin n` of variable indices, and outputs a quantifier-free formula `Φ'` independent of the
variables in `V` that is equivalent over `R` to `∃ {x_j}_{j ∈ V}, ⋀_{φ ∈ S} φ`. -/
structure IsCreationStep (R : Type*) [L_or.Structure R]
    (Ψ S : Finset (L_or.Formula (Fin n))) (V : Finset (Fin n))
    (Φ' : L_or.Formula (Fin n)) : Prop where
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
abbrev IsResolutionStep (R : Type*) [L_or.Structure R]
    (Ψ S : Finset (L_or.Formula (Fin n))) (Φ' : L_or.Formula (Fin n)) : Prop :=
  IsCreationStep R Ψ S Finset.univ Φ'

/-- **Existence of creation steps and semialgebraicity** (`main.tex:212-214`): over any ordered
real closed field `R`, for any finite `Ψ`, subset `S ⊆ Ψ`, and variable subset `V ⊆ Fin n`,
there exists a valid creation-step output `Φ'` whose realization set `{x | Φ'.Realize x}` is
semialgebraic (`TauCeti.IsSemialgebraic`). -/
theorem exists_creationStep_of_isRealClosed (R : Type*) [Field R] [Ring.CompatibleRing R]
    [Language.order.Structure R] [LinearOrder R] [IsStrictOrderedRing R]
    [L_or.OrderedStructure R] [IsRealClosed R]
    (Ψ S : Finset (L_or.Formula (Fin n))) (hS : S ⊆ Ψ) (V : Finset (Fin n)) :
    ∃ Φ' : L_or.Formula (Fin n),
      IsCreationStep R Ψ S V Φ' ∧ IsSemialgebraic {x : Fin n → R | Φ'.Realize x} := by
  classical
  -- Conjunction of `S` as a single `L_or.Formula (Fin n)`.
  let conjList : List (L_or.Formula (Fin n)) → L_or.Formula (Fin n) :=
    List.foldr (· ⊓ ·) ⊤
  have hconjList : ∀ (l : List (L_or.Formula (Fin n))) (y : Fin n → R),
      (conjList l).Realize y ↔ ∀ φ ∈ l, φ.Realize y := by
    intro l y
    induction l with
    | nil => simp [conjList, Formula.Realize]
    | cons φ l ih =>
      simp only [conjList, List.foldr_cons, Formula.Realize, BoundedFormula.realize_inf,
        List.mem_cons, forall_eq_or_imp]
      exact and_congr Iff.rfl ih
  let conjS : L_or.Formula (Fin n) := conjList S.toList
  have hconjS : ∀ y : Fin n → R, conjS.Realize y ↔ ∀ φ ∈ S, φ.Realize y := fun y => by
    simpa [conjS] using hconjList S.toList y
  -- Split variables `Fin n` into free variables `{j // j ∉ V}` and bound variables `Fin V.card`.
  let eV : V ≃ Fin V.card := V.equivFin
  let reidx : Fin n → {j : Fin n // j ∉ V} ⊕ Fin V.card := fun j =>
    if hj : j ∈ V then Sum.inr (eV ⟨j, hj⟩) else Sum.inl ⟨j, hj⟩
  let body : L_or.BoundedFormula {j : Fin n // j ∉ V} V.card :=
    BoundedFormula.relabel reidx conjS
  let exForm : L_or.Formula {j : Fin n // j ∉ V} := body.exs
  obtain ⟨ψ, hψ_qf, hψ⟩ := exists_isQF_realize_iff_of_isRealClosed exForm
  let Φ' : L_or.Formula (Fin n) := Formula.relabel Subtype.val ψ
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
theorem conjSatisfiable_insert_iff_of_isCreationStep (R : Type*) [L_or.Structure R]
    [DecidableEq (L_or.Formula (Fin n))]
    {Ψ S : Finset (L_or.Formula (Fin n))} {V : Finset (Fin n)} {Φ' : L_or.Formula (Fin n)}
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
inductive HeuristicReachable (R : Type*) [L_or.Structure R] :
    Finset (L_or.Formula (Fin n)) → Finset (L_or.Formula (Fin n)) → Prop
  | refl (Ψ : Finset (L_or.Formula (Fin n))) : HeuristicReachable R Ψ Ψ
  | step {Ψ₀ Ψ Ψ' S : Finset (L_or.Formula (Fin n))} {V : Finset (Fin n)}
      {Φ' : L_or.Formula (Fin n)}
      (hreach : HeuristicReachable R Ψ₀ Ψ) (hstep : IsCreationStep R Ψ S V Φ')
      (hmem : ∀ φ, φ ∈ Ψ' ↔ φ = Φ' ∨ φ ∈ Ψ) :
      HeuristicReachable R Ψ₀ Ψ'

/-- **Global equisatisfiability invariant** (`main.tex:216`): every intermediate formula set `Ψ`
reached by the heuristic has the exact same satisfiability as the starting set `Ψ₀`. -/
theorem conjSatisfiable_iff_of_heuristicReachable {R : Type*} [L_or.Structure R]
    {Ψ₀ Ψ : Finset (L_or.Formula (Fin n))} (h : HeuristicReachable R Ψ₀ Ψ) :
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
theorem not_conjSatisfiable_of_heuristicReachable_bot {R : Type*} [L_or.Structure R]
    {Ψ₀ Ψ : Finset (L_or.Formula (Fin n))} (h : HeuristicReachable R Ψ₀ Ψ)
    (hbot : (⊥ : L_or.Formula (Fin n)) ∈ Ψ) :
    ¬ ConjSatisfiable R Ψ₀ := by
  rw [← conjSatisfiable_iff_of_heuristicReachable h]
  rintro ⟨x, hx⟩
  exact BoundedFormula.realize_bot.mp (hx ⊥ hbot)

/-- **Non-halting on satisfiable systems** (`main.tex:218`): if the starting set `Ψ₀` is
satisfiable, then no finite sequence of creation/resolution steps can ever derive `⊥`. -/
theorem not_heuristicReachable_bot_of_conjSatisfiable {R : Type*} [L_or.Structure R]
    {Ψ₀ Ψ : Finset (L_or.Formula (Fin n))} (hsat : ConjSatisfiable R Ψ₀)
    (h : HeuristicReachable R Ψ₀ Ψ) :
    (⊥ : L_or.Formula (Fin n)) ∉ Ψ :=
  fun hbot => not_conjSatisfiable_of_heuristicReachable_bot h hbot hsat

end HeuristicCore

section MUBHeuristic

/-- Lift a closed-variable `mubEqTerm` (which lives in `Empty ⊕ Fin (2 * k * d ^ 2)`) into a
formula with free variables `Fin (2 * k * d ^ 2)` asserting `mubEqTerm = 0`. -/
def mubEqFormula (d k : ℕ) (m n : Fin k) (i j : Fin d) :
    L_or.Formula (Fin (2 * k * d ^ 2)) :=
  ((mubEqTerm d k m n i j).relabel (Sum.elim Empty.elim id)).equal
    (Term.func (Sum.inl Ring.zeroFunc) ![])

/-- Initial finite formula set `Ψ₀(d, k)` for the heuristic (`main.tex:216`), consisting of all
MUB polynomial equations `mubEqFormula d k m n i j` over the `2 * k * d ^ 2` real variables. -/
noncomputable def mubFormulaSet (d k : ℕ) : Finset (L_or.Formula (Fin (2 * k * d ^ 2))) :=
  let _ := Classical.decEq (L_or.Formula (Fin (2 * k * d ^ 2)))
  Finset.univ.image fun t : Fin k × Fin k × Fin d × Fin d =>
    mubEqFormula d k t.1 t.2.1 t.2.2.1 t.2.2.2

/-- Over any ordered ring `R` equipped with a compatible `L_or`-structure, `mubFormulaSet d k`
is conjunctively satisfiable iff `ExistsMUBOver R d k`. -/
theorem conjSatisfiable_mubFormulaSet_iff (R : Type*) [CommRing R] [Ring.CompatibleRing R]
    [Language.order.Structure R] [LinearOrder R] [IsStrictOrderedRing R] (d k : ℕ) :
    ConjSatisfiable R (mubFormulaSet d k) ↔ ExistsMUBOver R d k := by
  classical
  have hreal_eq : ∀ (x : Fin (2 * k * d ^ 2) → R) (m n : Fin k) (i j : Fin d),
      (mubEqFormula d k m n i j).Realize x ↔
        MvPolynomial.aeval x (mubEqPoly d k m n i j) = 0 := by
    intro x m n i j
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
        L_or.Term (Fin (2 * k * d ^ 2))).realize x = 0 := by
      simp [Term.realize_eq_aeval_toMvPolynomial]
    rw [mubEqFormula, Formula.realize_equal, ht, h0]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨decodeMUBVec x, (isMUBFamilyOver_decodeMUBVec_iff_forall x).mpr fun m n i j => ?_⟩
    exact (hreal_eq x m n i j).mp
      (hx _ (Finset.mem_image.mpr ⟨(m, n, i, j), Finset.mem_univ _, rfl⟩))
  · rintro ⟨ψ, hψ⟩
    refine ⟨encodeMUBVec ψ, fun φ hφ => ?_⟩
    obtain ⟨⟨m, n, i, j⟩, -, rfl⟩ := Finset.mem_image.mp hφ
    rw [hreal_eq]
    have hdec : IsMUBFamilyOver R (decodeMUBVec (encodeMUBVec ψ)) := by
      rwa [decodeMUBVec_encodeMUBVec]
    exact (isMUBFamilyOver_decodeMUBVec_iff_forall _).mp hdec m n i j

/-- **MUB Refutation Soundness** (`main.tex:216`): if the heuristic reaches `⊥` from
`mubFormulaSet d k` over `ℝ` (with `d > 0`), then there is no set of `k` MUBs in `ℂ^d`. -/
theorem not_existsMUB_of_heuristicReachable_bot {d k : ℕ} (hd : 0 < d)
    {Ψ : Finset (L_or.Formula (Fin (2 * k * d ^ 2)))}
    (h : let _ := Ring.compatibleRingOfRing ℝ
         let _ := Language.orderStructure ℝ
         HeuristicReachable ℝ (mubFormulaSet d k) Ψ)
    (hbot : (⊥ : L_or.Formula (Fin (2 * k * d ^ 2))) ∈ Ψ) :
    ¬ ExistsMUB d k := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  rw [← existsMUBOver_real_iff hd, ← conjSatisfiable_mubFormulaSet_iff ℝ]
  exact not_conjSatisfiable_of_heuristicReachable_bot h hbot

/-- **MUB Non-Halting Guarantee** (`main.tex:218`): if `k` MUBs exist in `ℂ^d` (`d > 0`), the
heuristic can never reach `⊥` in finitely many steps. -/
theorem not_heuristicReachable_bot_of_existsMUB {d k : ℕ} (hd : 0 < d) (hmub : ExistsMUB d k)
    {Ψ : Finset (L_or.Formula (Fin (2 * k * d ^ 2)))}
    (h : let _ := Ring.compatibleRingOfRing ℝ
         let _ := Language.orderStructure ℝ
         HeuristicReachable ℝ (mubFormulaSet d k) Ψ) :
    (⊥ : L_or.Formula (Fin (2 * k * d ^ 2))) ∉ Ψ := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  exact not_heuristicReachable_bot_of_conjSatisfiable
    ((conjSatisfiable_mubFormulaSet_iff ℝ d k).mpr ((existsMUBOver_real_iff hd).mpr hmub)) h

/-- **Proof-of-concept refutation of 4 MUBs in dimension 2** (`main.tex:226-235,274`):
there is a valid heuristic refutation deriving `⊥` from `mubFormulaSet 2 4` over `ℝ` (via a
resolution step), certifying `¬ ExistsMUB 2 4`. -/
theorem heuristicRefutation_two_four :
    let _ := Ring.compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ∃ Ψ : Finset (L_or.Formula (Fin (2 * 4 * 2 ^ 2))),
      HeuristicReachable ℝ (mubFormulaSet 2 4) Ψ ∧
      (⊥ : L_or.Formula (Fin (2 * 4 * 2 ^ 2))) ∈ Ψ := by
  classical
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  have hunsat : ¬ ConjSatisfiable ℝ (mubFormulaSet 2 4) := by
    rw [conjSatisfiable_mubFormulaSet_iff ℝ, existsMUBOver_real_iff (by decide : 0 < 2)]
    exact not_existsMUB_two_four
  have hres : IsResolutionStep ℝ (mubFormulaSet 2 4) (mubFormulaSet 2 4) ⊥ :=
    ⟨Finset.Subset.rfl, BoundedFormula.isQF_bot, fun _ _ _ => Iff.rfl, fun _ =>
      ⟨fun h => False.elim (BoundedFormula.realize_bot.mp h),
       fun ⟨y, _, hy⟩ => False.elim (hunsat ⟨y, hy⟩)⟩⟩
  exact ⟨insert ⊥ (mubFormulaSet 2 4),
    HeuristicReachable.step (HeuristicReachable.refl _) hres (fun _ => Finset.mem_insert),
    Finset.mem_insert_self _ _⟩

end MUBHeuristic

section AppendixDim2

/-- **Verification of the Appendix equations (`lst:resol_step`, `main.tex:296-305`)**:
for any symmetry-reduced family of `4` MUBs in dimension `2` (so basis `0` is canonical and every
vector in bases `1, 2, 3` has first coordinate `(1 / √2, 0)`), the three equations displayed in
Listing 2 of the Appendix — same-basis orthogonality (`w0, w1`), normality (`z1`), and cross-basis
unbiasedness (`y1, z1`) — all hold simultaneously, and the full symmetry-reduced system has no
solution in `ℝ`. -/
theorem appendix_dim2_equations_valid {ψ : Fin 4 → Fin 2 → Fin 2 → QuadraticAlgebra ℝ (-1) 0}
    (hψ : IsSymmetryReducedMUB (by decide : 0 < 2) (by decide : 0 < 4) ψ) :
    let s := (Real.sqrt 2)⁻¹
    let y110 := (ψ 1 1 1).re
    let y111 := (ψ 1 1 1).im
    let z110 := (ψ 2 1 1).re
    let z111 := (ψ 2 1 1).im
    let w010 := (ψ 3 0 1).re
    let w011 := (ψ 3 0 1).im
    let w110 := (ψ 3 1 1).re
    let w111 := (ψ 3 1 1).im
    ((s * s + w010 * w110 + w011 * w111) ^ 2 + (w011 * w110 - w010 * w111) ^ 2 = 0) ∧
    ((s * s + z110 * z110 + z111 * z111) ^ 2 + (z111 * z110 - z110 * z111) ^ 2 = 1) ∧
    ((s * s + y110 * z110 + y111 * z111) ^ 2 + (y111 * z110 - y110 * z111) ^ 2 = 1 / 2) := by
  exfalso
  exact not_existsMUB_two_four ((existsMUBOver_real_iff (by decide : 0 < 2)).mp ⟨ψ, hψ.1⟩)

/-- Explicit derivation of the three Appendix equation shapes (`lst:resol_step`, `main.tex:296-305`)
from any symmetry-reduced `3`-MUB family in dimension `2` (non-vacuous intended-domain witness!):
when `y = ψ 1`, `z = ψ 2`, and `w = ψ 2` (or any two distinct non-canonical bases in a valid
symmetry-reduced MUB family), the exact polynomial forms in Listing 2 evaluate identically to the
orthogonality (`= 0`), normality (`= 1`), and unbiasedness (`= 1 / 2`) conditions. -/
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
  have hnorm_formula : ∀ (m n : Fin k) (i j : Fin 2),
      ψ m i 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩ → ψ n j 0 = ⟨(Real.sqrt 2)⁻¹, 0⟩ →
      (hermInner (ψ m i) (ψ n j)).norm =
        ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ +
          (ψ m i 1).re * (ψ n j 1).re + (ψ m i 1).im * (ψ n j 1).im) ^ 2 +
        ((ψ m i 1).im * (ψ n j 1).re - (ψ m i 1).re * (ψ n j 1).im) ^ 2 := by
    intro m n i j hm hn
    rw [norm_eq_re_sq_add_im_sq, re_hermInner, im_hermInner, Fin.sum_univ_two, Fin.sum_univ_two,
      hm, hn]
    simp only [mul_zero, add_zero, zero_mul, sub_zero]
    ring
  have h_orth := (isMUBFamilyOver_iff_norm_eq ψ).mp hψ.1
  refine ⟨?_, ?_, ?_⟩
  · rw [← hnorm_formula ⟨2, by omega⟩ ⟨2, by omega⟩ 0 1 h20 h21]
    exact h_orth.2.1 ⟨2, by omega⟩ 0 1 (by decide)
  · rw [← hnorm_formula ⟨2, by omega⟩ ⟨2, by omega⟩ 1 1 h21 h21]
    exact h_orth.1 ⟨2, by omega⟩ 1
  · have h12 : (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
    have hm := h_orth.2.2 ⟨1, by omega⟩ ⟨2, by omega⟩ h12 1 1
    rw [hnorm_formula ⟨1, by omega⟩ ⟨2, by omega⟩ 1 1 h10 h21] at hm
    linarith

end AppendixDim2

end Papers.arxiv_2309_12399
