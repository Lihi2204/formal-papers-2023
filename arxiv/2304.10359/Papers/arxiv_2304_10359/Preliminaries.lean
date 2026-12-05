module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yankai Lin, Michelle S. Chong, Carlos
   Murguia, "Secondary Controller Design for the Safety of Nonlinear Systems via Sum-of-Squares
   Programming", arXiv:2304.10359 (v1), https://arxiv.org/abs/2304.10359v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Preliminaries on Sum-of-Squares Programming and Safe Nonlinear Control Formulation

This module formalizes Sections II and III (together with the semialgebraic attack constraint and
forward reachable set from early Section IV) of Yankai Lin, Michelle S. Chong, and Carlos Murguia,
*Secondary Controller Design for the Safety of Nonlinear Systems via Sum-of-Squares Programming*
(`arXiv:2304.10359v1`), in Lean with standard axioms:

1. **Semialgebraic sets and standard sum-of-squares programs**: superlevel sets `{x | 0 ≤ p(x)}`,
   unit sublevel sets `{x | V(x) ≤ 1}`, affine families `c_{i,0}(x) + ∑_j m_j c_{i,j}(x)`,
   convexity of SOS feasible sets, and exact positive-semidefinite Gram-matrix SDP equivalence.
2. **Polynomial S-procedure**: SOS multiplier certificates for containment of intersections of
   polynomial superlevel sets, plus single-constraint and unit-sublevel specializations.
3. **State-attack polynomial calculus, ellipsoids, and Lie derivatives**: joint state-attack
   polynomial evaluation and continuity, quadratic forms and ellipsoids `{x | xᵀ P x ≤ 1}`,
   formal Lie derivatives, and the analytical chain rule along trajectories on domains `s ⊆ ℝ`.
4. **Nonlinear plant, primary-secondary interconnection, and reachability-based safety**: pure-data
   structures for nonlinear plants and dynamic primary controllers, closed-loop interconnection and
   static state-feedback identities, explicit `MvPolynomial.aeval` closed-loop polynomial
   realization, admissible driven trajectories, forward reachable sets, and safety equivalence.

## Main declarations

- `Papers.arxiv_2304_10359.polySuperlevelSet`, `Papers.arxiv_2304_10359.polySublevelOne`,
  `Papers.arxiv_2304_10359.sosAffineFamily`, `Papers.arxiv_2304_10359.sosProgramFeasibleSet`,
  `Papers.arxiv_2304_10359.boundedSOSProgramFeasibleSet`,
  `Papers.arxiv_2304_10359.gramSDPFeasibleSet`,
  `Papers.arxiv_2304_10359.mem_boundedSOSProgramFeasibleSet_iff_exists_posSemidef`,
  `Papers.arxiv_2304_10359.mem_boundedSOSProgramFeasibleSet_iff_exists_mem_psdCone`,
  `Papers.arxiv_2304_10359.isLeast_boundedSOSProgram_iff_gramSDP`.
- `Papers.arxiv_2304_10359.s_procedure`, `Papers.arxiv_2304_10359.s_procedure_single`,
  `Papers.arxiv_2304_10359.s_procedure_sublevelOne`.
- `Papers.arxiv_2304_10359.liftStatePoly`, `Papers.arxiv_2304_10359.liftAttackPoly`,
  `Papers.arxiv_2304_10359.evalStateAttack`, `Papers.arxiv_2304_10359.evalPolyField`,
  `Papers.arxiv_2304_10359.evalPolyMatrix`, `Papers.arxiv_2304_10359.polyAttackRelation`,
  `Papers.arxiv_2304_10359.quadFormPoly`, `Papers.arxiv_2304_10359.ellipsoidSet`,
  `Papers.arxiv_2304_10359.polyLieDeriv`,
  `Papers.arxiv_2304_10359.hasDerivWithinAt_eval_mvPolynomial`,
  `Papers.arxiv_2304_10359.hasDerivWithinAt_eval_along_polyField`.
- `Papers.arxiv_2304_10359.ControlPlant`, `Papers.arxiv_2304_10359.IsRegularControlPlant`,
  `Papers.arxiv_2304_10359.DynamicPrimaryController`,
  `Papers.arxiv_2304_10359.interconnectedDrift`,
  `Papers.arxiv_2304_10359.interconnectedInputMatrix`,
  `Papers.arxiv_2304_10359.interconnected_closedLoop_eq`,
  `Papers.arxiv_2304_10359.stateFeedback_closedLoop_eq`,
  `Papers.arxiv_2304_10359.HasPolynomialClosedLoop`,
  `Papers.arxiv_2304_10359.hasPolynomialClosedLoop_of_mvPolynomial`,
  `Papers.arxiv_2304_10359.IsAdmissibleDrivenTrajectory`,
  `Papers.arxiv_2304_10359.reachableSet`, `Papers.arxiv_2304_10359.IsSafeDrivenSystem`,
  `Papers.arxiv_2304_10359.isSafeDrivenSystem_iff_reachableSet_subset`.

## Source correspondence

Corresponds to `arXiv:2304.10359v1` (`root.tex`):
- Section II, Eq. `(1)`, Lemma 1:
  `polySuperlevelSet`, `polySublevelOne`, `sosAffineFamily`, `sosProgramFeasibleSet`,
  `boundedSOSProgramFeasibleSet`, `gramSDPFeasibleSet`, `convex_sosProgramFeasibleSet`,
  `convex_boundedSOSProgramFeasibleSet`, `mem_boundedSOSProgramFeasibleSet_iff_exists_posSemidef`,
  `mem_boundedSOSProgramFeasibleSet_iff_exists_mem_psdCone`,
  `isLeast_boundedSOSProgram_iff_gramSDP`, `s_procedure`, `s_procedure_single`,
  `s_procedure_sublevelOne`.
- Section III, Eqs. `(2)`–`(8)`,
  Assumption 1, Remark 1, Definition 1, and Section IV
  Eqs. `\label{atkcons}`, `\label{closed-loop-pri}` and Definition 2: `ControlPlant`,
  `IsRegularControlPlant`, `DynamicPrimaryController`, `secondaryMeasurement`,
  `combinedControlInput`, `interconnectedDrift`, `interconnectedInputMatrix`,
  `interconnected_closedLoop_eq`, `stateFeedbackDrift`, `stateFeedbackInputMatrix`,
  `stateFeedback_closedLoop_eq`, `HasPolynomialClosedLoop`,
  `hasPolynomialClosedLoop_of_mvPolynomial`, `polyAttackRelation`,
  `IsAdmissibleDrivenTrajectory`, `reachableSet`, `IsSafeTrajectory`, `IsSafeDrivenSystem`,
  `isSafeDrivenSystem_iff_reachableSet_subset`.

## Formalization Notes

None in Sections II and III.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_10359

/-! ### Semialgebraic sets and standard sum-of-squares programs -/

section SemialgebraicAndSOSProgram

variable {σ ι κ : Type*}

/-- The polynomial superlevel set `{x : σ → ℝ | 0 ≤ p(x)}` of a real multivariate polynomial `p`. -/
def polySuperlevelSet (p : MvPolynomial σ ℝ) : Set (σ → ℝ) := {x | 0 ≤ MvPolynomial.eval x p}
theorem polySuperlevelSet_def (p : MvPolynomial σ ℝ) :
    polySuperlevelSet p = {x | 0 ≤ MvPolynomial.eval x p} := rfl
@[simp, grind =] theorem mem_polySuperlevelSet_iff {p : MvPolynomial σ ℝ} {x : σ → ℝ} :
    x ∈ polySuperlevelSet p ↔ 0 ≤ MvPolynomial.eval x p := Iff.rfl

/-- The unit polynomial sublevel set `{x : σ → ℝ | V(x) ≤ 1}` of `V : MvPolynomial σ ℝ`. -/
def polySublevelOne (V : MvPolynomial σ ℝ) : Set (σ → ℝ) := {x | MvPolynomial.eval x V ≤ 1}
theorem polySublevelOne_def (V : MvPolynomial σ ℝ) :
    polySublevelOne V = {x | MvPolynomial.eval x V ≤ 1} := rfl
@[simp, grind =] theorem mem_polySublevelOne_iff {V : MvPolynomial σ ℝ} {x : σ → ℝ} :
    x ∈ polySublevelOne V ↔ MvPolynomial.eval x V ≤ 1 := Iff.rfl

/-- The unit sublevel set `{x | V(x) ≤ 1}` coincides with `polySuperlevelSet (1 - V)`. -/
theorem polySublevelOne_eq_polySuperlevelSet_one_sub (V : MvPolynomial σ ℝ) :
    polySublevelOne V = polySuperlevelSet (1 - V) := by ext x; simp [sub_nonneg]

section FiniteDecision

variable [Fintype κ]

/-- Affine family of multivariate polynomials `p_i(x, m) = c₀ i + ∑ j, m j • c i j` indexed by
constraint index `i : ι` and decision vector `m : κ → ℝ`. -/
noncomputable def sosAffineFamily (c₀ : ι → MvPolynomial σ ℝ)
    (c : ι → κ → MvPolynomial σ ℝ) (m : κ → ℝ) (i : ι) : MvPolynomial σ ℝ :=
  c₀ i + ∑ j : κ, m j • c i j

theorem sosAffineFamily_def (c₀ : ι → MvPolynomial σ ℝ)
    (c : ι → κ → MvPolynomial σ ℝ) (m : κ → ℝ) :
    sosAffineFamily c₀ c m = fun i ↦ c₀ i + ∑ j : κ, m j • c i j := rfl
@[simp, grind =] theorem sosAffineFamily_apply (c₀ : ι → MvPolynomial σ ℝ)
    (c : ι → κ → MvPolynomial σ ℝ) (m : κ → ℝ) (i : ι) :
    sosAffineFamily c₀ c m i = c₀ i + ∑ j : κ, m j • c i j := rfl

/-- `sosAffineFamily` preserves affine combinations `a • m₁ + b • m₂` whenever `a + b = 1`. -/
theorem sosAffineFamily_affine_comb (c₀ : ι → MvPolynomial σ ℝ)
    (c : ι → κ → MvPolynomial σ ℝ) {m₁ m₂ : κ → ℝ} {a b : ℝ} (hab : a + b = 1) (i : ι) :
    sosAffineFamily c₀ c (a • m₁ + b • m₂) i =
      a • sosAffineFamily c₀ c m₁ i + b • sosAffineFamily c₀ c m₂ i := by
  simp only [sosAffineFamily_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_add,
    Finset.smul_sum]
  have hc₀ : c₀ i = a • c₀ i + b • c₀ i := by rw [← add_smul, hab, one_smul]
  conv_lhs => rw [hc₀]
  have hsum : (∑ j : κ, (a * m₁ j + b * m₂ j) • c i j) =
      (∑ j : κ, a • (m₁ j • c i j)) + ∑ j : κ, b • (m₂ j • c i j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_smul, mul_smul, mul_smul]
  rw [hsum]; abel

/-- Feasible set `{m : κ → ℝ | ∀ i, IsSumSq (sosAffineFamily c₀ c m i)}` of a standard
sum-of-squares optimization program. -/
def sosProgramFeasibleSet (c₀ : ι → MvPolynomial σ ℝ) (c : ι → κ → MvPolynomial σ ℝ) :
    Set (κ → ℝ) := {m | ∀ i, IsSumSq (sosAffineFamily c₀ c m i)}
theorem sosProgramFeasibleSet_def (c₀ : ι → MvPolynomial σ ℝ) (c : ι → κ → MvPolynomial σ ℝ) :
    sosProgramFeasibleSet c₀ c = {m | ∀ i, IsSumSq (sosAffineFamily c₀ c m i)} := rfl
@[simp, grind =] theorem mem_sosProgramFeasibleSet_iff {c₀ : ι → MvPolynomial σ ℝ}
    {c : ι → κ → MvPolynomial σ ℝ} {m : κ → ℝ} :
    m ∈ sosProgramFeasibleSet c₀ c ↔ ∀ i, IsSumSq (sosAffineFamily c₀ c m i) := Iff.rfl

/-- Feasible set `{m : κ → ℝ | ∀ i, IsBoundedDegreeSOS d (sosAffineFamily c₀ c m i)}` of a
sum-of-squares optimization program truncated at half-degree `d`. -/
def boundedSOSProgramFeasibleSet (d : ℕ) (c₀ : ι → MvPolynomial σ ℝ)
    (c : ι → κ → MvPolynomial σ ℝ) : Set (κ → ℝ) :=
  {m | ∀ i, Optimization.SumOfSquares.IsBoundedDegreeSOS d (sosAffineFamily c₀ c m i)}
theorem boundedSOSProgramFeasibleSet_def (d : ℕ) (c₀ : ι → MvPolynomial σ ℝ)
    (c : ι → κ → MvPolynomial σ ℝ) : boundedSOSProgramFeasibleSet d c₀ c =
      {m | ∀ i, Optimization.SumOfSquares.IsBoundedDegreeSOS d (sosAffineFamily c₀ c m i)} := rfl
@[simp, grind =] theorem mem_boundedSOSProgramFeasibleSet_iff {d : ℕ} {c₀ : ι → MvPolynomial σ ℝ}
    {c : ι → κ → MvPolynomial σ ℝ} {m : κ → ℝ} : m ∈ boundedSOSProgramFeasibleSet d c₀ c ↔
      ∀ i, Optimization.SumOfSquares.IsBoundedDegreeSOS d (sosAffineFamily c₀ c m i) := Iff.rfl

/-- The feasible set `sosProgramFeasibleSet c₀ c` of any SOS program is convex in `κ → ℝ`. -/
theorem convex_sosProgramFeasibleSet (c₀ : ι → MvPolynomial σ ℝ) (c : ι → κ → MvPolynomial σ ℝ) :
    Convex ℝ (sosProgramFeasibleSet c₀ c) := by
  intro m₁ hm₁ m₂ hm₂ a b ha hb hab i
  rw [sosAffineFamily_affine_comb c₀ c hab i]
  exact Optimization.SumOfSquares.convex_setOf_isSumSq σ (hm₁ i) (hm₂ i) ha hb hab

/-- For every half-degree `d`, `boundedSOSProgramFeasibleSet d c₀ c` is convex in `κ → ℝ`. -/
theorem convex_boundedSOSProgramFeasibleSet (d : ℕ) (c₀ : ι → MvPolynomial σ ℝ)
    (c : ι → κ → MvPolynomial σ ℝ) : Convex ℝ (boundedSOSProgramFeasibleSet d c₀ c) := by
  intro m₁ hm₁ m₂ hm₂ a b ha hb hab i
  rw [sosAffineFamily_affine_comb c₀ c hab i]
  exact Optimization.SumOfSquares.convex_setOf_isBoundedDegreeSOS σ d (hm₁ i) (hm₂ i) ha hb hab

end FiniteDecision

section GramSDPEquivalence

variable [Fintype σ] [Fintype κ]

/-- A decision vector `m` belongs to `boundedSOSProgramFeasibleSet d c₀ c` if and only if each
constraint polynomial `sosAffineFamily c₀ c m i` admits a positive semidefinite Gram matrix `Q i`
of half-degree `d`. -/
theorem mem_boundedSOSProgramFeasibleSet_iff_exists_posSemidef {d : ℕ}
    {c₀ : ι → MvPolynomial σ ℝ} {c : ι → κ → MvPolynomial σ ℝ} {m : κ → ℝ} :
    m ∈ boundedSOSProgramFeasibleSet d c₀ c ↔
      ∃ Q : ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d)
        (Optimization.SumOfSquares.BoundedDegreeIndex σ d) ℝ,
        (∀ i, (Q i).PosSemidef) ∧
          ∀ i, Optimization.SumOfSquares.gramPoly (Q i) = sosAffineFamily c₀ c m i := by
  refine ⟨fun hm ↦ ?_, fun ⟨Q, hQpsd, hQgram⟩ i ↦
    Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef.mpr
      ⟨Q i, hQpsd i, hQgram i⟩⟩
  have hex : ∀ i, ∃ Qi : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d)
      (Optimization.SumOfSquares.BoundedDegreeIndex σ d) ℝ,
      Qi.PosSemidef ∧ Optimization.SumOfSquares.gramPoly Qi = sosAffineFamily c₀ c m i :=
    fun i ↦ Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef.mp (hm i)
  choose Q hQpsd hQgram using hex
  exact ⟨Q, hQpsd, hQgram⟩

/-- Proper-cone LMI characterization of `boundedSOSProgramFeasibleSet d c₀ c` via symmetric Gram
matrices in `ProperCone.psdCone (BoundedDegreeIndex σ d)`. -/
theorem mem_boundedSOSProgramFeasibleSet_iff_exists_mem_psdCone {d : ℕ}
    {c₀ : ι → MvPolynomial σ ℝ} {c : ι → κ → MvPolynomial σ ℝ} {m : κ → ℝ} :
    m ∈ boundedSOSProgramFeasibleSet d c₀ c ↔
      ∃ Q : ι → Matrix.SymmFrobenius (Optimization.SumOfSquares.BoundedDegreeIndex σ d),
        (∀ i, Q i ∈ ProperCone.psdCone (Optimization.SumOfSquares.BoundedDegreeIndex σ d)) ∧
          ∀ i, Optimization.SumOfSquares.gramPoly (Q i).toMatrix = sosAffineFamily c₀ c m i := by
  refine ⟨fun hm ↦ ?_, fun ⟨Q, hQpsd, hQgram⟩ i ↦
    Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_mem_psdCone.mpr
      ⟨Q i, hQpsd i, hQgram i⟩⟩
  have hex : ∀ i, ∃ Qi ∈ ProperCone.psdCone (Optimization.SumOfSquares.BoundedDegreeIndex σ d),
      Optimization.SumOfSquares.gramPoly Qi.toMatrix = sosAffineFamily c₀ c m i :=
    fun i ↦ Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_mem_psdCone.mp (hm i)
  choose Q hQpsd hQgram using hex
  exact ⟨Q, hQpsd, hQgram⟩

/-- Joint primal-Gram feasible set of the semidefinite program associated to a bounded-degree SOS
program: pairs `(m, Q)` where each `Q i` is positive semidefinite and satisfies
`gramPoly (Q i) = sosAffineFamily c₀ c m i`. -/
def gramSDPFeasibleSet (d : ℕ) (c₀ : ι → MvPolynomial σ ℝ) (c : ι → κ → MvPolynomial σ ℝ) :
    Set ((κ → ℝ) × (ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d)
      (Optimization.SumOfSquares.BoundedDegreeIndex σ d) ℝ)) :=
  {mQ | (∀ i, (mQ.2 i).PosSemidef) ∧
    ∀ i, Optimization.SumOfSquares.gramPoly (mQ.2 i) = sosAffineFamily c₀ c mQ.1 i}
theorem gramSDPFeasibleSet_def (d : ℕ) (c₀ : ι → MvPolynomial σ ℝ) (c : ι → κ → MvPolynomial σ ℝ) :
    gramSDPFeasibleSet d c₀ c = {mQ | (∀ i, (mQ.2 i).PosSemidef) ∧
      ∀ i, Optimization.SumOfSquares.gramPoly (mQ.2 i) = sosAffineFamily c₀ c mQ.1 i} := rfl
@[simp, grind =] theorem mem_gramSDPFeasibleSet_iff {d : ℕ} {c₀ : ι → MvPolynomial σ ℝ}
    {c : ι → κ → MvPolynomial σ ℝ}
    {mQ : (κ → ℝ) × (ι → Matrix (Optimization.SumOfSquares.BoundedDegreeIndex σ d)
      (Optimization.SumOfSquares.BoundedDegreeIndex σ d) ℝ)} :
    mQ ∈ gramSDPFeasibleSet d c₀ c ↔ (∀ i, (mQ.2 i).PosSemidef) ∧
      ∀ i, Optimization.SumOfSquares.gramPoly (mQ.2 i) = sosAffineFamily c₀ c mQ.1 i := Iff.rfl

private lemma fst_image_gramSDPFeasibleSet (d : ℕ) (c₀ : ι → MvPolynomial σ ℝ)
    (c : ι → κ → MvPolynomial σ ℝ) :
    Prod.fst '' gramSDPFeasibleSet d c₀ c = boundedSOSProgramFeasibleSet d c₀ c := by
  ext m
  simp only [Set.mem_image, Prod.exists, mem_gramSDPFeasibleSet_iff,
    mem_boundedSOSProgramFeasibleSet_iff_exists_posSemidef]
  exact ⟨fun ⟨_, Q, ⟨hQ1, hQ2⟩, hm⟩ ↦ hm ▸ ⟨Q, hQ1, hQ2⟩,
    fun ⟨Q, hQ1, hQ2⟩ ↦ ⟨m, Q, ⟨hQ1, hQ2⟩, rfl⟩⟩

/-- The joint semidefinite program feasible set `gramSDPFeasibleSet d c₀ c` is convex. -/
theorem convex_gramSDPFeasibleSet (d : ℕ) (c₀ : ι → MvPolynomial σ ℝ)
    (c : ι → κ → MvPolynomial σ ℝ) : Convex ℝ (gramSDPFeasibleSet d c₀ c) := by
  intro mQ₁ hmQ₁ mQ₂ hmQ₂ a b ha hb hab
  refine ⟨fun i ↦ (hmQ₁.1 i).smul ha |>.add ((hmQ₂.1 i).smul hb), fun i ↦ ?_⟩
  change Optimization.SumOfSquares.gramPoly (a • mQ₁.2 i + b • mQ₂.2 i) =
    sosAffineFamily c₀ c (a • mQ₁.1 + b • mQ₂.1) i
  rw [Optimization.SumOfSquares.gramPoly_add, Optimization.SumOfSquares.gramPoly_smul,
    Optimization.SumOfSquares.gramPoly_smul, hmQ₁.2 i, hmQ₂.2 i,
    sosAffineFamily_affine_comb c₀ c hab i]

/-- Minimizing the linear objective `bᵀ m` over `boundedSOSProgramFeasibleSet d c₀ c` is equivalent
to minimizing `bᵀ m` over the positive-semidefinite Gram-matrix SDP `gramSDPFeasibleSet d c₀ c`. -/
theorem isLeast_boundedSOSProgram_iff_gramSDP (d : ℕ) (b : κ → ℝ)
    (c₀ : ι → MvPolynomial σ ℝ) (c : ι → κ → MvPolynomial σ ℝ) (v : ℝ) :
    IsLeast ((fun m ↦ dotProduct b m) '' boundedSOSProgramFeasibleSet d c₀ c) v ↔
      IsLeast ((fun mQ ↦ dotProduct b mQ.1) '' gramSDPFeasibleSet d c₀ c) v := by
  have himg : (fun mQ ↦ dotProduct b mQ.1) '' gramSDPFeasibleSet d c₀ c =
      (fun m ↦ dotProduct b m) '' boundedSOSProgramFeasibleSet d c₀ c := by
    rw [← fst_image_gramSDPFeasibleSet d c₀ c, Set.image_image]
  rw [himg]

end GramSDPEquivalence

end SemialgebraicAndSOSProgram

/-! ### Polynomial S-procedure -/

section SProcedure

variable {σ : Type*}

/-- **Polynomial S-Procedure**: if `lam i` are sum-of-squares multipliers for `i : Fin m` and
`p₀ - ∑ i, lam i * p i` is a sum of squares, then `(⋂ i, polySuperlevelSet (p i))` is contained in
`polySuperlevelSet p₀`. -/
theorem s_procedure {m : ℕ} (p₀ : MvPolynomial σ ℝ) (p lam : Fin m → MvPolynomial σ ℝ)
    (hlam : ∀ i, IsSumSq (lam i)) (hsos : IsSumSq (p₀ - ∑ i : Fin m, lam i * p i)) :
    (⋂ i : Fin m, polySuperlevelSet (p i)) ⊆ polySuperlevelSet p₀ := by
  intro x hx
  simp only [Set.mem_iInter, mem_polySuperlevelSet_iff] at hx ⊢
  have hdiff : 0 ≤ MvPolynomial.eval x (p₀ - ∑ i : Fin m, lam i * p i) :=
    MvPolynomial.isSumSq_eval_nonneg hsos x
  simp only [map_sub, map_sum, map_mul] at hdiff
  have hsum : 0 ≤ ∑ i : Fin m, MvPolynomial.eval x (lam i) * MvPolynomial.eval x (p i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (MvPolynomial.isSumSq_eval_nonneg (hlam i) x) (hx i)
  linarith

/-- Single-constraint polynomial S-procedure: if `lam` and `p₀ - lam * p₁` are sums of squares,
then `polySuperlevelSet p₁ ⊆ polySuperlevelSet p₀`. -/
theorem s_procedure_single {p₀ p₁ lam : MvPolynomial σ ℝ}
    (hlam : IsSumSq lam) (hsos : IsSumSq (p₀ - lam * p₁)) :
    polySuperlevelSet p₁ ⊆ polySuperlevelSet p₀ := fun _ hx ↦
  s_procedure p₀ (fun _ : Fin 1 ↦ p₁) (fun _ : Fin 1 ↦ lam) (fun _ ↦ hlam)
    (by simpa using hsos) (Set.mem_iInter.mpr fun _ ↦ hx)

/-- Unit-sublevel polynomial S-procedure: if `lam` and `p₀ - lam * (1 - V)` are sums of squares,
then `polySublevelOne V ⊆ polySuperlevelSet p₀`. -/
theorem s_procedure_sublevelOne {p₀ V lam : MvPolynomial σ ℝ}
    (hlam : IsSumSq lam) (hsos : IsSumSq (p₀ - lam * (1 - V))) :
    polySublevelOne V ⊆ polySuperlevelSet p₀ :=
  polySublevelOne_eq_polySuperlevelSet_one_sub V ▸ s_procedure_single hlam hsos

end SProcedure

/-! ### State-attack polynomial calculus, ellipsoids, and Lie derivatives -/

section StateAttackCalculus

variable {n m ns : ℕ}

/-- Canonical embedding of a state polynomial `p ∈ ℝ[x]` into `MvPolynomial (Fin n ⊕ Fin m) ℝ`. -/
noncomputable def liftStatePoly (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n ⊕ Fin m) ℝ :=
  MvPolynomial.rename Sum.inl p
theorem liftStatePoly_def (p : MvPolynomial (Fin n) ℝ) :
    liftStatePoly (m := m) p = MvPolynomial.rename Sum.inl p := rfl
@[simp, grind =] theorem liftStatePoly_zero : liftStatePoly (n := n) (m := m) 0 = 0 := map_zero _
@[simp, grind =] theorem liftStatePoly_one : liftStatePoly (n := n) (m := m) 1 = 1 := map_one _
@[simp, grind =] theorem liftStatePoly_add (p q : MvPolynomial (Fin n) ℝ) :
    liftStatePoly (m := m) (p + q) = liftStatePoly p + liftStatePoly q := map_add _ p q
@[simp, grind =] theorem liftStatePoly_neg (p : MvPolynomial (Fin n) ℝ) :
    liftStatePoly (m := m) (-p) = -liftStatePoly p := map_neg _ p
@[simp, grind =] theorem liftStatePoly_mul (p q : MvPolynomial (Fin n) ℝ) :
    liftStatePoly (m := m) (p * q) = liftStatePoly p * liftStatePoly q := map_mul _ p q
@[simp, grind =] theorem liftStatePoly_smul (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    liftStatePoly (m := m) (c • p) = c • liftStatePoly p := by simp [liftStatePoly_def]

/-- Canonical embedding of an attack polynomial `q ∈ ℝ[a]` into `MvPolynomial (Fin n ⊕ Fin m) ℝ`. -/
noncomputable def liftAttackPoly (q : MvPolynomial (Fin m) ℝ) : MvPolynomial (Fin n ⊕ Fin m) ℝ :=
  MvPolynomial.rename Sum.inr q
theorem liftAttackPoly_def (q : MvPolynomial (Fin m) ℝ) :
    liftAttackPoly (n := n) q = MvPolynomial.rename Sum.inr q := rfl
@[simp, grind =] theorem liftAttackPoly_zero : liftAttackPoly (n := n) (m := m) 0 = 0 := map_zero _
@[simp, grind =] theorem liftAttackPoly_one : liftAttackPoly (n := n) (m := m) 1 = 1 := map_one _
@[simp, grind =] theorem liftAttackPoly_add (p q : MvPolynomial (Fin m) ℝ) :
    liftAttackPoly (n := n) (p + q) = liftAttackPoly p + liftAttackPoly q := map_add _ p q
@[simp, grind =] theorem liftAttackPoly_mul (p q : MvPolynomial (Fin m) ℝ) :
    liftAttackPoly (n := n) (p * q) = liftAttackPoly p * liftAttackPoly q := map_mul _ p q

/-- Lifting a state sum-of-squares polynomial into `ℝ[x, a]` preserves `IsSumSq`. -/
theorem isSumSq_liftStatePoly {p : MvPolynomial (Fin n) ℝ} (hp : IsSumSq p) :
    IsSumSq (liftStatePoly (m := m) p) := by
  induction hp with
  | zero => simp [IsSumSq.zero]
  | sq_add f _ ih => rw [liftStatePoly_add, liftStatePoly_mul]; exact (IsSumSq.mul_self _).add ih

/-- Lifting an attack sum-of-squares polynomial into `ℝ[x, a]` preserves `IsSumSq`. -/
theorem isSumSq_liftAttackPoly {q : MvPolynomial (Fin m) ℝ} (hq : IsSumSq q) :
    IsSumSq (liftAttackPoly (n := n) q) := by
  induction hq with
  | zero => simp [IsSumSq.zero]
  | sq_add f _ ih => rw [liftAttackPoly_add, liftAttackPoly_mul]; exact (IsSumSq.mul_self _).add ih

/-- Joint evaluation `p(x, a)` of `p : MvPolynomial (Fin n ⊕ Fin m) ℝ` at `(x, a)`. -/
noncomputable def evalStateAttack (x : Fin n → ℝ) (a : Fin m → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin m) ℝ) : ℝ := MvPolynomial.eval (Sum.elim x a) p
theorem evalStateAttack_def (x : Fin n → ℝ) (a : Fin m → ℝ) (p : MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    evalStateAttack x a p = MvPolynomial.eval (Sum.elim x a) p := rfl
@[simp, grind =] theorem evalStateAttack_liftStatePoly (x : Fin n → ℝ) (a : Fin m → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    evalStateAttack x a (liftStatePoly p) = MvPolynomial.eval x p := by
  rw [evalStateAttack_def, liftStatePoly_def, MvPolynomial.eval_rename]; rfl
@[simp, grind =] theorem evalStateAttack_liftAttackPoly (x : Fin n → ℝ) (a : Fin m → ℝ)
    (q : MvPolynomial (Fin m) ℝ) :
    evalStateAttack x a (liftAttackPoly q) = MvPolynomial.eval a q := by
  rw [evalStateAttack_def, liftAttackPoly_def, MvPolynomial.eval_rename]; rfl
@[simp, grind =] theorem evalStateAttack_add (x : Fin n → ℝ) (a : Fin m → ℝ)
    (p q : MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    evalStateAttack x a (p + q) = evalStateAttack x a p + evalStateAttack x a q :=
  map_add (MvPolynomial.eval (Sum.elim x a)) p q
@[simp, grind =] theorem evalStateAttack_sub (x : Fin n → ℝ) (a : Fin m → ℝ)
    (p q : MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    evalStateAttack x a (p - q) = evalStateAttack x a p - evalStateAttack x a q :=
  map_sub (MvPolynomial.eval (Sum.elim x a)) p q
@[simp, grind =] theorem evalStateAttack_mul (x : Fin n → ℝ) (a : Fin m → ℝ)
    (p q : MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    evalStateAttack x a (p * q) = evalStateAttack x a p * evalStateAttack x a q :=
  map_mul (MvPolynomial.eval (Sum.elim x a)) p q
@[simp, grind =] theorem evalStateAttack_neg (x : Fin n → ℝ) (a : Fin m → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    evalStateAttack x a (-p) = -evalStateAttack x a p :=
  map_neg (MvPolynomial.eval (Sum.elim x a)) p
@[simp, grind =] theorem evalStateAttack_pow (x : Fin n → ℝ) (a : Fin m → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin m) ℝ) (k : ℕ) :
    evalStateAttack x a (p ^ k) = evalStateAttack x a p ^ k :=
  map_pow (MvPolynomial.eval (Sum.elim x a)) p k
@[simp, grind =] theorem evalStateAttack_smul (x : Fin n → ℝ) (a : Fin m → ℝ) (c : ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    evalStateAttack x a (c • p) = c * evalStateAttack x a p := by
  rw [evalStateAttack_def, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]; rfl
@[simp, grind =] theorem evalStateAttack_sum {ι : Type*} (x : Fin n → ℝ) (a : Fin m → ℝ)
    (s : Finset ι) (g : ι → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    evalStateAttack x a (∑ i ∈ s, g i) = ∑ i ∈ s, evalStateAttack x a (g i) :=
  map_sum (MvPolynomial.eval (Sum.elim x a)) g s
@[simp, grind =] theorem evalStateAttack_C (x : Fin n → ℝ) (a : Fin m → ℝ) (r : ℝ) :
    evalStateAttack x a (MvPolynomial.C r) = r := MvPolynomial.eval_C r
@[simp, grind =] theorem evalStateAttack_one (x : Fin n → ℝ) (a : Fin m → ℝ) :
    evalStateAttack x a 1 = 1 := map_one (MvPolynomial.eval (Sum.elim x a))
@[simp, grind =] theorem evalStateAttack_zero (x : Fin n → ℝ) (a : Fin m → ℝ) :
    evalStateAttack x a 0 = 0 := map_zero (MvPolynomial.eval (Sum.elim x a))
@[simp, grind =] theorem evalStateAttack_X_inl (x : Fin n → ℝ) (a : Fin m → ℝ) (i : Fin n) :
    evalStateAttack x a (MvPolynomial.X (Sum.inl i)) = x i := MvPolynomial.eval_X (Sum.inl i)
@[simp, grind =] theorem evalStateAttack_X_inr (x : Fin n → ℝ) (a : Fin m → ℝ) (j : Fin m) :
    evalStateAttack x a (MvPolynomial.X (Sum.inr j)) = a j := MvPolynomial.eval_X (Sum.inr j)

/-- Every sum-of-squares polynomial in `ℝ[x, a]` evaluates nonnegatively at all `(x, a)`. -/
theorem isSumSq_evalStateAttack_nonneg {p : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    (hp : IsSumSq p) (x : Fin n → ℝ) (a : Fin m → ℝ) : 0 ≤ evalStateAttack x a p :=
  MvPolynomial.isSumSq_eval_nonneg hp (Sum.elim x a)

/-- Joint evaluation `(x, a) ↦ evalStateAttack x a p` of `p ∈ ℝ[x, a]` is continuous. -/
theorem continuous_evalStateAttack (p : MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    Continuous (fun xa : (Fin n → ℝ) × (Fin m → ℝ) ↦ evalStateAttack xa.1 xa.2 p) := by
  refine (MvPolynomial.continuous_eval p).comp (continuous_pi fun s ↦ ?_)
  cases s with
  | inl i => exact (continuous_apply i).comp continuous_fst
  | inr j => exact (continuous_apply j).comp continuous_snd

/-- Componentwise evaluation of a polynomial vector field
`f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ` at state `x` and attack `a`. -/
noncomputable def evalPolyField (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (x : Fin n → ℝ) (a : Fin m → ℝ) : Fin n → ℝ := fun i ↦ evalStateAttack x a (f i)
theorem evalPolyField_def (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (x : Fin n → ℝ) (a : Fin m → ℝ) : evalPolyField f x a = fun i ↦ evalStateAttack x a (f i) := rfl
@[simp, grind =] theorem evalPolyField_apply (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (x : Fin n → ℝ) (a : Fin m → ℝ) (i : Fin n) :
    evalPolyField f x a i = evalStateAttack x a (f i) := rfl

/-- Joint continuity of `(x, a) ↦ evalPolyField f x a` on `(Fin n → ℝ) × (Fin m → ℝ)`. -/
theorem continuous_evalPolyField (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    Continuous (fun xa : (Fin n → ℝ) × (Fin m → ℝ) ↦ evalPolyField f xa.1 xa.2) :=
  continuous_pi fun i ↦ continuous_evalStateAttack (f i)

/-- Entrywise evaluation of a polynomial matrix
`g : Matrix (Fin n) (Fin ns) (MvPolynomial (Fin n) ℝ)` at state `x : Fin n → ℝ`. -/
noncomputable def evalPolyMatrix (g : Matrix (Fin n) (Fin ns) (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin ns) ℝ := Matrix.of fun i j ↦ MvPolynomial.eval x (g i j)
theorem evalPolyMatrix_def (g : Matrix (Fin n) (Fin ns) (MvPolynomial (Fin n) ℝ)) (x : Fin n → ℝ) :
    evalPolyMatrix g x = Matrix.of fun i j ↦ MvPolynomial.eval x (g i j) := rfl
@[simp, grind =] theorem evalPolyMatrix_apply (g : Matrix (Fin n) (Fin ns) (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) (i : Fin n) (j : Fin ns) :
    evalPolyMatrix g x i j = MvPolynomial.eval x (g i j) := rfl
@[simp] theorem evalPolyMatrix_zero (x : Fin n → ℝ) :
    evalPolyMatrix (0 : Matrix (Fin n) (Fin ns) (MvPolynomial (Fin n) ℝ)) x = 0 := by ext i j; simp

/-- Continuity of `x ↦ evalPolyMatrix g x` on `Fin n → ℝ`. -/
theorem continuous_evalPolyMatrix (g : Matrix (Fin n) (Fin ns) (MvPolynomial (Fin n) ℝ)) :
    Continuous (evalPolyMatrix g) :=
  continuous_matrix fun i j ↦ MvPolynomial.continuous_eval (g i j)

/-- State-dependent semialgebraic attack constraint relation `{(x, a) | 0 ≤ A(x, a)}`. -/
def polyAttackRelation (A : MvPolynomial (Fin n ⊕ Fin m) ℝ) : Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
  {xa | 0 ≤ evalStateAttack xa.1 xa.2 A}
theorem polyAttackRelation_def (A : MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    polyAttackRelation A = {xa | 0 ≤ evalStateAttack xa.1 xa.2 A} := rfl
@[simp, grind =] theorem mem_polyAttackRelation_iff {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {xa : (Fin n → ℝ) × (Fin m → ℝ)} :
    xa ∈ polyAttackRelation A ↔ 0 ≤ evalStateAttack xa.1 xa.2 A := Iff.rfl

/-- Homogeneous quadratic-form polynomial `∑ i, ∑ j, P_{i,j} X_i X_j` of `P`. -/
noncomputable def quadFormPoly (P : Matrix (Fin n) (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, MvPolynomial.C (P i j) * MvPolynomial.X i * MvPolynomial.X j
theorem quadFormPoly_def (P : Matrix (Fin n) (Fin n) ℝ) : quadFormPoly P =
    ∑ i : Fin n, ∑ j : Fin n, MvPolynomial.C (P i j) * MvPolynomial.X i * MvPolynomial.X j := rfl
@[simp, grind =] theorem eval_quadFormPoly (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (quadFormPoly P) = dotProduct x (P.mulVec x) := by
  simp only [quadFormPoly_def, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Sublevel ellipsoid `{x : Fin n → ℝ | xᵀ P x ≤ 1}` associated to a matrix `P`. -/
def ellipsoidSet (P : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | dotProduct x (P.mulVec x) ≤ 1}
theorem ellipsoidSet_def (P : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoidSet P = {x | dotProduct x (P.mulVec x) ≤ 1} := rfl
@[simp, grind =] theorem mem_ellipsoidSet_iff {P : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} :
    x ∈ ellipsoidSet P ↔ dotProduct x (P.mulVec x) ≤ 1 := Iff.rfl

/-- Every ellipsoid `{x | xᵀ P x ≤ 1}` is the unit sublevel set of `quadFormPoly P`. -/
theorem ellipsoidSet_eq_polySublevelOne (P : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoidSet P = polySublevelOne (quadFormPoly P) := by ext x; simp

/-- If `P : Matrix (Fin n) (Fin n) ℝ` is positive semidefinite, then its quadratic-form polynomial
`quadFormPoly P` is a sum of squares. -/
theorem isSumSq_quadFormPoly_of_posSemidef {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) : IsSumSq (quadFormPoly P) := by
  classical
  open scoped MatrixOrder in
  let R := CFC.sqrt P
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)
  have hR_symm : ∀ i k : Fin n, R i k = R k i := fun i k ↦ by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hR_psd.isHermitian k) i
  have hRR : R * R = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hdecomp : quadFormPoly P =
      ∑ k : Fin n, (∑ i : Fin n, MvPolynomial.C (R k i) * MvPolynomial.X i) ^ 2 := by
    have hsq : ∀ k : Fin n, (∑ i : Fin n, MvPolynomial.C (R k i) * MvPolynomial.X i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          MvPolynomial.C (R k i * R k j) * MvPolynomial.X i * MvPolynomial.X j := fun k ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
    rw [quadFormPoly_def]
    simp_rw [hsq]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hPij : P i j = ∑ k : Fin n, R k i * R k j := by
      rw [← hRR, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hR_symm i k]
    rw [hPij, map_sum, Finset.sum_mul, Finset.sum_mul]
  rw [hdecomp]
  exact IsSumSq.sum_sq Finset.univ _

/-- Formal polynomial Lie derivative `∑ i, (∂V / ∂x_i) * f_i(x, a)` of `V` along `f`. -/
noncomputable def polyLieDeriv (V : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) : MvPolynomial (Fin n ⊕ Fin m) ℝ :=
  ∑ i : Fin n, liftStatePoly (MvPolynomial.pderiv i V) * f i
theorem polyLieDeriv_def (V : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    polyLieDeriv V f = ∑ i : Fin n, liftStatePoly (MvPolynomial.pderiv i V) * f i := rfl
@[simp] theorem polyLieDeriv_zero_left (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    polyLieDeriv 0 f = 0 := by simp [polyLieDeriv_def]
@[simp] theorem polyLieDeriv_C_left (c : ℝ) (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    polyLieDeriv (MvPolynomial.C c) f = 0 := by simp [polyLieDeriv_def]
theorem polyLieDeriv_add_left (V₁ V₂ : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    polyLieDeriv (V₁ + V₂) f = polyLieDeriv V₁ f + polyLieDeriv V₂ f := by
  simp only [polyLieDeriv_def, map_add, liftStatePoly_add, add_mul, Finset.sum_add_distrib]
theorem polyLieDeriv_smul_left (c : ℝ) (V : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    polyLieDeriv (c • V) f = c • polyLieDeriv V f := by
  simp only [polyLieDeriv_def, Derivation.map_smul, liftStatePoly_smul, smul_mul_assoc,
    Finset.smul_sum]
theorem polyLieDeriv_neg_left (V : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    polyLieDeriv (-V) f = -polyLieDeriv V f := by
  simp only [polyLieDeriv_def, map_neg, liftStatePoly_neg, neg_mul, Finset.sum_neg_distrib]
theorem polyLieDeriv_sub_left (V₁ V₂ : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    polyLieDeriv (V₁ - V₂) f = polyLieDeriv V₁ f - polyLieDeriv V₂ f := by
  rw [sub_eq_add_neg, polyLieDeriv_add_left, polyLieDeriv_neg_left, ← sub_eq_add_neg]
@[simp] theorem polyLieDeriv_zero_right (V : MvPolynomial (Fin n) ℝ) :
    polyLieDeriv V (0 : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) = 0 := by simp [polyLieDeriv_def]
theorem polyLieDeriv_add_right (V : MvPolynomial (Fin n) ℝ)
    (f₁ f₂ : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    polyLieDeriv V (f₁ + f₂) = polyLieDeriv V f₁ + polyLieDeriv V f₂ := by
  simp only [polyLieDeriv_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem polyLieDeriv_smul_right (V : MvPolynomial (Fin n) ℝ) (c : ℝ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    polyLieDeriv V (c • f) = c • polyLieDeriv V f := by
  simp only [polyLieDeriv_def, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
@[simp, grind =] theorem evalStateAttack_polyLieDeriv (x : Fin n → ℝ) (a : Fin m → ℝ)
    (V : MvPolynomial (Fin n) ℝ) (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    evalStateAttack x a (polyLieDeriv V f) =
      ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) * evalStateAttack x a (f i) := by
  simp [polyLieDeriv_def]

/-- **Analytical Chain Rule for Multivariate Polynomials**: along any curve `φ : ℝ → (Fin n → ℝ)`
having within-domain derivative `v` on `s` at `t`, the scalar composition `τ ↦ V(φ(τ))` has
within-domain derivative `∑ i, (∂V / ∂x_i)(φ(t)) * v_i` on `s` at `t`. -/
theorem hasDerivWithinAt_eval_mvPolynomial (V : MvPolynomial (Fin n) ℝ)
    {φ : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {s : Set ℝ} {t : ℝ} (hφ : HasDerivWithinAt φ v s t) :
    HasDerivWithinAt (fun τ ↦ MvPolynomial.eval (φ τ) V)
      (∑ i : Fin n, MvPolynomial.eval (φ t) (MvPolynomial.pderiv i V) * v i) s t := by
  have hφi : ∀ i : Fin n, HasDerivWithinAt (fun τ ↦ φ τ i) (v i) s t := hasDerivWithinAt_pi.mp hφ
  induction V using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
    exact hasDerivWithinAt_const t s r
  | add p q ihp ihq =>
    refine ((ihp.add ihq).congr (fun τ _ ↦ map_add _ p q) (map_add _ p q)).congr_deriv ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, map_add, add_mul]
  | mul_X p j ihp =>
    refine ((ihp.mul (hφi j)).congr (fun τ _ ↦ by simp) (by simp)).congr_deriv ?_
    have hterm : ∀ i : Fin n,
        MvPolynomial.eval (φ t) (MvPolynomial.pderiv i (p * MvPolynomial.X j)) * v i =
          MvPolynomial.eval (φ t) (MvPolynomial.pderiv i p) * v i * φ t j +
            MvPolynomial.eval (φ t) p *
              (MvPolynomial.eval (φ t) (MvPolynomial.pderiv i (MvPolynomial.X j)) * v i) :=
      fun i ↦ by rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; rw [MvPolynomial.pderiv_X_of_ne hij.symm, map_zero, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Specialization of `hasDerivWithinAt_eval_mvPolynomial` along a polynomial vector field `f`:
if `φ` has within-domain derivative `evalPolyField f (φ t) (a t)` on `s` at `t`, then
`τ ↦ V(φ(τ))` has within-domain derivative `evalStateAttack (φ t) (a t) (polyLieDeriv V f)`. -/
theorem hasDerivWithinAt_eval_along_polyField (V : MvPolynomial (Fin n) ℝ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ)
    {φ : ℝ → Fin n → ℝ} {a : ℝ → Fin m → ℝ} {s : Set ℝ} {t : ℝ}
    (hφ : HasDerivWithinAt φ (evalPolyField f (φ t) (a t)) s t) :
    HasDerivWithinAt (fun τ ↦ MvPolynomial.eval (φ τ) V)
      (evalStateAttack (φ t) (a t) (polyLieDeriv V f)) s t := by
  rw [evalStateAttack_polyLieDeriv]; exact hasDerivWithinAt_eval_mvPolynomial V hφ

end StateAttackCalculus

/-! ### Nonlinear plant, primary-secondary interconnection, and safety formulation -/

section ProblemFormulation

/-- Input-affine nonlinear control plant `ẋ_p = f_p(x_p) + g_p(x_p) u`, `y = h_p(x_p)`. -/
@[ext]
structure ControlPlant (np ny nu : ℕ) where
  /-- Plant drift vector field `f_p : ℝ^{np} → ℝ^{np}`. -/
  fp : (Fin np → ℝ) → (Fin np → ℝ)
  /-- Plant control input matrix map `g_p : ℝ^{np} → ℝ^{np × nu}`. -/
  gp : (Fin np → ℝ) → Matrix (Fin np) (Fin nu) ℝ
  /-- Plant measured output map `h_p : ℝ^{np} → ℝ^{ny}`. -/
  hp : (Fin np → ℝ) → (Fin ny → ℝ)

/-- Standing regularity conditions on `ControlPlant`: `Continuous fp`, `fp 0 = 0`, and
`Continuous gp`. -/
def IsRegularControlPlant {np ny nu : ℕ} (P : ControlPlant np ny nu) : Prop :=
  Continuous P.fp ∧ P.fp 0 = 0 ∧ Continuous P.gp
theorem isRegularControlPlant_def {np ny nu : ℕ} (P : ControlPlant np ny nu) :
    IsRegularControlPlant P = (Continuous P.fp ∧ P.fp 0 = 0 ∧ Continuous P.gp) := rfl
@[simp, grind =] theorem isRegularControlPlant_iff {np ny nu : ℕ} {P : ControlPlant np ny nu} :
    IsRegularControlPlant P ↔ Continuous P.fp ∧ P.fp 0 = 0 ∧ Continuous P.gp := Iff.rfl

/-- Dynamic output-feedback primary controller `ẋ_c = f_c(x_c, y + a_y)`, `u_p = h_c(x_c) + a_u`. -/
@[ext]
structure DynamicPrimaryController (nc ny nu : ℕ) where
  /-- Controller state vector field `f_c : ℝ^{nc} × ℝ^{ny} → ℝ^{nc}`. -/
  fc : (Fin nc → ℝ) → (Fin ny → ℝ) → (Fin nc → ℝ)
  /-- Controller output map `h_c : ℝ^{nc} → ℝ^{nu}`. -/
  hc : (Fin nc → ℝ) → (Fin nu → ℝ)

/-- Plant state derivative `f_p(x_p) + g_p(x_p) u` driven by plant input `u`. -/
def plantDeriv {np ny nu : ℕ} (P : ControlPlant np ny nu)
    (xp : Fin np → ℝ) (u : Fin nu → ℝ) : Fin np → ℝ := P.fp xp + (P.gp xp).mulVec u
@[simp, grind =] theorem plantDeriv_apply {np ny nu : ℕ} (P : ControlPlant np ny nu)
    (xp : Fin np → ℝ) (u : Fin nu → ℝ) (i : Fin np) :
    plantDeriv P xp u i = P.fp xp i + (P.gp xp).mulVec u i := rfl

/-- Primary controller state derivative `f_c(x_c, y + a_y)` under sensor attack `a_y`. -/
def primaryControllerDeriv {nc ny nu : ℕ} (C : DynamicPrimaryController nc ny nu)
    (xc : Fin nc → ℝ) (y ay : Fin ny → ℝ) : Fin nc → ℝ := C.fc xc (y + ay)
@[simp, grind =] theorem primaryControllerDeriv_apply {nc ny nu : ℕ}
    (C : DynamicPrimaryController nc ny nu) (xc : Fin nc → ℝ) (y ay : Fin ny → ℝ) (i : Fin nc) :
    primaryControllerDeriv C xc y ay i = C.fc xc (y + ay) i := rfl

/-- Corrupted primary control signal `u_p = h_c(x_c) + a_u` under actuator attack `a_u`. -/
def primaryControlSignal {nc ny nu : ℕ} (C : DynamicPrimaryController nc ny nu)
    (xc : Fin nc → ℝ) (au : Fin nu → ℝ) : Fin nu → ℝ := C.hc xc + au
@[simp, grind =] theorem primaryControlSignal_apply {nc ny nu : ℕ}
    (C : DynamicPrimaryController nc ny nu) (xc : Fin nc → ℝ) (au : Fin nu → ℝ) (i : Fin nu) :
    primaryControlSignal C xc au i = C.hc xc i + au i := rfl

/-- Plant state block `x_p : Fin np → ℝ` extracted from composite state `x : Fin (np + nc) → ℝ`. -/
def plantState {np nc : ℕ} (x : Fin (np + nc) → ℝ) : Fin np → ℝ := fun i ↦ x (Fin.castAdd nc i)
theorem plantState_def {np nc : ℕ} (x : Fin (np + nc) → ℝ) :
    plantState x = fun i ↦ x (Fin.castAdd nc i) := rfl
theorem plantState_apply {np nc : ℕ} (x : Fin (np + nc) → ℝ) (i : Fin np) :
    plantState x i = x (Fin.castAdd nc i) := rfl
/-- Controller state block `x_c : Fin nc → ℝ` extracted from `x : Fin (np + nc) → ℝ`. -/
def controllerState {np nc : ℕ} (x : Fin (np + nc) → ℝ) : Fin nc → ℝ := fun i ↦ x (Fin.natAdd np i)
theorem controllerState_def {np nc : ℕ} (x : Fin (np + nc) → ℝ) :
    controllerState x = fun i ↦ x (Fin.natAdd np i) := rfl
theorem controllerState_apply {np nc : ℕ} (x : Fin (np + nc) → ℝ) (i : Fin nc) :
    controllerState x i = x (Fin.natAdd np i) := rfl
/-- Stacked composite state `[x_pᵀ, x_cᵀ]ᵀ : Fin (np + nc) → ℝ`. -/
def stackState {np nc : ℕ} (xp : Fin np → ℝ) (xc : Fin nc → ℝ) : Fin (np + nc) → ℝ :=
  Fin.addCases xp xc
theorem stackState_def {np nc : ℕ} (xp : Fin np → ℝ) (xc : Fin nc → ℝ) :
    stackState xp xc = Fin.addCases xp xc := rfl
@[simp, grind =] theorem plantState_zero {np nc : ℕ} :
    plantState (0 : Fin (np + nc) → ℝ) = 0 := rfl
@[simp, grind =] theorem controllerState_zero {np nc : ℕ} :
    controllerState (0 : Fin (np + nc) → ℝ) = 0 := rfl
@[simp, grind =] theorem plantState_stackState {np nc : ℕ} (xp : Fin np → ℝ) (xc : Fin nc → ℝ) :
    plantState (stackState xp xc) = xp := by ext i; simp [plantState, stackState]
@[simp, grind =] theorem controllerState_stackState {np nc : ℕ}
    (xp : Fin np → ℝ) (xc : Fin nc → ℝ) :
    controllerState (stackState xp xc) = xc := by ext i; simp [controllerState, stackState]
@[simp, grind =] theorem stackState_plantState_controllerState {np nc : ℕ}
    (x : Fin (np + nc) → ℝ) : stackState (plantState x) (controllerState x) = x := by
  ext i
  exact Fin.addCases (fun ip ↦ by simp [stackState, plantState])
    (fun ic ↦ by simp [stackState, controllerState]) i

/-- Actuator attack block `a_u : Fin nu → ℝ` extracted from `a : Fin (nu + ny) → ℝ`. -/
def actuatorAttack {nu ny : ℕ} (a : Fin (nu + ny) → ℝ) : Fin nu → ℝ := fun i ↦ a (Fin.castAdd ny i)
theorem actuatorAttack_def {nu ny : ℕ} (a : Fin (nu + ny) → ℝ) :
    actuatorAttack a = fun i ↦ a (Fin.castAdd ny i) := rfl
theorem actuatorAttack_apply {nu ny : ℕ} (a : Fin (nu + ny) → ℝ) (i : Fin nu) :
    actuatorAttack a i = a (Fin.castAdd ny i) := rfl
/-- Sensor attack block `a_y : Fin ny → ℝ` extracted from `a : Fin (nu + ny) → ℝ`. -/
def sensorAttack {nu ny : ℕ} (a : Fin (nu + ny) → ℝ) : Fin ny → ℝ := fun i ↦ a (Fin.natAdd nu i)
theorem sensorAttack_def {nu ny : ℕ} (a : Fin (nu + ny) → ℝ) :
    sensorAttack a = fun i ↦ a (Fin.natAdd nu i) := rfl
theorem sensorAttack_apply {nu ny : ℕ} (a : Fin (nu + ny) → ℝ) (i : Fin ny) :
    sensorAttack a i = a (Fin.natAdd nu i) := rfl
/-- Stacked composite attack `[a_uᵀ, a_yᵀ]ᵀ : Fin (nu + ny) → ℝ`. -/
def stackAttack {nu ny : ℕ} (au : Fin nu → ℝ) (ay : Fin ny → ℝ) : Fin (nu + ny) → ℝ :=
  Fin.addCases au ay
theorem stackAttack_def {nu ny : ℕ} (au : Fin nu → ℝ) (ay : Fin ny → ℝ) :
    stackAttack au ay = Fin.addCases au ay := rfl
@[simp, grind =] theorem actuatorAttack_zero {nu ny : ℕ} :
    actuatorAttack (0 : Fin (nu + ny) → ℝ) = 0 := rfl
@[simp, grind =] theorem sensorAttack_zero {nu ny : ℕ} :
    sensorAttack (0 : Fin (nu + ny) → ℝ) = 0 := rfl
@[simp, grind =] theorem actuatorAttack_stackAttack {nu ny : ℕ}
    (au : Fin nu → ℝ) (ay : Fin ny → ℝ) :
    actuatorAttack (stackAttack au ay) = au := by ext i; simp [actuatorAttack, stackAttack]
@[simp, grind =] theorem sensorAttack_stackAttack {nu ny : ℕ} (au : Fin nu → ℝ) (ay : Fin ny → ℝ) :
    sensorAttack (stackAttack au ay) = ay := by ext i; simp [sensorAttack, stackAttack]
@[simp, grind =] theorem stackAttack_actuatorAttack_sensorAttack {nu ny : ℕ}
    (a : Fin (nu + ny) → ℝ) : stackAttack (actuatorAttack a) (sensorAttack a) = a := by
  ext i
  exact Fin.addCases (fun iu ↦ by simp [stackAttack, actuatorAttack])
    (fun iy ↦ by simp [stackAttack, sensorAttack]) i

/-- Safeguarded secondary measurement `x_s = C_s h_p(x_p)` available to the secondary controller. -/
def secondaryMeasurement {np ny nu nxs : ℕ} (P : ControlPlant np ny nu)
    (Cs : Matrix (Fin nxs) (Fin ny) ℝ) (xp : Fin np → ℝ) : Fin nxs → ℝ := Cs.mulVec (P.hp xp)
theorem secondaryMeasurement_def {np ny nu nxs : ℕ} (P : ControlPlant np ny nu)
    (Cs : Matrix (Fin nxs) (Fin ny) ℝ) (xp : Fin np → ℝ) :
    secondaryMeasurement P Cs xp = Cs.mulVec (P.hp xp) := rfl
@[simp, grind =] theorem secondaryMeasurement_apply {np ny nu nxs : ℕ} (P : ControlPlant np ny nu)
    (Cs : Matrix (Fin nxs) (Fin ny) ℝ) (xp : Fin np → ℝ) (i : Fin nxs) :
    secondaryMeasurement P Cs xp i = (Cs.mulVec (P.hp xp)) i := rfl

/-- Combined primary-secondary plant input `u = u_p + E_u u_s`. -/
def combinedControlInput {nu ns : ℕ} (up : Fin nu → ℝ)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) (us : Fin ns → ℝ) : Fin nu → ℝ := up + Eu.mulVec us
theorem combinedControlInput_def {nu ns : ℕ} (up : Fin nu → ℝ)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) (us : Fin ns → ℝ) :
    combinedControlInput up Eu us = up + Eu.mulVec us := rfl
@[simp, grind =] theorem combinedControlInput_apply {nu ns : ℕ} (up : Fin nu → ℝ)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) (us : Fin ns → ℝ) (i : Fin nu) :
    combinedControlInput up Eu us i = up i + (Eu.mulVec us) i := rfl

/-- Closed-loop drift vector field `f(x, a)` of the interconnected plant and primary controller:
`[f_p(x_p) + g_p(x_p)(h_c(x_c) + a_u); f_c(x_c, h_p(x_p) + a_y)]`. -/
def interconnectedDrift {np nc ny nu : ℕ} (P : ControlPlant np ny nu)
    (C : DynamicPrimaryController nc ny nu) (x : Fin (np + nc) → ℝ)
    (a : Fin (nu + ny) → ℝ) : Fin (np + nc) → ℝ :=
  Fin.addCases
    (P.fp (plantState x) +
      (P.gp (plantState x)).mulVec (C.hc (controllerState x) + actuatorAttack a))
    (C.fc (controllerState x) (P.hp (plantState x) + sensorAttack a))
theorem interconnectedDrift_def {np nc ny nu : ℕ} (P : ControlPlant np ny nu)
    (C : DynamicPrimaryController nc ny nu) (x : Fin (np + nc) → ℝ) (a : Fin (nu + ny) → ℝ) :
    interconnectedDrift P C x a = Fin.addCases
      (P.fp (plantState x) +
        (P.gp (plantState x)).mulVec (C.hc (controllerState x) + actuatorAttack a))
      (C.fc (controllerState x) (P.hp (plantState x) + sensorAttack a)) := rfl

/-- Closed-loop secondary control input matrix `g(x) = [g_p(x_p) E_u; 0]`. -/
def interconnectedInputMatrix {np nc ny nu ns : ℕ} (P : ControlPlant np ny nu)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) (x : Fin (np + nc) → ℝ) :
    Matrix (Fin (np + nc)) (Fin ns) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun ip ↦ (P.gp (plantState x) * Eu) ip j) (fun _ ↦ (0 : ℝ)) i
theorem interconnectedInputMatrix_def {np nc ny nu ns : ℕ} (P : ControlPlant np ny nu)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) (x : Fin (np + nc) → ℝ) :
    interconnectedInputMatrix P Eu x = Matrix.of fun i j ↦
      Fin.addCases (fun ip ↦ (P.gp (plantState x) * Eu) ip j) (fun _ ↦ (0 : ℝ)) i := rfl
@[simp] theorem interconnectedInputMatrix_zero {np nc ny nu ns : ℕ} (P : ControlPlant np ny nu)
    (x : Fin (np + nc) → ℝ) :
    interconnectedInputMatrix P (0 : Matrix (Fin nu) (Fin ns) ℝ) x = 0 := by
  ext i j
  exact Fin.addCases (fun ip ↦ by simp [interconnectedInputMatrix])
    (fun ic ↦ by simp [interconnectedInputMatrix]) i

/-- **Closed-Loop Interconnection Identity**: stacking the plant state derivative under
`u = (h_c(x_c) + a_u) + E_u h_s(C_s h_p(x_p))` with the primary controller state derivative under
`y + a_y = h_p(x_p) + a_y` yields `f(x, a) + g(x) h_s(C_s h_p(x_p))`. -/
theorem interconnected_closedLoop_eq {np nc ny nu nxs ns : ℕ}
    (P : ControlPlant np ny nu) (C : DynamicPrimaryController nc ny nu)
    (Cs : Matrix (Fin nxs) (Fin ny) ℝ) (Eu : Matrix (Fin nu) (Fin ns) ℝ)
    (hs : (Fin nxs → ℝ) → (Fin ns → ℝ)) (x : Fin (np + nc) → ℝ) (a : Fin (nu + ny) → ℝ) :
    stackState
      (plantDeriv P (plantState x)
        (combinedControlInput (primaryControlSignal C (controllerState x) (actuatorAttack a))
          Eu (hs (secondaryMeasurement P Cs (plantState x)))))
      (primaryControllerDeriv C (controllerState x) (P.hp (plantState x)) (sensorAttack a)) =
      interconnectedDrift P C x a +
        (interconnectedInputMatrix P Eu x).mulVec
          (hs (secondaryMeasurement P Cs (plantState x))) := by
  ext i
  refine Fin.addCases (fun ip ↦ ?_) (fun ic ↦ ?_) i
  · simp only [stackState, interconnectedDrift, Fin.addCases_left, plantDeriv_apply,
      combinedControlInput_def, primaryControlSignal, Pi.add_apply, Matrix.mulVec_add,
      Matrix.mulVec_mulVec]
    have hmul : ((interconnectedInputMatrix P Eu x).mulVec
          (hs (secondaryMeasurement P Cs (plantState x)))) (Fin.castAdd nc ip) =
        ((P.gp (plantState x) * Eu).mulVec (hs (secondaryMeasurement P Cs (plantState x)))) ip := by
      simp [interconnectedInputMatrix, Matrix.mulVec, dotProduct]
    rw [hmul]; ring
  · simp [stackState, interconnectedDrift, primaryControllerDeriv, interconnectedInputMatrix,
      Matrix.mulVec, dotProduct]

/-- When `Eu = 0`, the closed-loop dynamics reduce to `interconnectedDrift P C x a`. -/
theorem interconnected_closedLoop_primary_only {np nc ny nu nxs ns : ℕ}
    (P : ControlPlant np ny nu) (C : DynamicPrimaryController nc ny nu)
    (Cs : Matrix (Fin nxs) (Fin ny) ℝ) (hs : (Fin nxs → ℝ) → (Fin ns → ℝ))
    (x : Fin (np + nc) → ℝ) (a : Fin (nu + ny) → ℝ) :
    stackState
      (plantDeriv P (plantState x)
        (combinedControlInput (primaryControlSignal C (controllerState x) (actuatorAttack a))
          (0 : Matrix (Fin nu) (Fin ns) ℝ) (hs (secondaryMeasurement P Cs (plantState x)))))
      (primaryControllerDeriv C (controllerState x) (P.hp (plantState x)) (sensorAttack a)) =
      interconnectedDrift P C x a := by
  rw [interconnected_closedLoop_eq, interconnectedInputMatrix_zero, Matrix.zero_mulVec, add_zero]

/-- Static state-feedback closed-loop drift `f_p(x_p) + g_p(x_p)(h_c(x_p + a_y) + a_u)`. -/
def stateFeedbackDrift {np nu : ℕ} (P : ControlPlant np np nu)
    (hc : (Fin np → ℝ) → (Fin nu → ℝ)) (xp : Fin np → ℝ) (a : Fin (nu + np) → ℝ) : Fin np → ℝ :=
  P.fp xp + (P.gp xp).mulVec (hc (xp + sensorAttack a) + actuatorAttack a)

/-- Static state-feedback secondary control input matrix `g_p(x_p) E_u`. -/
def stateFeedbackInputMatrix {np nu ns : ℕ} (P : ControlPlant np np nu)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) (xp : Fin np → ℝ) : Matrix (Fin np) (Fin ns) ℝ :=
  P.gp xp * Eu

/-- **Static State-Feedback Closed-Loop Identity**: under static primary state feedback
`u_p = h_c(x_p + a_y) + a_u` and `u = u_p + E_u u_s`, the plant derivative equals
`stateFeedbackDrift P hc xp a + (stateFeedbackInputMatrix P Eu xp).mulVec us`. -/
theorem stateFeedback_closedLoop_eq {np nu ns : ℕ} (P : ControlPlant np np nu)
    (hc : (Fin np → ℝ) → (Fin nu → ℝ)) (Eu : Matrix (Fin nu) (Fin ns) ℝ)
    (us : Fin ns → ℝ) (xp : Fin np → ℝ) (a : Fin (nu + np) → ℝ) :
    plantDeriv P xp (combinedControlInput (hc (xp + sensorAttack a) + actuatorAttack a) Eu us) =
      stateFeedbackDrift P hc xp a + (stateFeedbackInputMatrix P Eu xp).mulVec us := by
  simp only [plantDeriv, combinedControlInput_def, stateFeedbackDrift,
    stateFeedbackInputMatrix, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-! ### Polynomial closed-loop assumption and explicit polynomial realization -/

/-- Standing polynomial closed-loop assumption: `interconnectedDrift P C` is represented by a
polynomial vector field in `(x, a)` and `interconnectedInputMatrix P Eu` by a polynomial matrix
in `x`. -/
def HasPolynomialClosedLoop {np nc ny nu ns : ℕ}
    (P : ControlPlant np ny nu) (C : DynamicPrimaryController nc ny nu)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) : Prop :=
  (∃ fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ,
    ∀ x a, interconnectedDrift P C x a = evalPolyField fPoly x a) ∧
  (∃ gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ),
    ∀ x, interconnectedInputMatrix P Eu x = evalPolyMatrix gPoly x)
theorem hasPolynomialClosedLoop_def {np nc ny nu ns : ℕ}
    (P : ControlPlant np ny nu) (C : DynamicPrimaryController nc ny nu)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) : HasPolynomialClosedLoop P C Eu =
      ((∃ fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ,
        ∀ x a, interconnectedDrift P C x a = evalPolyField fPoly x a) ∧
      (∃ gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ),
        ∀ x, interconnectedInputMatrix P Eu x = evalPolyMatrix gPoly x)) := rfl
@[simp, grind =] theorem hasPolynomialClosedLoop_iff {np nc ny nu ns : ℕ}
    {P : ControlPlant np ny nu} {C : DynamicPrimaryController nc ny nu}
    {Eu : Matrix (Fin nu) (Fin ns) ℝ} : HasPolynomialClosedLoop P C Eu ↔
      (∃ fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ,
        ∀ x a, interconnectedDrift P C x a = evalPolyField fPoly x a) ∧
      (∃ gPoly : Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ),
        ∀ x, interconnectedInputMatrix P Eu x = evalPolyMatrix gPoly x) := Iff.rfl

private lemma eval_aeval_mvPolynomial {σ τ : Type*} (v : τ → ℝ)
    (sub : σ → MvPolynomial τ ℝ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval v (MvPolynomial.aeval sub p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (sub i)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Explicit closed-loop drift polynomial vector `f(x, a) ∈ ℝ^{np + nc}[x, a]` assembled via
`MvPolynomial.aeval` from polynomial representations of `(f_p, g_p, h_p, f_c, h_c)`. -/
noncomputable def closedLoopDriftPoly {np nc ny nu : ℕ}
    (fpPoly : Fin np → MvPolynomial (Fin np) ℝ)
    (gpPoly : Matrix (Fin np) (Fin nu) (MvPolynomial (Fin np) ℝ))
    (hpPoly : Fin ny → MvPolynomial (Fin np) ℝ)
    (fcPoly : Fin nc → MvPolynomial (Fin nc ⊕ Fin ny) ℝ)
    (hcPoly : Fin nu → MvPolynomial (Fin nc) ℝ) :
    Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ :=
  let xpSub : Fin np → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ :=
    fun k ↦ MvPolynomial.X (Sum.inl (Fin.castAdd nc k))
  let xcSub : Fin nc → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ :=
    fun k ↦ MvPolynomial.X (Sum.inl (Fin.natAdd np k))
  let yAttackSub : Fin ny → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ :=
    fun iy ↦ MvPolynomial.aeval xpSub (hpPoly iy) + MvPolynomial.X (Sum.inr (Fin.natAdd nu iy))
  Fin.addCases
    (fun ip ↦ MvPolynomial.aeval xpSub (fpPoly ip) + ∑ iu : Fin nu,
      MvPolynomial.aeval xpSub (gpPoly ip iu) *
        (MvPolynomial.aeval xcSub (hcPoly iu) + MvPolynomial.X (Sum.inr (Fin.castAdd ny iu))))
    (fun ic ↦ MvPolynomial.aeval (Sum.elim xcSub yAttackSub) (fcPoly ic))

/-- Explicit closed-loop input polynomial matrix `g(x) ∈ ℝ^{(np + nc) × ns}[x]` assembled via
`MvPolynomial.aeval` from a polynomial representation of `g_p` and selection matrix `E_u`. -/
noncomputable def closedLoopInputMatrixPoly {np nc nu ns : ℕ}
    (gpPoly : Matrix (Fin np) (Fin nu) (MvPolynomial (Fin np) ℝ))
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) :
    Matrix (Fin (np + nc)) (Fin ns) (MvPolynomial (Fin (np + nc)) ℝ) :=
  let xpSub : Fin np → MvPolynomial (Fin (np + nc)) ℝ := fun k ↦ MvPolynomial.X (Fin.castAdd nc k)
  Matrix.of fun i js ↦ Fin.addCases
    (fun ip ↦ ∑ iu : Fin nu, MvPolynomial.aeval xpSub (gpPoly ip iu) * MvPolynomial.C (Eu iu js))
    (fun _ ↦ 0) i

/-- If `(f_p, g_p, h_p, f_c, h_c)` are given by multivariate polynomials in their respective
arguments, then the interconnected closed-loop system satisfies `HasPolynomialClosedLoop`. -/
theorem hasPolynomialClosedLoop_of_mvPolynomial {np nc ny nu ns : ℕ}
    (P : ControlPlant np ny nu) (C : DynamicPrimaryController nc ny nu)
    (Eu : Matrix (Fin nu) (Fin ns) ℝ) (fpPoly : Fin np → MvPolynomial (Fin np) ℝ)
    (gpPoly : Matrix (Fin np) (Fin nu) (MvPolynomial (Fin np) ℝ))
    (hpPoly : Fin ny → MvPolynomial (Fin np) ℝ)
    (fcPoly : Fin nc → MvPolynomial (Fin nc ⊕ Fin ny) ℝ)
    (hcPoly : Fin nu → MvPolynomial (Fin nc) ℝ)
    (hfp : ∀ xp, P.fp xp = fun i ↦ MvPolynomial.eval xp (fpPoly i))
    (hgp : ∀ xp, P.gp xp = Matrix.of fun i j ↦ MvPolynomial.eval xp (gpPoly i j))
    (hhp : ∀ xp, P.hp xp = fun i ↦ MvPolynomial.eval xp (hpPoly i))
    (hfc : ∀ xc y, C.fc xc y = fun i ↦ MvPolynomial.eval (Sum.elim xc y) (fcPoly i))
    (hhc : ∀ xc, C.hc xc = fun i ↦ MvPolynomial.eval xc (hcPoly i)) :
    HasPolynomialClosedLoop P C Eu := by
  refine ⟨⟨closedLoopDriftPoly fpPoly gpPoly hpPoly fcPoly hcPoly, fun x a ↦ ?_⟩,
    ⟨closedLoopInputMatrixPoly gpPoly Eu, fun x ↦ ?_⟩⟩
  · ext i
    refine Fin.addCases (fun ip ↦ ?_) (fun ic ↦ ?_) i
    · simp only [interconnectedDrift, Fin.addCases_left, Pi.add_apply, evalPolyField_apply,
        evalStateAttack_def, closedLoopDriftPoly, map_add, map_sum, map_mul,
        eval_aeval_mvPolynomial, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
      have hxp : (fun k : Fin np ↦ x (Fin.castAdd nc k)) = plantState x := rfl
      have hxc : (fun k : Fin nc ↦ x (Fin.natAdd np k)) = controllerState x := rfl
      rw [hxp, hxc, hfp (plantState x), hgp (plantState x), hhc (controllerState x)]
      simp [Matrix.mulVec, dotProduct, actuatorAttack]
    · simp only [interconnectedDrift, Fin.addCases_right, evalPolyField_apply,
        evalStateAttack_def, closedLoopDriftPoly, eval_aeval_mvPolynomial]
      rw [hfc (controllerState x) (P.hp (plantState x) + sensorAttack a)]
      refine congrArg (fun v ↦ MvPolynomial.eval v (fcPoly ic)) (funext fun s ↦ ?_)
      cases s with
      | inl k => simp [controllerState]
      | inr iy =>
        simp only [Sum.elim_inr, Sum.elim_inl, map_add, eval_aeval_mvPolynomial,
          MvPolynomial.eval_X]
        have hxp : (fun k : Fin np ↦ x (Fin.castAdd nc k)) = plantState x := rfl
        rw [hxp, hhp (plantState x)]; rfl
  · ext i js
    refine Fin.addCases (fun ip ↦ ?_) (fun ic ↦ ?_) i
    · simp only [interconnectedInputMatrix, Matrix.of_apply, Fin.addCases_left,
        evalPolyMatrix_apply, closedLoopInputMatrixPoly, map_sum, map_mul,
        eval_aeval_mvPolynomial, MvPolynomial.eval_X, MvPolynomial.eval_C]
      have hxp : (fun k : Fin np ↦ x (Fin.castAdd nc k)) = plantState x := rfl
      rw [hxp, hgp (plantState x), Matrix.mul_apply]; rfl
    · simp [interconnectedInputMatrix, closedLoopInputMatrixPoly]

/-! ### Admissible driven trajectories, reachable sets, and system safety -/

/-- An admissible state-attack trajectory pair `(φ, a)` of `ẋ = F(x, a)` from `TSet` under `ARel`:
`φ 0 ∈ TSet`, `(φ t, a t) ∈ ARel` for `t ≥ 0`, `a` bounded on `[0, T]`, and within-domain
derivative `F (φ t) (a t)` within `[0, ∞)` at every `t ≥ 0`. -/
def IsAdmissibleDrivenTrajectory {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (TSet : Set (Fin n → ℝ)) (ARel : Set ((Fin n → ℝ) × (Fin m → ℝ)))
    (φ : ℝ → (Fin n → ℝ)) (a : ℝ → (Fin m → ℝ)) : Prop :=
  φ 0 ∈ TSet ∧ (∀ t, 0 ≤ t → (φ t, a t) ∈ ARel) ∧
    (∀ T, 0 ≤ T → Bornology.IsBounded (a '' Set.Icc 0 T)) ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt φ (F (φ t) (a t)) (Set.Ici 0) t
theorem isAdmissibleDrivenTrajectory_def {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (TSet : Set (Fin n → ℝ)) (ARel : Set ((Fin n → ℝ) × (Fin m → ℝ)))
    (φ : ℝ → (Fin n → ℝ)) (a : ℝ → (Fin m → ℝ)) : IsAdmissibleDrivenTrajectory F TSet ARel φ a =
      (φ 0 ∈ TSet ∧ (∀ t, 0 ≤ t → (φ t, a t) ∈ ARel) ∧
        (∀ T, 0 ≤ T → Bornology.IsBounded (a '' Set.Icc 0 T)) ∧
        ∀ t, 0 ≤ t → HasDerivWithinAt φ (F (φ t) (a t)) (Set.Ici 0) t) := rfl
theorem isAdmissibleDrivenTrajectory_iff {n m : ℕ}
    {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {TSet : Set (Fin n → ℝ)} {ARel : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    {φ : ℝ → (Fin n → ℝ)} {a : ℝ → (Fin m → ℝ)} : IsAdmissibleDrivenTrajectory F TSet ARel φ a ↔
      φ 0 ∈ TSet ∧ (∀ t, 0 ≤ t → (φ t, a t) ∈ ARel) ∧
        (∀ T, 0 ≤ T → Bornology.IsBounded (a '' Set.Icc 0 T)) ∧
        ∀ t, 0 ≤ t → HasDerivWithinAt φ (F (φ t) (a t)) (Set.Ici 0) t := Iff.rfl

/-- Forward reachable set `R_a` of `ẋ = F(x, a)` from initial set `TSet` under `ARel`. -/
def reachableSet {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (TSet : Set (Fin n → ℝ)) (ARel : Set ((Fin n → ℝ) × (Fin m → ℝ))) : Set (Fin n → ℝ) :=
  {y | ∃ φ a, IsAdmissibleDrivenTrajectory F TSet ARel φ a ∧ ∃ t, 0 ≤ t ∧ φ t = y}
theorem reachableSet_def {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (TSet : Set (Fin n → ℝ)) (ARel : Set ((Fin n → ℝ) × (Fin m → ℝ))) : reachableSet F TSet ARel =
      {y | ∃ φ a, IsAdmissibleDrivenTrajectory F TSet ARel φ a ∧ ∃ t, 0 ≤ t ∧ φ t = y} := rfl
@[simp, grind =] theorem mem_reachableSet_iff {n m : ℕ}
    {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {TSet : Set (Fin n → ℝ)} {ARel : Set ((Fin n → ℝ) × (Fin m → ℝ))} {y : Fin n → ℝ} :
    y ∈ reachableSet F TSet ARel ↔
      ∃ φ a, IsAdmissibleDrivenTrajectory F TSet ARel φ a ∧ ∃ t, 0 ≤ t ∧ φ t = y := Iff.rfl

/-- Every trajectory `φ` stays within a prescribed safe set `S` for all `t ≥ 0`. -/
def IsSafeTrajectory {n : ℕ} (S : Set (Fin n → ℝ)) (φ : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ t, 0 ≤ t → φ t ∈ S
theorem isSafeTrajectory_def {n : ℕ} (S : Set (Fin n → ℝ)) (φ : ℝ → (Fin n → ℝ)) :
    IsSafeTrajectory S φ = (∀ t, 0 ≤ t → φ t ∈ S) := rfl
theorem isSafeTrajectory_iff {n : ℕ} {S : Set (Fin n → ℝ)} {φ : ℝ → (Fin n → ℝ)} :
    IsSafeTrajectory S φ ↔ ∀ t, 0 ≤ t → φ t ∈ S := Iff.rfl

/-- Safety of `ẋ = F(x, a)` from `TSet` under `ARel` with respect to safe set `S`. -/
def IsSafeDrivenSystem {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (TSet : Set (Fin n → ℝ)) (ARel : Set ((Fin n → ℝ) × (Fin m → ℝ))) (S : Set (Fin n → ℝ)) :
    Prop := ∀ φ a, IsAdmissibleDrivenTrajectory F TSet ARel φ a → IsSafeTrajectory S φ
theorem isSafeDrivenSystem_def {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (TSet : Set (Fin n → ℝ)) (ARel : Set ((Fin n → ℝ) × (Fin m → ℝ))) (S : Set (Fin n → ℝ)) :
    IsSafeDrivenSystem F TSet ARel S =
      (∀ φ a, IsAdmissibleDrivenTrajectory F TSet ARel φ a → IsSafeTrajectory S φ) := rfl
theorem isSafeDrivenSystem_iff {n m : ℕ} {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {TSet : Set (Fin n → ℝ)} {ARel : Set ((Fin n → ℝ) × (Fin m → ℝ))} {S : Set (Fin n → ℝ)} :
    IsSafeDrivenSystem F TSet ARel S ↔
      ∀ φ a, IsAdmissibleDrivenTrajectory F TSet ARel φ a → IsSafeTrajectory S φ := Iff.rfl

/-- A driven system is safe with respect to `S` if and only if `reachableSet F TSet ARel ⊆ S`. -/
@[simp] theorem isSafeDrivenSystem_iff_reachableSet_subset {n m : ℕ}
    {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {TSet : Set (Fin n → ℝ)} {ARel : Set ((Fin n → ℝ) × (Fin m → ℝ))} {S : Set (Fin n → ℝ)} :
    IsSafeDrivenSystem F TSet ARel S ↔ reachableSet F TSet ARel ⊆ S := by
  refine ⟨fun h y hy ↦ ?_, fun h φ a hadm t ht ↦ h ⟨φ, a, hadm, t, ht, rfl⟩⟩
  obtain ⟨φ, a, hadm, t, ht, rfl⟩ := hy; exact h φ a hadm t ht

/-- Any equilibrium state `x₀ ∈ TSet` with `(x₀, a₀) ∈ ARel` and `F x₀ a₀ = 0` belongs to
`reachableSet F TSet ARel` via the constant trajectory. -/
theorem mem_reachableSet_of_equilibrium {n m : ℕ}
    {F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {TSet : Set (Fin n → ℝ)} {ARel : Set ((Fin n → ℝ) × (Fin m → ℝ))}
    {x₀ : Fin n → ℝ} {a₀ : Fin m → ℝ}
    (hx₀ : x₀ ∈ TSet) (ha₀ : (x₀, a₀) ∈ ARel) (hF : F x₀ a₀ = 0) :
    x₀ ∈ reachableSet F TSet ARel := by
  refine ⟨fun _ ↦ x₀, fun _ ↦ a₀, ⟨hx₀, fun _ _ ↦ ha₀, fun _ _ ↦ ?_, fun t _ ↦ ?_⟩, 0, le_rfl, rfl⟩
  · exact (Bornology.isBounded_singleton (x := a₀)).subset
      (fun _ hy ↦ by obtain ⟨_, _, rfl⟩ := hy; rfl)
  · rw [hF]; exact hasDerivWithinAt_const t (Set.Ici 0) x₀

/-- Any attack signal `a` satisfying `∑ j, a t j ^ 2 ≤ R ^ 2` for `t ≥ 0` is bounded on `[0, T]`. -/
theorem isBounded_attack_of_sum_sq_le {m : ℕ} {a : ℝ → Fin m → ℝ} {R : ℝ}
    (ha : ∀ t, 0 ≤ t → ∑ j : Fin m, a t j ^ 2 ≤ R ^ 2) :
    ∀ T, 0 ≤ T → Bornology.IsBounded (a '' Set.Icc 0 T) := by
  intro T _
  refine Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := |R|).subset ?_
  rintro y ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg R)).mpr fun j ↦ ?_
  have hj_sq : a t j ^ 2 ≤ R ^ 2 :=
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg (a t k)) (Finset.mem_univ j)).trans (ha t ht.1)
  have hsqrt := Real.sqrt_le_sqrt hj_sq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs] at hsqrt

end ProblemFormulation

/-! ### Non-vacuity witnesses on a 2-state cubic nonlinear polynomial control plant -/

section NonVacuityWitnesses

private noncomputable def benchmarkFpPoly : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![-MvPolynomial.X 0 + MvPolynomial.X 1,
    -MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1]

/-- Concrete 2-state cubic nonlinear polynomial plant
`ẋ₁ = -x₁ + x₂`, `ẋ₂ = -x₂ - x₁² x₂ + u`, `y = x₂`. -/
def benchmarkNonlinearPlant : ControlPlant 2 1 1 where
  fp xp := ![-xp 0 + xp 1, -xp 1 - xp 0 ^ 2 * xp 1]
  gp _ := Matrix.of fun i _ ↦ ![0, 1] i
  hp xp := ![xp 1]

private lemma benchmarkNonlinearPlant_fp_eq :
    benchmarkNonlinearPlant.fp = fun xp i ↦ MvPolynomial.eval xp (benchmarkFpPoly i) := by
  ext xp i; fin_cases i <;> simp [benchmarkNonlinearPlant, benchmarkFpPoly]

/-- Dynamic 1-state primary controller `ẋ_c = -x_c + y`, `u_p = -x_c` for
`benchmarkNonlinearPlant`. -/
def benchmarkPrimaryController : DynamicPrimaryController 1 1 1 where
  fc xc y := ![-xc 0 + y 0]
  hc xc := ![-xc 0]

/-- `benchmarkNonlinearPlant` satisfies `IsRegularControlPlant` and has nonlinear drift. -/
theorem isRegularControlPlant_benchmarkNonlinearPlant :
    IsRegularControlPlant benchmarkNonlinearPlant ∧
      benchmarkNonlinearPlant.fp ![1, 1] ≠
        benchmarkNonlinearPlant.fp ![1, 0] + benchmarkNonlinearPlant.fp ![0, 1] := by
  refine ⟨⟨?_, ?_, continuous_const⟩, ?_⟩
  · rw [benchmarkNonlinearPlant_fp_eq]
    exact continuous_pi fun i ↦ MvPolynomial.continuous_eval (benchmarkFpPoly i)
  · ext i; fin_cases i <;> simp [benchmarkNonlinearPlant]
  · intro hlin
    have h1 := congrFun hlin 1
    simp [benchmarkNonlinearPlant] at h1

/-- `benchmarkNonlinearPlant` and `benchmarkPrimaryController` satisfy `HasPolynomialClosedLoop`
via `hasPolynomialClosedLoop_of_mvPolynomial`, and `0` belongs to the closed-loop reachable set. -/
theorem hasPolynomialClosedLoop_benchmarkNonlinearPlant :
    HasPolynomialClosedLoop benchmarkNonlinearPlant benchmarkPrimaryController
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (0 : Fin (2 + 1) → ℝ) ∈
        reachableSet (interconnectedDrift benchmarkNonlinearPlant benchmarkPrimaryController)
          {(0 : Fin (2 + 1) → ℝ)}
          (polyAttackRelation
            (1 - (MvPolynomial.X (Sum.inr 0)) ^ 2 - (MvPolynomial.X (Sum.inr 1)) ^ 2)) := by
  refine ⟨hasPolynomialClosedLoop_of_mvPolynomial
    benchmarkNonlinearPlant benchmarkPrimaryController (1 : Matrix (Fin 1) (Fin 1) ℝ)
    benchmarkFpPoly
    (Matrix.of fun i _ ↦ ![0, (1 : MvPolynomial (Fin 2) ℝ)] i)
    ![MvPolynomial.X 1]
    ![-MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr 0)]
    ![-MvPolynomial.X 0]
    (fun xp ↦ congrFun benchmarkNonlinearPlant_fp_eq xp)
    (fun xp ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [benchmarkNonlinearPlant])
    (fun xp ↦ by ext i; fin_cases i; simp [benchmarkNonlinearPlant])
    (fun xc y ↦ by ext i; fin_cases i; simp [benchmarkPrimaryController])
    (fun xc ↦ by ext i; fin_cases i; simp [benchmarkPrimaryController]),
    mem_reachableSet_of_equilibrium (a₀ := 0) (Set.mem_singleton 0) (by simp) ?_⟩
  ext i
  refine Fin.addCases (fun ip ↦ ?_) (fun ic ↦ ?_) i
  · simp only [interconnectedDrift, Fin.addCases_left, Pi.zero_apply]
    fin_cases ip <;> simp [benchmarkNonlinearPlant, benchmarkPrimaryController]
  · simp only [interconnectedDrift, Fin.addCases_right, Pi.zero_apply]
    fin_cases ic; simp [benchmarkNonlinearPlant, benchmarkPrimaryController]

end NonVacuityWitnesses

end Papers.arxiv_2304_10359
