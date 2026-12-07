module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, Pierre-David
   Letourneau, Dalton Jones, M. Harper Langston, "An Efficient Framework for Global Non-Convex
   Polynomial Optimization with Algebraic Constraints", arXiv:2311.02037,
   https://arxiv.org/abs/2311.02037. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02037.GlobalOptimality

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Benchmark Problem Families and Dimension-Bound Counterexample

Analytical feasible-set characterizations, unique global minimizers, exact local-minima
classifications, and moment-reformulation instantiations for the Elliptical Annulus and
Disjoint Patches constrained polynomial optimization benchmark families in arbitrary positive
dimension `D`, together with the non-degenerate counterexample at `(D, d) = (2, 2)` to the
unshifted polynomial space dimension upper bound.

## Main declarations

* `ellipticalAnnulusObj`, `ellipticalAnnulusConstraint`,
  `zeroLocus_ellipticalAnnulusConstraint_eq_algebraicSubcube`,
  `mem_algebraicSubcube_ellipticalAnnulus_iff`, `isMinOn_ellipticalAnnulusObj`,
  `isMinOn_ellipticalAnnulusObj_iff`, `isLocalMinOn_ellipticalAnnulusObj_iff`, and
  `sInf_reformulationObj_ellipticalAnnulus_eq`: exact feasible-set characterization as the union
  of concentric spheres of radii `1` and `1 / 2` in `[-1, 1]^D`, exact classification of all
  four constrained local minima, unique global minimum `-121 / 100` at `Pi.single 0 (-1)` for
  every `D ≥ 1`, and instantiation on the degree-`4` moment reformulation.
* `disjointPatchesObj`, `disjointPatchesConstraint`,
  `zeroLocus_disjointPatchesConstraint_eq_algebraicSubcube`,
  `mem_algebraicSubcube_disjointPatches_iff`, `natCard_disjointPatches_feasible`,
  `natCard_algebraicSubcube_disjointPatches`, `isMinOn_disjointPatchesObj`,
  `isMinOn_disjointPatchesObj_iff`, `isLocalMinOn_disjointPatchesObj_of_mem`, and
  `sInf_reformulationObj_disjointPatches_eq`: exact feasible-set characterization as
  `{-1/3, 0, 2/3}^D` of cardinality `3 ^ D`, local minimality of every feasible point, unique
  global minimum `-(529 / 900) * D` at `(2/3, ..., 2/3)`, and instantiation on the degree-`3`
  moment reformulation.
* `not_choose_add_le_min_pow_paper`: disproof at `(D, d) = (2, 2)`
  (`Module.finrank ℝ (polySpace 2 2) = 6 > 4 = min (2 ^ 2) (2 ^ 2)`) of the unshifted bound
  `\binom{D + d}{d} \le \min(D^d, d^D)`, contrasted with `choose_add_le_min_pow`.

## Source correspondence

Formalizes `arXiv:2311.02037v2` (`main.tex`), Section 4 and
Section 2.1:
* Section 4.1, Eqs. (25)–(26) (`\label{eqn:ellipticalannulus}`, `main.tex`, lines 395–410):
  `ellipticalAnnulusObj`, `ellipticalAnnulusConstraint`,
  `zeroLocus_ellipticalAnnulusConstraint_eq_algebraicSubcube`,
  `mem_algebraicSubcube_ellipticalAnnulus_iff`, `isMinOn_ellipticalAnnulusObj`,
  `isMinOn_ellipticalAnnulusObj_iff`, `isLocalMinOn_ellipticalAnnulusObj_iff`, and
  `sInf_reformulationObj_ellipticalAnnulus_eq`.
* Section 4.2, Eq. (27) (`\label{eqn:disjointpatches}`, `main.tex`, lines 455–481, 495):
  `disjointPatchesObj`, `disjointPatchesConstraint`,
  `zeroLocus_disjointPatchesConstraint_eq_algebraicSubcube`,
  `mem_algebraicSubcube_disjointPatches_iff`, `natCard_disjointPatches_feasible`,
  `natCard_algebraicSubcube_disjointPatches`, `isMinOn_disjointPatchesObj`,
  `isMinOn_disjointPatchesObj_iff`, `isLocalMinOn_disjointPatchesObj_of_mem`, and
  `sInf_reformulationObj_disjointPatches_eq`.
* Section 2.1, Eq. (4) (`main.tex`, line 155): `not_choose_add_le_min_pow_paper`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2311_02037

open Filter MeasureTheory Set
open scoped Topology

private lemma totalDegree_finset_sum_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (B : ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

section EllipticalAnnulus

/-- Objective polynomial `p(x) = -(x_0 - 1 / 10)^2` of the Elliptical Annulus problem. -/
noncomputable def ellipticalAnnulusObj (D : ℕ) [NeZero D] : MvPolynomial (Fin D) ℝ :=
  -((MvPolynomial.X 0 - MvPolynomial.C (1 / 10 : ℝ)) ^ 2)

/-- Definitional unfolding of `ellipticalAnnulusObj`. -/
theorem ellipticalAnnulusObj_def (D : ℕ) [NeZero D] :
    ellipticalAnnulusObj D = -((MvPolynomial.X 0 - MvPolynomial.C (1 / 10 : ℝ)) ^ 2) := by rfl

/-- Evaluation formula for `ellipticalAnnulusObj`. -/
@[simp, grind =]
theorem eval_ellipticalAnnulusObj (D : ℕ) [NeZero D] (x : Fin D → ℝ) :
    MvPolynomial.eval x (ellipticalAnnulusObj D) = -((x 0 - 1 / 10) ^ 2) := by
  simp [ellipticalAnnulusObj_def]

/-- Total degree of `ellipticalAnnulusObj D` is at most `2`. -/
theorem totalDegree_ellipticalAnnulusObj_le (D : ℕ) [NeZero D] :
    (ellipticalAnnulusObj D).totalDegree ≤ 2 := by
  rw [ellipticalAnnulusObj_def, MvPolynomial.totalDegree_neg]
  refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
  have hsub : (MvPolynomial.X (0 : Fin D) - MvPolynomial.C (1 / 10 : ℝ)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]
    · simp
  omega

/-- Constraint polynomial `g(x) = (∑ i, x_i^2 - 1)(∑ i, x_i^2 - 1 / 4)` of the Elliptical
Annulus problem. -/
noncomputable def ellipticalAnnulusConstraint (D : ℕ) : MvPolynomial (Fin D) ℝ :=
  ((∑ i : Fin D, MvPolynomial.X i ^ 2) - 1) *
    ((∑ i : Fin D, MvPolynomial.X i ^ 2) - MvPolynomial.C (1 / 4 : ℝ))

/-- Definitional unfolding of `ellipticalAnnulusConstraint`. -/
theorem ellipticalAnnulusConstraint_def (D : ℕ) :
    ellipticalAnnulusConstraint D =
      ((∑ i : Fin D, MvPolynomial.X i ^ 2) - 1) *
        ((∑ i : Fin D, MvPolynomial.X i ^ 2) - MvPolynomial.C (1 / 4 : ℝ)) := by rfl

/-- Evaluation formula for `ellipticalAnnulusConstraint`. -/
@[simp, grind =]
theorem eval_ellipticalAnnulusConstraint (D : ℕ) (x : Fin D → ℝ) :
    MvPolynomial.eval x (ellipticalAnnulusConstraint D) =
      ((∑ i : Fin D, x i ^ 2) - 1) * ((∑ i : Fin D, x i ^ 2) - 1 / 4) := by
  simp [ellipticalAnnulusConstraint_def]

/-- Total degree of `ellipticalAnnulusConstraint D` is at most `4`. -/
theorem totalDegree_ellipticalAnnulusConstraint_le (D : ℕ) :
    (ellipticalAnnulusConstraint D).totalDegree ≤ 4 := by
  have hsum : (∑ i : Fin D, (MvPolynomial.X i : MvPolynomial (Fin D) ℝ) ^ 2).totalDegree ≤ 2 := by
    refine totalDegree_finset_sum_le Finset.univ _ 2 fun i _ ↦ ?_
    rw [MvPolynomial.totalDegree_X_pow]
  rw [ellipticalAnnulusConstraint_def]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((∑ i : Fin D, (MvPolynomial.X i : MvPolynomial (Fin D) ℝ) ^ 2) - 1).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le hsum (by simp))
  have h2 :
      ((∑ i : Fin D, (MvPolynomial.X i : MvPolynomial (Fin D) ℝ) ^ 2) -
        MvPolynomial.C (1 / 4 : ℝ)).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le hsum (by simp))
  omega

/-- Membership in the Elliptical Annulus feasible region characterizes points in `[-1, 1]^D`
lying on either the unit sphere `∑ i, x_i^2 = 1` or the concentric sphere `∑ i, x_i^2 = 1 / 4`. -/
theorem mem_algebraicSubcube_ellipticalAnnulus_iff (D : ℕ) (x : Fin D → ℝ) :
    x ∈ algebraicSubcube (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D) ↔
      x ∈ unitHypercube D ∧ ((∑ i : Fin D, x i ^ 2) = 1 ∨ (∑ i : Fin D, x i ^ 2) = 1 / 4) := by
  rw [mem_algebraicSubcube_iff_unitHypercube]
  simp [mul_eq_zero, sub_eq_zero]

/-- The unconstrained zero locus `{x : Fin D → ℝ | eval x (ellipticalAnnulusConstraint D) = 0}`
is automatically contained in `[-1, 1]^D` and coincides with `algebraicSubcube`. -/
theorem zeroLocus_ellipticalAnnulusConstraint_eq_algebraicSubcube (D : ℕ) :
    {x : Fin D → ℝ | MvPolynomial.eval x (ellipticalAnnulusConstraint D) = 0} =
      algebraicSubcube (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D) := by
  ext x
  rw [Set.mem_ofPred_eq, mem_algebraicSubcube_ellipticalAnnulus_iff]
  constructor
  · intro h0
    rw [eval_ellipticalAnnulusConstraint, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h0
    have hsum_le : ∑ i : Fin D, x i ^ 2 ≤ 1 := by
      rcases h0 with h1 | h2 <;> linarith
    refine ⟨(mem_unitHypercube_iff D x).mpr fun i ↦ ?_, h0⟩
    have hxi_sq : x i ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans hsum_le
    exact ⟨by nlinarith [sq_nonneg (x i + 1)], by nlinarith [sq_nonneg (x i - 1)]⟩
  · rintro ⟨_, h0⟩
    rw [eval_ellipticalAnnulusConstraint, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    exact h0

/-- Global minimizer `x^* = (-1, 0, ..., 0)` of the Elliptical Annulus problem. -/
noncomputable def ellipticalAnnulusMinPoint (D : ℕ) [NeZero D] : Fin D → ℝ :=
  Pi.single 0 (-1)

/-- `ellipticalAnnulusMinPoint D` lies in the Elliptical Annulus feasible set. -/
theorem ellipticalAnnulusMinPoint_mem_algebraicSubcube (D : ℕ) [NeZero D] :
    ellipticalAnnulusMinPoint D ∈
      algebraicSubcube (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D) := by
  rw [mem_algebraicSubcube_ellipticalAnnulus_iff]
  refine ⟨?_, Or.inl ?_⟩
  · rw [mem_unitHypercube_iff]
    intro i
    by_cases hi : i = 0
    · subst hi
      simp [ellipticalAnnulusMinPoint]
    · simp [ellipticalAnnulusMinPoint, hi]
  · rw [Finset.sum_eq_single 0]
    · simp [ellipticalAnnulusMinPoint]
    · intro i _ hi
      simp [ellipticalAnnulusMinPoint, hi]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0

/-- Objective value at `ellipticalAnnulusMinPoint D` equals `-121 / 100` (`-1.21`). -/
theorem eval_ellipticalAnnulusMinPoint (D : ℕ) [NeZero D] :
    MvPolynomial.eval (ellipticalAnnulusMinPoint D) (ellipticalAnnulusObj D) =
      -(121 / 100 : ℝ) := by
  simp only [eval_ellipticalAnnulusObj, ellipticalAnnulusMinPoint, Pi.single_eq_same]
  norm_num

/-- `ellipticalAnnulusMinPoint D` is a global minimizer of `ellipticalAnnulusObj D` on the
Elliptical Annulus feasible region in any positive dimension `D`. -/
theorem isMinOn_ellipticalAnnulusObj (D : ℕ) [NeZero D] :
    IsMinOn (fun x : Fin D → ℝ ↦ MvPolynomial.eval x (ellipticalAnnulusObj D))
      (algebraicSubcube (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D))
      (ellipticalAnnulusMinPoint D) := by
  intro x hx
  change MvPolynomial.eval (ellipticalAnnulusMinPoint D) (ellipticalAnnulusObj D) ≤
    MvPolynomial.eval x (ellipticalAnnulusObj D)
  rw [eval_ellipticalAnnulusMinPoint, eval_ellipticalAnnulusObj]
  rw [mem_algebraicSubcube_ellipticalAnnulus_iff, mem_unitHypercube_iff] at hx
  have hx0_lo : -1 ≤ x 0 := (hx.1 0).1
  have hx0_hi : x 0 ≤ 1 := (hx.1 0).2
  nlinarith

/-- `ellipticalAnnulusMinPoint D` is the unique global minimizer of `ellipticalAnnulusObj D` on
the Elliptical Annulus feasible region in any positive dimension `D`. -/
theorem isMinOn_ellipticalAnnulusObj_iff (D : ℕ) [NeZero D] (x : Fin D → ℝ) :
    x ∈ algebraicSubcube (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D) ∧
      IsMinOn (fun y : Fin D → ℝ ↦ MvPolynomial.eval y (ellipticalAnnulusObj D))
        (algebraicSubcube (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D)) x ↔
      x = ellipticalAnnulusMinPoint D := by
  constructor
  · rintro ⟨hx, hmin⟩
    have hle : MvPolynomial.eval x (ellipticalAnnulusObj D) ≤
        MvPolynomial.eval (ellipticalAnnulusMinPoint D) (ellipticalAnnulusObj D) :=
      hmin (ellipticalAnnulusMinPoint_mem_algebraicSubcube D)
    rw [eval_ellipticalAnnulusObj, eval_ellipticalAnnulusMinPoint] at hle
    rw [mem_algebraicSubcube_ellipticalAnnulus_iff, mem_unitHypercube_iff] at hx
    have hx0_lo : -1 ≤ x 0 := (hx.1 0).1
    have hx0_hi : x 0 ≤ 1 := (hx.1 0).2
    have hx0_eq : x 0 = -1 := by nlinarith
    have hsum_split : ∑ i : Fin D, x i ^ 2 =
        x 0 ^ 2 + ∑ i ∈ Finset.univ.erase 0, x i ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ 2) (Finset.mem_univ 0)).symm
    have hrest_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase 0, x i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
    have hrest_zero : ∑ i ∈ Finset.univ.erase 0, x i ^ 2 = 0 := by
      rcases hx.2 with h1 | h2 <;> nlinarith
    have hrest_each : ∀ i ∈ Finset.univ.erase 0, x i = 0 := by
      intro i hi
      have hsq : x i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j)).mp hrest_zero i hi
      exact sq_eq_zero_iff.mp hsq
    ext i
    by_cases hi : i = 0
    · subst hi
      simp [ellipticalAnnulusMinPoint, hx0_eq]
    · simp [ellipticalAnnulusMinPoint, hi,
        hrest_each i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
  · rintro rfl
    exact ⟨ellipticalAnnulusMinPoint_mem_algebraicSubcube D, isMinOn_ellipticalAnnulusObj D⟩

private lemma isLocalMinOn_ellipticalAnnulus_single (D : ℕ) [NeZero D] {r s : ℝ}
    (hr : r = 1 ∨ r = 1 / 2) (hs : s = -1 ∨ s = 1) :
    IsLocalMinOn (fun y : Fin D → ℝ ↦ MvPolynomial.eval y (ellipticalAnnulusObj D))
      (algebraicSubcube (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D))
      (Pi.single 0 (s * r)) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  let x : Fin D → ℝ := Pi.single 0 (s * r)
  have hx0 : x 0 = s * r := by simp [x]
  have hx_sum : ∑ i : Fin D, x i ^ 2 = r ^ 2 := by
    rw [Finset.sum_eq_single 0]
    · rw [hx0]
      rcases hs with rfl | rfl <;> ring
    · intro i _ hi
      simp [x, hi]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  let δ : ℝ := min (1 / (4 * (D : ℝ))) (1 / 4)
  have hδ : 0 < δ := by
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    exact lt_min (by positivity) (by norm_num)
  rw [IsLocalMinOn, IsMinFilter, Metric.nhdsWithin_basis_ball.eventually_iff]
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rcases hy with ⟨hy_ball, hy_sub⟩
  change MvPolynomial.eval x (ellipticalAnnulusObj D) ≤
    MvPolynomial.eval y (ellipticalAnnulusObj D)
  rw [eval_ellipticalAnnulusObj, eval_ellipticalAnnulusObj, hx0]
  have hy_coord : ∀ i : Fin D, |y i - x i| < δ := fun i ↦
    (dist_pi_lt_iff hδ).mp hy_ball i
  rw [mem_algebraicSubcube_ellipticalAnnulus_iff, mem_unitHypercube_iff] at hy_sub
  have hy_sum_eq : ∑ i : Fin D, y i ^ 2 = r ^ 2 := by
    have hdiff_le : |∑ i : Fin D, y i ^ 2 - ∑ i : Fin D, x i ^ 2| ≤ 1 / 2 := by
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ i : Fin D, (y i ^ 2 - x i ^ 2)|
            ≤ ∑ i : Fin D, |y i ^ 2 - x i ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin D, (1 / (2 * (D : ℝ))) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h1 : |y i - x i| ≤ 1 / (4 * (D : ℝ)) :=
                (hy_coord i).le.trans (min_le_left _ _)
              have hx_abs : |x i| ≤ 1 := by
                by_cases hi : i = 0
                · subst hi
                  rw [hx0]
                  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num
                · simp [x, hi]
              have hy_abs : |y i| ≤ 1 := abs_le.mpr (hy_sub.1 i)
              have h2 : |y i + x i| ≤ 2 :=
                (abs_add_le (y i) (x i)).trans (by linarith)
              calc
                |y i ^ 2 - x i ^ 2| = |(y i - x i) * (y i + x i)| := by ring_nf
                _ = |y i - x i| * |y i + x i| := abs_mul _ _
                _ ≤ (1 / (4 * (D : ℝ))) * 2 :=
                      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                _ = 1 / (2 * (D : ℝ)) := by ring
        _ = (D : ℝ) * (1 / (2 * (D : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = 1 / 2 := by
              have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
              field_simp [hD_ne]
    rw [hx_sum] at hdiff_le
    have hbounds := abs_le.mp hdiff_le
    rcases hr with rfl | rfl <;> rcases hy_sub.2 with hy1 | hy2 <;> linarith
  have hy0_sq : y 0 ^ 2 ≤ r ^ 2 :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ 0)).trans_eq hy_sum_eq
  have hy0_close : |y 0 - s * r| < 1 / 4 := by
    rw [← hx0]
    exact (hy_coord 0).trans_le (min_le_right _ _)
  have hy0_close_bounds := abs_lt.mp hy0_close
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> nlinarith

/-- In any positive dimension `D`, the Elliptical Annulus problem has exactly four constrained
local minima: `Pi.single 0 (-1)`, `Pi.single 0 1`, `Pi.single 0 (-1 / 2)`, and
`Pi.single 0 (1 / 2)`. -/
theorem isLocalMinOn_ellipticalAnnulusObj_iff (D : ℕ) [NeZero D] {x : Fin D → ℝ}
    (hx : x ∈ algebraicSubcube (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D)) :
    IsLocalMinOn (fun y : Fin D → ℝ ↦ MvPolynomial.eval y (ellipticalAnnulusObj D))
      (algebraicSubcube (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D)) x ↔
      x = Pi.single 0 (-1) ∨ x = Pi.single 0 1 ∨
        x = Pi.single 0 (-(1 / 2 : ℝ)) ∨ x = Pi.single 0 (1 / 2 : ℝ) := by
  constructor
  · intro hloc
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne1, hne2, hne3, hne4⟩
    have hx_sphere := (mem_algebraicSubcube_ellipticalAnnulus_iff D x).mp hx
    have hsum_split : ∑ i : Fin D, x i ^ 2 =
        x 0 ^ 2 + ∑ i ∈ Finset.univ.erase 0, x i ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ 2) (Finset.mem_univ 0)).symm
    have hrest_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase 0, x i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
    have hrest_pos : 0 < ∑ i ∈ Finset.univ.erase 0, x i ^ 2 := by
      refine lt_of_le_of_ne hrest_nonneg ?_
      intro hzero
      have hrest_each : ∀ i ∈ Finset.univ.erase 0, x i = 0 := by
        intro i hi
        have hsq : x i ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j)).mp hzero.symm i hi
        exact sq_eq_zero_iff.mp hsq
      have hx_single : x = Pi.single 0 (x 0) := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi, hrest_each i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
      rw [← hzero, add_zero] at hsum_split
      rcases hx_sphere.2 with h1 | h2
      · rw [h1] at hsum_split
        have hx0_cases : x 0 = 1 ∨ x 0 = -1 := sq_eq_one_iff.mp hsum_split.symm
        rcases hx0_cases with hx0_pos | hx0_neg
        · exact hne2 (by rw [hx_single, hx0_pos])
        · exact hne1 (by rw [hx_single, hx0_neg])
      · rw [h2] at hsum_split
        have hx0_cases : x 0 = 1 / 2 ∨ x 0 = -(1 / 2 : ℝ) := by
          have hfac : (x 0 - 1 / 2) * (x 0 + 1 / 2) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with ha | hb
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        rcases hx0_cases with hx0_pos | hx0_neg
        · exact hne4 (by rw [hx_single, hx0_pos])
        · exact hne3 (by rw [hx_single, hx0_neg])
    have hex_k : ∃ k ∈ Finset.univ.erase 0, x k ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i ∈ Finset.univ.erase 0, x i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hall i hi]
      linarith
    obtain ⟨k, hk_mem, hxk_ne⟩ := hex_k
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk_mem).1
    have hxk_sq_pos : 0 < x k ^ 2 := sq_pos_of_ne_zero hxk_ne
    have hxk_abs_pos : 0 < |x k| := abs_pos.mpr hxk_ne
    rw [IsLocalMinOn, IsMinFilter, Metric.nhdsWithin_basis_ball.eventually_iff] at hloc
    obtain ⟨δ, hδ, hball⟩ := hloc
    let σ : ℝ := if x 0 ≤ 1 / 10 then -1 else 1
    have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hσ_sign : 0 ≤ σ * (x 0 - 1 / 10) := by
      dsimp [σ]
      split_ifs with hle <;> nlinarith
    let τ : ℝ := if 0 ≤ x k then 1 else -1
    have hτ_sq : τ ^ 2 = 1 := by dsimp [τ]; split_ifs <;> norm_num
    have hτ_xk : τ * x k = |x k| := by
      dsimp [τ]
      split_ifs with hle
      · rw [one_mul, abs_of_nonneg hle]
      · push Not at hle
        rw [abs_of_neg hle]; ring
    let M : ℝ := 2 * |x 0| + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := min (min (1 / 2) (δ / 2)) (min (x k ^ 2 / (2 * M)) (δ * |x k| / (2 * M)))
    have ht_pos : 0 < t := by positivity
    have ht_lt_δ : t < δ :=
      (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
    have ht_le_half : t ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hMt_lt_sq : M * t < x k ^ 2 := by
      have ht1 : t ≤ x k ^ 2 / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : M * t ≤ x k ^ 2 / 2 := by
        calc M * t ≤ M * (x k ^ 2 / (2 * M)) := mul_le_mul_of_nonneg_left ht1 hM_pos.le
          _ = x k ^ 2 / 2 := by field_simp [hM_pos.ne']
      linarith
    have hMt_lt_δxk : M * t < δ * |x k| := by
      have ht2 : t ≤ δ * |x k| / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : M * t ≤ δ * |x k| / 2 := by
        calc M * t ≤ M * (δ * |x k| / (2 * M)) := mul_le_mul_of_nonneg_left ht2 hM_pos.le
          _ = δ * |x k| / 2 := by field_simp [hM_pos.ne']
      have hδxk_pos : 0 < δ * |x k| := mul_pos hδ hxk_abs_pos
      linarith
    have hpert_abs_le : |2 * σ * x 0 * t + t ^ 2| ≤ M * t := by
      have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
      have h1 : |2 * σ * x 0 * t| ≤ 2 * |x 0| * t := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, hσ_abs, mul_one, abs_of_pos ht_pos]
      have h2 : |t ^ 2| ≤ 1 * t := by
        rw [abs_of_nonneg (sq_nonneg t)]
        nlinarith
      calc |2 * σ * x 0 * t + t ^ 2|
          ≤ |2 * σ * x 0 * t| + |t ^ 2| := abs_add_le _ _
        _ ≤ 2 * |x 0| * t + 1 * t := add_le_add h1 h2
        _ = M * t := by dsimp only [M]; ring
    have hpert_le : 2 * σ * x 0 * t + t ^ 2 ≤ M * t :=
      (le_abs_self _).trans hpert_abs_le
    have hpert_neg_le : -(2 * σ * x 0 * t + t ^ 2) ≤ M * t :=
      (neg_le_abs _).trans hpert_abs_le
    let u : ℝ := x k ^ 2 - (2 * σ * x 0 * t + t ^ 2)
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    let y : Fin D → ℝ := fun i ↦
      if i = 0 then x 0 + σ * t else if i = k then τ * Real.sqrt u else x i
    have hy0 : y 0 = x 0 + σ * t := by simp [y]
    have hyk : y k = τ * Real.sqrt u := by simp [y, hk0]
    have hy_other : ∀ i : Fin D, i ≠ 0 → i ≠ k → y i = x i := fun i hi0 hik ↦ by
      simp [y, hi0, hik]
    have hy_sq_pair : y 0 ^ 2 + y k ^ 2 = x 0 ^ 2 + x k ^ 2 := by
      rw [hy0, hyk, mul_pow, hτ_sq, one_mul, Real.sq_sqrt hu_pos.le]
      dsimp only [u]
      calc (x 0 + σ * t) ^ 2 + (x k ^ 2 - (2 * σ * x 0 * t + t ^ 2))
          = x 0 ^ 2 + σ ^ 2 * t ^ 2 + x k ^ 2 - t ^ 2 := by ring
        _ = x 0 ^ 2 + x k ^ 2 := by rw [hσ_sq]; ring
    have hy_sum : ∑ i : Fin D, y i ^ 2 = ∑ i : Fin D, x i ^ 2 := by
      have hsplit_y : ∑ i : Fin D, y i ^ 2 =
          y 0 ^ 2 + (y k ^ 2 + ∑ i ∈ (Finset.univ.erase 0).erase k, y i ^ 2) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ y i ^ 2) (Finset.mem_univ 0),
          ← Finset.add_sum_erase (Finset.univ.erase 0) (fun i ↦ y i ^ 2) hk_mem]
      have hsplit_x : ∑ i : Fin D, x i ^ 2 =
          x 0 ^ 2 + (x k ^ 2 + ∑ i ∈ (Finset.univ.erase 0).erase k, x i ^ 2) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ 2) (Finset.mem_univ 0),
          ← Finset.add_sum_erase (Finset.univ.erase 0) (fun i ↦ x i ^ 2) hk_mem]
      have hrest_eq : ∑ i ∈ (Finset.univ.erase 0).erase k, y i ^ 2 =
          ∑ i ∈ (Finset.univ.erase 0).erase k, x i ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [hy_other i hi0 hik]
      rw [hsplit_y, hsplit_x, hrest_eq]
      linarith
    have hy_mem : y ∈ algebraicSubcube (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D) := by
      rw [← zeroLocus_ellipticalAnnulusConstraint_eq_algebraicSubcube, Set.mem_ofPred_eq,
        eval_ellipticalAnnulusConstraint, hy_sum]
      rw [← zeroLocus_ellipticalAnnulusConstraint_eq_algebraicSubcube, Set.mem_ofPred_eq,
        eval_ellipticalAnnulusConstraint] at hx
      exact hx
    have hy_dist : dist y x < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      rw [Real.dist_eq]
      by_cases hi0 : i = 0
      · subst hi0
        rw [hy0]
        have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
        calc |(x 0 + σ * t) - x 0| = |σ| * |t| := by rw [add_sub_cancel_left, abs_mul]
          _ = t := by rw [hσ_abs, one_mul, abs_of_pos ht_pos]
          _ < δ := ht_lt_δ
      · by_cases hik : i = k
        · rw [hik, hyk]
          have hsqrt_nonneg : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
          have hdiff_eq : |τ * Real.sqrt u - x k| = |Real.sqrt u - (|x k|)| := by
            have h1 : τ * (τ * Real.sqrt u - x k) = Real.sqrt u - |x k| := by
              calc τ * (τ * Real.sqrt u - x k) = τ ^ 2 * Real.sqrt u - τ * x k := by ring
                _ = Real.sqrt u - |x k| := by rw [hτ_sq, one_mul, hτ_xk]
            have hτ_abs : |τ| = 1 := by dsimp [τ]; split_ifs <;> norm_num
            calc |τ * Real.sqrt u - x k| = |τ| * |τ * Real.sqrt u - x k| := by rw [hτ_abs, one_mul]
              _ = |τ * (τ * Real.sqrt u - x k)| := (abs_mul _ _).symm
              _ = |Real.sqrt u - (|x k|)| := by rw [h1]
          rw [hdiff_eq, abs_lt]
          have hsq_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
          have hsq_xk : |x k| ^ 2 = x k ^ 2 := sq_abs (x k)
          have hbound_lo : |x k| ^ 2 - Real.sqrt u ^ 2 < δ * |x k| := by
            rw [hsq_u, hsq_xk]
            dsimp only [u]
            linarith
          have hbound_hi : Real.sqrt u ^ 2 - |x k| ^ 2 < δ * |x k| := by
            rw [hsq_u, hsq_xk]
            dsimp only [u]
            linarith
          constructor <;> nlinarith
        · rw [hy_other i hi0 hik, sub_self, abs_zero]
          exact hδ
    have hobj_le := hball ⟨hy_dist, hy_mem⟩
    change MvPolynomial.eval x (ellipticalAnnulusObj D) ≤
      MvPolynomial.eval y (ellipticalAnnulusObj D) at hobj_le
    rw [eval_ellipticalAnnulusObj, eval_ellipticalAnnulusObj, hy0] at hobj_le
    have hstrict : ((x 0 - 1 / 10) ^ 2) < ((x 0 + σ * t - 1 / 10) ^ 2) := by
      calc (x 0 - 1 / 10) ^ 2
          < (x 0 - 1 / 10) ^ 2 + 2 * (σ * (x 0 - 1 / 10)) * t + t ^ 2 := by nlinarith
        _ = (x 0 - 1 / 10) ^ 2 + 2 * (σ * (x 0 - 1 / 10)) * t + σ ^ 2 * t ^ 2 := by
              rw [hσ_sq, one_mul]
        _ = (x 0 + σ * t - 1 / 10) ^ 2 := by ring
    linarith
  · rintro (rfl | rfl | rfl | rfl)
    · simpa using isLocalMinOn_ellipticalAnnulus_single D (Or.inl rfl) (Or.inl rfl)
    · simpa using isLocalMinOn_ellipticalAnnulus_single D (Or.inl rfl) (Or.inr rfl)
    · simpa using isLocalMinOn_ellipticalAnnulus_single D (Or.inr rfl) (Or.inl rfl)
    · simpa using isLocalMinOn_ellipticalAnnulus_single D (Or.inr rfl) (Or.inr rfl)

/-- The global minimum value of both the Elliptical Annulus problem and its degree-`4` moment
reformulation is `-121 / 100`, and `pointMomentLift (ellipticalAnnulusMinPoint D)` satisfies the
two-component local-minimality characterization. -/
theorem sInf_reformulationObj_ellipticalAnnulus_eq (D : ℕ) [NeZero D] :
    sInf (reformulationObj (ellipticalAnnulusObj D) ''
        ReformulationFeasible D 4 2 1 (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D)) =
      -(121 / 100 : ℝ) ∧
      ∀ l : Fin 2,
        compMass (pointMomentLift (d := 4) (L := 2) (ellipticalAnnulusMinPoint D) l) ≠ 0 →
          IsLocalMinOn (reformulationObj (ellipticalAnnulusObj D))
            (ReformulationFeasible D 4 2 1 (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D))
            (normalizedComponent
              (pointMomentLift (d := 4) (L := 2) (ellipticalAnnulusMinPoint D)) l) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hobj_deg := totalDegree_ellipticalAnnulusObj_le D
  have hp : (ellipticalAnnulusObj D).totalDegree ≤ 2 * 4 := by omega
  have hcon_deg := totalDegree_ellipticalAnnulusConstraint_le D
  have hg : ∀ j : Fin 1, ((fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D) j).totalDegree ≤ 4 :=
    fun _ ↦ by dsimp only; omega
  have hxStar_mem := ellipticalAnnulusMinPoint_mem_algebraicSubcube D
  have hmin_x := isMinOn_ellipticalAnnulusObj D
  have hne :
      (algebraicSubcube (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D)).Nonempty :=
    ⟨_, hxStar_mem⟩
  have hsInf_x :
      sInf ((fun x : Fin D → ℝ ↦ MvPolynomial.eval x (ellipticalAnnulusObj D)) ''
          algebraicSubcube (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D)) =
        -(121 / 100 : ℝ) := by
    apply le_antisymm
    · calc
        sInf ((fun x : Fin D → ℝ ↦ MvPolynomial.eval x (ellipticalAnnulusObj D)) ''
            algebraicSubcube (fun _ : Fin 1 ↦ ellipticalAnnulusConstraint D))
            ≤ MvPolynomial.eval (ellipticalAnnulusMinPoint D) (ellipticalAnnulusObj D) :=
          csInf_le (bddBelow_eval_algebraicSubcube _ _) ⟨_, hxStar_mem, rfl⟩
        _ = -(121 / 100 : ℝ) := eval_ellipticalAnnulusMinPoint D
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [← eval_ellipticalAnnulusMinPoint D]
      exact hmin_x hx
  refine ⟨?_, ?_⟩
  · rw [sInf_reformulationObj_eq_sInf_algebraicSubcube hD hp hg hne, hsInf_x]
  · have hlift_feas :=
      pointMomentLift_mem_reformulationFeasible_of_mem_algebraicSubcube (L := 2) hD hg hxStar_mem
    have hlift_min := isMinOn_reformulationObj_pointMomentLift (L := 2) hD hp hg _ hmin_x
    exact (isMinOn_reformulationObj_iff_forall_isLocalMinOn_normalizedComponent hD
      (ellipticalAnnulusObj D) hlift_feas).mp hlift_min

end EllipticalAnnulus

section DisjointPatches

/-- Objective polynomial `p(x) = -∑ i, (x_i + 1 / 10)^2` of the Disjoint Patches problem. -/
noncomputable def disjointPatchesObj (D : ℕ) : MvPolynomial (Fin D) ℝ :=
  -∑ i : Fin D, (MvPolynomial.X i + MvPolynomial.C (1 / 10 : ℝ)) ^ 2

/-- Definitional unfolding of `disjointPatchesObj`. -/
theorem disjointPatchesObj_def (D : ℕ) :
    disjointPatchesObj D =
      -∑ i : Fin D, (MvPolynomial.X i + MvPolynomial.C (1 / 10 : ℝ)) ^ 2 := by rfl

/-- Evaluation formula for `disjointPatchesObj`. -/
@[simp, grind =]
theorem eval_disjointPatchesObj (D : ℕ) (x : Fin D → ℝ) :
    MvPolynomial.eval x (disjointPatchesObj D) = -∑ i : Fin D, (x i + 1 / 10) ^ 2 := by
  simp [disjointPatchesObj_def]

/-- Total degree of `disjointPatchesObj D` is at most `2`. -/
theorem totalDegree_disjointPatchesObj_le (D : ℕ) :
    (disjointPatchesObj D).totalDegree ≤ 2 := by
  rw [disjointPatchesObj_def, MvPolynomial.totalDegree_neg]
  refine totalDegree_finset_sum_le Finset.univ _ 2 fun i _ ↦ ?_
  refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
  have hadd : (MvPolynomial.X i + MvPolynomial.C (1 / 10 : ℝ)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]
    · simp
  omega

/-- Coordinate constraint polynomial `g^{(i)}(x) = (x_i + 1 / 3) x_i (x_i - 2 / 3)` of the
Disjoint Patches problem. -/
noncomputable def disjointPatchesConstraint (D : ℕ) (i : Fin D) : MvPolynomial (Fin D) ℝ :=
  (MvPolynomial.X i + MvPolynomial.C (1 / 3 : ℝ)) * MvPolynomial.X i *
    (MvPolynomial.X i - MvPolynomial.C (2 / 3 : ℝ))

/-- Definitional unfolding of `disjointPatchesConstraint`. -/
theorem disjointPatchesConstraint_def (D : ℕ) (i : Fin D) :
    disjointPatchesConstraint D i =
      (MvPolynomial.X i + MvPolynomial.C (1 / 3 : ℝ)) * MvPolynomial.X i *
        (MvPolynomial.X i - MvPolynomial.C (2 / 3 : ℝ)) := by rfl

/-- Evaluation formula for `disjointPatchesConstraint`. -/
@[simp, grind =]
theorem eval_disjointPatchesConstraint (D : ℕ) (i : Fin D) (x : Fin D → ℝ) :
    MvPolynomial.eval x (disjointPatchesConstraint D i) =
      (x i + 1 / 3) * x i * (x i - 2 / 3) := by
  simp [disjointPatchesConstraint_def]

/-- Total degree of `disjointPatchesConstraint D i` is at most `3`. -/
theorem totalDegree_disjointPatchesConstraint_le (D : ℕ) (i : Fin D) :
    (disjointPatchesConstraint D i).totalDegree ≤ 3 := by
  have hX : (MvPolynomial.X i : MvPolynomial (Fin D) ℝ).totalDegree = 1 :=
    MvPolynomial.totalDegree_X i
  have h1 : (MvPolynomial.X i + MvPolynomial.C (1 / 3 : ℝ)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by simp))
  have h2 : (MvPolynomial.X i - MvPolynomial.C (2 / 3 : ℝ)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by omega) (by simp))
  rw [disjointPatchesConstraint_def]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h12 :
      ((MvPolynomial.X i + MvPolynomial.C (1 / 3 : ℝ)) * MvPolynomial.X i).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  omega

/-- Membership in the Disjoint Patches feasible region characterizes points `x : Fin D → ℝ`
whose coordinates lie in `{-1 / 3, 0, 2 / 3}`. -/
theorem mem_algebraicSubcube_disjointPatches_iff (D : ℕ) (x : Fin D → ℝ) :
    x ∈ algebraicSubcube (disjointPatchesConstraint D) ↔
      ∀ i : Fin D, x i = -(1 / 3 : ℝ) ∨ x i = 0 ∨ x i = (2 / 3 : ℝ) := by
  rw [mem_algebraicSubcube_iff_unitHypercube, mem_unitHypercube_iff]
  constructor
  · rintro ⟨_, hg⟩ i
    have h0 := hg i
    rw [eval_disjointPatchesConstraint, mul_eq_zero, mul_eq_zero] at h0
    rcases h0 with (h1 | h2) | h3
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by linarith))
  · intro hx
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases hx i with h1 | h2 | h3
      · rw [h1]; constructor <;> norm_num
      · rw [h2]; constructor <;> norm_num
      · rw [h3]; constructor <;> norm_num
    · rw [eval_disjointPatchesConstraint]
      rcases hx i with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]

/-- The unconstrained zero locus `{x : Fin D → ℝ | ∀ i, eval x (disjointPatchesConstraint D i) = 0}`
is automatically contained in `[-1, 1]^D` and coincides with `algebraicSubcube`. -/
theorem zeroLocus_disjointPatchesConstraint_eq_algebraicSubcube (D : ℕ) :
    {x : Fin D → ℝ | ∀ i : Fin D, MvPolynomial.eval x (disjointPatchesConstraint D i) = 0} =
      algebraicSubcube (disjointPatchesConstraint D) := by
  ext x
  rw [Set.mem_ofPred_eq, mem_algebraicSubcube_iff_unitHypercube]
  refine ⟨fun hg ↦ ⟨?_, hg⟩, fun hx ↦ hx.2⟩
  have hcoords : ∀ i : Fin D, x i = -(1 / 3 : ℝ) ∨ x i = 0 ∨ x i = (2 / 3 : ℝ) := by
    intro i
    have h0 := hg i
    rw [eval_disjointPatchesConstraint, mul_eq_zero, mul_eq_zero] at h0
    rcases h0 with (h1 | h2) | h3
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by linarith))
  rw [mem_unitHypercube_iff]
  intro i
  rcases hcoords i with h1 | h2 | h3
  · rw [h1]; constructor <;> norm_num
  · rw [h2]; constructor <;> norm_num
  · rw [h3]; constructor <;> norm_num

/-- The discrete feasible region of the Disjoint Patches problem has cardinality `3 ^ D`. -/
theorem natCard_disjointPatches_feasible (D : ℕ) :
    Nat.card {x : Fin D → ℝ // ∀ i : Fin D, x i = -(1 / 3 : ℝ) ∨ x i = 0 ∨ x i = (2 / 3 : ℝ)} =
      3 ^ D := by
  let S := {t : ℝ // t = -(1 / 3 : ℝ) ∨ t = 0 ∨ t = (2 / 3 : ℝ)}
  let e : Fin 3 ≃ S :=
    { toFun := fun k ↦ match k with
        | 0 => ⟨-(1 / 3 : ℝ), Or.inl rfl⟩
        | 1 => ⟨0, Or.inr (Or.inl rfl)⟩
        | 2 => ⟨2 / 3, Or.inr (Or.inr rfl)⟩
      invFun := fun s ↦ if s.1 = -(1 / 3 : ℝ) then 0 else if s.1 = 0 then 1 else 2
      left_inv := fun k ↦ by fin_cases k <;> simp ; norm_num
      right_inv := fun ⟨t, ht⟩ ↦ by
        rcases ht with rfl | rfl | rfl <;> ext <;> simp ; norm_num }
  let ePi : {x : Fin D → ℝ // ∀ i : Fin D, x i = -(1 / 3 : ℝ) ∨ x i = 0 ∨ x i = (2 / 3 : ℝ)} ≃
      (Fin D → Fin 3) :=
    { toFun := fun x i ↦ e.symm ⟨x.1 i, x.2 i⟩
      invFun := fun f ↦ ⟨fun i ↦ (e (f i)).1, fun i ↦ (e (f i)).2⟩
      left_inv := fun x ↦ by
        ext i
        simp
      right_inv := fun f ↦ by
        ext i
        exact congrArg Fin.val (e.symm_apply_apply (f i)) }
  rw [Nat.card_congr ePi, Nat.card_fun, Nat.card_fin, Nat.card_fin]

/-- `algebraicSubcube (disjointPatchesConstraint D)` has cardinality `3 ^ D`. -/
theorem natCard_algebraicSubcube_disjointPatches (D : ℕ) :
    Nat.card (algebraicSubcube (disjointPatchesConstraint D)) = 3 ^ D := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (mem_algebraicSubcube_disjointPatches_iff D))]
  exact natCard_disjointPatches_feasible D

/-- Global minimizer `x^* = (2 / 3, ..., 2 / 3)` of the Disjoint Patches problem. -/
noncomputable def disjointPatchesMinPoint (D : ℕ) : Fin D → ℝ :=
  fun _ ↦ 2 / 3

/-- `disjointPatchesMinPoint D` lies in the Disjoint Patches feasible set. -/
theorem disjointPatchesMinPoint_mem_algebraicSubcube (D : ℕ) :
    disjointPatchesMinPoint D ∈ algebraicSubcube (disjointPatchesConstraint D) := by
  rw [mem_algebraicSubcube_disjointPatches_iff]
  intro _
  exact Or.inr (Or.inr rfl)

/-- Objective value at `disjointPatchesMinPoint D` equals `-(529 / 900) * D`. -/
theorem eval_disjointPatchesMinPoint (D : ℕ) :
    MvPolynomial.eval (disjointPatchesMinPoint D) (disjointPatchesObj D) =
      -(529 / 900 : ℝ) * (D : ℝ) := by
  simp only [eval_disjointPatchesObj, disjointPatchesMinPoint, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  ring

/-- `disjointPatchesMinPoint D` is a global minimizer of `disjointPatchesObj D` on the Disjoint
Patches feasible region in any dimension `D`. -/
theorem isMinOn_disjointPatchesObj (D : ℕ) :
    IsMinOn (fun x : Fin D → ℝ ↦ MvPolynomial.eval x (disjointPatchesObj D))
      (algebraicSubcube (disjointPatchesConstraint D))
      (disjointPatchesMinPoint D) := by
  intro x hx
  change MvPolynomial.eval (disjointPatchesMinPoint D) (disjointPatchesObj D) ≤
    MvPolynomial.eval x (disjointPatchesObj D)
  rw [eval_disjointPatchesObj, eval_disjointPatchesObj, neg_le_neg_iff]
  rw [mem_algebraicSubcube_disjointPatches_iff] at hx
  refine Finset.sum_le_sum fun i _ ↦ ?_
  dsimp only [disjointPatchesMinPoint]
  rcases hx i with h1 | h2 | h3
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]

/-- `disjointPatchesMinPoint D` is the unique global minimizer of `disjointPatchesObj D` on the
Disjoint Patches feasible region in any dimension `D`. -/
theorem isMinOn_disjointPatchesObj_iff (D : ℕ) (x : Fin D → ℝ) :
    x ∈ algebraicSubcube (disjointPatchesConstraint D) ∧
      IsMinOn (fun y : Fin D → ℝ ↦ MvPolynomial.eval y (disjointPatchesObj D))
        (algebraicSubcube (disjointPatchesConstraint D)) x ↔
      x = disjointPatchesMinPoint D := by
  constructor
  · rintro ⟨hx, hmin⟩
    have hle : MvPolynomial.eval x (disjointPatchesObj D) ≤
        MvPolynomial.eval (disjointPatchesMinPoint D) (disjointPatchesObj D) :=
      hmin (disjointPatchesMinPoint_mem_algebraicSubcube D)
    rw [eval_disjointPatchesObj, eval_disjointPatchesObj, neg_le_neg_iff] at hle
    rw [mem_algebraicSubcube_disjointPatches_iff] at hx
    have hdiff_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin D)),
        0 ≤ ((2 / 3 : ℝ) + 1 / 10) ^ 2 - (x i + 1 / 10) ^ 2 := by
      intro i _
      rcases hx i with h1 | h2 | h3
      · rw [h1]; norm_num
      · rw [h2]; norm_num
      · rw [h3]; norm_num
    have hdiff_sum :
        ∑ i : Fin D, (((2 / 3 : ℝ) + 1 / 10) ^ 2 - (x i + 1 / 10) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib]
      dsimp only [disjointPatchesMinPoint] at hle
      linarith [Finset.sum_le_sum fun i hi ↦ sub_nonneg.mp (hdiff_nonneg i hi)]
    ext i
    dsimp only [disjointPatchesMinPoint]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum i (Finset.mem_univ i)
    rcases hx i with h1 | h2 | h3
    · rw [h1] at hi0; norm_num at hi0
    · rw [h2] at hi0; norm_num at hi0
    · exact h3
  · rintro rfl
    exact ⟨disjointPatchesMinPoint_mem_algebraicSubcube D, isMinOn_disjointPatchesObj D⟩

/-- Every point of the discrete feasible region `algebraicSubcube (disjointPatchesConstraint D)`
is isolated and therefore a constrained local minimum of `disjointPatchesObj D`. -/
theorem isLocalMinOn_disjointPatchesObj_of_mem {D : ℕ} {x : Fin D → ℝ}
    (hx : x ∈ algebraicSubcube (disjointPatchesConstraint D)) :
    IsLocalMinOn (fun y : Fin D → ℝ ↦ MvPolynomial.eval y (disjointPatchesObj D))
      (algebraicSubcube (disjointPatchesConstraint D)) x := by
  rw [IsLocalMinOn, IsMinFilter, Metric.nhdsWithin_basis_ball.eventually_iff]
  refine ⟨1 / 6, by norm_num, fun y hy ↦ ?_⟩
  rcases hy with ⟨hy_ball, hy_sub⟩
  have hy_eq : y = x := by
    ext i
    have hdist : |y i - x i| < 1 / 6 := by
      rw [← Real.dist_eq]
      exact (dist_pi_lt_iff (by norm_num)).mp hy_ball i
    have hdist_bounds := abs_lt.mp hdist
    have hxi := (mem_algebraicSubcube_disjointPatches_iff D x).mp hx i
    have hyi := (mem_algebraicSubcube_disjointPatches_iff D y).mp hy_sub i
    rcases hxi with h1 | h2 | h3 <;> rcases hyi with k1 | k2 | k3 <;> linarith
  subst hy_eq
  exact le_rfl

/-- For `0 < D`, the global minimum value of both the Disjoint Patches problem and its
degree-`3` moment reformulation is `-(529 / 900) * D`, and
`pointMomentLift (disjointPatchesMinPoint D)` satisfies the two-component local-minimality
characterization. -/
theorem sInf_reformulationObj_disjointPatches_eq {D : ℕ} (hD : 0 < D) :
    sInf (reformulationObj (disjointPatchesObj D) ''
        ReformulationFeasible D 3 2 D (disjointPatchesConstraint D)) =
      -(529 / 900 : ℝ) * (D : ℝ) ∧
      ∀ l : Fin 2,
        compMass (pointMomentLift (d := 3) (L := 2) (disjointPatchesMinPoint D) l) ≠ 0 →
          IsLocalMinOn (reformulationObj (disjointPatchesObj D))
            (ReformulationFeasible D 3 2 D (disjointPatchesConstraint D))
            (normalizedComponent
              (pointMomentLift (d := 3) (L := 2) (disjointPatchesMinPoint D)) l) := by
  have hobj_deg := totalDegree_disjointPatchesObj_le D
  have hp : (disjointPatchesObj D).totalDegree ≤ 2 * 3 := by omega
  have hg : ∀ i : Fin D, (disjointPatchesConstraint D i).totalDegree ≤ 3 :=
    totalDegree_disjointPatchesConstraint_le D
  have hxStar_mem := disjointPatchesMinPoint_mem_algebraicSubcube D
  have hmin_x := isMinOn_disjointPatchesObj D
  have hne : (algebraicSubcube (disjointPatchesConstraint D)).Nonempty := ⟨_, hxStar_mem⟩
  have hsInf_x :
      sInf ((fun x : Fin D → ℝ ↦ MvPolynomial.eval x (disjointPatchesObj D)) ''
          algebraicSubcube (disjointPatchesConstraint D)) =
        -(529 / 900 : ℝ) * (D : ℝ) := by
    apply le_antisymm
    · calc
        sInf ((fun x : Fin D → ℝ ↦ MvPolynomial.eval x (disjointPatchesObj D)) ''
            algebraicSubcube (disjointPatchesConstraint D))
            ≤ MvPolynomial.eval (disjointPatchesMinPoint D) (disjointPatchesObj D) :=
          csInf_le (bddBelow_eval_algebraicSubcube _ _) ⟨_, hxStar_mem, rfl⟩
        _ = -(529 / 900 : ℝ) * (D : ℝ) := eval_disjointPatchesMinPoint D
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [← eval_disjointPatchesMinPoint D]
      exact hmin_x hx
  refine ⟨?_, ?_⟩
  · rw [sInf_reformulationObj_eq_sInf_algebraicSubcube hD hp hg hne, hsInf_x]
  · have hlift_feas :=
      pointMomentLift_mem_reformulationFeasible_of_mem_algebraicSubcube (L := 2) hD hg hxStar_mem
    have hlift_min := isMinOn_reformulationObj_pointMomentLift (L := 2) hD hp hg _ hmin_x
    exact (isMinOn_reformulationObj_iff_forall_isLocalMinOn_normalizedComponent hD
      (disjointPatchesObj D) hlift_feas).mp hlift_min

end DisjointPatches

section DimensionBoundCounterexample

/-- Non-degenerate counterexample at `(D, d) = (2, 2)` to the unshifted dimension bound
`Module.finrank ℝ (polySpace D d) ≤ min (D ^ d) (d ^ D)`: `Module.finrank ℝ (polySpace 2 2) = 6`,
whereas `min (2 ^ 2) (2 ^ 2) = 4`. Contrast with the sharp universal bound
`choose_add_le_min_pow : (D + d).choose d ≤ min ((D + 1) ^ d) ((d + 1) ^ D)`. -/
theorem not_choose_add_le_min_pow_paper :
    ∃ D ≥ 2, ∃ d ≥ 2, ¬ Module.finrank ℝ (polySpace D d) ≤ min (D ^ d) (d ^ D) := by
  refine ⟨2, le_rfl, 2, le_rfl, ?_⟩
  rw [finrank_polySpace]
  decide

end DimensionBoundCounterexample

end Papers.arxiv_2311_02037
