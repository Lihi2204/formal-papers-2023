module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, Giovanni Bruccola, Gabriele
   Scrivanti, The Hung Tran, "Forward-Backward algorithms for weakly convex problems",
   arXiv:2303.14021 (v1), https://arxiv.org/abs/2303.14021. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2303_14021.ProximalMapping

/-!
# Applications to Binary-Constrained Feasibility, Discrete Tomography, and Sharpness

Formalizes Section 8, Subsection 8.1, and Appendix D of
Bednarczuk, Bruccola, Scrivanti, and Tran, *Forward-Backward algorithms for weakly convex problems*
(`arXiv:2303.14021v1`, `13_arxiv.tex`), together with a
non-degenerate Discrete Tomography Forward-Backward witness on `EuclideanSpace ℝ (Fin 2)` under
standard Lean axioms.

## Main declarations

* `spherePenalty`, `spherePenalty_add_norm_sq_eq_max`, `abs_abs_sub_one_eq_min`,
  `abs_abs_sub_one_le_abs_sq_sub_one`, `isGammaRho_spherePenalty`, `solutionSet_spherePenalty`,
  `infDist_sphere_zero_one`, `isGloballySharp_spherePenalty`, `isGloballySharp_one_spherePenalty`:
  Appendix D and Figure 1.
* `binarySet`, `binaryPenalty`, `isGammaRho_binaryPenalty`, `solutionSet_binaryPenalty`,
  `infDist_binarySet`, `isGloballySharp_binaryPenalty`, `isGloballySharp_one_binaryPenalty`,
  `scalarBinaryProx`, `binaryProx`, `proxMap_scalarBinary`, `mem_proxMap_binaryPenalty_iff`,
  `proxMap_binaryPenalty`: `\eqref{eq:binaryfunction}` and Remark 8.
* `fenchelConjugate_half_norm_sq_add_charIndicator`, `lem_dist_fenchelConjugate`,
  `lem_dist_fenchelConjugate_toReal`, `lem_dist_gradient`, `hasGradientAt_infDist_sq`,
  `hasLipschitzGrad_halfInfDistSq`: Lemma 5.
* `theo_sharpness_1_local`, `theo_sharpness_1_global`, `theo_sharpness_1_global_of_subset_inter`,
  `not_theo_sharpness_1_global_of_local_nonneg`, `exists_theo_sharpness_1_global_witness`,
  `feasibilitySmooth`, `feasibilityObj`, `solutionSet_feasibilityObj`,
  `isLocallySharp_feasibilityObj`, `exists_isGloballySharp_feasibilityObj`: Theorem 2,
  counterexample, global witness, and local/global sharpness of `\eqref{FP0}`.
* `discreteTomographyConstraint`, `discreteTomographyObj`, `charIndicator_closedBall_eq`,
  `nearestPointProj_closedBall_eq_sub_proximalOp`, `nearestPointProj_closedBall_eq_add_sub`,
  `convexOn_feasibilitySmooth`, `hasLipschitzGrad_feasibilitySmooth`,
  `hasLipschitzGrad_discreteTomographySmooth`, `isFBProblem_feasibility`,
  `isFBProblem_discreteTomography`, `exists_nondegenerate_discreteTomography_fb_instance`:
  Subsection 8.1 and 2D inexact/exact FB tube witness.

## Source correspondence

Anchored to `13_arxiv.tex` (`arXiv:2303.14021v1`):

* `\label{app:proof_of_lemma_sharp}` (`13_arxiv.tex:2467`) and `\label{fig:comparisons}`
  (`13_arxiv.tex:2037`): `spherePenalty`, `spherePenalty_add_norm_sq_eq_max`,
  `abs_abs_sub_one_eq_min`, `abs_abs_sub_one_le_abs_sq_sub_one`, `isGammaRho_spherePenalty`,
  `solutionSet_spherePenalty`, `infDist_sphere_zero_one`, `isGloballySharp_spherePenalty`,
  `isGloballySharp_one_spherePenalty`.
* `\eqref{FP0}` (`13_arxiv.tex:1913`), `\eqref{eq:binaryfunction}` (`13_arxiv.tex:1937`),
  `\label{rmk: prox form of x2 -1}` (`13_arxiv.tex:1946`), `\eqref{eq:prox_of_f}`
  (`13_arxiv.tex:1970`): `binarySet`, `binaryPenalty`, `isGammaRho_binaryPenalty`,
  `solutionSet_binaryPenalty`, `infDist_binarySet`, `isGloballySharp_binaryPenalty`,
  `isGloballySharp_one_binaryPenalty`, `scalarBinaryProx`, `binaryProx`, `proxMap_scalarBinary`,
  `mem_proxMap_binaryPenalty_iff`, `proxMap_binaryPenalty`, `feasibilitySmooth`, `feasibilityObj`,
  `coe_feasibilityObj_eq_compositeObjective`, `solutionSet_feasibilityObj`,
  `convexOn_feasibilitySmooth`, `hasLipschitzGrad_feasibilitySmooth`, `isFBProblem_feasibility`.
* `\label{lem:dist}` (`13_arxiv.tex:2072`, `13_arxiv.tex:2078`), `\eqref{eq:dist_func:diff_conv}`
  (`13_arxiv.tex:2074`): `fenchelConjugate_half_norm_sq_add_charIndicator`,
  `lem_dist_fenchelConjugate`, `lem_dist_fenchelConjugate_toReal`, `lem_dist_gradient`,
  `hasGradientAt_infDist_sq`, `hasLipschitzGrad_halfInfDistSq`.
* `\label{theo:sharpness 1}` (`13_arxiv.tex:2105`): `theo_sharpness_1_local`,
  `theo_sharpness_1_global`, `theo_sharpness_1_global_of_subset_inter`,
  `not_theo_sharpness_1_global_of_local_nonneg`, `exists_theo_sharpness_1_global_witness`,
  `isLocallySharp_feasibilityObj`, `exists_isGloballySharp_feasibilityObj`.
* `\label{sec:discrete_tomography}` (`13_arxiv.tex:2127`),
  `\eqref{eq:binary1}` (`13_arxiv.tex:2139`),
  `\eqref{eq:discrete_tomography_objective}` (`13_arxiv.tex:2143`),
  `\eqref{eq:discrete_tomography_objective_final}` (`13_arxiv.tex:2148`):
  `discreteTomographyConstraint`, `discreteTomographyConstraint_eq_preimage`,
  `discreteTomographyObj`, `charIndicator_closedBall_eq`,
  `nearestPointProj_closedBall_eq_sub_proximalOp`, `nearestPointProj_closedBall_eq_add_sub`,
  `hasLipschitzGrad_discreteTomographySmooth`, `isFBProblem_discreteTomography`,
  `exists_nondegenerate_discreteTomography_fb_instance`.

## Formalization notes

* Theorem 2 (`\label{theo:sharpness 1}`, `13_arxiv.tex:2105–2114`, `arXiv:2303.14021v1`): global
  sharpness of `h₁ + h₂` fails under local nonnegativity `(iii)` alone when `S ⊆ S₁` and `S₂ = ∅`
  (`not_theo_sharpness_1_global_of_local_nonneg`); global sharpness holds under global `h₂ ≥ 0`
  (`theo_sharpness_1_global`) or `S ⊆ S₂` (`theo_sharpness_1_global_of_subset_inter`), and holds
  unconditionally for `\eqref{FP0}` (`exists_isGloballySharp_feasibilityObj`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_14021

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

private lemma coe_iInf_eq_zero_of_nonneg {Z : Type*} (φ : Z → ℝ) (hnn : ∀ z, 0 ≤ φ z)
    (z₀ : Z) (hz₀ : φ z₀ = 0) : (⨅ z : Z, (φ z : EReal)) = 0 :=
  le_antisymm (iInf_le_of_le z₀ (by simp [hz₀])) (le_iInf fun z ↦ EReal.coe_nonneg.2 (hnn z))

/-! ### Unit-sphere penalty and scalar sharpness inequality -/

section SpherePenalty

/-- Nonsmooth unit-sphere penalty `|‖x‖ ^ 2 - 1|` on a seminormed additive group `X`. -/
def spherePenalty {X : Type*} [SeminormedAddCommGroup X] (x : X) : ℝ := |‖x‖ ^ 2 - 1|
/-- Definitional unfolding of `spherePenalty`. -/
theorem spherePenalty_def (X : Type*) [SeminormedAddCommGroup X] :
    spherePenalty (X := X) = fun x ↦ |‖x‖ ^ 2 - 1| := rfl
@[simp, grind =] theorem spherePenalty_apply {X : Type*} [SeminormedAddCommGroup X] (x : X) :
    spherePenalty x = |‖x‖ ^ 2 - 1| := rfl

/-- Pointwise maximum decomposition `spherePenalty x + ‖x‖ ^ 2 = max (2 * ‖x‖ ^ 2 - 1) 1`. -/
theorem spherePenalty_add_norm_sq_eq_max {X : Type*} [SeminormedAddCommGroup X] (x : X) :
    spherePenalty x + ‖x‖ ^ 2 = max (2 * ‖x‖ ^ 2 - 1) 1 := by
  rw [spherePenalty_apply]
  rcases le_total 0 (‖x‖ ^ 2 - 1) with hnn | hnp
  · rw [abs_of_nonneg hnn, max_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos hnp, max_eq_right (by linarith)]; ring

/-- Scalar distance-to-`{-1, 1}` identity `|(|t| - 1)| = min |t - 1| |t + 1|` for `t : ℝ`. -/
theorem abs_abs_sub_one_eq_min (t : ℝ) : |(|t| - 1)| = min |t - 1| |t + 1| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, min_eq_left]
    rw [abs_of_nonneg (by linarith : 0 ≤ t + 1)]; exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hneg : |t| - 1 = -(t + 1) := by rw [abs_of_nonpos ht]; ring
    rw [hneg, abs_neg, min_eq_right]
    rw [abs_of_nonpos (by linarith : t - 1 ≤ 0)]; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Scalar comparison inequality `|(|t| - 1)| ≤ |t ^ 2 - 1|` for all `t : ℝ`. -/
theorem abs_abs_sub_one_le_abs_sq_sub_one (t : ℝ) : |(|t| - 1)| ≤ |t ^ 2 - 1| := by
  have hfac : |t ^ 2 - 1| = (|t| + 1) * |(|t| - 1)| := by
    calc |t ^ 2 - 1| = |(|t| ^ 2 - 1)| := by rw [sq_abs]
      _ = |((|t| + 1) * (|t| - 1))| := by ring_nf
      _ = (|t| + 1) * |(|t| - 1)| := by rw [abs_mul, abs_of_pos (by positivity : 0 < |t| + 1)]
  rw [hfac]; nlinarith [abs_nonneg t, abs_nonneg (|t| - 1)]

private lemma mul_abs_abs_sub_one_le_abs_sq_sub_one {δ : ℝ} (hδ : δ ≤ 1) (t : ℝ) :
    δ * |(|t| - 1)| ≤ |t ^ 2 - 1| := by
  nlinarith [abs_nonneg (|t| - 1), abs_abs_sub_one_le_abs_sq_sub_one t]

section InnerSphere

private lemma convexOn_norm_sq_univ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    ConvexOn ℝ (univ : Set X) (fun x : X ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]

/-- The unit-sphere penalty `spherePenalty` belongs to `Γ_2(X)` on any real inner product space. -/
theorem isGammaRho_spherePenalty (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    IsGammaRho 2 (fun x : X ↦ (spherePenalty x : EReal)) := by
  rw [isGammaRho_iff]; refine ⟨TauCeti.isProper_coe _, (continuous_coe_real_ereal.comp
    (((continuous_norm.pow 2).sub continuous_const).abs)).lowerSemicontinuous, ?_⟩
  refine VariationalAnalysis.isWeaklyConvexEReal_of_isWeaklyConvexOn ?_
  rw [PaperLib.Optimization.isWeaklyConvexOn_iff]
  refine ⟨by norm_num, convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hmx (z : X) : spherePenalty z + 2 / 2 * ‖z‖ ^ 2 = max (2 * ‖z‖ ^ 2 - 1) 1 := by
    simpa using spherePenalty_add_norm_sq_eq_max z
  simp only [smul_eq_mul, hmx]; refine max_le ?_ ?_
  · have hcv := (convexOn_norm_sq_univ (X := X)).2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hcv
    nlinarith [le_max_left (2 * ‖x‖ ^ 2 - 1) 1, le_max_left (2 * ‖y‖ ^ 2 - 1) 1]
  · nlinarith [le_max_right (2 * ‖x‖ ^ 2 - 1) 1, le_max_right (2 * ‖y‖ ^ 2 - 1) 1]

private lemma exists_mem_sphere_zero_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] : ∃ u : X, u ∈ Metric.sphere (0 : X) 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X); have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ hv_pos.ne']⟩

/-- On a nontrivial real inner product space `X`,
`solutionSet (spherePenalty ·) = Metric.sphere 0 1`. -/
theorem solutionSet_spherePenalty (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Nontrivial X] :
    solutionSet (fun x : X ↦ (spherePenalty x : EReal)) = Metric.sphere (0 : X) 1 := by
  obtain ⟨u, hu⟩ := exists_mem_sphere_zero_one (X := X)
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  ext x; rw [mem_solutionSet_iff]
  simp only [EReal.coe_le_coe_iff, spherePenalty_apply, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun h ↦ ?_, fun hx y ↦ by simp [hx, abs_nonneg]⟩
  have hle : |‖x‖ ^ 2 - 1| ≤ 0 := by simpa [hu_norm] using h u
  have hsq : ‖x‖ ^ 2 = 1 := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hle (abs_nonneg _)))
  nlinarith [norm_nonneg x]

/-- On a nontrivial real inner product space `X`,
`Metric.infDist x (Metric.sphere 0 1) = |‖x‖ - 1|`. -/
theorem infDist_sphere_zero_one {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Nontrivial X] (x : X) :
    Metric.infDist x (Metric.sphere (0 : X) 1) = |‖x‖ - 1| := by
  obtain ⟨u, hu⟩ := exists_mem_sphere_zero_one (X := X)
  refine le_antisymm ?_ ((Metric.le_infDist ⟨u, hu⟩).2 fun s hs ↦ ?_)
  · rcases eq_or_ne x 0 with rfl | hx
    · have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
      exact (Metric.infDist_le_dist_of_mem hu).trans_eq (by simp [dist_zero_left, hu_norm])
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx; set s : X := ‖x‖⁻¹ • x
      have hs : s ∈ Metric.sphere (0 : X) 1 := by simp [s, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      calc Metric.infDist x (Metric.sphere (0 : X) 1)
          ≤ dist x s := Metric.infDist_le_dist_of_mem hs
        _ = ‖(1 - ‖x‖⁻¹) • x‖ := by rw [dist_eq_norm]; congr 1; simp [s, sub_smul]
        _ = |‖x‖ - 1| := by
          conv_lhs => rw [norm_smul, Real.norm_eq_abs]; rhs; rw [← abs_of_pos hx_pos]
          rw [← abs_mul, show (1 - ‖x‖⁻¹) * ‖x‖ = ‖x‖ - 1 by field_simp [hx_pos.ne']]
  · have hs_norm : ‖s‖ = 1 := by simpa [Metric.mem_sphere] using hs
    rw [dist_eq_norm, ← hs_norm]; exact abs_norm_sub_norm_le x s

/-- On any nontrivial real inner product space `X`, `spherePenalty` satisfies `IsGloballySharp μ`
for every `μ ∈ (0, 1]`. -/
theorem isGloballySharp_spherePenalty (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Nontrivial X] {μ : ℝ} (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1) :
    IsGloballySharp μ (fun x : X ↦ (spherePenalty x : EReal)) := by
  obtain ⟨u, hu⟩ := exists_mem_sphere_zero_one (X := X)
  have hu_val : spherePenalty u = 0 := by
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    simp [spherePenalty_apply, hu_norm]
  have hinf := coe_iInf_eq_zero_of_nonneg spherePenalty (fun z : X ↦ abs_nonneg _) u hu_val
  rw [isGloballySharp_iff]
  refine ⟨hμ_pos, by rw [solutionSet_spherePenalty]; exact ⟨u, hu⟩, fun x ↦ ?_⟩
  rw [hinf, zero_add, solutionSet_spherePenalty, infDist_sphere_zero_one, EReal.coe_le_coe_iff]
  simpa [spherePenalty_apply, abs_of_nonneg (norm_nonneg x)] using
    mul_abs_abs_sub_one_le_abs_sq_sub_one hμ_le ‖x‖

/-- On any nontrivial real inner product space `X`, `spherePenalty` is globally sharp with modulus
`μ = 1`. -/
theorem isGloballySharp_one_spherePenalty (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [Nontrivial X] :
    IsGloballySharp 1 (fun x : X ↦ (spherePenalty x : EReal)) :=
  isGloballySharp_spherePenalty X zero_lt_one le_rfl

end InnerSphere

end SpherePenalty

/-! ### Binary constraint penalty and closed-form proximal operator -/

section BinaryPenalty

/-- Binary hypercube `{x : EuclideanSpace ℝ (Fin n) | ∀ i, x i = -1 ∨ x i = 1}`. -/
def binarySet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, x i = -1 ∨ x i = 1}
/-- Definitional unfolding of `binarySet`. -/
theorem binarySet_def (n : ℕ) :
    binarySet n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i = -1 ∨ x i = 1} := rfl
@[simp, grind =] theorem mem_binarySet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ binarySet n ↔ ∀ i : Fin n, x i = -1 ∨ x i = 1 := Iff.rfl

/-- The binary hypercube `binarySet n` is nonempty for every `n : ℕ`. -/
theorem binarySet_nonempty (n : ℕ) : (binarySet n).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ Or.inr rfl⟩

/-- The binary hypercube `binarySet n` is finite for every `n : ℕ`. -/
theorem finite_binarySet (n : ℕ) : (binarySet n).Finite := by
  refine (Set.finite_range (fun b : Fin n → Bool ↦
    WithLp.toLp 2 (fun i ↦ if b i then (1 : ℝ) else -1))).subset fun x hx ↦ ?_
  refine ⟨fun i ↦ decide (x i = 1), ?_⟩; ext i
  rcases hx i with hneg | hpos
  · simp [hneg]; norm_num
  · simp [hpos]

/-- Separable nonsmooth binary penalty `∑ i : Fin n, |(x i) ^ 2 - 1|` on
`EuclideanSpace ℝ (Fin n)`. -/
def binaryPenalty (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i : Fin n, |(x i) ^ 2 - 1|
/-- Definitional unfolding of `binaryPenalty`. -/
theorem binaryPenalty_def (n : ℕ) :
    binaryPenalty n = fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, |(x i) ^ 2 - 1| := rfl
@[simp, grind =] theorem binaryPenalty_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    binaryPenalty n x = ∑ i : Fin n, |(x i) ^ 2 - 1| := rfl

/-- Nonnegativity of `binaryPenalty n`. -/
theorem binaryPenalty_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ binaryPenalty n x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Zero-locus characterization `binaryPenalty n x = 0 ↔ x ∈ binarySet n`. -/
theorem binaryPenalty_eq_zero_iff (n : ℕ) {x : EuclideanSpace ℝ (Fin n)} :
    binaryPenalty n x = 0 ↔ x ∈ binarySet n := by
  rw [binaryPenalty_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _),
    mem_binarySet_iff]
  refine ⟨fun h i ↦ (sq_eq_one_iff.1 <| sub_eq_zero.1 <| abs_eq_zero.1 <|
      h i (Finset.mem_univ i)).symm, fun h i _ ↦ ?_⟩
  rcases h i with hneg | hpos
  · simp [hneg]
  · simp [hpos]

/-- For every `n : ℕ`, `binaryPenalty n` belongs to `Γ_2` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isGammaRho_binaryPenalty (n : ℕ) :
    IsGammaRho 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ (binaryPenalty n x : EReal)) := by
  rw [isGammaRho_iff]; refine ⟨TauCeti.isProper_coe _, ?_, ?_⟩
  · have hcont : Continuous (binaryPenalty n) := by
      rw [binaryPenalty_def]
      refine Finset.univ.induction_on (continuous_const (y := (0 : ℝ))) fun i s hi ih ↦ ?_
      exact ((((EuclideanSpace.proj i).continuous.pow 2).sub
        (continuous_const (y := (1 : ℝ)))).abs.add ih).congr fun x ↦ by simp [Finset.sum_insert hi]
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  · refine VariationalAnalysis.isWeaklyConvexEReal_of_isWeaklyConvexOn ?_
    rw [PaperLib.Optimization.isWeaklyConvexOn_iff]
    refine ⟨by norm_num, convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsum (z : EuclideanSpace ℝ (Fin n)) :
        binaryPenalty n z + 2 / 2 * ‖z‖ ^ 2 = ∑ i : Fin n, max (2 * (z i) ^ 2 - 1) 1 := by
      rw [binaryPenalty_apply, div_self two_ne_zero, one_mul, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa [Real.norm_eq_abs, sq_abs] using spherePenalty_add_norm_sq_eq_max (z i)
    simp only [smul_eq_mul, hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change max (2 * (a * x i + b * y i) ^ 2 - 1) 1 ≤ _
    refine max_le ?_ ?_
    · have h1 := le_max_left (2 * (x i) ^ 2 - 1) 1
      have h2 := le_max_left (2 * (y i) ^ 2 - 1) 1
      obtain rfl : b = 1 - a := by linarith
      nlinarith [sq_nonneg (x i - y i), mul_nonneg ha hb]
    · have h1 := le_max_right (2 * (x i) ^ 2 - 1) 1
      have h2 := le_max_right (2 * (y i) ^ 2 - 1) 1
      nlinarith

/-- The global minimizer set of `binaryPenalty n` is `binarySet n`. -/
theorem solutionSet_binaryPenalty (n : ℕ) :
    solutionSet (fun x : EuclideanSpace ℝ (Fin n) ↦ (binaryPenalty n x : EReal)) =
      binarySet n := by
  obtain ⟨s₀, hs₀⟩ := binarySet_nonempty n
  have hs₀_zero : binaryPenalty n s₀ = 0 := (binaryPenalty_eq_zero_iff n).2 hs₀
  ext x; rw [mem_solutionSet_iff]; simp only [EReal.coe_le_coe_iff]
  exact ⟨fun h ↦ (binaryPenalty_eq_zero_iff n).1
      (le_antisymm (hs₀_zero ▸ h s₀) (binaryPenalty_nonneg n x)),
    fun hx y ↦ ((binaryPenalty_eq_zero_iff n).2 hx).symm ▸ binaryPenalty_nonneg n y⟩

private def nearestBinary (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if 0 ≤ x i then (1 : ℝ) else -1)

private lemma nearestBinary_mem (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    nearestBinary n x ∈ binarySet n := fun i ↦ by dsimp [nearestBinary]; split_ifs <;> simp

private lemma dist_nearestBinary_sq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    dist x (nearestBinary n x) ^ 2 = ∑ i : Fin n, (|x i| - 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖x i - (if 0 ≤ x i then (1 : ℝ) else -1)‖ ^ 2 = (|x i| - 1) ^ 2
  rw [Real.norm_eq_abs, sq_abs]
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

/-- Exact Euclidean distance `Metric.infDist x (binarySet n) = √(∑ i, (|x i| - 1) ^ 2)`. -/
theorem infDist_binarySet (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x (binarySet n) = Real.sqrt (∑ i : Fin n, (|x i| - 1) ^ 2) := by
  have hdist_nb : dist x (nearestBinary n x) = Real.sqrt (∑ i : Fin n, (|x i| - 1) ^ 2) := by
    rw [← dist_nearestBinary_sq, Real.sqrt_sq dist_nonneg]
  refine le_antisymm (hdist_nb ▸ Metric.infDist_le_dist_of_mem (nearestBinary_mem n x))
    ((Metric.le_infDist (binarySet_nonempty n)).2 fun s hs ↦ ?_)
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hs_abs : |s i| = 1 := by rcases hs i with h | h <;> simp [h]
  have habs : |(|x i| - 1)| ≤ |x i - s i| := hs_abs ▸ abs_abs_sub_abs_le_abs_sub (x i) (s i)
  calc (|x i| - 1) ^ 2 = |(|x i| - 1)| ^ 2 := (sq_abs _).symm
    _ ≤ |x i - s i| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = ‖x i - s i‖ ^ 2 := by rw [Real.norm_eq_abs]

private lemma dist_nearestBinary_eq_infDist (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    dist x (nearestBinary n x) = Metric.infDist x (binarySet n) := by
  rw [infDist_binarySet, ← dist_nearestBinary_sq, Real.sqrt_sq dist_nonneg]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    nlinarith [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), mul_nonneg ha_nn hs_nn]

/-- For every `n : ℕ` and `μ ∈ (0, 1]`, `binaryPenalty n` satisfies `IsGloballySharp μ`. -/
theorem isGloballySharp_binaryPenalty (n : ℕ) {μ : ℝ} (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1) :
    IsGloballySharp μ (fun x : EuclideanSpace ℝ (Fin n) ↦ (binaryPenalty n x : EReal)) := by
  obtain ⟨s₀, hs₀⟩ := binarySet_nonempty n
  have hinf := coe_iInf_eq_zero_of_nonneg (binaryPenalty n) (binaryPenalty_nonneg n) s₀
    ((binaryPenalty_eq_zero_iff n).2 hs₀)
  rw [isGloballySharp_iff]
  refine ⟨hμ_pos, by rw [solutionSet_binaryPenalty]; exact ⟨s₀, hs₀⟩, fun x ↦ ?_⟩
  rw [hinf, zero_add, solutionSet_binaryPenalty, infDist_binarySet, EReal.coe_le_coe_iff,
    binaryPenalty_apply]
  have hsum_nn : 0 ≤ ∑ i : Fin n, |(|x i| - 1)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsqrt : Real.sqrt (∑ i : Fin n, (|x i| - 1) ^ 2) ≤ ∑ i : Fin n, |(|x i| - 1)| := by
    rw [← Real.sqrt_sq hsum_nn]; refine Real.sqrt_le_sqrt ?_
    rw [show (∑ i : Fin n, (|x i| - 1) ^ 2) = ∑ i : Fin n, |(|x i| - 1)| ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm]
    exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ abs_nonneg _
  have hpen : ∑ i : Fin n, |(|x i| - 1)| ≤ ∑ i : Fin n, |(x i) ^ 2 - 1| :=
    Finset.sum_le_sum fun i _ ↦ abs_abs_sub_one_le_abs_sq_sub_one (x i)
  nlinarith [Real.sqrt_nonneg (∑ i : Fin n, (|x i| - 1) ^ 2)]

/-- For every `n : ℕ`, `binaryPenalty n` is globally sharp with modulus `μ = 1`. -/
theorem isGloballySharp_one_binaryPenalty (n : ℕ) :
    IsGloballySharp 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ (binaryPenalty n x : EReal)) :=
  isGloballySharp_binaryPenalty n zero_lt_one le_rfl

/-- Closed-form scalar proximal map associated with `x ↦ |x ^ 2 - 1|` for step parameter `α` at
`y : ℝ`. -/
def scalarBinaryProx (α y : ℝ) : ℝ :=
  if 1 + 2 * α < |y| then y / (1 + 2 * α)
  else if |y| < 1 - 2 * α then y / (1 - 2 * α) else y / |y|
/-- Definitional unfolding of `scalarBinaryProx`. -/
theorem scalarBinaryProx_def (α y : ℝ) :
    scalarBinaryProx α y = if 1 + 2 * α < |y| then y / (1 + 2 * α)
      else if |y| < 1 - 2 * α then y / (1 - 2 * α) else y / |y| := rfl
@[simp, grind =] theorem scalarBinaryProx_apply (α y : ℝ) :
    scalarBinaryProx α y = if 1 + 2 * α < |y| then y / (1 + 2 * α)
      else if |y| < 1 - 2 * α then y / (1 - 2 * α) else y / |y| := rfl

/-- Coordinatewise proximal map `i ↦ scalarBinaryProx α (y i)` of `binaryPenalty n` on
`EuclideanSpace ℝ (Fin n)`. -/
def binaryProx (n : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ scalarBinaryProx α (y i))
/-- Definitional unfolding of `binaryProx`. -/
theorem binaryProx_def (n : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    binaryProx n α y = WithLp.toLp 2 (fun i ↦ scalarBinaryProx α (y i)) := rfl
@[simp, grind =] theorem binaryProx_apply (n : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : binaryProx n α y i = scalarBinaryProx α (y i) := rfl

private lemma scalarBinaryProx_quad_growth {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / 2)
    (y z : ℝ) :
    (1 - 2 * α) * (z - scalarBinaryProx α y) ^ 2 ≤
      (2 * α * |z ^ 2 - 1| + (z - y) ^ 2) -
        (2 * α * |(scalarBinaryProx α y) ^ 2 - 1| + (scalarBinaryProx α y - y) ^ 2) := by
  set p := scalarBinaryProx α y
  have h1p : 0 < 1 + 2 * α := by linarith
  have h1m : 0 < 1 - 2 * α := by linarith
  by_cases hhi : 1 + 2 * α < |y|
  · have hp : p = y / (1 + 2 * α) := by simp [p, scalarBinaryProx_apply, hhi]
    have hy : y = (1 + 2 * α) * p := by rw [hp]; field_simp [h1p.ne']
    have hp_gt : 1 < |p| := by
      rw [hp, abs_div, abs_of_pos h1p]; exact (lt_div_iff₀ h1p).2 (by linarith)
    have hp_sq : 0 ≤ p ^ 2 - 1 := by
      have : 1 < p ^ 2 := by rw [← sq_abs]; nlinarith
      linarith
    have hz_ge : 2 * α * (z ^ 2 - 1) ≤ 2 * α * |z ^ 2 - 1| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    rw [abs_of_nonneg hp_sq]
    have hid : (2 * α * (z ^ 2 - 1) + (z - y) ^ 2) - (2 * α * (p ^ 2 - 1) + (p - y) ^ 2) =
        (1 + 2 * α) * (z - p) ^ 2 := by rw [hy]; ring
    nlinarith [sq_nonneg (z - p)]
  · by_cases hlo : |y| < 1 - 2 * α
    · have hp : p = y / (1 - 2 * α) := by simp [p, scalarBinaryProx_apply, hhi, hlo]
      have hy : y = (1 - 2 * α) * p := by rw [hp]; field_simp [h1m.ne']
      have hp_lt : |p| < 1 := by rw [hp, abs_div, abs_of_pos h1m]; exact (div_lt_one h1m).2 hlo
      have hp_sq : p ^ 2 - 1 ≤ 0 := by
        have : p ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg p]
        linarith
      have hz_ge : 2 * α * (1 - z ^ 2) ≤ 2 * α * |z ^ 2 - 1| :=
        mul_le_mul_of_nonneg_left (neg_sub (z ^ 2) 1 ▸ neg_le_abs _) (by positivity)
      rw [abs_of_nonpos hp_sq]
      have hid : (2 * α * (1 - z ^ 2) + (z - y) ^ 2) - (2 * α * -(p ^ 2 - 1) + (p - y) ^ 2) =
          (1 - 2 * α) * (z - p) ^ 2 := by rw [hy]; ring
      linarith
    · set a : ℝ := |y|
      have hp : p = y / a := by simp [p, a, scalarBinaryProx_apply, hhi, hlo]
      have hy_ge : 1 - 2 * α ≤ a := not_lt.1 hlo
      have hy_le : a ≤ 1 + 2 * α := not_lt.1 hhi
      have hy_pos : 0 < a := h1m.trans_le hy_ge
      have hy_ne : y ≠ 0 := abs_pos.1 hy_pos
      have hp_sq : p ^ 2 = 1 := by
        rw [hp, div_pow, sq_abs, div_self (pow_ne_zero 2 hy_ne)]
      have hy_eq : y = a * p := by rw [hp]; field_simp [hy_pos.ne']
      have hc_abs : |a - 1| ≤ 2 * α := abs_le.2 ⟨by linarith, by linarith⟩
      have hc_le : (a - 1) * (z ^ 2 - 1) ≤ 2 * α * |z ^ 2 - 1| :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right hc_abs (abs_nonneg _)))
      have hid : (a - 1) * (z ^ 2 - 1) + (z - y) ^ 2 - (p - y) ^ 2 = a * (z - p) ^ 2 := by
        rw [hy_eq]; linear_combination (a - 1) * hp_sq
      rw [hp_sq, sub_self, abs_zero, mul_zero, zero_add]
      nlinarith [sq_nonneg (z - p)]

/-- For `0 < α < 1 / 2` and `y : ℝ`, the proximal set `proxMap α (fun x ↦ |x ^ 2 - 1|) y` equals
`{scalarBinaryProx α y}`. -/
theorem proxMap_scalarBinary {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / 2) (y : ℝ) :
    proxMap α (fun x : ℝ ↦ ((|x ^ 2 - 1| : ℝ) : EReal)) y = {scalarBinaryProx α y} := by
  have h2α : 0 < 2 * α := by positivity
  have h1m : 0 < 1 - 2 * α := by linarith
  ext x; rw [mem_proxMap_iff, isMinOn_univ_iff, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx z ↦ ?_⟩
  · have hle : |x ^ 2 - 1| + ‖x - y‖ ^ 2 / (2 * α) ≤
        |(scalarBinaryProx α y) ^ 2 - 1| + ‖scalarBinaryProx α y - y‖ ^ 2 / (2 * α) := by
      have h1 := hx (scalarBinaryProx α y)
      rwa [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs] at hle
    have hmul : 2 * α * |x ^ 2 - 1| + (x - y) ^ 2 ≤
        2 * α * |(scalarBinaryProx α y) ^ 2 - 1| + (scalarBinaryProx α y - y) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hle h2α.le; field_simp [h2α.ne'] at this ⊢; linarith
    have hqg := scalarBinaryProx_quad_growth hα_pos hα_lt y x
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _)))
  · subst hx; rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    have hqg := scalarBinaryProx_quad_growth hα_pos hα_lt y z
    have hnn : 0 ≤ (1 - 2 * α) * (z - scalarBinaryProx α y) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right (by linarith :
      2 * α * |(scalarBinaryProx α y) ^ 2 - 1| + (scalarBinaryProx α y - y) ^ 2 ≤
        2 * α * |z ^ 2 - 1| + (z - y) ^ 2) h2α.le
    field_simp [h2α.ne'] at hdiv ⊢; linarith

/-- Coordinatewise factorization of `proxMap α (binaryPenalty n ·) y` into scalar proximal sets
`proxMap α (fun t ↦ |t ^ 2 - 1|) (y i)` for all `n : ℕ` and `α : ℝ`. -/
theorem mem_proxMap_binaryPenalty_iff (n : ℕ) (α : ℝ) {x y : EuclideanSpace ℝ (Fin n)} :
    x ∈ proxMap α (fun z ↦ (binaryPenalty n z : EReal)) y ↔
      ∀ i : Fin n, x i ∈ proxMap α (fun t : ℝ ↦ ((|t ^ 2 - 1| : ℝ) : EReal)) (y i) := by
  have hsum (z : EuclideanSpace ℝ (Fin n)) :
      binaryPenalty n z + ‖z - y‖ ^ 2 / (2 * α) =
        ∑ i : Fin n, (|(z i) ^ 2 - 1| + (z i - y i) ^ 2 / (2 * α)) := by
    rw [binaryPenalty_apply, EuclideanSpace.norm_sq_eq, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  simp only [mem_proxMap_iff, isMinOn_univ_iff]
  refine ⟨fun hx i t ↦ ?_, fun hcoord z ↦ ?_⟩
  · classical
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update (fun j ↦ x j) i t)
    have hz : binaryPenalty n x + ‖x - y‖ ^ 2 / (2 * α) ≤
        binaryPenalty n z + ‖z - y‖ ^ 2 / (2 * α) := by
      have h1 := hx z; rwa [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [hsum x, hsum z] at hz
    have hsplit_x := Finset.add_sum_erase Finset.univ
      (fun j ↦ |(x j) ^ 2 - 1| + (x j - y j) ^ 2 / (2 * α)) (Finset.mem_univ i)
    have hsplit_z := Finset.add_sum_erase Finset.univ
      (fun j ↦ |(z j) ^ 2 - 1| + (z j - y j) ^ 2 / (2 * α)) (Finset.mem_univ i)
    have hrest : ∑ j ∈ Finset.univ.erase i, (|(z j) ^ 2 - 1| + (z j - y j) ^ 2 / (2 * α)) =
        ∑ j ∈ Finset.univ.erase i, (|(x j) ^ 2 - 1| + (x j - y j) ^ 2 / (2 * α)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        change |(Function.update (fun k ↦ x k) i t j) ^ 2 - 1| +
            (Function.update (fun k ↦ x k) i t j - y j) ^ 2 / (2 * α) = _
        simp [hne]
    have hzi : z i = t := by change Function.update (fun k ↦ x k) i t i = t; simp
    rw [hzi] at hsplit_z; linarith
  · rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hsum x, hsum z]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hcoord i (z i)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
    simpa [Real.norm_eq_abs, sq_abs] using hi

/-- For `0 < α < 1 / 2` and `y : EuclideanSpace ℝ (Fin n)`, the proximal set
`proxMap α (binaryPenalty n ·) y` equals `{binaryProx n α y}`. -/
theorem proxMap_binaryPenalty (n : ℕ) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / 2)
    (y : EuclideanSpace ℝ (Fin n)) :
    proxMap α (fun x ↦ (binaryPenalty n x : EReal)) y = {binaryProx n α y} := by
  ext x; rw [mem_proxMap_binaryPenalty_iff, mem_singleton_iff]
  simp only [proxMap_scalarBinary hα_pos hα_lt, mem_singleton_iff]
  exact ⟨fun h ↦ by ext i; exact h i, fun h i ↦ by rw [h, binaryProx_apply]⟩

end BinaryPenalty

/-! ### Fenchel conjugate representation and `1`-Lipschitz gradient of `halfInfDistSq` -/

section DistanceLemma

section InnerDist

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- On a real inner product space `X`, the Fenchel conjugate of
`y ↦ ‖y‖ ^ 2 / 2 + charIndicator D y` for nonempty `D ⊆ X` equals `‖x‖ ^ 2 / 2 - halfInfDistSq D x`.
-/
theorem fenchelConjugate_half_norm_sq_add_charIndicator {D : Set X} (hD_ne : D.Nonempty) (x : X) :
    TauCeti.fenchelConjugate (innerₗ X)
      (fun y : X ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal) + charIndicator D y) x =
      ((‖x‖ ^ 2 / 2 - halfInfDistSq D x : ℝ) : EReal) := by
  set φ : X → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal) + charIndicator D y
  set r : ℝ := ‖x‖ ^ 2 / 2 - halfInfDistSq D x
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ X) fun y ↦ ?_)
    (le_of_forall_lt fun z hz ↦ ?_)
  · by_cases hy : y ∈ D
    · dsimp only [φ]
      rw [charIndicator_of_mem hy, add_zero, innerₗ_apply_apply, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have hid : ⟪y, x⟫ - ‖y‖ ^ 2 / 2 = ‖x‖ ^ 2 / 2 - ‖x - y‖ ^ 2 / 2 := by
        rw [norm_sub_sq_real, real_inner_comm]; ring
      have hdist : Metric.infDist x D ≤ ‖x - y‖ :=
        dist_eq_norm x y ▸ Metric.infDist_le_dist_of_mem hy
      have hsq : Metric.infDist x D ^ 2 ≤ ‖x - y‖ ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hdist 2
      dsimp only [r]; rw [halfInfDistSq_def, hid]; linarith
    · simp [φ, charIndicator_of_notMem hy]
  · rcases eq_or_ne z ⊥ with rfl | hz_bot
    · obtain ⟨y₀, hy₀⟩ := hD_ne
      exact (EReal.bot_lt_coe _).trans_le (by
        simpa [φ, charIndicator_of_mem hy₀, ← EReal.coe_sub] using
          TauCeti.sub_le_fenchelConjugate (B := innerₗ X) φ y₀ x)
    · have hz_top : z ≠ ⊤ := ne_top_of_lt hz
      set s : ℝ := z.toReal
      have hzs : (s : EReal) = z := EReal.coe_toReal hz_top hz_bot
      rw [← hzs, EReal.coe_lt_coe_iff] at hz
      set ε : ℝ := r - s; have hε : 0 < ε := sub_pos.2 hz
      set d : ℝ := Metric.infDist x D; have hd_nn : 0 ≤ d := Metric.infDist_nonneg
      set δ : ℝ := min 1 (ε / (d + 1))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hδ_mul : δ * (d + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      obtain ⟨y, hyD, hdy⟩ := (Metric.infDist_lt_iff hD_ne).1 (lt_add_of_pos_right d hδ_pos)
      rw [dist_eq_norm] at hdy
      have hsq : ‖x - y‖ ^ 2 < d ^ 2 + 2 * ε := by
        have := pow_lt_pow_left₀ hdy (norm_nonneg _) two_ne_zero; nlinarith
      have hlt_val : s < ⟪y, x⟫ - ‖y‖ ^ 2 / 2 := by
        have hid : ⟪y, x⟫ - ‖y‖ ^ 2 / 2 = ‖x‖ ^ 2 / 2 - ‖x - y‖ ^ 2 / 2 := by
          rw [norm_sub_sq_real, real_inner_comm]; ring
        have hd_half : halfInfDistSq D x = d ^ 2 / 2 := by rw [halfInfDistSq_def]; ring
        dsimp only [ε, r] at *; linarith
      have hle_conj := TauCeti.sub_le_fenchelConjugate (B := innerₗ X) φ y x
      simp only [φ, charIndicator_of_mem hyD, add_zero, innerₗ_apply_apply, ← EReal.coe_sub]
        at hle_conj
      exact hzs ▸ (EReal.coe_lt_coe_iff.2 hlt_val).trans_le hle_conj

/-- Extended-real difference-of-convex representation of `halfInfDistSq D x` as `‖x‖ ^ 2 / 2` minus
the Fenchel conjugate of `y ↦ ‖y‖ ^ 2 / 2 + charIndicator D y` for nonempty `D ⊆ X`. -/
theorem lem_dist_fenchelConjugate {D : Set X} (hD_ne : D.Nonempty) (x : X) :
    ((halfInfDistSq D x : ℝ) : EReal) =
      ((‖x‖ ^ 2 / 2 : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ X)
          (fun y : X ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal) + charIndicator D y) x := by
  rw [fenchelConjugate_half_norm_sq_add_charIndicator hD_ne x, ← EReal.coe_sub]; congr 1; ring

/-- Real-valued difference-of-convex identity expressing `halfInfDistSq D x` as `‖x‖ ^ 2 / 2` minus
the `toReal` Fenchel conjugate of `y ↦ ‖y‖ ^ 2 / 2 + charIndicator D y` for nonempty `D ⊆ X`. -/
theorem lem_dist_fenchelConjugate_toReal {D : Set X} (hD_ne : D.Nonempty) (x : X) :
    halfInfDistSq D x =
      ‖x‖ ^ 2 / 2 -
        (TauCeti.fenchelConjugate (innerₗ X)
          (fun y : X ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal) + charIndicator D y) x).toReal := by
  rw [fenchelConjugate_half_norm_sq_add_charIndicator hD_ne x, EReal.toReal_coe]; ring

end InnerDist

section HilbertDist

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- On a real Hilbert space `X`, for any nonempty closed convex subset `D ⊆ X`, `halfInfDistSq D`
has Fréchet gradient `x - Metric.nearestPointProj D x` at every `x : X`. -/
theorem lem_dist_gradient {D : Set X} (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (x : X) :
    HasGradientAt (halfInfDistSq D) (x - Metric.nearestPointProj D x) x :=
  VariationalAnalysis.hasGradientAt_halfInfDistSq_of_isClosed_convex hD_ne hD_closed hD_conv x

/-- On a real Hilbert space `X`, for any nonempty closed convex subset `D ⊆ X`,
`z ↦ Metric.infDist z D ^ 2` has Fréchet gradient `(2 : ℝ) • (x - Metric.nearestPointProj D x)` at
every `x : X`. -/
theorem hasGradientAt_infDist_sq {D : Set X} (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (x : X) :
    HasGradientAt (fun z : X ↦ Metric.infDist z D ^ 2)
      ((2 : ℝ) • (x - Metric.nearestPointProj D x)) x := by
  have h := (lem_dist_gradient hD_ne hD_closed hD_conv x).hasFDerivAt.const_smul (2 : ℝ)
  have hfn : (2 : ℝ) • halfInfDistSq D = fun z : X ↦ Metric.infDist z D ^ 2 := by
    ext z; rw [Pi.smul_apply, smul_eq_mul, halfInfDistSq_def]; ring
  rw [hfn] at h
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact h

/-- On a real Hilbert space `X`, `halfInfDistSq D` has `1`-Lipschitz Fréchet gradient
`x ↦ x - Metric.nearestPointProj D x` for every nonempty closed convex subset `D ⊆ X`. -/
theorem hasLipschitzGrad_halfInfDistSq {D : Set X} (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) :
    TauCeti.HasLipschitzGrad 1 (halfInfDistSq D) (fun x ↦ x - Metric.nearestPointProj D x) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact (lem_dist_gradient hD_ne hD_closed hD_conv x).hasFDerivAt.congr_fderiv (by ext v; rfl)
  have hnx := sub_mem_convexNormalCone_of_nearestPointProj hD_ne hD_closed hD_conv x
  have hny := sub_mem_convexNormalCone_of_nearestPointProj hD_ne hD_closed hD_conv y
  set px := Metric.nearestPointProj D x; set py := Metric.nearestPointProj D y
  have h1 : ⟪x - px, py - px⟫ ≤ 0 := hnx.2 py hny.1
  have h2 : ⟪y - py, px - py⟫ ≤ 0 := hny.2 px hnx.1
  have hmono : 0 ≤ ⟪(x - px) - (y - py), px - py⟫ := by
    rw [inner_sub_left]
    have h1' : -⟪x - px, px - py⟫ ≤ 0 := by
      rwa [show px - py = -(py - px) by abel, inner_neg_right, neg_neg]
    linarith
  have hsplit : ‖x - y‖ ^ 2 =
      ‖(x - px) - (y - py)‖ ^ 2 + 2 * ⟪(x - px) - (y - py), px - py⟫ + ‖px - py‖ ^ 2 := by
    rw [show x - y = ((x - px) - (y - py)) + (px - py) by abel, norm_add_sq_real]
  rw [one_mul]
  nlinarith [sq_nonneg ‖px - py‖, norm_nonneg (x - y), norm_nonneg ((x - px) - (y - py))]

end HilbertDist

end DistanceLemma

/-! ### Sharpness of sums, counterexample, and binary-constrained feasibility -/

section SumSharpness

/-- Local sharpness of `h₁ + h₂` on a pseudometric space `X`: if `S := solutionSet (h₁ + h₂)` is
nonempty with zero optimal value, `h₁` and `h₂` are nonnegative on `setNeighborhood S δ₂`, and `h₁`
has infimum `0` and modulus-`μ` sharpness relative to `S` on `setNeighborhood S δ₁`, then `h₁ + h₂`
satisfies `IsLocallySharp μ (min δ₁ δ₂)`. -/
theorem theo_sharpness_1_local {X : Type*} [PseudoMetricSpace X] {h₁ h₂ : X → ℝ} {μ δ₁ δ₂ : ℝ}
    (hS : (solutionSet (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal))).Nonempty)
    (h_inf : (⨅ x : X, ((h₁ x + h₂ x : ℝ) : EReal)) = 0)
    (hδ₂ : 0 < δ₂)
    (h_nonneg : ∀ x ∈ setNeighborhood (solutionSet (fun z ↦ ((h₁ z + h₂ z : ℝ) : EReal))) δ₂,
      0 ≤ h₁ x ∧ 0 ≤ h₂ x)
    (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (h_inf₁ : (⨅ x : X, (h₁ x : EReal)) = 0)
    (h_sharp₁ : ∀ x ∈ setNeighborhood (solutionSet (fun z ↦ ((h₁ z + h₂ z : ℝ) : EReal))) δ₁,
      (⨅ z : X, (h₁ z : EReal)) +
        ((μ * Metric.infDist x (solutionSet (fun z ↦ ((h₁ z + h₂ z : ℝ) : EReal))) : ℝ) : EReal) ≤
        (h₁ x : EReal)) :
    IsLocallySharp μ (min δ₁ δ₂) (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal)) := by
  set S := solutionSet (fun z : X ↦ ((h₁ z + h₂ z : ℝ) : EReal))
  rw [isLocallySharp_iff]; refine ⟨hμ, lt_min hδ₁ hδ₂, hS, fun x hx ↦ ?_⟩
  rw [mem_setNeighborhood_iff_infDist_lt hS, lt_min_iff] at hx
  have hs₁ := h_sharp₁ x ((mem_setNeighborhood_iff_infDist_lt hS).2 hx.1)
  have h₂_nn := (h_nonneg x ((mem_setNeighborhood_iff_infDist_lt hS).2 hx.2)).2
  rw [h_inf₁, zero_add, EReal.coe_le_coe_iff] at hs₁
  rw [h_inf, zero_add, EReal.coe_le_coe_iff]; linarith

/-- Global sharpness of `h₁ + h₂` on a pseudometric space `X`: if `S := solutionSet (h₁ + h₂)` is
nonempty with zero optimal value, `0 ≤ h₂ x` for all `x : X`, and `h₁` has infimum `0` and global
modulus-`μ` sharpness relative to `S`, then `h₁ + h₂` satisfies `IsGloballySharp μ`. -/
theorem theo_sharpness_1_global {X : Type*} [PseudoMetricSpace X] {h₁ h₂ : X → ℝ} {μ : ℝ}
    (hS : (solutionSet (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal))).Nonempty)
    (h_inf : (⨅ x : X, ((h₁ x + h₂ x : ℝ) : EReal)) = 0) (h₂_nonneg : ∀ x : X, 0 ≤ h₂ x)
    (hμ : 0 < μ) (h_inf₁ : (⨅ x : X, (h₁ x : EReal)) = 0)
    (h_sharp₁ : ∀ x : X,
      (⨅ z : X, (h₁ z : EReal)) +
        ((μ * Metric.infDist x (solutionSet (fun z ↦ ((h₁ z + h₂ z : ℝ) : EReal))) : ℝ) : EReal) ≤
        (h₁ x : EReal)) :
    IsGloballySharp μ (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal)) := by
  rw [isGloballySharp_iff]; refine ⟨hμ, hS, fun x ↦ ?_⟩
  have hs₁ := h_sharp₁ x; rw [h_inf₁, zero_add, EReal.coe_le_coe_iff] at hs₁
  rw [h_inf, zero_add, EReal.coe_le_coe_iff]; linarith [h₂_nonneg x]

/-- Global sharpness of `h₁ + h₂` on a pseudometric space `X` when
`solutionSet (h₁ + h₂) ⊆ solutionSet h₂`: local nonnegativity on
`setNeighborhood (solutionSet (h₁ + h₂)) δ₂` forces `0 ≤ h₂` globally, yielding
`IsGloballySharp μ (h₁ + h₂)`. -/
theorem theo_sharpness_1_global_of_subset_inter {X : Type*} [PseudoMetricSpace X] {h₁ h₂ : X → ℝ}
    {μ δ₂ : ℝ}
    (hS : (solutionSet (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal))).Nonempty)
    (hsub₂ : solutionSet (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal)) ⊆
      solutionSet (fun x ↦ (h₂ x : EReal)))
    (h_inf : (⨅ x : X, ((h₁ x + h₂ x : ℝ) : EReal)) = 0) (hδ₂ : 0 < δ₂)
    (h_nonneg : ∀ x ∈ setNeighborhood (solutionSet (fun z ↦ ((h₁ z + h₂ z : ℝ) : EReal))) δ₂,
      0 ≤ h₁ x ∧ 0 ≤ h₂ x)
    (hμ : 0 < μ) (h_inf₁ : (⨅ x : X, (h₁ x : EReal)) = 0)
    (h_sharp₁ : ∀ x : X,
      (⨅ z : X, (h₁ z : EReal)) +
        ((μ * Metric.infDist x (solutionSet (fun z ↦ ((h₁ z + h₂ z : ℝ) : EReal))) : ℝ) : EReal) ≤
        (h₁ x : EReal)) :
    IsGloballySharp μ (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal)) := by
  rcases hS with ⟨xStar, hxStar⟩
  have hxStar_nhd : xStar ∈
      setNeighborhood (solutionSet (fun z ↦ ((h₁ z + h₂ z : ℝ) : EReal))) δ₂ :=
    mem_setNeighborhood_iff.2 ⟨xStar, hxStar, by rw [dist_self]; exact hδ₂⟩
  have hxStar_min := mem_solutionSet_iff.1 (hsub₂ hxStar)
  exact theo_sharpness_1_global ⟨xStar, hxStar⟩ h_inf
    (fun x ↦ (h_nonneg xStar hxStar_nhd).2.trans (EReal.coe_le_coe_iff.1 (hxStar_min x)))
    hμ h_inf₁ h_sharp₁

/-- Counterexample on `ℝ` showing that local nonnegativity near `S := solutionSet (h₁ + h₂)` does
not imply global sharpness of `h₁ + h₂` when `S ⊆ solutionSet h₁` and `solutionSet h₂ = ∅`:
`h₁(x) = |x|` and `h₂(x) = min 0 (1 - |x|)` satisfy local nonnegativity and global `h₁`-sharpness
with `S = {0}`, yet `h₁ + h₂` fails `IsGloballySharp μ'` for every `μ' > 0`. -/
theorem not_theo_sharpness_1_global_of_local_nonneg :
    ∃ (h₁ h₂ : ℝ → ℝ) (μ δ₂ : ℝ),
      Continuous h₁ ∧ Continuous h₂ ∧
      (solutionSet (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal))).Nonempty ∧
      solutionSet (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal)) ⊆
        solutionSet (fun x ↦ (h₁ x : EReal)) ∧
      solutionSet (fun x ↦ (h₂ x : EReal)) = ∅ ∧
      (⨅ x : ℝ, ((h₁ x + h₂ x : ℝ) : EReal)) = 0 ∧ 0 < δ₂ ∧
      (∀ x ∈ setNeighborhood (solutionSet (fun z ↦ ((h₁ z + h₂ z : ℝ) : EReal))) δ₂,
        0 ≤ h₁ x ∧ 0 ≤ h₂ x) ∧
      0 < μ ∧ (⨅ x : ℝ, (h₁ x : EReal)) = 0 ∧ IsGloballySharp μ (fun x ↦ (h₁ x : EReal)) ∧
      (∀ x : ℝ,
        (⨅ z : ℝ, (h₁ z : EReal)) +
          ((μ * Metric.infDist x
            (solutionSet (fun z ↦ ((h₁ z + h₂ z : ℝ) : EReal))) : ℝ) : EReal) ≤
          (h₁ x : EReal)) ∧
      ∀ μ' > 0, ¬ IsGloballySharp μ' (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal)) := by
  let h₁ : ℝ → ℝ := fun x ↦ |x|
  let h₂ : ℝ → ℝ := fun x ↦ min 0 (1 - |x|)
  have hsum_eq : ∀ x : ℝ, h₁ x + h₂ x = min |x| 1 := fun x ↦ by
    dsimp [h₁, h₂]; rcases le_total |x| 1 with hx | hx
    · rw [min_eq_left (by linarith), min_eq_left hx, add_zero]
    · rw [min_eq_right (by linarith), min_eq_right hx]; ring
  have hS : solutionSet (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal)) = {0} := by
    ext x; rw [mem_solutionSet_iff, mem_singleton_iff]; simp only [hsum_eq, EReal.coe_le_coe_iff]
    refine ⟨fun hx ↦ ?_, fun hx y ↦ by subst hx; simp [abs_nonneg]⟩
    rcases min_le_iff.1 (by simpa using hx 0 : min |x| 1 ≤ 0) with h | h
    · exact abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
    · linarith
  have hS₁ : solutionSet (fun x ↦ (h₁ x : EReal)) = {0} := by
    ext x; rw [mem_solutionSet_iff, mem_singleton_iff]; simp only [h₁, EReal.coe_le_coe_iff]
    exact ⟨fun hx ↦ abs_eq_zero.1 (le_antisymm (by simpa using hx 0) (abs_nonneg _)),
      fun hx y ↦ by subst hx; simp [abs_nonneg]⟩
  have hS₂ : solutionSet (fun x ↦ (h₂ x : EReal)) = ∅ := by
    ext x; rw [mem_solutionSet_iff]
    simp only [h₂, EReal.coe_le_coe_iff, mem_empty_iff_false, iff_false]; push Not
    refine ⟨|x| + 2, ?_⟩
    have hlo : -|x| ≤ min 0 (1 - |x|) := le_min (neg_nonpos.2 (abs_nonneg x)) (by linarith)
    have hval : min 0 (1 - |(|x| + 2)|) = -|x| - 1 := by
      rw [abs_of_pos (by positivity : 0 < |x| + 2), min_eq_right (by linarith [abs_nonneg x])]; ring
    linarith
  have hinf_sum : (⨅ x : ℝ, ((h₁ x + h₂ x : ℝ) : EReal)) = 0 :=
    coe_iInf_eq_zero_of_nonneg (fun x ↦ h₁ x + h₂ x)
      (fun x ↦ by rw [hsum_eq]; exact le_min (abs_nonneg x) zero_le_one) 0 (by simp [h₁, h₂])
  have hinf₁ : (⨅ x : ℝ, (h₁ x : EReal)) = 0 :=
    coe_iInf_eq_zero_of_nonneg h₁ (fun x ↦ abs_nonneg x) 0 (by simp [h₁])
  have hsharp₁ : IsGloballySharp 1 (fun x ↦ (h₁ x : EReal)) := by
    rw [isGloballySharp_iff]
    refine ⟨zero_lt_one, by rw [hS₁]; exact singleton_nonempty 0, fun x ↦ ?_⟩
    rw [hinf₁, zero_add, hS₁, Metric.infDist_singleton, Real.dist_eq, sub_zero, one_mul]
  refine ⟨h₁, h₂, 1, 1, continuous_abs, continuous_const.min (continuous_const.sub continuous_abs),
    by rw [hS]; exact singleton_nonempty 0, by rw [hS, hS₁], hS₂, hinf_sum, zero_lt_one, ?_,
    zero_lt_one, hinf₁, hsharp₁, ?_, ?_⟩
  · intro x hx; rw [hS, mem_setNeighborhood_iff] at hx; obtain ⟨_, rfl, hx_lt⟩ := hx
    rw [Real.dist_eq, sub_zero] at hx_lt; exact ⟨abs_nonneg x, le_min le_rfl (by linarith)⟩
  · intro x; rw [hinf₁, zero_add, hS, Metric.infDist_singleton, Real.dist_eq, sub_zero, one_mul]
  · intro μ' hμ' hg
    rw [isGloballySharp_iff] at hg
    have hle : (⨅ z, ((h₁ z + h₂ z : ℝ) : EReal)) +
        ((μ' * Metric.infDist (2 / μ' + 1)
          (solutionSet fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal)) : ℝ) : EReal) ≤
        ((h₁ (2 / μ' + 1) + h₂ (2 / μ' + 1) : ℝ) : EReal) := hg.2.2 (2 / μ' + 1)
    rw [hinf_sum, zero_add, hS, Metric.infDist_singleton, Real.dist_eq, sub_zero, hsum_eq,
      EReal.coe_le_coe_iff, abs_of_pos (by positivity : 0 < 2 / μ' + 1),
      min_eq_right (by linarith [div_pos zero_lt_two hμ'] : 1 ≤ 2 / μ' + 1)] at hle
    have hmul : μ' * (2 / μ' + 1) = 2 + μ' := by field_simp [hμ'.ne']
    linarith

/-- Non-degenerate joint witness on `EuclideanSpace ℝ (Fin 2)` inhabiting all hypotheses of both
`theo_sharpness_1_global` and `theo_sharpness_1_global_of_subset_inter` (`h₁ = binaryPenalty 2`,
`h₂ = halfInfDistSq (Metric.closedBall 0 2)`, `μ = 1`, `δ₂ = 1`, `S = binarySet 2 ⊆ D = S₂`). -/
theorem exists_theo_sharpness_1_global_witness :
    ∃ (h₁ h₂ : EuclideanSpace ℝ (Fin 2) → ℝ) (μ δ₂ : ℝ),
      (solutionSet (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal))).Nonempty ∧
      solutionSet (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal)) ⊆
        solutionSet (fun x ↦ (h₂ x : EReal)) ∧
      (⨅ x, ((h₁ x + h₂ x : ℝ) : EReal)) = 0 ∧
      (∀ x, 0 ≤ h₂ x) ∧ 0 < δ₂ ∧
      (∀ x ∈ setNeighborhood (solutionSet (fun z ↦ ((h₁ z + h₂ z : ℝ) : EReal))) δ₂,
        0 ≤ h₁ x ∧ 0 ≤ h₂ x) ∧
      0 < μ ∧ (⨅ x, (h₁ x : EReal)) = 0 ∧
      (∀ x, (⨅ z, (h₁ z : EReal)) +
        ((μ * Metric.infDist x
          (solutionSet (fun z ↦ ((h₁ z + h₂ z : ℝ) : EReal))) : ℝ) : EReal) ≤ (h₁ x : EReal)) ∧
      IsGloballySharp μ (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal)) := by
  let E := EuclideanSpace ℝ (Fin 2); let D : Set E := Metric.closedBall (0 : E) 2
  let h₁ : E → ℝ := binaryPenalty 2; let h₂ : E → ℝ := halfInfDistSq D
  have hbin_sub : binarySet 2 ⊆ D := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        show ‖x 0‖ ^ 2 = 1 by rcases hx 0 with h | h <;> simp [h],
        show ‖x 1‖ ^ 2 = 1 by rcases hx 1 with h | h <;> simp [h]]; norm_num
    nlinarith [norm_nonneg x]
  obtain ⟨b₀, hb₀⟩ := binarySet_nonempty 2
  have hb₀_zero : h₁ b₀ + h₂ b₀ = 0 := by
    have h1 := (binaryPenalty_eq_zero_iff 2).2 hb₀; have h2 := halfInfDistSq_of_mem (hbin_sub hb₀)
    dsimp only [h₁, h₂]; linarith
  have hS : solutionSet (fun x ↦ ((h₁ x + h₂ x : ℝ) : EReal)) = binarySet 2 := by
    ext x; rw [mem_solutionSet_iff]; simp only [EReal.coe_le_coe_iff]
    refine ⟨fun hx ↦ (binaryPenalty_eq_zero_iff 2).1 (by
      have hle : h₁ x + h₂ x ≤ 0 := hb₀_zero ▸ hx b₀
      dsimp only [h₁, h₂] at hle; linarith [binaryPenalty_nonneg 2 x, halfInfDistSq_nonneg D x]),
      fun hx y ↦ by
        have h1 := (binaryPenalty_eq_zero_iff 2).2 hx; have h2 := halfInfDistSq_of_mem (hbin_sub hx)
        have hx0 : h₁ x + h₂ x = 0 := by dsimp only [h₁, h₂]; linarith
        rw [hx0]; exact add_nonneg (binaryPenalty_nonneg 2 y) (halfInfDistSq_nonneg D y)⟩
  have hS₂ : solutionSet (fun x ↦ (h₂ x : EReal)) = D := by
    ext x; rw [mem_solutionSet_iff]; simp only [EReal.coe_le_coe_iff, h₂]
    exact ⟨fun hx ↦ (halfInfDistSq_eq_zero_iff ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
      Metric.isClosed_closedBall).1 (le_antisymm (halfInfDistSq_of_mem (hbin_sub hb₀) ▸ hx b₀)
      (halfInfDistSq_nonneg D x)), fun hx y ↦
      (halfInfDistSq_of_mem hx).symm ▸ halfInfDistSq_nonneg D y⟩
  have hinf_sum : (⨅ x : E, ((h₁ x + h₂ x : ℝ) : EReal)) = 0 := coe_iInf_eq_zero_of_nonneg
    (fun x ↦ h₁ x + h₂ x)
    (fun x ↦ add_nonneg (binaryPenalty_nonneg 2 x) (halfInfDistSq_nonneg D x)) b₀ hb₀_zero
  have hinf₁ : (⨅ x : E, (h₁ x : EReal)) = 0 := coe_iInf_eq_zero_of_nonneg h₁
    (binaryPenalty_nonneg 2) b₀ ((binaryPenalty_eq_zero_iff 2).2 hb₀)
  have hsharp₁ : ∀ x : E, (⨅ z : E, (h₁ z : EReal)) + ((1 * Metric.infDist x (solutionSet
      (fun z ↦ ((h₁ z + h₂ z : ℝ) : EReal))) : ℝ) : EReal) ≤ (h₁ x : EReal) := fun x ↦ by
    have h := (isGloballySharp_one_binaryPenalty 2).2.2 x; rwa [solutionSet_binaryPenalty,
      ← hS] at h
  exact ⟨h₁, h₂, 1, 1, hS ▸ ⟨b₀, hb₀⟩, by rw [hS, hS₂]; exact hbin_sub, hinf_sum, fun x ↦
    halfInfDistSq_nonneg D x, zero_lt_one, fun x _ ↦ ⟨binaryPenalty_nonneg 2 x,
    halfInfDistSq_nonneg D x⟩, zero_lt_one, hinf₁, hsharp₁, theo_sharpness_1_global (hS ▸
    ⟨b₀, hb₀⟩) hinf_sum (fun x ↦ halfInfDistSq_nonneg D x) zero_lt_one hinf₁ hsharp₁⟩

/-- Squared-distance constraint penalty `x ↦ halfInfDistSq D (A x)` associated with a subset
`D ⊆ Y` and continuous linear operator `A : X →L[ℝ] Y`. -/
def feasibilitySmooth {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (D : Set Y) (A : X →L[ℝ] Y) (x : X) : ℝ :=
  halfInfDistSq D (A x)
/-- Definitional unfolding of `feasibilitySmooth`. -/
theorem feasibilitySmooth_def {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (D : Set Y) (A : X →L[ℝ] Y) :
    feasibilitySmooth D A = fun x ↦ halfInfDistSq D (A x) := rfl
@[simp, grind =] theorem feasibilitySmooth_apply {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (D : Set Y) (A : X →L[ℝ] Y)
    (x : X) : feasibilitySmooth D A x = halfInfDistSq D (A x) := rfl

/-- Binary-constrained feasibility objective `binaryPenalty n x + halfInfDistSq D (A x)` on
`EuclideanSpace ℝ (Fin n)`. -/
def feasibilityObj {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ) (D : Set Y)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  binaryPenalty n x + halfInfDistSq D (A x)
/-- Definitional unfolding of `feasibilityObj`. -/
theorem feasibilityObj_def {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ)
    (D : Set Y) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y) :
    feasibilityObj n D A = fun x ↦ binaryPenalty n x + halfInfDistSq D (A x) := rfl
@[simp, grind =] theorem feasibilityObj_apply {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] (n : ℕ) (D : Set Y) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y)
    (x : EuclideanSpace ℝ (Fin n)) :
    feasibilityObj n D A x = binaryPenalty n x + halfInfDistSq D (A x) := rfl

/-- Coerced equality between `feasibilityObj n D A` and
`compositeObjective (binaryPenalty n ·) (feasibilitySmooth D A)`. -/
theorem coe_feasibilityObj_eq_compositeObjective {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] (n : ℕ) (D : Set Y) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y)
    (x : EuclideanSpace ℝ (Fin n)) :
    ((feasibilityObj n D A x : ℝ) : EReal) =
      compositeObjective (fun z ↦ (binaryPenalty n z : EReal)) (feasibilitySmooth D A) x := by
  rw [compositeObjective_apply, feasibilityObj_apply, feasibilitySmooth_apply, EReal.coe_add]

/-- When `D ⊆ Y` is nonempty and closed and `binarySet n ∩ A ⁻¹' D` is nonempty,
`solutionSet (feasibilityObj n D A ·) = binarySet n ∩ A ⁻¹' D`. -/
theorem solutionSet_feasibilityObj {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    {D : Set Y} {A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hfeas : (binarySet n ∩ A ⁻¹' D).Nonempty) :
    solutionSet (fun x ↦ ((feasibilityObj n D A x : ℝ) : EReal)) = binarySet n ∩ A ⁻¹' D := by
  obtain ⟨s₀, hs₀_bin, hs₀_D⟩ := hfeas
  have hs₀_zero : feasibilityObj n D A s₀ = 0 := by
    rw [feasibilityObj_apply, (binaryPenalty_eq_zero_iff n).2 hs₀_bin,
      halfInfDistSq_of_mem (mem_preimage.1 hs₀_D), add_zero]
  ext x; rw [mem_solutionSet_iff]; simp only [EReal.coe_le_coe_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨hx_bin, hx_D⟩ z ↦ ?_⟩
  · have hle0 : feasibilityObj n D A x ≤ 0 := hs₀_zero ▸ hx s₀
    have hnn1 := binaryPenalty_nonneg n x; have hnn2 := halfInfDistSq_nonneg D (A x)
    have h1 : binaryPenalty n x = 0 := by rw [feasibilityObj_apply] at hle0; linarith
    have h2 : halfInfDistSq D (A x) = 0 := by rw [feasibilityObj_apply] at hle0; linarith
    exact ⟨(binaryPenalty_eq_zero_iff n).1 h1, (halfInfDistSq_eq_zero_iff hD_ne hD_closed).1 h2⟩
  · rw [feasibilityObj_apply, (binaryPenalty_eq_zero_iff n).2 hx_bin,
      halfInfDistSq_of_mem (mem_preimage.1 hx_D), add_zero, feasibilityObj_apply]
    exact add_nonneg (binaryPenalty_nonneg n z) (halfInfDistSq_nonneg D (A z))

/-- When `D ⊆ Y` is nonempty and closed and `binarySet n ∩ A ⁻¹' D` is nonempty,
`feasibilityObj n D A` satisfies `IsLocallySharp 1 1`. -/
theorem isLocallySharp_feasibilityObj {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {D : Set Y} {A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hfeas : (binarySet n ∩ A ⁻¹' D).Nonempty) :
    IsLocallySharp 1 1 (fun x ↦ ((feasibilityObj n D A x : ℝ) : EReal)) := by
  have hfun : (fun z ↦ ((binaryPenalty n z + feasibilitySmooth D A z : ℝ) : EReal)) =
      fun z ↦ ((feasibilityObj n D A z : ℝ) : EReal) := rfl
  have hsol_eq := solutionSet_feasibilityObj hD_ne hD_closed hfeas
  obtain ⟨s₀, hs₀⟩ := hfeas
  have hinf0 := coe_iInf_eq_zero_of_nonneg (feasibilityObj n D A)
    (fun z ↦ add_nonneg (binaryPenalty_nonneg n z) (halfInfDistSq_nonneg D (A z))) s₀
    (by rw [feasibilityObj_apply, (binaryPenalty_eq_zero_iff n).2 hs₀.1,
      halfInfDistSq_of_mem (mem_preimage.1 hs₀.2), add_zero])
  obtain ⟨b₀, hb₀⟩ := binarySet_nonempty n
  have hinf₁ := coe_iInf_eq_zero_of_nonneg (binaryPenalty n) (binaryPenalty_nonneg n) b₀
    ((binaryPenalty_eq_zero_iff n).2 hb₀)
  have hloc := theo_sharpness_1_local (h₁ := binaryPenalty n) (h₂ := feasibilitySmooth D A)
    (μ := 1) (δ₁ := 1) (δ₂ := 1) ⟨s₀, hfun ▸ hsol_eq.symm ▸ hs₀⟩ (hfun ▸ hinf0) zero_lt_one
    (fun x _ ↦ ⟨binaryPenalty_nonneg n x, halfInfDistSq_nonneg D (A x)⟩) zero_lt_one zero_lt_one
    hinf₁ fun x hx ↦ by
      rw [hfun, hsol_eq, mem_setNeighborhood_iff] at hx; obtain ⟨s, hs, hxs⟩ := hx
      rw [hinf₁, zero_add, hfun, hsol_eq, EReal.coe_le_coe_iff, one_mul]
      have hnb_eq : nearestBinary n x = s := by
        ext i
        have hcoord : |x i - s i| < 1 := by
          have h1 : ‖x i - s i‖ ^ 2 ≤ ‖x - s‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j - s j‖) (Finset.mem_univ i)
          have h2 : ‖x - s‖ ^ 2 < 1 := by
            rw [← dist_eq_norm]; nlinarith [dist_nonneg (x := x) (y := s)]
          have h3 : (x i - s i) ^ 2 < 1 := by simpa [Real.norm_eq_abs, sq_abs] using h1.trans_lt h2
          exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
        change (if 0 ≤ x i then (1 : ℝ) else -1) = s i
        rcases hs.1 i with hneg | hpos
        · rw [hneg] at hcoord ⊢
          exact ite_eq_right_iff.2 fun h0 ↦ absurd h0 (not_le.2 (by linarith [(abs_lt.1 hcoord).2]))
        · rw [hpos] at hcoord ⊢
          exact ite_eq_left_iff.2 fun h0 ↦ absurd (by linarith [(abs_lt.1 hcoord).1] : 0 ≤ x i) h0
      calc Metric.infDist x (binarySet n ∩ A ⁻¹' D)
          ≤ dist x (nearestBinary n x) := Metric.infDist_le_dist_of_mem (hnb_eq.symm ▸ hs)
        _ = Metric.infDist x (binarySet n) := dist_nearestBinary_eq_infDist n x
        _ ≤ binaryPenalty n x := by
          have hglob := (isGloballySharp_one_binaryPenalty n).2.2 x
          rwa [hinf₁, zero_add, solutionSet_binaryPenalty, one_mul, EReal.coe_le_coe_iff] at hglob
  simpa [min_self, hfun] using hloc

private lemma dist_le_two_mul_succ_of_mem_binarySet {n : ℕ} {s₁ s₂ : EuclideanSpace ℝ (Fin n)}
    (hs₁ : s₁ ∈ binarySet n) (hs₂ : s₂ ∈ binarySet n) : dist s₁ s₂ ≤ 2 * (n + 1 : ℝ) := by
  have hnorm {s : EuclideanSpace ℝ (Fin n)} (hs : s ∈ binarySet n) : ‖s‖ ≤ n + 1 := by
    have hsq : ‖s‖ ^ 2 = n := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∀ i : Fin n, ‖s i‖ ^ 2 = (1 : ℝ) := fun i ↦ by rcases hs i with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i]; simp
    have hle : ‖s‖ ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by rw [hsq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [norm_nonneg s, show (0 : ℝ) ≤ n + 1 by positivity]
  calc dist s₁ s₂ ≤ dist s₁ 0 + dist 0 s₂ := dist_triangle s₁ 0 s₂
    _ = ‖s₁‖ + ‖s₂‖ := by simp [dist_zero_right, dist_zero_left]
    _ ≤ (n + 1 : ℝ) + (n + 1 : ℝ) := add_le_add (hnorm hs₁) (hnorm hs₂)
    _ = 2 * (n + 1 : ℝ) := by ring

/-- Whenever `D ⊆ Y` is nonempty and closed and `binarySet n ∩ A ⁻¹' D` is nonempty, there exists
`μ > 0` such that `feasibilityObj n D A` satisfies `IsGloballySharp μ`. -/
theorem exists_isGloballySharp_feasibilityObj {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {D : Set Y} {A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hfeas : (binarySet n ∩ A ⁻¹' D).Nonempty) :
    ∃ μ > 0, IsGloballySharp μ (fun x ↦ ((feasibilityObj n D A x : ℝ) : EReal)) := by
  classical
  set S := binarySet n ∩ A ⁻¹' D
  have hsol_eq : solutionSet (fun x ↦ ((feasibilityObj n D A x : ℝ) : EReal)) = S :=
    solutionSet_feasibilityObj hD_ne hD_closed hfeas
  obtain ⟨s₀, hs₀⟩ := hfeas
  have hs₀_sol : s₀ ∈ solutionSet (fun x ↦ ((feasibilityObj n D A x : ℝ) : EReal)) :=
    hsol_eq.symm ▸ hs₀
  have hinf0 := coe_iInf_eq_zero_of_nonneg (feasibilityObj n D A)
    (fun z ↦ add_nonneg (binaryPenalty_nonneg n z) (halfInfDistSq_nonneg D (A z))) s₀
    (by rw [feasibilityObj_apply, (binaryPenalty_eq_zero_iff n).2 hs₀.1,
      halfInfDistSq_of_mem (mem_preimage.1 hs₀.2), add_zero])
  obtain ⟨b₀, hb₀⟩ := binarySet_nonempty n
  have hinf₁ := coe_iInf_eq_zero_of_nonneg (binaryPenalty n) (binaryPenalty_nonneg n) b₀
    ((binaryPenalty_eq_zero_iff n).2 hb₀)
  have hbin_sharp : ∀ x : EuclideanSpace ℝ (Fin n),
      Metric.infDist x (binarySet n) ≤ binaryPenalty n x := fun x ↦ by
    have hg := (isGloballySharp_one_binaryPenalty n).2.2 x
    rwa [hinf₁, zero_add, solutionSet_binaryPenalty, one_mul, EReal.coe_le_coe_iff] at hg
  by_cases hsub : binarySet n ⊆ S
  · refine ⟨1, zero_lt_one, isGloballySharp_iff.2 ⟨zero_lt_one, ⟨s₀, hs₀_sol⟩, fun x ↦ ?_⟩⟩
    have hS_bin : S = binarySet n := Subset.antisymm inter_subset_left hsub
    rw [hinf0, zero_add, hsol_eq, hS_bin, one_mul, EReal.coe_le_coe_iff, feasibilityObj_apply]
    linarith [hbin_sharp x, halfInfDistSq_nonneg D (A x)]
  · obtain ⟨s_bad, hs_bad_bin, hs_bad_not⟩ := not_subset.1 hsub
    have hK_ne : (binarySet n \ S).Nonempty := ⟨s_bad, hs_bad_bin, hs_bad_not⟩
    have hK_fin : (binarySet n \ S).Finite := (finite_binarySet n).sdiff
    let KF : Finset (EuclideanSpace ℝ (Fin n)) := hK_fin.toFinset
    have hKF_ne : KF.Nonempty := hK_fin.toFinset_nonempty.2 hK_ne
    have hpos_on : ∀ s ∈ KF, 0 < Metric.infDist (A s) D := fun s hs ↦ by
      have hs_diff : s ∈ binarySet n \ S := hK_fin.mem_toFinset.1 hs
      have hne0 : Metric.infDist (A s) D ≠ 0 :=
        fun h0 ↦ hs_diff.2 ⟨hs_diff.1, (hD_closed.mem_iff_infDist_zero hD_ne).2 h0⟩
      exact lt_of_le_of_ne Metric.infDist_nonneg hne0.symm
    set d₀ : ℝ := KF.inf' hKF_ne (fun s ↦ Metric.infDist (A s) D)
    have hd₀_pos : 0 < d₀ := (Finset.lt_inf'_iff hKF_ne).2 hpos_on
    set R : ℝ := 2 * (n + 1 : ℝ); have hR_pos : 0 < R := by positivity
    set r : ℝ := d₀ / (2 * (‖A‖ + 1)); have hr_pos : 0 < r := div_pos hd₀_pos (by positivity)
    set μ₂ : ℝ := (1 + R / r)⁻¹; set μ₃ : ℝ := d₀ ^ 2 / (8 * (r + R))
    set μ : ℝ := min 1 (min μ₂ μ₃)
    have hμ_pos : 0 < μ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    refine ⟨μ, hμ_pos, isGloballySharp_iff.2 ⟨hμ_pos, ⟨s₀, hs₀_sol⟩, fun x ↦ ?_⟩⟩
    rw [hinf0, zero_add, hsol_eq, EReal.coe_le_coe_iff, feasibilityObj_apply]
    set s₁ := nearestBinary n x; have hs₁_bin : s₁ ∈ binarySet n := nearestBinary_mem n x
    have hs₁_dist : dist x s₁ ≤ binaryPenalty n x :=
      (dist_nearestBinary_eq_infDist n x).trans_le (hbin_sharp x)
    by_cases hs₁_S : s₁ ∈ S
    · have hμ1 : μ ≤ 1 := min_le_left _ _
      have h1 : Metric.infDist x S ≤ dist x s₁ := Metric.infDist_le_dist_of_mem hs₁_S
      nlinarith [Metric.infDist_nonneg (x := x) (s := S), halfInfDistSq_nonneg D (A x)]
    · have hd₀_le : d₀ ≤ Metric.infDist (A s₁) D :=
        Finset.inf'_le _ (hK_fin.mem_toFinset.2 ⟨hs₁_bin, hs₁_S⟩)
      have hinf_le : Metric.infDist x S ≤ dist x s₁ + R :=
        (Metric.infDist_le_dist_of_mem hs₀).trans ((dist_triangle x s₁ s₀).trans
          (add_le_add_right (dist_le_two_mul_succ_of_mem_binarySet hs₁_bin hs₀.1) _))
      by_cases hfar : r ≤ dist x s₁
      · have hμ2 : μ ≤ μ₂ := (min_le_right _ _).trans (min_le_left _ _)
        have hR_le : R ≤ (R / r) * dist x s₁ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]; nlinarith
        have hbound : Metric.infDist x S ≤ (1 + R / r) * binaryPenalty n x :=
          (hinf_le.trans (by linarith : dist x s₁ + R ≤ (1 + R / r) * dist x s₁)).trans
            (mul_le_mul_of_nonneg_left hs₁_dist (by positivity))
        have hinv : μ₂ * Metric.infDist x S ≤ binaryPenalty n x := by
          dsimp only [μ₂]; exact (inv_mul_le_iff₀ (by positivity)).2 hbound
        nlinarith [Metric.infDist_nonneg (x := x) (s := S), halfInfDistSq_nonneg D (A x)]
      · have hnear : dist x s₁ < r := not_le.1 hfar
        have hμ3 : μ ≤ μ₃ := (min_le_right _ _).trans (min_le_right _ _)
        have hAdist : dist (A s₁) (A x) ≤ d₀ / 2 := by
          calc dist (A s₁) (A x) = ‖A (s₁ - x)‖ := by rw [dist_eq_norm, map_sub]
            _ ≤ ‖A‖ * ‖s₁ - x‖ := A.le_opNorm _
            _ ≤ (‖A‖ + 1) * r := by
              rw [← dist_eq_norm, dist_comm]
              exact mul_le_mul (by linarith) hnear.le dist_nonneg (by positivity)
            _ = d₀ / 2 := by dsimp only [r]; field_simp [show ‖A‖ + 1 ≠ 0 by positivity]
        have hAx_ge : d₀ / 2 ≤ Metric.infDist (A x) D := by
          have := Metric.infDist_le_infDist_add_dist (x := A s₁) (y := A x) (s := D); linarith
        have hhalf_ge : d₀ ^ 2 / 8 ≤ halfInfDistSq D (A x) := by
          rw [halfInfDistSq_def]
          have := pow_le_pow_left₀ (by positivity) hAx_ge 2; linarith
        have hmul3 : μ₃ * Metric.infDist x S ≤ d₀ ^ 2 / 8 := by
          dsimp only [μ₃]
          calc d₀ ^ 2 / (8 * (r + R)) * Metric.infDist x S
              ≤ d₀ ^ 2 / (8 * (r + R)) * (r + R) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = d₀ ^ 2 / 8 := by field_simp [show r + R ≠ 0 by positivity]
        nlinarith [Metric.infDist_nonneg (x := x) (s := S), binaryPenalty_nonneg n x]

end SumSharpness

/-! ### Discrete tomography, closed-ball projection, and `‖A‖ ^ 2`-smoothness -/

section DiscreteTomography

/-- Linear discrepancy constraint set `{x : X | ‖A x - y‖ ≤ θ}` for `A : X →L[ℝ] Y`, target
`y : Y`, and tolerance `θ : ℝ`. -/
def discreteTomographyConstraint {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y : Y) (θ : ℝ) : Set X :=
  {x : X | ‖A x - y‖ ≤ θ}
/-- Definitional unfolding of `discreteTomographyConstraint`. -/
theorem discreteTomographyConstraint_def {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y : Y) (θ : ℝ) :
    discreteTomographyConstraint A y θ = {x : X | ‖A x - y‖ ≤ θ} := rfl
@[simp, grind =] theorem mem_discreteTomographyConstraint_iff {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : X →L[ℝ] Y} {y : Y} {θ : ℝ} {x : X} :
    x ∈ discreteTomographyConstraint A y θ ↔ ‖A x - y‖ ≤ θ := Iff.rfl

/-- Preimage identification `discreteTomographyConstraint A y θ = A ⁻¹' Metric.closedBall y θ`. -/
theorem discreteTomographyConstraint_eq_preimage {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (y : Y)
    (θ : ℝ) : discreteTomographyConstraint A y θ = A ⁻¹' Metric.closedBall y θ := by
  ext x; simp [Metric.mem_closedBall, dist_eq_norm]

/-- Continuously relaxed discrete tomography objective
`binaryPenalty n x + halfInfDistSq (Metric.closedBall y θ) (A x)` on `EuclideanSpace ℝ (Fin n)`. -/
def discreteTomographyObj {m : ℕ} (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((binaryPenalty n x + halfInfDistSq (Metric.closedBall y θ) (A x) : ℝ) : EReal)
/-- Definitional unfolding of `discreteTomographyObj`. -/
theorem discreteTomographyObj_def {m : ℕ} (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (θ : ℝ) :
    discreteTomographyObj n A y θ =
      fun x ↦ ((binaryPenalty n x + halfInfDistSq (Metric.closedBall y θ) (A x) : ℝ) : EReal) :=
  rfl
@[simp, grind =] theorem discreteTomographyObj_apply {m : ℕ} (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    discreteTomographyObj n A y θ x =
      ((binaryPenalty n x + halfInfDistSq (Metric.closedBall y θ) (A x) : ℝ) : EReal) := rfl

/-- Indicator shift identity `charIndicator (Metric.closedBall y θ) z =
charIndicator (Metric.closedBall 0 θ) (z - y)`. -/
theorem charIndicator_closedBall_eq {Y : Type*} [SeminormedAddCommGroup Y] (y : Y) (θ : ℝ)
    (z : Y) :
    charIndicator (Metric.closedBall y θ) z = charIndicator (Metric.closedBall (0 : Y) θ) (z - y) :=
  by
  by_cases hz : z ∈ Metric.closedBall y θ
  · rw [charIndicator_of_mem hz,
      charIndicator_of_mem (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)]
  · rw [charIndicator_of_notMem hz,
      charIndicator_of_notMem (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)]

/-- On a seminormed space `X` and real Hilbert space `Y`, `feasibilitySmooth D A` is convex on
`univ` for any nonempty closed convex `D ⊆ Y` and `A : X →L[ℝ] Y`. -/
theorem convexOn_feasibilitySmooth {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {D : Set Y}
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (A : X →L[ℝ] Y) :
    ConvexOn ℝ univ (feasibilitySmooth D A) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [feasibilitySmooth_apply, map_add, map_smul]
  exact (convexOn_halfInfDistSq_of_isClosed_convex hD_ne hD_closed hD_conv).2 trivial trivial
    ha hb hab

section HilbertTomography

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- On a real Hilbert space `Y`, for `0 < θ`, `Metric.nearestPointProj (Metric.closedBall y θ) z`
equals `z - proximalOp (‖·‖) (Real.toNNReal θ) (z - y)`. -/
theorem nearestPointProj_closedBall_eq_sub_proximalOp {θ : ℝ} (hθ : 0 < θ) (y z : Y) :
    Metric.nearestPointProj (Metric.closedBall y θ) z =
      z - proximalOp (fun u : Y ↦ (‖u‖ : EReal)) (Real.toNNReal θ) (z - y) := by
  set τ : ℝ≥0 := Real.toNNReal θ
  have hτ : 0 < τ := Real.toNNReal_pos.2 hθ
  have hτ_coe : (τ : ℝ) = θ := Real.coe_toNNReal θ hθ.le
  rw [proximalOp_norm hτ (z - y), hτ_coe]
  by_cases hz : ‖z - y‖ ≤ θ
  · have hmem : z ∈ Metric.closedBall y θ := by rwa [Metric.mem_closedBall, dist_eq_norm]
    rw [ite_eq_left_iff.2 fun h ↦ absurd hz h, sub_zero, Metric.nearestPointProj_of_mem hmem]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hz]
    have hlt : θ < ‖z - y‖ := not_le.1 hz; have hpos : 0 < ‖z - y‖ := hθ.trans hlt
    have hunp : z ∈ Metric.unpSet (Metric.closedBall y θ) := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨y, Metric.mem_closedBall_self hθ.le⟩
        Metric.isClosed_closedBall (convex_closedBall y θ)]; trivial
    set p : Y := z - (1 - θ / ‖z - y‖) • (z - y)
    have hp_eq : p = y + (θ / ‖z - y‖) • (z - y) := by dsimp only [p]; module
    symm; refine Metric.eq_nearestPointProj_of_mem_unpSet hunp
      ((Metric.mem_metricProjSet_iff_inner_le_zero (convex_closedBall y θ)).2 ⟨?_, fun w hw ↦ ?_⟩)
    · rw [hp_eq, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hθ.le hpos.le), div_mul_cancel₀ θ hpos.ne']
    · have hzp : z - p = (1 - θ / ‖z - y‖) • (z - y) := by dsimp only [p]; abel
      have hwp : w - p = (w - y) - (θ / ‖z - y‖) • (z - y) := by rw [hp_eq]; abel
      have hc_nn : 0 ≤ 1 - θ / ‖z - y‖ := sub_nonneg.2 ((div_le_one hpos).2 hlt.le)
      have hw_norm : ‖w - y‖ ≤ θ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have hinner : ⟪z - y, w - p⟫ ≤ 0 := by
        rw [hwp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          show θ / ‖z - y‖ * ‖z - y‖ ^ 2 = θ * ‖z - y‖ by field_simp [hpos.ne']]
        linarith [(real_inner_le_norm (z - y) (w - y)).trans
          (mul_le_mul_of_nonneg_left hw_norm hpos.le)]
      rw [hzp, real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hc_nn hinner

/-- On a real Hilbert space `Y`, for `0 < θ`, `Metric.nearestPointProj (Metric.closedBall y θ) z`
equals `y + Metric.nearestPointProj (Metric.closedBall 0 θ) (z - y)`. -/
theorem nearestPointProj_closedBall_eq_add_sub {θ : ℝ} (hθ : 0 < θ) (y z : Y) :
    Metric.nearestPointProj (Metric.closedBall y θ) z =
      y + Metric.nearestPointProj (Metric.closedBall (0 : Y) θ) (z - y) := by
  rw [nearestPointProj_closedBall_eq_sub_proximalOp hθ y z,
    nearestPointProj_closedBall_eq_sub_proximalOp hθ 0 (z - y), sub_zero]; abel

/-- Between real Hilbert spaces `X` and `Y`, for any nonempty closed convex `D ⊆ Y` and
`A : X →L[ℝ] Y`, `feasibilitySmooth D A` has `‖A‖ ^ 2`-Lipschitz Fréchet gradient
`x ↦ A.adjoint (A x - Metric.nearestPointProj D (A x))`. -/
theorem hasLipschitzGrad_feasibilitySmooth {D : Set Y} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (A : X →L[ℝ] Y) :
    TauCeti.HasLipschitzGrad (‖A‖ ^ 2) (feasibilitySmooth D A)
      (fun x ↦ A.adjoint (A x - Metric.nearestPointProj D (A x))) := by
  have hbase := hasLipschitzGrad_halfInfDistSq hD_ne hD_closed hD_conv
  rw [TauCeti.hasLipschitzGrad_iff] at hbase ⊢
  refine ⟨sq_nonneg ‖A‖, fun x ↦ ((hbase.2.1 (A x)).comp x A.hasFDerivAt).congr_fderiv ?_,
    fun x₁ x₂ ↦ ?_⟩
  · ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.adjoint_inner_left]
  · set r₁ := A x₁ - Metric.nearestPointProj D (A x₁)
    set r₂ := A x₂ - Metric.nearestPointProj D (A x₂)
    calc ‖A.adjoint r₁ - A.adjoint r₂‖
        = ‖A.adjoint (r₁ - r₂)‖ := by rw [← map_sub]
      _ ≤ ‖A.adjoint‖ * ‖r₁ - r₂‖ := A.adjoint.le_opNorm _
      _ = ‖A‖ * ‖r₁ - r₂‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖A‖ * (1 * ‖A x₁ - A x₂‖) :=
          mul_le_mul_of_nonneg_left (hbase.2.2 (A x₁) (A x₂)) (norm_nonneg A)
      _ ≤ ‖A‖ * (‖A‖ * ‖x₁ - x₂‖) := by
          rw [one_mul, ← map_sub]; exact mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg A)
      _ = ‖A‖ ^ 2 * ‖x₁ - x₂‖ := by ring

/-- Between real Hilbert spaces `X` and `Y`, for `0 < θ`, `A : X →L[ℝ] Y`, and `y : Y`,
`feasibilitySmooth (Metric.closedBall y θ) A` has `‖A‖ ^ 2`-Lipschitz Fréchet gradient
`x ↦ A.adjoint (proximalOp (‖·‖) (Real.toNNReal θ) (A x - y))`. -/
theorem hasLipschitzGrad_discreteTomographySmooth {θ : ℝ} (hθ : 0 < θ) (A : X →L[ℝ] Y) (y : Y) :
    TauCeti.HasLipschitzGrad (‖A‖ ^ 2) (feasibilitySmooth (Metric.closedBall y θ) A)
      (fun x ↦ A.adjoint (proximalOp (fun u : Y ↦ (‖u‖ : EReal)) (Real.toNNReal θ) (A x - y))) := by
  convert hasLipschitzGrad_feasibilitySmooth ⟨y, Metric.mem_closedBall_self hθ.le⟩
    Metric.isClosed_closedBall (convex_closedBall y θ) A using 1
  ext x; rw [nearestPointProj_closedBall_eq_sub_proximalOp hθ y (A x), sub_sub_cancel]

/-- For any nonempty closed convex `D ⊆ Y` in a real Hilbert space `Y` and
`A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y` with `binarySet n ∩ A ⁻¹' D` nonempty, `binaryPenalty n` and
`feasibilitySmooth D A` satisfy `IsFBProblem 2 (‖A‖ ^ 2)`. -/
theorem isFBProblem_feasibility {n : ℕ} {D : Set Y} (hD_ne : D.Nonempty) (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y)
    (hfeas : (binarySet n ∩ A ⁻¹' D).Nonempty) :
    IsFBProblem 2 (‖A‖ ^ 2) (fun x ↦ (binaryPenalty n x : EReal)) (feasibilitySmooth D A)
      (fun x ↦ A.adjoint (A x - Metric.nearestPointProj D (A x))) := by
  rw [isFBProblem_iff]
  refine ⟨isGammaRho_binaryPenalty n,
    ⟨0, fun x ↦ EReal.coe_le_coe_iff.2 (binaryPenalty_nonneg n x)⟩,
    convexOn_feasibilitySmooth hD_ne hD_closed hD_conv A,
    hasLipschitzGrad_feasibilitySmooth hD_ne hD_closed hD_conv A, ?_⟩
  have hobj : compositeObjective (fun x ↦ (binaryPenalty n x : EReal)) (feasibilitySmooth D A) =
      fun x ↦ ((feasibilityObj n D A x : ℝ) : EReal) := by
    ext x; exact (coe_feasibilityObj_eq_compositeObjective n D A x).symm
  rwa [hobj, solutionSet_feasibilityObj hD_ne hD_closed hfeas]

/-- Every feasible discrete tomography instance with `0 < θ` and
`binarySet n ∩ discreteTomographyConstraint A y θ` nonempty satisfies `IsFBProblem 2 (‖A‖ ^ 2)` with
smooth gradient expressed via `proximalOp (‖·‖)`. -/
theorem isFBProblem_discreteTomography {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) {θ : ℝ} (hθ : 0 < θ)
    (hfeas : (binarySet n ∩ discreteTomographyConstraint A y θ).Nonempty) :
    IsFBProblem 2 (‖A‖ ^ 2) (fun x ↦ (binaryPenalty n x : EReal))
      (feasibilitySmooth (Metric.closedBall y θ) A)
      (fun x ↦ A.adjoint (proximalOp (fun u : EuclideanSpace ℝ (Fin m) ↦ (‖u‖ : EReal))
        (Real.toNNReal θ) (A x - y))) := by
  rw [discreteTomographyConstraint_eq_preimage] at hfeas
  convert isFBProblem_feasibility ⟨y, Metric.mem_closedBall_self hθ.le⟩
    Metric.isClosed_closedBall (convex_closedBall y θ) A hfeas using 1
  ext x; rw [nearestPointProj_closedBall_eq_sub_proximalOp hθ y (A x), sub_sub_cancel]

end HilbertTomography

/-! ### Joint intended-domain non-vacuity on `EuclideanSpace ℝ (Fin 2)` -/

/-- Non-degenerate two-dimensional discrete tomography forward-backward instance (`n = 2, m = 1`,
rank-one projection `A x = (x 0)` with `‖A‖ = 1`, target `y = (1)`, `θ = 1 / 2`, proper binary
solution set `S ⊂ binarySet 2`) jointly inhabiting `IsFBProblem`, `IsGloballySharp`,
`StepSizeConditions`, strict interior initial-tube bounds
`tubeLower < Metric.infDist x₀ S < tubeUpper` for both `εPos > 0` and `ε = 0`, and infinite
`IsInexactFBSeq` trajectories. -/
theorem exists_nondegenerate_discreteTomography_fb_instance :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (y : EuclideanSpace ℝ (Fin 1)) (θ μ α εPos : ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → EReal) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradG : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (xSeq : ℕ → EuclideanSpace ℝ (Fin 2)),
      0 < θ ∧ 0 < ‖A‖ ^ 2 ∧ 0 < μ ∧ 0 < εPos ∧
      compositeObjective f g = discreteTomographyObj 2 A y θ ∧
      solutionSet (compositeObjective f g) ⊂ binarySet 2 ∧
      IsFBProblem 2 (‖A‖ ^ 2) f g gradG ∧
      IsGloballySharp μ (compositeObjective f g) ∧
      StepSizeConditions μ 2 (‖A‖ ^ 2) εPos α ∧
      StepSizeConditions μ 2 (‖A‖ ^ 2) 0 α ∧
      x₀ ∉ solutionSet (compositeObjective f g) ∧
      tubeLower μ 2 εPos α < Metric.infDist x₀ (solutionSet (compositeObjective f g)) ∧
      Metric.infDist x₀ (solutionSet (compositeObjective f g)) < tubeUpper μ 2 εPos α ∧
      tubeLower μ 2 0 α < Metric.infDist x₀ (solutionSet (compositeObjective f g)) ∧
      Metric.infDist x₀ (solutionSet (compositeObjective f g)) < tubeUpper μ 2 0 α ∧
      Metric.infDist x₀ (solutionSet (compositeObjective f g)) < 2 * μ / 2 ∧
      xSeq 0 = x₀ ∧
      IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ εPos) xSeq ∧
      IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ 0) xSeq := by
  let Aₗ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun _ ↦ x 0)
      map_add' := fun x z ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  have hA_bound : ∀ x : EuclideanSpace ℝ (Fin 2), ‖Aₗ x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
    simp only [Aₗ, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_one, Fin.sum_univ_two]
    linarith [sq_nonneg ‖x 1‖]
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) := Aₗ.mkContinuous 1 hA_bound
  have hA_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) : A x i = x 0 := rfl
  have hA_norm : ‖A‖ = 1 := by
    refine le_antisymm (Aₗ.mkContinuous_norm_le zero_le_one hA_bound) ?_
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [e₀]
      nlinarith [norm_nonneg e₀]
    have hAe₀ : ‖A e₀‖ = 1 := by
      have hsq : ‖A e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; norm_num [hA_apply, e₀]
      nlinarith [norm_nonneg (A e₀)]
    have hle := A.le_opNorm e₀; rwa [he₀, hAe₀, mul_one] at hle
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let θ : ℝ := 1 / 2; have hθ : 0 < θ := by norm_num [θ]
  let sStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hsStar_feas : sStar ∈ binarySet 2 ∩ discreteTomographyConstraint A y θ := by
    refine ⟨fun i ↦ by fin_cases i <;> exact Or.inr rfl, ?_⟩
    rw [mem_discreteTomographyConstraint_iff]
    have h0 : ‖A sStar - y‖ ^ 2 = 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [hA_apply, sStar, y]
    nlinarith [norm_nonneg (A sStar - y), hθ]
  let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ (binaryPenalty 2 x : EReal)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := feasibilitySmooth (Metric.closedBall y θ) A
  let gradG : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ A.adjoint (proximalOp (fun u : EuclideanSpace ℝ (Fin 1) ↦ (‖u‖ : EReal))
      (Real.toNNReal θ) (A x - y))
  have hcomp_eq : compositeObjective f g = discreteTomographyObj 2 A y θ := by
    ext x; rw [compositeObjective_apply, discreteTomographyObj_apply, EReal.coe_add]; rfl
  have hcomp_feas : compositeObjective f g =
      fun x ↦ ((feasibilityObj 2 (Metric.closedBall y θ) A x : ℝ) : EReal) := by
    ext x; exact (coe_feasibilityObj_eq_compositeObjective 2 (Metric.closedBall y θ) A x).symm
  have hfeas_pre : (binarySet 2 ∩ A ⁻¹' Metric.closedBall y θ).Nonempty := by
    rw [← discreteTomographyConstraint_eq_preimage]; exact ⟨sStar, hsStar_feas⟩
  have hsol_eq : solutionSet (compositeObjective f g) =
      binarySet 2 ∩ A ⁻¹' Metric.closedBall y θ := by
    rw [hcomp_feas]
    exact solutionSet_feasibilityObj ⟨y, Metric.mem_closedBall_self hθ.le⟩
      Metric.isClosed_closedBall hfeas_pre
  have hssub : solutionSet (compositeObjective f g) ⊂ binarySet 2 := by
    rw [hsol_eq, ssubset_iff_subset_not_subset]; refine ⟨inter_subset_left, fun hsub ↦ ?_⟩
    let sBad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    have hsBad_bin : sBad ∈ binarySet 2 := fun i ↦ by fin_cases i <;> simp [sBad]
    have hsBad_ball : ‖A sBad - y‖ ≤ θ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using (hsub hsBad_bin).2
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hsBad_ball 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at hsq
    norm_num [hA_apply, sBad, y, θ] at hsq
  obtain ⟨μ, hμ_pos, hsharp_feas⟩ := exists_isGloballySharp_feasibilityObj
    ⟨y, Metric.mem_closedBall_self hθ.le⟩ Metric.isClosed_closedBall hfeas_pre
  have hsharp : IsGloballySharp μ (compositeObjective f g) := hcomp_feas.symm ▸ hsharp_feas
  have hfb : IsFBProblem 2 (‖A‖ ^ 2) f g gradG :=
    isFBProblem_discreteTomography A y hθ ⟨sStar, hsStar_feas⟩
  let α : ℝ := 1 / 6
  have hα_pos : 0 < α := by norm_num [α]
  have hα_lt : α < 1 / 2 := by norm_num [α]
  let r₀ : ℝ := min (1 / 2) (μ / 6); have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 + r₀, 1]
  have hx₀_not_sol : x₀ ∉ solutionSet (compositeObjective f g) := fun hx₀ ↦ by
    rcases (hsol_eq ▸ hx₀).1 0 with hneg | hpos
    · simp [x₀] at hneg; linarith
    · simp [x₀] at hpos; linarith
  have hsStar_sol : sStar ∈ solutionSet (compositeObjective f g) := by
    rw [hsol_eq, ← discreteTomographyConstraint_eq_preimage]; exact hsStar_feas
  set d₀ : ℝ := Metric.infDist x₀ (solutionSet (compositeObjective f g))
  have hx₀_dist_le : d₀ ≤ r₀ := by
    refine (Metric.infDist_le_dist_of_mem hsStar_sol).trans ?_
    rw [dist_eq_norm]
    have hsq : ‖x₀ - sStar‖ ^ 2 = r₀ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀, sStar]
    nlinarith [norm_nonneg (x₀ - sStar)]
  have hx₀_dist_pos : 0 < d₀ :=
    lt_of_le_of_ne Metric.infDist_nonneg (fun h0 ↦ hx₀_not_sol
      ((hfb.isClosed_solutionSet.mem_iff_infDist_zero ⟨sStar, hsStar_sol⟩).2 h0.symm))
  have hd₀_lt : d₀ < μ / 3 := by
    have hr₀_le : r₀ ≤ μ / 6 := min_le_right _ _
    linarith
  let B : ℝ := μ ^ 2 / (2 * (2 + 1)) * min (1 / (‖A‖ ^ 2 + 1)) (1 / (2 + 2))
  have hB_eq : B = μ ^ 2 / 24 := by dsimp [B]; rw [hA_norm]; norm_num; ring
  have hB_pos : 0 < B := by rw [hB_eq]; positivity
  have hgap_pos : 0 < 3 * d₀ * (2 * μ - 3 * d₀) := mul_pos (by positivity) (by linarith)
  let εPos : ℝ := min (min (B / 2) (μ ^ 2 / 60)) (3 * d₀ * (2 * μ - 3 * d₀) / 84)
  have hε_pos : 0 < εPos :=
    lt_min (lt_min (half_pos hB_pos) (by positivity)) (div_pos hgap_pos (by norm_num))
  have hstep_pos : StepSizeConditions μ 2 (‖A‖ ^ 2) εPos α := by
    rw [stepSizeConditions_iff]
    have hε_lt_B : εPos < B :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hB_pos)
    have hε_le60 : εPos ≤ μ ^ 2 / 60 := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨hε_pos.le, hα_pos, hε_lt_B, ?_, by rw [hA_norm]; norm_num [α], by norm_num [α]⟩
    rw [div_le_iff₀ (by nlinarith : 0 < μ ^ 2 - 2 * εPos * (2 + 1))]; dsimp [α]; nlinarith
  have hstep_zero : StepSizeConditions μ 2 (‖A‖ ^ 2) 0 α := by
    rw [stepSizeConditions_iff]
    exact ⟨le_rfl, hα_pos, hB_pos, by simp [hα_pos.le], by rw [hA_norm]; norm_num [α],
      by norm_num [α]⟩
  have htube_pos_lo : tubeLower μ 2 εPos α < d₀ := by
    rw [tubeLower_def]
    have hε_gap : εPos ≤ 3 * d₀ * (2 * μ - 3 * d₀) / 84 := min_le_right _ _
    have h42 : 2 * εPos * (2 + 1) * ((α + 1) / α) = 42 * εPos := by dsimp [α]; norm_num; ring
    have hid : (μ - 3 * d₀) ^ 2 = μ ^ 2 - 3 * d₀ * (2 * μ - 3 * d₀) := by ring
    have hsqrt_gt : μ - 3 * d₀ < Real.sqrt (μ ^ 2 - 2 * εPos * (2 + 1) * ((α + 1) / α)) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    linarith
  have htube_pos_hi : d₀ < tubeUpper μ 2 εPos α := by
    rw [tubeUpper_def]
    linarith [Real.sqrt_nonneg (μ ^ 2 - 2 * εPos * (2 + 1) * ((α + 1) / α))]
  have htube_lo : tubeLower μ 2 0 α = 0 := by rw [tubeLower_def]; simp [Real.sqrt_sq hμ_pos.le]
  have htube_hi : tubeUpper μ 2 0 α = 2 * μ / 3 := by
    rw [tubeUpper_def]; simp only [mul_zero, zero_mul, sub_zero, Real.sqrt_sq hμ_pos.le]; ring
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec x₀ fun _ xt ↦ binaryProx 2 α (xt - α • gradG xt)
  have hxSeq_step (ε : ℝ) (hε : 0 ≤ ε) :
      IsInexactFBSeq f gradG (fun _ ↦ α) (fun _ ↦ ε) xSeq := by
    rw [isInexactFBSeq_iff]
    refine ⟨EReal.coe_ne_top _, fun _ ↦ hε, fun _ ↦ hα_pos, fun t ↦ ?_⟩
    set w := xSeq t - α • gradG (xSeq t)
    have hmem : xSeq (t + 1) ∈ proxMap α f w := by
      change binaryProx 2 α w ∈ proxMap α f w; rw [proxMap_binaryPenalty 2 hα_pos hα_lt w]; rfl
    rw [mem_proxMap_iff, isMinOn_univ_iff] at hmem; rw [mem_epsProxSet_iff, isEpsSolution_iff]
    exact ⟨by simp [f], by simp [f], fun z ↦ (hmem z).trans (le_add_of_nonneg_right
      (EReal.coe_nonneg.2 hε))⟩
  exact ⟨A, y, θ, μ, α, εPos, f, g, gradG, x₀, xSeq, hθ, by rw [hA_norm]; norm_num, hμ_pos,
    hε_pos, hcomp_eq, hssub, hfb, hsharp, hstep_pos, hstep_zero, hx₀_not_sol, htube_pos_lo,
    htube_pos_hi, by linarith, by linarith, by linarith, rfl, hxSeq_step εPos hε_pos.le,
    hxSeq_step 0 le_rfl⟩

end DiscreteTomography

end Papers.arxiv_2303_14021

end
