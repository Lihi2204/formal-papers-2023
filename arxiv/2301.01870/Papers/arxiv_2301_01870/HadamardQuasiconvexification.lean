module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Grabovsky, Lev Truskinovsky, "A class
   of nonlinear elasticity problems with no local but many global minimizers",
   arXiv:2301.01870 (v1), https://arxiv.org/abs/2301.01870. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import Papers.arxiv_2301_01870.NullLagrangianJ2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Quasiconvexification of Geometrically Linearized Hadamard Materials

This module formalizes Theorem 2.1, Corollary 2.2, and the acoustic-threshold remark of
Section 2 of Yury Grabovsky and Lev Truskinovsky, *A class of nonlinear
elasticity problems with no local but many global minimizers* (`arXiv:2301.01870v1`), under
standard Lean axioms:

1. **Periodic quasiconvexification and Theorem 2.1 (`\label{th:exqcx}`, `\eqref{ex:qcx}`,
   `\eqref{Fdef}`, `\eqref{qcxper}`, `\eqref{enerform}`, `\eqref{ex:keyineq}`)**:
   - `phiPotential`, `periodicQuasiconvexEnv`, `admissibleGradientSet`, and
     `hadamardLinearizedEnergy_eq_phiPotential`.
   - `exists_periodic_laminate_integral_eq`: explicit rank-one periodic laminate attainment on
     $(0, 1)^d$ (`\eqref{lever_rule}`, `\eqref{peratt}`).
   - `periodicQuasiconvexEnv_hadamardLinearizedEnergy`:
     $QW_0(\mathbf{H}) = \Phi^{**}(\mathrm{Tr}\,\mathbf{H}) +
     \frac{\mu}{4}|\mathbf{H} - \mathbf{H}^{\mathsf{T}}|^2 - 2\mu J_2(\mathbf{H})$.
2. **Bi-quadratic common tangent binodal and Corollary 2.2 (`\eqref{th12}`,
   and Remark)**:
   - `binodalLeft`, `binodalRight`, `binodalLeft_lt_binodalRight`, `biQuadraticPhiEnv`,
     `isConvexEnvelopeOf_biQuadraticPhiEnv`,
     `admissibleGradientSet_hadamardLinearizedEnergy_biQuadratic`, and
     `periodicQuasiconvexEnv_hadamardLinearizedEnergy_smul_one`.
-/

@[expose] public section

namespace Papers.arxiv_2301_01870

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped ENNReal Matrix NNReal Topology

/-! ### 1. Periodic Quasiconvexification and Theorem 2.1 -/

section Quasiconvexification

/-- Effective scalar volumetric potential
$\Phi(\theta) = f(\theta) + \frac{d-1}{d}\mu \theta^2$ (`\eqref{Fdef}`). -/
noncomputable def phiPotential (d : ℕ) (f : ℝ → ℝ) (μ θ : ℝ) : ℝ :=
  f θ + ((d - 1 : ℝ) / d) * μ * θ ^ 2

/-- Definitional formula for `phiPotential`. -/
lemma phiPotential_def (d : ℕ) (f : ℝ → ℝ) (μ θ : ℝ) :
    phiPotential d f μ θ = f θ + ((d - 1 : ℝ) / d) * μ * θ ^ 2 := rfl

/-- Periodic quasiconvex envelope $QW(\mathbf{H})$ defined as the infimum of unit-cube cell
averages over all Lipschitz $\mathbb{Z}^d$-periodic displacement perturbations
(`\eqref{qcxper}`). -/
noncomputable def periodicQuasiconvexEnv {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf {v : ℝ | ∃ φ : (Fin d → ℝ) → (Fin d → ℝ),
    (∃ L : NNReal, LipschitzWith L φ) ∧ IsUnitCubePeriodic d φ ∧
      ∫ x in unitCube d, W (H + jacobianMatrix φ x) = v}

/-- Set of admissible displacement gradients $\mathcal{A} = \{\mathbf{H} : W(\mathbf{H}) =
QW(\mathbf{H})\}$ (`\eqref{admset}`). -/
def admissibleGradientSet {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  {H | W H = periodicQuasiconvexEnv W H}

/-- Membership characterization of `admissibleGradientSet`. -/
@[simp, grind =] lemma mem_admissibleGradientSet_iff {d : ℕ}
    {W : Matrix (Fin d) (Fin d) ℝ → ℝ} {H : Matrix (Fin d) (Fin d) ℝ} :
    H ∈ admissibleGradientSet W ↔ W H = periodicQuasiconvexEnv W H := Iff.rfl

/-- Reformulation of `hadamardLinearizedEnergy` in terms of `phiPotential`, the skew-symmetric
part `H - Hᵀ`, and `j2Invariant` (`\eqref{enerform}`). -/
theorem hadamardLinearizedEnergy_eq_phiPotential {d : ℕ} (hd : 0 < d) (f : ℝ → ℝ) (μ : ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    hadamardLinearizedEnergy d f μ H =
      phiPotential d f μ H.trace + (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ) -
        2 * μ * j2Invariant H := by
  rw [hadamardLinearizedEnergy_def, trace_linStrain, frobInner_devStrain_self hd H, phiPotential]
  ring

private lemma volume_unitCube_ne_top' (d : ℕ) : volume (unitCube d) ≠ ⊤ := by
  rw [volume_unitCube]; exact ENNReal.one_ne_top

private lemma isProbabilityMeasure_restrict_unitCube' (d : ℕ) :
    IsProbabilityMeasure (volume.restrict (unitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩

private lemma integrable_finset_sum_qcx {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_qcx {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_qcx s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma norm_pi_single_le_one' {d : ℕ} (j : Fin d) :
    ‖(Pi.single j (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k; by_cases hk : k = j <;> simp [hk]

private lemma aestronglyMeasurable_jacobianMatrix_entry' {d : ℕ} {K : ℝ≥0}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hL : LipschitzWith K φ) (i j : Fin d) :
    AEStronglyMeasurable (fun x ↦ jacobianMatrix φ x i j) volume := by
  have hi : LipschitzWith K (fun x ↦ φ x i) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦
      (dist_le_pi_dist (φ x) (φ y) i).trans (hL.dist_le_mul x y)
  refine (measurable_lineDeriv (𝕜 := ℝ) (v := Pi.single j 1) hi.continuous).aestronglyMeasurable
    |>.congr ?_
  filter_upwards [hL.ae_differentiableAt, hi.ae_differentiableAt] with x hx hx_i
  rw [jacobianMatrix_apply, fderiv_pi (differentiableAt_pi.mp hx), ContinuousLinearMap.pi_apply,
    hx_i.lineDeriv_eq_fderiv]

private lemma norm_jacobianMatrix_entry_le' {d : ℕ} {K : ℝ≥0}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hL : LipschitzWith K φ) (x : Fin d → ℝ) (i j : Fin d) :
    |jacobianMatrix φ x i j| ≤ K := by
  by_cases hdiff : DifferentiableAt ℝ φ x
  · have h1 := (le_opNorm (fderiv ℝ φ x) (Pi.single j 1)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_pi_single_le_one' j))
    have h4 : |jacobianMatrix φ x i j| ≤ ‖fderiv ℝ φ x (Pi.single j 1)‖ := by
      rw [jacobianMatrix_apply, ← Real.norm_eq_abs]; exact norm_le_pi_norm _ i
    exact h4.trans (h1.trans (norm_fderiv_le_of_lipschitz ℝ hL))
  · simp [jacobianMatrix_apply, fderiv_zero_of_not_differentiableAt hdiff]

private lemma integrableOn_jacobianMatrix_entry' {d : ℕ} {K : ℝ≥0}
    {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hL : LipschitzWith K φ) (i j : Fin d) :
    IntegrableOn (fun x ↦ jacobianMatrix φ x i j) (unitCube d) :=
  Measure.integrableOn_of_bounded (volume_unitCube_ne_top' d)
    (aestronglyMeasurable_jacobianMatrix_entry' hL i j) (M := K) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact norm_jacobianMatrix_entry_le' hL x i j)

private lemma entry_abs_le_sum_abs' {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |H i j| ≤ ∑ a : Fin d, ∑ b : Fin d, |H a b| :=
  (Finset.single_le_sum (fun b _ ↦ abs_nonneg (H i b)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (H a b))
      (Finset.mem_univ i))

private lemma abs_j2Invariant_le_of_entry_bound' {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j : Fin d, |A i j| ≤ B) :
    |j2Invariant A| ≤ (1 / 2 : ℝ) * (((d : ℝ) * B) ^ 2 + (d : ℝ) ^ 2 * B ^ 2) := by
  rw [j2Invariant_def, abs_mul, abs_of_nonneg (by positivity)]
  have htr_abs : |A.trace| ≤ (d : ℝ) * B := by
    rw [Matrix.trace]; exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hA i i).trans (by simp))
  have htr2_abs : |(A * A).trace| ≤ (d : ℝ) ^ 2 * B ^ 2 := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply]
    calc |∑ i : Fin d, ∑ j : Fin d, A i j * A j i|
        ≤ ∑ i : Fin d, |∑ j : Fin d, A i j * A j i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j * A j i| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, B ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, sq]; exact mul_le_mul (hA i j) (hA j i) (abs_nonneg _) hB
      _ = (d : ℝ) ^ 2 * B ^ 2 := by simp [sq]; ring
  have hsub_abs : |A.trace ^ 2 - (A * A).trace| ≤ ((d : ℝ) * B) ^ 2 + (d : ℝ) ^ 2 * B ^ 2 :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) htr_abs 2) htr2_abs)
  nlinarith

private lemma integrableOn_j2Invariant_add_jacobianMatrix' {d : ℕ} {K : ℝ≥0}
    (H : Matrix (Fin d) (Fin d) ℝ) {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hL : LipschitzWith K φ) :
    IntegrableOn (fun x ↦ j2Invariant (H + jacobianMatrix φ x)) (unitCube d) := by
  let M_H : ℝ := ∑ i : Fin d, ∑ j : Fin d, |H i j|
  have haes : AEStronglyMeasurable (fun x ↦ j2Invariant (H + jacobianMatrix φ x)) volume := by
    simp only [j2Invariant_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply]
    have hae1 := fun a b : Fin d ↦ aestronglyMeasurable_jacobianMatrix_entry' hL a b; fun_prop
  refine Measure.integrableOn_of_bounded (volume_unitCube_ne_top' d) haes
    (M := (1 / 2 : ℝ) * (((d : ℝ) * (M_H + K)) ^ 2 + (d : ℝ) ^ 2 * (M_H + K) ^ 2))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; refine abs_j2Invariant_le_of_entry_bound' (by positivity) fun i j ↦ ?_
  rw [Matrix.add_apply]; exact (abs_add_le _ _).trans (add_le_add (entry_abs_le_sum_abs' H i j)
    (norm_jacobianMatrix_entry_le' hL x i j))

private lemma integrableOn_frobInner_skew_add {d : ℕ} {K : ℝ≥0}
    (H : Matrix (Fin d) (Fin d) ℝ) {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hL : LipschitzWith K φ) :
    IntegrableOn (fun x ↦ Matrix.frobInner
      ((H + jacobianMatrix φ x) - (H + jacobianMatrix φ x)ᵀ)
      ((H + jacobianMatrix φ x) - (H + jacobianMatrix φ x)ᵀ)) (unitCube d) := by
  let M_H : ℝ := ∑ i : Fin d, ∑ j : Fin d, |H i j|
  have hae := fun a b : Fin d ↦ aestronglyMeasurable_jacobianMatrix_entry' hL a b
  have haes : AEStronglyMeasurable (fun x ↦ Matrix.frobInner
      ((H + jacobianMatrix φ x) - (H + jacobianMatrix φ x)ᵀ)
      ((H + jacobianMatrix φ x) - (H + jacobianMatrix φ x)ᵀ)) volume := by
    simp only [Matrix.frobInner_eq_sum, Matrix.sub_apply, Matrix.add_apply,
      Matrix.transpose_apply]; fun_prop
  refine Measure.integrableOn_of_bounded (volume_unitCube_ne_top' d) haes
    (M := (d : ℝ) ^ 2 * (2 * (M_H + K)) ^ 2) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Matrix.frobInner_self_nonneg _), Matrix.frobInner_eq_sum]
  calc ∑ i : Fin d, ∑ j : Fin d,
        (((H + jacobianMatrix φ x) - (H + jacobianMatrix φ x)ᵀ) i j) *
        (((H + jacobianMatrix φ x) - (H + jacobianMatrix φ x)ᵀ) i j)
      ≤ ∑ _ : Fin d, ∑ _ : Fin d, (2 * (M_H + K)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [← sq, ← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply]
        have h1 := entry_abs_le_sum_abs' H i j; have h2 := entry_abs_le_sum_abs' H j i
        linarith [abs_sub (H i j + jacobianMatrix φ x i j) (H j i + jacobianMatrix φ x j i),
          abs_add_le (H i j) (jacobianMatrix φ x i j), abs_add_le (H j i) (jacobianMatrix φ x j i),
          norm_jacobianMatrix_entry_le' hL x i j, norm_jacobianMatrix_entry_le' hL x j i]
    _ = (d : ℝ) ^ 2 * (2 * (M_H + K)) ^ 2 := by simp [sq]; ring

private lemma integrableOn_frobInner_skew_jacobianMatrix {d : ℕ} {K : ℝ≥0}
    (H : Matrix (Fin d) (Fin d) ℝ) {φ : (Fin d → ℝ) → (Fin d → ℝ)} (hL : LipschitzWith K φ) :
    IntegrableOn
      (fun x ↦ Matrix.frobInner (H - Hᵀ) (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ))
      (unitCube d) := by
  simp only [Matrix.frobInner_eq_sum, Matrix.sub_apply, Matrix.transpose_apply]
  exact integrable_finset_sum_qcx Finset.univ fun i _ ↦
    integrable_finset_sum_qcx Finset.univ fun j _ ↦
      ((integrableOn_jacobianMatrix_entry' hL i j).sub
        (integrableOn_jacobianMatrix_entry' hL j i)).const_mul _

private lemma integral_frobInner_skew_jacobianMatrix_eq_zero {d : ℕ} {K : ℝ≥0}
    (H : Matrix (Fin d) (Fin d) ℝ) {φ : (Fin d → ℝ) → (Fin d → ℝ)}
    (hL : LipschitzWith K φ) (hper : IsUnitCubePeriodic d φ) :
    ∫ x in unitCube d,
      Matrix.frobInner (H - Hᵀ) (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) = 0 := by
  have hint_ij : ∀ i j : Fin d, IntegrableOn
      (fun x ↦ (H i j - H j i) * (jacobianMatrix φ x i j - jacobianMatrix φ x j i))
      (unitCube d) := fun i j ↦ ((integrableOn_jacobianMatrix_entry' hL i j).sub
    (integrableOn_jacobianMatrix_entry' hL j i)).const_mul (H i j - H j i)
  simp only [Matrix.frobInner_eq_sum, Matrix.sub_apply, Matrix.transpose_apply]
  rw [integral_finset_sum_qcx Finset.univ fun i _ ↦
    integrable_finset_sum_qcx Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finset_sum_qcx Finset.univ fun j _ ↦ hint_ij i j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, integral_sub (integrableOn_jacobianMatrix_entry' hL i j)
    (integrableOn_jacobianMatrix_entry' hL j i),
    integral_jacobianMatrix_eq_zero_of_isUnitCubePeriodic ⟨K, hL⟩ hper,
    integral_jacobianMatrix_eq_zero_of_isUnitCubePeriodic ⟨K, hL⟩ hper]; ring

private lemma le_periodicQuasiconvexEnv_hadamardLinearizedEnergy {d : ℕ} (hd : 0 < d)
    {f : ℝ → ℝ} (hf_cont : Continuous f) {μ : ℝ} (hμ : 0 ≤ μ)
    {phiEnv : ℝ → ℝ} (henv : Convex.IsConvexEnvelopeOf Set.univ (phiPotential d f μ) phiEnv)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    phiEnv H.trace + (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ) - 2 * μ * j2Invariant H ≤
      periodicQuasiconvexEnv (hadamardLinearizedEnergy d f μ) H := by
  have hconv : ConvexOn ℝ Set.univ phiEnv := by simpa only [convexHull_univ] using henv.1.1
  have hphiEnv_contOn : ContinuousOn phiEnv Set.univ := hconv.continuousOn isOpen_univ
  refine le_csInf ⟨hadamardLinearizedEnergy d f μ H, fun _ ↦ 0, ⟨0, LipschitzWith.const _⟩,
      fun _ _ ↦ rfl, by simp [Measure.real, volume_unitCube]⟩ ?_
  rintro v ⟨φ, ⟨L, hL⟩, hper, rfl⟩
  let μQ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have : IsProbabilityMeasure μQ := isProbabilityMeasure_restrict_unitCube' d
  let trG : (Fin d → ℝ) → ℝ := fun x ↦ (H + jacobianMatrix φ x).trace
  have htrG_aes : AEStronglyMeasurable trG volume := by
    simp only [trG, Matrix.trace, Matrix.diag_apply, Matrix.add_apply]
    have hae := fun i : Fin d ↦ aestronglyMeasurable_jacobianMatrix_entry' hL i i; fun_prop
  have htrG_bound : ∀ x : Fin d → ℝ, |trG x| ≤ |H.trace| + (d : ℝ) * L := fun x ↦ by
    simp only [trG, Matrix.trace_add]
    calc |H.trace + (jacobianMatrix φ x).trace|
        ≤ |H.trace| + |(jacobianMatrix φ x).trace| := abs_add_le _ _
      _ ≤ |H.trace| + ∑ i : Fin d, |jacobianMatrix φ x i i| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ |H.trace| + ∑ _ : Fin d, (L : ℝ) := by
          gcongr with i _; exact norm_jacobianMatrix_entry_le' hL x i i
      _ = |H.trace| + (d : ℝ) * L := by simp
  have htrG_int : Integrable trG μQ := Measure.integrableOn_of_bounded (volume_unitCube_ne_top' d)
    htrG_aes (M := |H.trace| + (d : ℝ) * L) (Eventually.of_forall htrG_bound)
  have htrG_mean : ∫ x, trG x ∂μQ = H.trace := by
    simp only [trG, Matrix.trace, Matrix.diag_apply, Matrix.add_apply]
    rw [integral_finset_sum_qcx (f := fun i x ↦ H i i + jacobianMatrix φ x i i) Finset.univ
      fun i _ ↦ (integrable_const _).add (integrableOn_jacobianMatrix_entry' hL i i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_add (f := fun _ ↦ H i i) (g := fun x ↦ jacobianMatrix φ x i i)
      (integrable_const _) (integrableOn_jacobianMatrix_entry' hL i i),
      integral_jacobianMatrix_eq_zero_of_isUnitCubePeriodic ⟨L, hL⟩ hper]; simp [μQ, Measure.real]
  have hphi_cont : Continuous (phiPotential d f μ) := by unfold phiPotential; fun_prop
  obtain ⟨Mphi, hMphi⟩ := (isCompact_Icc (a := -(|H.trace| + (d : ℝ) * L))
    (b := |H.trace| + (d : ℝ) * L)).exists_bound_of_continuousOn hphi_cont.continuousOn
  obtain ⟨Menv, hMenv⟩ := (isCompact_Icc (a := -(|H.trace| + (d : ℝ) * L))
    (b := |H.trace| + (d : ℝ) * L)).exists_bound_of_continuousOn
    (hphiEnv_contOn.mono (Set.subset_univ _))
  have hint_phi : Integrable (fun x ↦ phiPotential d f μ (trG x)) μQ :=
    Measure.integrableOn_of_bounded (volume_unitCube_ne_top' d)
      (hphi_cont.comp_aestronglyMeasurable htrG_aes) (M := Mphi) (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using hMphi (trG x) (abs_le.mp (htrG_bound x)))
  have hint_env : Integrable (phiEnv ∘ trG) μQ :=
    Measure.integrableOn_of_bounded (volume_unitCube_ne_top' d)
      ((continuousOn_univ.mp hphiEnv_contOn).comp_aestronglyMeasurable htrG_aes) (M := Menv)
      (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using hMenv (trG x) (abs_le.mp (htrG_bound x)))
  have hjensen : phiEnv H.trace ≤ ∫ x, phiPotential d f μ (trG x) ∂μQ := by
    rw [← htrG_mean]; exact (hconv.map_integral_le hphiEnv_contOn isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) htrG_int hint_env).trans
      (integral_mono hint_env hint_phi fun x ↦ henv.1.2 (trG x) (Set.mem_univ _))
  let skewTerm : (Fin d → ℝ) → ℝ := fun x ↦
    (μ / 4) * Matrix.frobInner ((H + jacobianMatrix φ x) - (H + jacobianMatrix φ x)ᵀ)
      ((H + jacobianMatrix φ x) - (H + jacobianMatrix φ x)ᵀ)
  have hskew_int : Integrable skewTerm μQ := (integrableOn_frobInner_skew_add H hL).const_mul _
  let skewCross : (Fin d → ℝ) → ℝ := fun x ↦
    (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ) +
      (μ / 4) * (2 * Matrix.frobInner (H - Hᵀ) (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ))
  have hskew_lb : (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ) ≤ ∫ x, skewTerm x ∂μQ := by
    have h0 := integral_frobInner_skew_jacobianMatrix_eq_zero H hL hper
    rw [← show ∫ x, skewCross x ∂μQ = (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ) by
      dsimp only [skewCross]; rw [integral_add (integrable_const _)
          (((integrableOn_frobInner_skew_jacobianMatrix H hL).const_mul _).const_mul _)]
      simp_rw [integral_const_mul]
      rw [h0, mul_zero, mul_zero, add_zero, integral_const]; simp [μQ]]
    refine integral_mono ((integrable_const _).add
      (((integrableOn_frobInner_skew_jacobianMatrix H hL).const_mul _).const_mul _)) hskew_int
      fun x ↦ ?_
    dsimp only [skewCross, skewTerm]
    rw [show (H + jacobianMatrix φ x) - (H + jacobianMatrix φ x)ᵀ =
        (H - Hᵀ) + (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) by rw [Matrix.transpose_add]; abel,
      Matrix.frobInner_add_self]
    linarith [mul_nonneg (show (0 : ℝ) ≤ μ / 4 by positivity)
      (Matrix.frobInner_self_nonneg (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ))]
  let j2Term : (Fin d → ℝ) → ℝ := fun x ↦ 2 * μ * j2Invariant (H + jacobianMatrix φ x)
  have hj2_int : Integrable j2Term μQ :=
    (integrableOn_j2Invariant_add_jacobianMatrix' H hL).const_mul _
  have hj2_eq : ∫ x, j2Term x ∂μQ = 2 * μ * j2Invariant H := by
    dsimp only [j2Term]; rw [integral_const_mul,
      integral_j2Invariant_add_jacobianMatrix_of_isUnitCubePeriodic H ⟨L, hL⟩ hper]
  have hint_lhs : Integrable (fun x ↦ phiPotential d f μ (trG x) + skewTerm x) μQ :=
    hint_phi.add hskew_int
  have htot : ∫ x in unitCube d, hadamardLinearizedEnergy d f μ (H + jacobianMatrix φ x) =
      (∫ x, phiPotential d f μ (trG x) ∂μQ) + (∫ x, skewTerm x ∂μQ) - ∫ x, j2Term x ∂μQ := by
    change ∫ x, hadamardLinearizedEnergy d f μ (H + jacobianMatrix φ x) ∂μQ = _
    rw [show (fun x ↦ hadamardLinearizedEnergy d f μ (H + jacobianMatrix φ x)) =
        (fun x ↦ (phiPotential d f μ (trG x) + skewTerm x) - j2Term x) from
        funext fun x ↦ hadamardLinearizedEnergy_eq_phiPotential hd f μ _,
      integral_sub hint_lhs hj2_int, integral_add hint_phi hskew_int]
  linarith [htot, hjensen, hskew_lb, hj2_eq]

private noncomputable def laminateSawtooth (w jump : ℝ) (t : ℝ) : ℝ :=
  if Int.fract t ≤ w then (1 - w) * jump * Int.fract t
  else w * (1 - w) * jump - w * jump * (Int.fract t - w)

private lemma laminateSawtooth_add_one (w jump t : ℝ) :
    laminateSawtooth w jump (t + 1) = laminateSawtooth w jump t := by
  simp [laminateSawtooth, Int.fract_add_one]

private lemma laminateSawtooth_of_mem_Icc_left {w jump t : ℝ} (ht0 : 0 ≤ t) (htw : t ≤ w)
    (hw1 : w < 1) : laminateSawtooth w jump t = (1 - w) * jump * t := by
  simp [laminateSawtooth, Int.fract_eq_self.mpr ⟨ht0, htw.trans_lt hw1⟩, htw]

private lemma laminateSawtooth_of_mem_Ico_right {w jump t : ℝ} (hwt : w < t) (ht1 : t < 1)
    (hw0 : 0 ≤ w) : laminateSawtooth w jump t = w * (1 - w) * jump - w * jump * (t - w) := by
  simp [laminateSawtooth, Int.fract_eq_self.mpr ⟨hw0.trans hwt.le, ht1⟩, not_le.mpr hwt]

private lemma laminateSawtooth_lipschitzWith {w jump : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    ∃ L : NNReal, LipschitzWith L (laminateSawtooth w jump) := by
  set c1 : ℝ := (1 - w) * jump; set c2 : ℝ := w * jump
  let L : NNReal := ⟨max |c1| |c2|, le_trans (abs_nonneg _) (le_max_left _ _)⟩
  have hL1 : |c1| ≤ L := le_max_left _ _; have hL2 : |c2| ≤ L := le_max_right _ _
  have h0 : laminateSawtooth w jump 0 = 0 := by
    rw [laminateSawtooth_of_mem_Icc_left le_rfl hw0.le hw1]; ring
  have h1 : laminateSawtooth w jump 1 = 0 := by simpa [h0] using laminateSawtooth_add_one w jump 0
  have hright_val : ∀ t : ℝ, w ≤ t → t ≤ 1 →
      laminateSawtooth w jump t = w * (1 - w) * jump - w * jump * (t - w) := by
    intro t hwt ht1; rcases eq_or_lt_of_le hwt with rfl | hwt'
    · rw [laminateSawtooth_of_mem_Icc_left hw0.le le_rfl hw1]; ring
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · rw [h1]; ring
      · exact laminateSawtooth_of_mem_Ico_right hwt' ht1' hw0.le
  have hunit : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      |laminateSawtooth w jump t - laminateSawtooth w jump s| ≤ L * (t - s) := by
    have hleft : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ w →
        |laminateSawtooth w jump t - laminateSawtooth w jump s| ≤ L * (t - s) := by
      intro s t hs0 hst htw
      rw [laminateSawtooth_of_mem_Icc_left hs0 (hst.trans htw) hw1,
        laminateSawtooth_of_mem_Icc_left (hs0.trans hst) htw hw1,
        show (1 - w) * jump * t - (1 - w) * jump * s = c1 * (t - s) by dsimp only [c1]; ring,
        abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact mul_le_mul_of_nonneg_right hL1 (sub_nonneg.mpr hst)
    have hright : ∀ s t : ℝ, w ≤ s → s ≤ t → t ≤ 1 →
        |laminateSawtooth w jump t - laminateSawtooth w jump s| ≤ L * (t - s) := by
      intro s t hws hst ht1
      rw [hright_val t (hws.trans hst) ht1, hright_val s hws (hst.trans ht1),
        show (w * (1 - w) * jump - w * jump * (t - w)) -
          (w * (1 - w) * jump - w * jump * (s - w)) = -(c2 * (t - s)) by dsimp only [c2]; ring,
        abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact mul_le_mul_of_nonneg_right hL2 (sub_nonneg.mpr hst)
    intro s t hs0 hst ht1
    rcases le_total t w with htw | hwt
    · exact hleft s t hs0 hst htw
    · rcases le_total w s with hws | hsw
      · exact hright s t hws hst ht1
      · calc |laminateSawtooth w jump t - laminateSawtooth w jump s|
            ≤ |laminateSawtooth w jump t - laminateSawtooth w jump w| +
                |laminateSawtooth w jump w - laminateSawtooth w jump s| := abs_sub_le _ _ _
          _ ≤ L * (t - w) + L * (w - s) :=
              add_le_add (hright w t le_rfl hwt ht1) (hleft s w hs0 hsw le_rfl)
          _ = L * (t - s) := by ring
  have hfract_eq : ∀ t : ℝ, laminateSawtooth w jump t = laminateSawtooth w jump (Int.fract t) :=
    fun t ↦ by simp [laminateSawtooth, Int.fract_fract]
  have hpair : ∀ s t : ℝ, s ≤ t →
      |laminateSawtooth w jump t - laminateSawtooth w jump s| ≤ L * (t - s) := by
    intro s t hst; rw [hfract_eq t, hfract_eq s]
    rcases eq_or_lt_of_le (Int.floor_mono hst) with heq | hlt
    · have hdiff : Int.fract t - Int.fract s = t - s := by simp only [Int.fract, heq]; ring
      rw [← hdiff]; exact hunit _ _ (Int.fract_nonneg s) (by linarith [sub_nonneg.mpr hst])
        (Int.fract_lt_one t).le
    · have hbd1 : |laminateSawtooth w jump (Int.fract t) - laminateSawtooth w jump 0| ≤
          L * Int.fract t := by
        simpa using hunit 0 (Int.fract t) le_rfl (Int.fract_nonneg t) (Int.fract_lt_one t).le
      have hbd2 := hunit (Int.fract s) 1 (Int.fract_nonneg s) (Int.fract_lt_one s).le le_rfl
      have hgap : Int.fract t + (1 - Int.fract s) ≤ t - s := by
        have hfl_ge : (⌊s⌋ : ℝ) + 1 ≤ (⌊t⌋ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        simp only [Int.fract]; linarith
      have htri : |laminateSawtooth w jump (Int.fract t) - laminateSawtooth w jump (Int.fract s)| ≤
          |laminateSawtooth w jump (Int.fract t) - laminateSawtooth w jump 0| +
            |laminateSawtooth w jump 1 - laminateSawtooth w jump (Int.fract s)| := by
        rw [h0, h1, sub_zero, zero_sub, abs_neg]; exact abs_sub _ _
      nlinarith [NNReal.coe_nonneg L]
  refine ⟨L, lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ ?_⟩
  rcases le_total s t with hst | hts
  · rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm s t,
      abs_of_nonneg (sub_nonneg.mpr hst)]; exact hpair s t hst
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]; exact hpair t s hts

private noncomputable def laminatePerturbation (d : ℕ) (hd : 0 < d) (w jump : ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  laminateSawtooth w jump (x ⟨0, hd⟩) • Pi.single ⟨0, hd⟩ 1

private lemma isUnitCubePeriodic_laminatePerturbation {d : ℕ} (hd : 0 < d) (w jump : ℝ) :
    IsUnitCubePeriodic d (laminatePerturbation d hd w jump) := by
  intro i x; dsimp only [laminatePerturbation]
  by_cases hi : i = ⟨0, hd⟩
  · rw [hi]; simp [laminateSawtooth_add_one]
  · rw [Function.update_of_ne (Ne.symm hi)]

private lemma lipschitzWith_laminatePerturbation {d : ℕ} (hd : 0 < d) {w jump : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) :
    ∃ L : NNReal, LipschitzWith L (laminatePerturbation d hd w jump) := by
  obtain ⟨Lψ, hLψ⟩ := laminateSawtooth_lipschitzWith (jump := jump) hw0 hw1
  let i₀ : Fin d := ⟨0, hd⟩; refine ⟨Lψ, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  have h1 : dist (laminatePerturbation d hd w jump x) (laminatePerturbation d hd w jump y) =
      |laminateSawtooth w jump (x i₀) - laminateSawtooth w jump (y i₀)| *
        ‖(Pi.single i₀ (1 : ℝ) : Fin d → ℝ)‖ := by
    rw [dist_eq_norm]; dsimp only [laminatePerturbation]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have h2 := hLψ.dist_le_mul (x i₀) (y i₀); rw [Real.dist_eq, Real.dist_eq] at h2
  have h3 : |x i₀ - y i₀| ≤ dist x y := by rw [← Real.dist_eq]; exact dist_le_pi_dist x y i₀
  have h4 := norm_pi_single_le_one' i₀
  nlinarith [abs_nonneg (laminateSawtooth w jump (x i₀) - laminateSawtooth w jump (y i₀)),
    NNReal.coe_nonneg Lψ, dist_nonneg (x := x) (y := y)]

private lemma jacobianMatrix_smul_pi_single_of_hasDerivAt {d : ℕ} (hd : 0 < d)
    {ψ : ℝ → ℝ} {c : ℝ} {x : Fin d → ℝ} (hderiv : HasDerivAt ψ c (x ⟨0, hd⟩)) :
    jacobianMatrix (fun z : Fin d → ℝ ↦ ψ (z ⟨0, hd⟩) • Pi.single ⟨0, hd⟩ 1) x =
      c • Matrix.single ⟨0, hd⟩ ⟨0, hd⟩ 1 := by
  let i₀ : Fin d := ⟨0, hd⟩; let e₀ : Fin d → ℝ := Pi.single i₀ (1 : ℝ)
  let p₀ : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i₀
  have hfderiv := (hderiv.hasFDerivAt.comp x p₀.hasFDerivAt).smul_const e₀
  ext i j
  rw [jacobianMatrix_apply,
    show (fun z : Fin d → ℝ ↦ ψ (z ⟨0, hd⟩) • Pi.single ⟨0, hd⟩ 1) = (fun y ↦ (ψ ∘ p₀) y • e₀) from
      rfl, hfderiv.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, p₀, ContinuousLinearMap.proj_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.single_apply, i₀, e₀]
  by_cases hi : i = ⟨0, hd⟩ <;> by_cases hj : j = ⟨0, hd⟩ <;> simp_all [eq_comm]

private lemma jacobianMatrix_laminatePerturbation_of_mem_left {d : ℕ} (hd : 0 < d)
    {w jump : ℝ} (hw1 : w < 1) {x : Fin d → ℝ} (hx0 : 0 < x ⟨0, hd⟩) (hxw : x ⟨0, hd⟩ < w) :
    jacobianMatrix (laminatePerturbation d hd w jump) x =
      ((1 - w) * jump) • Matrix.single ⟨0, hd⟩ ⟨0, hd⟩ 1 := by
  have hev : laminateSawtooth w jump =ᶠ[𝓝 (x ⟨0, hd⟩)] fun t ↦ (1 - w) * jump * t := by
    filter_upwards [Ioo_mem_nhds hx0 hxw] with t ht
    exact laminateSawtooth_of_mem_Icc_left ht.1.le ht.2.le hw1
  have h1 := ((hasDerivAt_id (x ⟨0, hd⟩)).const_mul ((1 - w) * jump)).congr_of_eventuallyEq hev
  exact jacobianMatrix_smul_pi_single_of_hasDerivAt hd (h1.congr_deriv (by ring))

private lemma jacobianMatrix_laminatePerturbation_of_mem_right {d : ℕ} (hd : 0 < d)
    {w jump : ℝ} (hw0 : 0 < w) {x : Fin d → ℝ} (hxw : w < x ⟨0, hd⟩) (hx1 : x ⟨0, hd⟩ < 1) :
    jacobianMatrix (laminatePerturbation d hd w jump) x =
      (-w * jump) • Matrix.single ⟨0, hd⟩ ⟨0, hd⟩ 1 := by
  have hev : laminateSawtooth w jump =ᶠ[𝓝 (x ⟨0, hd⟩)]
      fun t ↦ w * (1 - w) * jump - w * jump * (t - w) := by
    filter_upwards [Ioo_mem_nhds hxw hx1] with t ht
    exact laminateSawtooth_of_mem_Ico_right ht.1 ht.2 hw0.le
  have h1 := (hasDerivAt_const (x ⟨0, hd⟩) (w * (1 - w) * jump)).sub
    (((hasDerivAt_id (x ⟨0, hd⟩)).sub_const w).const_mul (w * jump))
  exact jacobianMatrix_smul_pi_single_of_hasDerivAt hd
    ((h1.congr_of_eventuallyEq hev).congr_deriv (by ring))

private lemma volume_unitCube_inter_coord_Ioo {d : ℕ} (hd : 0 < d) {a b : ℝ}
    (ha0 : 0 ≤ a) (_hab : a ≤ b) (hb1 : b ≤ 1) :
    volume (unitCube d ∩ {x : Fin d → ℝ | x ⟨0, hd⟩ ∈ Set.Ioo a b}) = ENNReal.ofReal (b - a) := by
  let i₀ : Fin d := ⟨0, hd⟩; have heq : unitCube d ∩ {x : Fin d → ℝ | x i₀ ∈ Set.Ioo a b} =
      Set.pi Set.univ fun k : Fin d ↦ if k = i₀ then Set.Ioo a b else Set.Ioo (0 : ℝ) 1 := by
    ext x; simp only [unitCube_def, mem_inter_iff, Set.mem_pi, mem_ofPred_eq]
    refine ⟨fun ⟨hc, hlt⟩ k _ ↦ ?_, fun hc ↦ ⟨fun k _ ↦ ?_, ?_⟩⟩
    · by_cases hk : k = i₀
      · subst hk; simp [hlt]
      · simp [hk, hc k (mem_univ k)]
    · have h1 := hc k (mem_univ k); by_cases hk : k = i₀
      · subst hk; simp only [↓reduceIte, mem_Ioo] at h1 ⊢
        exact ⟨ha0.trans_lt h1.1, h1.2.trans_le hb1⟩
      · simpa [hk] using h1
    · simpa only [↓reduceIte] using hc i₀ (mem_univ i₀)
  rw [heq]; change (Measure.pi fun _ : Fin d ↦ volume) (Set.univ.pi _) = _
  rw [Measure.pi_pi]; simp [apply_ite volume, Finset.prod_ite_eq', Real.volume_Ioo]

private lemma volume_unitCube_inter_coord_eq {d : ℕ} (hd : 0 < d) (a : ℝ) :
    volume (unitCube d ∩ {x : Fin d → ℝ | x ⟨0, hd⟩ = a}) = 0 := by
  let i₀ : Fin d := ⟨0, hd⟩; have hsub : unitCube d ∩ {x : Fin d → ℝ | x i₀ = a} ⊆
      Set.pi Set.univ fun k : Fin d ↦ if k = i₀ then ({a} : Set ℝ) else Set.Ioo (0 : ℝ) 1 := by
    intro x hx k _; simp only [unitCube_def, mem_inter_iff, Set.mem_pi, mem_ofPred_eq] at hx
    by_cases hk : k = i₀
    · subst hk; simp [hx.2]
    · simp [hk, hx.1 k (mem_univ k)]
  refine measure_mono_null hsub ?_; change (Measure.pi fun _ : Fin d ↦ volume) (Set.univ.pi _) = 0
  rw [Measure.pi_pi]; simp [apply_ite volume, Finset.prod_ite_eq']

/-- Explicit rank-one periodic laminate attainment on the unit cube for any convex combination
`H.trace = w * θ₁ + (1 - w) * θ₂` (`0 ≤ w ≤ 1`). -/
theorem exists_periodic_laminate_integral_eq {d : ℕ} (hd : 0 < d) (f : ℝ → ℝ) (μ : ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) {θ₁ θ₂ w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (htrace : H.trace = w * θ₁ + (1 - w) * θ₂) :
    ∃ φ : (Fin d → ℝ) → (Fin d → ℝ),
      (∃ L : NNReal, LipschitzWith L φ) ∧ IsUnitCubePeriodic d φ ∧
        ∫ x in unitCube d, hadamardLinearizedEnergy d f μ (H + jacobianMatrix φ x) =
          w * phiPotential d f μ θ₁ + (1 - w) * phiPotential d f μ θ₂ +
            (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ) - 2 * μ * j2Invariant H := by
  have htrivial : ∀ θ : ℝ, H.trace = θ →
      ∫ x in unitCube d, hadamardLinearizedEnergy d f μ (H + jacobianMatrix (fun _ ↦ 0) x) =
        phiPotential d f μ θ + (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ) -
          2 * μ * j2Invariant H := fun θ hθ ↦ by
    simp only [jacobianMatrix_zero, add_zero, setIntegral_const, Measure.real, volume_unitCube,
      ENNReal.toReal_one, one_smul, hadamardLinearizedEnergy_eq_phiPotential hd f μ H, hθ]
  rcases eq_or_lt_of_le hw0 with rfl | hw_pos
  · refine ⟨fun _ ↦ 0, ⟨0, LipschitzWith.const _⟩, fun _ _ ↦ rfl, ?_⟩
    simpa [htrace] using htrivial θ₂ (by linarith)
  rcases eq_or_lt_of_le hw1 with rfl | hw_lt1
  · refine ⟨fun _ ↦ 0, ⟨0, LipschitzWith.const _⟩, fun _ _ ↦ rfl, ?_⟩
    simpa [htrace] using htrivial θ₁ (by linarith)
  let i₀ : Fin d := ⟨0, hd⟩; let φ := laminatePerturbation d hd w (θ₁ - θ₂)
  obtain ⟨Lφ, hLφ⟩ := lipschitzWith_laminatePerturbation hd hw_pos hw_lt1
  refine ⟨φ, ⟨Lφ, hLφ⟩, isUnitCubePeriodic_laminatePerturbation hd w (θ₁ - θ₂), ?_⟩
  let Q := unitCube d; let Q₁ := Q ∩ {x : Fin d → ℝ | x i₀ ∈ Set.Ioo (0 : ℝ) w}
  let Q₂ := Q ∩ {x : Fin d → ℝ | x i₀ ∈ Set.Ioo w 1}; let Q₀ := Q ∩ {x : Fin d → ℝ | x i₀ = w}
  have hQ₁_meas : MeasurableSet Q₁ :=
    (measurableSet_unitCube d).inter (measurableSet_Ioo.preimage (measurable_pi_apply i₀))
  have hQ₂_meas : MeasurableSet Q₂ :=
    (measurableSet_unitCube d).inter (measurableSet_Ioo.preimage (measurable_pi_apply i₀))
  have hQ_ae : Q =ᵐ[volume] Q₁ ∪ Q₂ := by
    have hsub : Q ⊆ (Q₁ ∪ Q₂) ∪ Q₀ := by
      intro x hx; rcases lt_trichotomy (x i₀) w with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hx, ⟨(hx i₀ (mem_univ i₀)).1, hlt⟩⟩)
      · exact Or.inr ⟨hx, heq⟩
      · exact Or.inl (Or.inr ⟨hx, ⟨hgt, (hx i₀ (mem_univ i₀)).2⟩⟩)
    rw [Subset.antisymm hsub (by rintro x ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx)]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr (volume_unitCube_inter_coord_eq hd w))
  let mainTerm : (Fin d → ℝ) → ℝ := fun x ↦
    phiPotential d f μ (H + jacobianMatrix φ x).trace +
      (μ / 4) * Matrix.frobInner ((H + jacobianMatrix φ x) - (H + jacobianMatrix φ x)ᵀ)
        ((H + jacobianMatrix φ x) - (H + jacobianMatrix φ x)ᵀ)
  let j2Term : (Fin d → ℝ) → ℝ := fun x ↦ 2 * μ * j2Invariant (H + jacobianMatrix φ x)
  let m₁ : ℝ := phiPotential d f μ θ₁ + (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ)
  let m₂ : ℝ := phiPotential d f μ θ₂ + (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ)
  have hMain_single : ∀ {c θ : ℝ}, H.trace + c = θ →
      phiPotential d f μ (H + c • Matrix.single i₀ i₀ (1 : ℝ)).trace +
        (μ / 4) * Matrix.frobInner
          ((H + c • Matrix.single i₀ i₀ (1 : ℝ)) - (H + c • Matrix.single i₀ i₀ (1 : ℝ))ᵀ)
          ((H + c • Matrix.single i₀ i₀ (1 : ℝ)) - (H + c • Matrix.single i₀ i₀ (1 : ℝ))ᵀ) =
      phiPotential d f μ θ + (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ) := by
    intro c θ hc
    have hsymm : (H + c • Matrix.single i₀ i₀ (1 : ℝ)) -
        (H + c • Matrix.single i₀ i₀ (1 : ℝ))ᵀ = H - Hᵀ := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp_all [eq_comm]
    have htr : (H + c • Matrix.single i₀ i₀ (1 : ℝ)).trace = θ := by
      rw [Matrix.trace_add, Matrix.trace_smul, show (Matrix.single i₀ i₀ (1 : ℝ)).trace = 1 by
        simp [Matrix.trace], smul_eq_mul, mul_one, hc]
    rw [hsymm, htr]
  have hMain₁ : EqOn mainTerm (fun _ ↦ m₁) Q₁ := fun x ⟨_, hxw⟩ ↦ by
    dsimp only [mainTerm, m₁]
    rw [jacobianMatrix_laminatePerturbation_of_mem_left hd hw_lt1 hxw.1 hxw.2]
    exact hMain_single (by linarith)
  have hMain₂ : EqOn mainTerm (fun _ ↦ m₂) Q₂ := fun x ⟨_, hxw⟩ ↦ by
    dsimp only [mainTerm, m₂]
    rw [jacobianMatrix_laminatePerturbation_of_mem_right hd hw_pos hxw.1 hxw.2]
    exact hMain_single (by linarith)
  have hint_Q₁ : IntegrableOn mainTerm Q₁ :=
    (integrableOn_const (hs := by
      rw [volume_unitCube_inter_coord_Ioo hd le_rfl hw_pos.le hw_lt1.le]
      exact ENNReal.ofReal_ne_top)).congr_fun hMain₁.symm hQ₁_meas
  have hint_Q₂ : IntegrableOn mainTerm Q₂ :=
    (integrableOn_const (hs := by
      rw [volume_unitCube_inter_coord_Ioo hd hw_pos.le hw_lt1.le le_rfl]
      exact ENNReal.ofReal_ne_top)).congr_fun hMain₂.symm hQ₂_meas
  have hQ_disj : Disjoint Q₁ Q₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2.not_gt h2.2.1
  have hmain_int_eq : ∫ x in Q, mainTerm x = w * m₁ + (1 - w) * m₂ := by
    rw [setIntegral_congr_set hQ_ae, setIntegral_union hQ_disj hQ₂_meas hint_Q₁ hint_Q₂,
      setIntegral_congr_fun hQ₁_meas hMain₁, setIntegral_congr_fun hQ₂_meas hMain₂,
      setIntegral_const, setIntegral_const, Measure.real, Measure.real,
      volume_unitCube_inter_coord_Ioo hd le_rfl hw_pos.le hw_lt1.le,
      volume_unitCube_inter_coord_Ioo hd hw_pos.le hw_lt1.le le_rfl,
      sub_zero, ENNReal.toReal_ofReal hw_pos.le,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hw_lt1.le), smul_eq_mul, smul_eq_mul]
  have hint_main : IntegrableOn mainTerm (unitCube d) := by
    change IntegrableOn mainTerm Q
    rw [integrableOn_congr_set_ae hQ_ae]
    exact hint_Q₁.union hint_Q₂
  simp_rw [hadamardLinearizedEnergy_eq_phiPotential hd f μ]
  change ∫ x in Q, (mainTerm x - j2Term x) = _
  rw [integral_sub (f := mainTerm) (g := j2Term) hint_main
        ((integrableOn_j2Invariant_add_jacobianMatrix' H hLφ).const_mul _),
      hmain_int_eq, show ∫ x in Q, j2Term x = 2 * μ * j2Invariant H by
        dsimp only [j2Term]; rw [integral_const_mul,
          integral_j2Invariant_add_jacobianMatrix_of_isUnitCubePeriodic H ⟨Lφ, hLφ⟩
            (isUnitCubePeriodic_laminatePerturbation hd w (θ₁ - θ₂))]]
  dsimp only [m₁, m₂]; ring

private lemma periodicQuasiconvexEnv_hadamardLinearizedEnergy_le {d : ℕ} (hd : 0 < d)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : BddBelow (Set.range f))
    {μ : ℝ} (hμ : 0 ≤ μ)
    {phiEnv : ℝ → ℝ} (henv : Convex.IsConvexEnvelopeOf Set.univ (phiPotential d f μ) phiEnv)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    periodicQuasiconvexEnv (hadamardLinearizedEnergy d f μ) H ≤
      phiEnv H.trace + (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ) - 2 * μ * j2Invariant H := by
  let Φ : ℝ → ℝ := phiPotential d f μ
  have hΦ_cont : Continuous Φ := by unfold Φ phiPotential; fun_prop
  obtain ⟨m₀, hm₀⟩ := hf_bdd
  have hΦ_ge_m₀ : ∀ θ : ℝ, m₀ ≤ Φ θ := fun θ ↦ by
    dsimp only [Φ, phiPotential]
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ d from Nat.one_le_cast.mpr hd]
    linarith [show m₀ ≤ f θ from hm₀ ⟨θ, rfl⟩,
      show 0 ≤ ((d - 1 : ℝ) / d) * μ * θ ^ 2 by positivity]
  let I : ℕ → Set ℝ := fun n ↦ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hI_hull : ∀ n, convexHull ℝ (I n) = I n := fun _ ↦ (convex_Icc _ _).convexHull_eq
  let envN : ℕ → ℝ → ℝ := fun n ↦ Convex.convexEnvelopeOf (I n) Φ
  have hΦ_bdd_on : ∀ n, BddBelow (Φ '' I n) :=
    fun _ ↦ ⟨m₀, by rintro _ ⟨θ, _, rfl⟩; exact hΦ_ge_m₀ θ⟩
  have hmem_I_of_ge : ∀ (θ : ℝ) (n : ℕ), Nat.ceil |θ| ≤ n → θ ∈ I n := fun θ n hn ↦
    abs_le.mp ((Nat.le_ceil |θ|).trans (by exact_mod_cast Nat.le_succ_of_le hn))
  have henvN_ge_m₀ : ∀ n θ, θ ∈ I n → m₀ ≤ envN n θ := fun n θ hθ ↦
    Convex.le_convexEnvelopeOf_of_mem (S := I n) (f := Φ)
      (Convex.IsConvexMinorantOf.const fun y _ ↦ hΦ_ge_m₀ y) (by rw [hI_hull]; exact hθ)
  let h : ℝ → ℝ := fun θ ↦ ⨅ n : ℕ, envN (n + Nat.ceil |θ|) θ
  have hbdd_h : ∀ θ : ℝ, BddBelow (Set.range fun n : ℕ ↦ envN (n + Nat.ceil |θ|) θ) := fun θ ↦
    ⟨m₀, by rintro _ ⟨n, rfl⟩; exact henvN_ge_m₀ _ θ (hmem_I_of_ge θ _ (Nat.le_add_left _ n))⟩
  have hh_tendsto_of_ge : ∀ (θ : ℝ) (N₀ : ℕ), Nat.ceil |θ| ≤ N₀ →
      Tendsto (fun n : ℕ ↦ envN (n + N₀) θ) atTop (𝓝 (h θ)) := by
    intro θ N₀ hN₀; have hbdd_seq : BddBelow (Set.range fun n : ℕ ↦ envN (n + N₀) θ) := ⟨m₀, by
      rintro _ ⟨n, rfl⟩
      exact henvN_ge_m₀ (n + N₀) θ (hmem_I_of_ge θ (n + N₀) (hN₀.trans (Nat.le_add_left N₀ n)))⟩
    rw [← show (⨅ n : ℕ, envN (n + N₀) θ) = h θ from le_antisymm
      (le_ciInf fun k ↦ (ciInf_le hbdd_seq k).trans (Convex.convexEnvelopeOf_mono_set
        (Set.Icc_subset_Icc (by gcongr) (by gcongr)) (hΦ_bdd_on (k + N₀))
        ((hI_hull (k + Nat.ceil |θ|)).symm ▸
          hmem_I_of_ge θ (k + Nat.ceil |θ|) (Nat.le_add_left _ k))))
      (le_ciInf fun k ↦ by
        have hle1 : h θ ≤ envN ((k + (N₀ - Nat.ceil |θ|)) + Nat.ceil |θ|) θ :=
          ciInf_le (hbdd_h θ) (k + (N₀ - Nat.ceil |θ|))
        rwa [show k + (N₀ - Nat.ceil |θ|) + Nat.ceil |θ| = k + N₀ by omega] at hle1)]
    exact tendsto_atTop_ciInf (fun a b hab ↦ Convex.convexEnvelopeOf_mono_set
      (Set.Icc_subset_Icc (by gcongr) (by gcongr)) (hΦ_bdd_on (b + N₀))
      ((hI_hull (a + N₀)).symm ▸ hmem_I_of_ge θ (a + N₀) (hN₀.trans (Nat.le_add_left N₀ a))))
      hbdd_seq
  have hh_conv : ConvexOn ℝ Set.univ h := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    let N₀ : ℕ := max (Nat.ceil |x|) (max (Nat.ceil |y|) (Nat.ceil |a * x + b * y|))
    refine le_of_tendsto_of_tendsto
      (hh_tendsto_of_ge _ N₀ ((le_max_right _ _).trans (le_max_right _ _)))
      (((hh_tendsto_of_ge x N₀ (le_max_left _ _)).const_mul a).add
        ((hh_tendsto_of_ge y N₀ ((le_max_left _ _).trans (le_max_right _ _))).const_mul b))
      (Eventually.of_forall fun n ↦ ?_)
    have hconvN := Convex.convexOn_convexEnvelopeOf (hΦ_bdd_on (n + N₀)); rw [hI_hull] at hconvN
    simpa only [smul_eq_mul] using hconvN.2
      (hmem_I_of_ge x (n + N₀) ((le_max_left _ _).trans (Nat.le_add_left N₀ n)))
      (hmem_I_of_ge y (n + N₀) (((le_max_left _ _).trans (le_max_right _ _)).trans
        (Nat.le_add_left N₀ n))) ha hb hab
  have hh_le_phiEnv : ∀ θ : ℝ, h θ ≤ phiEnv θ := fun θ ↦
    henv.2 h ⟨by simpa only [convexHull_univ] using hh_conv, fun x _ ↦
      (ciInf_le (hbdd_h x) 0).trans (by
        rw [zero_add]
        exact Convex.convexEnvelopeOf_le_of_mem (hΦ_bdd_on _) (hmem_I_of_ge x _ le_rfl))⟩
      θ (by rw [convexHull_univ]; exact Set.mem_univ θ)
  let N₀ : ℕ := Nat.ceil |H.trace|
  let shift : ℝ := (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ) - 2 * μ * j2Invariant H
  have hbdd_below_qcx : BddBelow {v : ℝ | ∃ ψ : (Fin d → ℝ) → (Fin d → ℝ),
      (∃ L : NNReal, LipschitzWith L ψ) ∧ IsUnitCubePeriodic d ψ ∧
        ∫ x in unitCube d, hadamardLinearizedEnergy d f μ (H + jacobianMatrix ψ x) = v} := by
    refine ⟨m₀ - 2 * μ * j2Invariant H, ?_⟩; rintro _ ⟨ψ, ⟨Lψ, hLψ⟩, hperψ, rfl⟩
    let trψ : (Fin d → ℝ) → ℝ := fun x ↦ (H + jacobianMatrix ψ x).trace
    have htrψ_aes : AEStronglyMeasurable trψ volume := by
      simp only [trψ, Matrix.trace, Matrix.diag_apply, Matrix.add_apply]
      have hae := fun i : Fin d ↦ aestronglyMeasurable_jacobianMatrix_entry' hLψ i i; fun_prop
    have htrψ_bd : ∀ x : Fin d → ℝ, |trψ x| ≤ |H.trace| + (d : ℝ) * Lψ := fun x ↦ by
      simp only [trψ, Matrix.trace_add]
      calc |H.trace + (jacobianMatrix ψ x).trace|
          ≤ |H.trace| + |(jacobianMatrix ψ x).trace| := abs_add_le _ _
        _ ≤ |H.trace| + ∑ i : Fin d, |jacobianMatrix ψ x i i| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ |H.trace| + ∑ _ : Fin d, (Lψ : ℝ) := by
            gcongr with i _; exact norm_jacobianMatrix_entry_le' hLψ x i i
        _ = |H.trace| + (d : ℝ) * Lψ := by simp
    obtain ⟨MΦ, hMΦ⟩ := (isCompact_Icc (a := -(|H.trace| + (d : ℝ) * Lψ))
      (b := |H.trace| + (d : ℝ) * Lψ)).exists_bound_of_continuousOn hΦ_cont.continuousOn
    have hint_Φ : IntegrableOn (fun x ↦ Φ (trψ x)) (unitCube d) :=
      Measure.integrableOn_of_bounded (volume_unitCube_ne_top' d)
        (hΦ_cont.comp_aestronglyMeasurable htrψ_aes) (M := MΦ) (Eventually.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using hMΦ (trψ x) (abs_le.mp (htrψ_bd x)))
    have hint_W : IntegrableOn
        (fun x ↦ hadamardLinearizedEnergy d f μ (H + jacobianMatrix ψ x)) (unitCube d) := by
      simp_rw [hadamardLinearizedEnergy_eq_phiPotential hd f μ]
      exact (hint_Φ.add ((integrableOn_frobInner_skew_add H hLψ).const_mul _)).sub
        ((integrableOn_j2Invariant_add_jacobianMatrix' H hLψ).const_mul _)
    have hint_lb : IntegrableOn
        (fun x ↦ m₀ - 2 * μ * j2Invariant (H + jacobianMatrix ψ x)) (unitCube d) :=
      (integrableOn_const (volume_unitCube_ne_top' d)).sub
        ((integrableOn_j2Invariant_add_jacobianMatrix' H hLψ).const_mul _)
    have hmono := setIntegral_mono_on hint_lb hint_W (measurableSet_unitCube d) fun x _ ↦ by
      rw [hadamardLinearizedEnergy_eq_phiPotential hd f μ]
      linarith [hΦ_ge_m₀ (H + jacobianMatrix ψ x).trace, mul_nonneg (show (0 : ℝ) ≤ μ / 4 by
        positivity) (Matrix.frobInner_self_nonneg
          ((H + jacobianMatrix ψ x) - (H + jacobianMatrix ψ x)ᵀ))]
    rwa [integral_sub (integrableOn_const (volume_unitCube_ne_top' d))
        ((integrableOn_j2Invariant_add_jacobianMatrix' H hLψ).const_mul _),
      setIntegral_const, Measure.real, volume_unitCube, ENNReal.toReal_one, one_smul,
      integral_const_mul,
      integral_j2Invariant_add_jacobianMatrix_of_isUnitCubePeriodic H ⟨Lψ, hLψ⟩ hperψ] at hmono
  have hseq_le : ∀ n : ℕ, periodicQuasiconvexEnv (hadamardLinearizedEnergy d f μ) H ≤
      envN (n + N₀) H.trace + shift := by
    intro n; obtain ⟨w, θ, hw0, hw1, _, hcomb, hval⟩ := Convex.exists_caratheodory_convexEnvelopeOf
      isCompact_Icc (hΦ_cont.lowerSemicontinuous.lowerSemicontinuousOn _)
      (by rw [hI_hull]; exact hmem_I_of_ge H.trace (n + N₀) (Nat.le_add_left N₀ n))
    let i0 : Fin (Module.finrank ℝ ℝ + 1) := ⟨0, by simp⟩
    let i1 : Fin (Module.finrank ℝ ℝ + 1) := ⟨1, by simp⟩
    have hsum_two : ∀ g : Fin (Module.finrank ℝ ℝ + 1) → ℝ, ∑ i, g i = g i0 + g i1 := fun g ↦ by
      have h1 : (Finset.univ : Finset (Fin (Module.finrank ℝ ℝ + 1))) = {i0, i1} := by
        ext ⟨k, hk⟩; simp only [Module.finrank_self] at hk
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          Fin.mk.injEq, true_iff, i0, i1]; omega
      rw [h1, Finset.sum_pair (by simp [Fin.ext_iff, i0, i1])]
    have hw1_eq : w i1 = 1 - w i0 := by
      linarith [show w i0 + w i1 = 1 by simpa [hsum_two] using hw1]
    have hcomb' : H.trace = w i0 * θ i0 + (1 - w i0) * θ i1 := by
      have hc : w i0 * θ i0 + w i1 * θ i1 = H.trace := by simpa [hsum_two, smul_eq_mul] using hcomb
      rw [← hc, hw1_eq]
    have hval' : envN (n + N₀) H.trace = w i0 * Φ (θ i0) + (1 - w i0) * Φ (θ i1) := by
      rw [← show w i0 * Φ (θ i0) + w i1 * Φ (θ i1) = envN (n + N₀) H.trace by
        rw [← hsum_two (fun i ↦ w i * Φ (θ i))]; exact hval, hw1_eq]
    obtain ⟨φ, hφ_lip, hφ_per, hint_eq⟩ :=
      exists_periodic_laminate_integral_eq hd f μ H (hw0 i0) (by linarith [hw0 i1]) hcomb'
    refine (csInf_le hbdd_below_qcx ⟨φ, hφ_lip, hφ_per, hint_eq⟩).trans_eq ?_
    dsimp only [Φ, shift] at hval' ⊢; rw [hval']; ring
  have hlim_le := ge_of_tendsto' ((hh_tendsto_of_ge H.trace N₀ le_rfl).add_const shift) hseq_le
  dsimp only [shift] at hlim_le; linarith [hlim_le, hh_le_phiEnv H.trace]

/-- **Theorem 2.1 (`\label{th:exqcx}`, `\eqref{ex:qcx}`)**:
For $d > 0$, $\mu \ge 0$, and continuous bounded-below $f : \mathbb{R} \to \mathbb{R}$, the
periodic quasiconvexification of the geometrically linearized Hadamard energy $W_0$ is
$$QW_0(\mathbf{H}) = \Phi^{**}(\mathrm{Tr}\,\mathbf{H}) +
\frac{\mu}{4}|\mathbf{H} - \mathbf{H}^{\mathsf{T}}|^2 - 2\mu J_2(\mathbf{H}),$$
where $\Phi^{**}$ is the convex envelope of
$\Phi(\theta) = f(\theta) + \frac{d-1}{d}\mu\theta^2$ on $\mathbb{R}$. -/
theorem periodicQuasiconvexEnv_hadamardLinearizedEnergy {d : ℕ} (hd : 0 < d)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : BddBelow (Set.range f))
    {μ : ℝ} (hμ : 0 ≤ μ)
    {phiEnv : ℝ → ℝ} (henv : Convex.IsConvexEnvelopeOf Set.univ (phiPotential d f μ) phiEnv)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    periodicQuasiconvexEnv (hadamardLinearizedEnergy d f μ) H =
      phiEnv H.trace + (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ) - 2 * μ * j2Invariant H :=
  le_antisymm
    (periodicQuasiconvexEnv_hadamardLinearizedEnergy_le hd hf_cont hf_bdd hμ henv H)
    (le_periodicQuasiconvexEnv_hadamardLinearizedEnergy hd hf_cont hμ henv H)

end Quasiconvexification

/-! ### 2. Bi-Quadratic Binodal, Corollary 2.2, and Acoustic-Threshold Remark -/

section BiQuadraticBinodal

/-- Left binodal trace threshold $\theta_1$ of the common tangent construction (`\eqref{th12}`):
$$\theta_1 = \frac{1}{2}\left(\frac{f_0}{\kappa_0 \theta_p} +
\frac{(d - 1)\mu \theta_p}{d \kappa_0 + (d - 1)\mu}\right).$$ -/
noncomputable def binodalLeft (d : ℕ) (κ₀ θ_p f₀ μ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (f₀ / (κ₀ * θ_p) + ((d - 1 : ℝ) * μ * θ_p) / (d * κ₀ + (d - 1 : ℝ) * μ))

/-- Right binodal trace threshold $\theta_2$ of the common tangent construction (`\eqref{th12}`):
$$\theta_2 = \theta_p + \frac{1}{2}\left(\frac{f_0}{\kappa_0 \theta_p} -
\frac{(d - 1)\mu \theta_p}{d \kappa_0 + (d - 1)\mu}\right).$$ -/
noncomputable def binodalRight (d : ℕ) (κ₀ θ_p f₀ μ : ℝ) : ℝ :=
  θ_p + (1 / 2 : ℝ) * (f₀ / (κ₀ * θ_p) - ((d - 1 : ℝ) * μ * θ_p) / (d * κ₀ + (d - 1 : ℝ) * μ))

/-- Strict ordering $\theta_1 < \theta_2$ of the bi-quadratic binodal thresholds for $d > 0$,
$\kappa_0 > 0$, $\theta_p > 0$, and $\mu \ge 0$. -/
theorem binodalLeft_lt_binodalRight {d : ℕ} (hd : 0 < d) {κ₀ θ_p f₀ μ : ℝ}
    (hκ : 0 < κ₀) (hθp : 0 < θ_p) (hμ : 0 ≤ μ) :
    binodalLeft d κ₀ θ_p f₀ μ < binodalRight d κ₀ θ_p f₀ μ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ d from Nat.one_le_cast.mpr hd]
  have hden : 0 < (d : ℝ) * κ₀ + ((d : ℝ) - 1) * μ := by positivity
  rw [← sub_pos, show binodalRight d κ₀ θ_p f₀ μ - binodalLeft d κ₀ θ_p f₀ μ =
    ((d : ℝ) * κ₀ * θ_p) / ((d : ℝ) * κ₀ + ((d : ℝ) - 1) * μ) by
      dsimp only [binodalLeft, binodalRight]; field_simp [hden.ne']; ring]
  positivity

/-- Explicit convex envelope $\Phi^{**}(\theta)$ of the effective volumetric potential
$\Phi(\theta) = \min\{\kappa_0\theta^2, \kappa_0(\theta - \theta_p)^2 + f_0\} +
\frac{d-1}{d}\mu\theta^2$, equal to the common tangent affine segment on $[\theta_1, \theta_2]$
and coinciding with $\Phi(\theta)$ outside $(\theta_1, \theta_2)$. -/
noncomputable def biQuadraticPhiEnv (d : ℕ) (κ₀ θ_p f₀ μ θ : ℝ) : ℝ :=
  let A : ℝ := κ₀ + ((d - 1 : ℝ) / d) * μ; let θ₁ : ℝ := binodalLeft d κ₀ θ_p f₀ μ
  let θ₂ : ℝ := binodalRight d κ₀ θ_p f₀ μ
  (2 * A * θ₁ * θ - A * θ₁ ^ 2) + A * (max 0 (θ₁ - θ)) ^ 2 + A * (max 0 (θ - θ₂)) ^ 2

private lemma biQuadratic_common_tangent_identities {d : ℕ} (hd : 0 < d) {κ₀ θ_p f₀ μ : ℝ}
    (hκ : 0 < κ₀) (hθp : 0 < θ_p) (hμ : 0 ≤ μ) :
    let A : ℝ := κ₀ + ((d - 1 : ℝ) / d) * μ; let θ₁ : ℝ := binodalLeft d κ₀ θ_p f₀ μ
    let θ₂ : ℝ := binodalRight d κ₀ θ_p f₀ μ; let ℓ : ℝ → ℝ := fun θ ↦ 2 * A * θ₁ * θ - A * θ₁ ^ 2
    (∀ θ : ℝ, κ₀ * θ ^ 2 + ((d - 1 : ℝ) / d) * μ * θ ^ 2 = ℓ θ + A * (θ - θ₁) ^ 2) ∧
    (∀ θ : ℝ, κ₀ * (θ - θ_p) ^ 2 + f₀ + ((d - 1 : ℝ) / d) * μ * θ ^ 2 =
      ℓ θ + A * (θ - θ₂) ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ d from Nat.one_le_cast.mpr hd]
  have hden : 0 < (d : ℝ) * κ₀ + ((d : ℝ) - 1) * μ := by positivity
  intro A θ₁ θ₂ ℓ
  refine ⟨fun θ ↦ by dsimp only [ℓ, A]; ring, fun θ ↦ ?_⟩
  have hsum : θ₁ + θ₂ = θ_p + f₀ / (κ₀ * θ_p) := by
    dsimp only [θ₁, θ₂, binodalLeft, binodalRight]; ring
  have hA_diff : A * (θ₂ - θ₁) = κ₀ * θ_p := by
    dsimp only [A, θ₁, θ₂, binodalLeft, binodalRight]; field_simp [hd_pos.ne', hden.ne']; ring
  have hconst : A * (θ₂ ^ 2 - θ₁ ^ 2) = κ₀ * θ_p ^ 2 + f₀ := by
    rw [show A * (θ₂ ^ 2 - θ₁ ^ 2) = (A * (θ₂ - θ₁)) * (θ₁ + θ₂) by ring, hA_diff, hsum]
    field_simp [hκ.ne', hθp.ne']
  have hlin : 2 * A * θ₂ - 2 * κ₀ * θ_p = 2 * A * θ₁ := by linarith [hA_diff]
  have hA_def : κ₀ * θ ^ 2 + ((d - 1 : ℝ) / d) * μ * θ ^ 2 = A * θ ^ 2 := by dsimp only [A]; ring
  clear_value A; dsimp only [ℓ]; linear_combination hA_def - hconst + θ * hlin

private lemma convexOn_max_zero_sq (c : ℝ) (hc : 0 ≤ c) (a : ℝ) (s : ℝ) :
    ConvexOn ℝ Set.univ (fun θ : ℝ ↦ c * (max 0 (s * (θ - a))) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩; simp only [smul_eq_mul]
  have hmax_le : max 0 (s * (u * x + v * y - a)) ≤
      u * max 0 (s * (x - a)) + v * max 0 (s * (y - a)) := by
    rw [show s * (u * x + v * y - a) = u * (s * (x - a)) + v * (s * (y - a)) by
      calc s * (u * x + v * y - a) = s * (u * x + v * y - (u + v) * a) := by rw [huv, one_mul]
        _ = u * (s * (x - a)) + v * (s * (y - a)) := by ring]
    exact max_le (by positivity) (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hv))
  have hsq_le := pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
  have hconv_sq : (u * max 0 (s * (x - a)) + v * max 0 (s * (y - a))) ^ 2 ≤
      u * (max 0 (s * (x - a))) ^ 2 + v * (max 0 (s * (y - a))) ^ 2 := by
    have hu1 : u * (1 - u) = u * v := by rw [show 1 - u = v by linarith]
    have hv1 : v * (1 - v) = u * v := by rw [show 1 - v = u by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg hu hv)
      (sq_nonneg (max 0 (s * (x - a)) - max 0 (s * (y - a))))]
  nlinarith

/-- For $d > 0$, $\kappa_0 > 0$, $\theta_p > 0$, and $\mu \ge 0$, `biQuadraticPhiEnv` is the
convex envelope of `phiPotential d (biQuadraticPotential κ₀ θ_p f₀) μ` on $\mathbb{R}$, and
coincides with it if and only if $\theta \notin (\theta_1, \theta_2)$. -/
theorem isConvexEnvelopeOf_biQuadraticPhiEnv {d : ℕ} (hd : 0 < d) {κ₀ θ_p f₀ μ : ℝ}
    (hκ : 0 < κ₀) (hθp : 0 < θ_p) (hμ : 0 ≤ μ) :
    Convex.IsConvexEnvelopeOf Set.univ
      (phiPotential d (biQuadraticPotential κ₀ θ_p f₀) μ)
      (biQuadraticPhiEnv d κ₀ θ_p f₀ μ) ∧
    ∀ θ : ℝ, biQuadraticPhiEnv d κ₀ θ_p f₀ μ θ =
      phiPotential d (biQuadraticPotential κ₀ θ_p f₀) μ θ ↔
        θ ∉ Set.Ioo (binodalLeft d κ₀ θ_p f₀ μ) (binodalRight d κ₀ θ_p f₀ μ) := by
  set A : ℝ := κ₀ + ((d - 1 : ℝ) / d) * μ
  have hA_pos : 0 < A := by
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ d from Nat.one_le_cast.mpr hd]
    dsimp only [A]; positivity
  set θ₁ : ℝ := binodalLeft d κ₀ θ_p f₀ μ; set θ₂ : ℝ := binodalRight d κ₀ θ_p f₀ μ
  have hθ12 : θ₁ < θ₂ := binodalLeft_lt_binodalRight hd hκ hθp hμ
  set ℓ : ℝ → ℝ := fun θ ↦ 2 * A * θ₁ * θ - A * θ₁ ^ 2
  obtain ⟨hbr1, hbr2⟩ := biQuadratic_common_tangent_identities hd hκ hθp hμ
  have hΦ_eq : ∀ θ : ℝ, phiPotential d (biQuadraticPotential κ₀ θ_p f₀) μ θ =
      ℓ θ + A * min ((θ - θ₁) ^ 2) ((θ - θ₂) ^ 2) := fun θ ↦ by
    dsimp only [phiPotential]; rw [biQuadraticPotential_def]
    rw [← min_add_add_right, hbr1 θ, hbr2 θ, min_add_add_left, mul_min_of_nonneg _ _ hA_pos.le]
  have hg_conv : ConvexOn ℝ Set.univ (biQuadraticPhiEnv d κ₀ θ_p f₀ μ) := by
    have hℓ_conv : ConvexOn ℝ Set.univ ℓ := ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      simp only [ℓ, smul_eq_mul]; rw [show 2 * A * θ₁ * (a * x + b * y) - A * θ₁ ^ 2 =
          a * (2 * A * θ₁ * x - A * θ₁ ^ 2) + b * (2 * A * θ₁ * y - A * θ₁ ^ 2) +
            (a + b - 1) * A * θ₁ ^ 2 by ring, hab]; exact le_of_eq (by ring)⟩
    refine ((hℓ_conv.add (convexOn_max_zero_sq A hA_pos.le θ₁ (-1))).add
      (convexOn_max_zero_sq A hA_pos.le θ₂ 1)).congr fun θ _ ↦ ?_
    simp only [Pi.add_apply, biQuadraticPhiEnv, ℓ, neg_one_mul, neg_sub, one_mul]; ring
  have hgap : ∀ θ : ℝ,
      phiPotential d (biQuadraticPotential κ₀ θ_p f₀) μ θ -
        biQuadraticPhiEnv d κ₀ θ_p f₀ μ θ =
      if θ < θ₁ then 0 else if θ ≤ θ₂ then A * min ((θ - θ₁) ^ 2) ((θ - θ₂) ^ 2) else 0 := by
    intro θ; rw [hΦ_eq θ]; dsimp only [biQuadraticPhiEnv, ℓ]
    split_ifs with hlt hle
    · rw [max_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_left (by nlinarith [show θ₁ - θ > 0 by linarith, show θ₂ - θ₁ > 0 by linarith])]
      ring
    · rw [max_eq_left (by linarith [not_lt.mp hlt]), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith [not_lt.mp hlt]), max_eq_right (by linarith [not_le.mp hle]),
        min_eq_right (by nlinarith [show θ - θ₂ > 0 by linarith [not_le.mp hle],
          show θ₂ - θ₁ > 0 by linarith])]; ring
  have hg_le : ∀ θ : ℝ, biQuadraticPhiEnv d κ₀ θ_p f₀ μ θ ≤
      phiPotential d (biQuadraticPotential κ₀ θ_p f₀) μ θ := fun θ ↦ by
    have hg := hgap θ; split_ifs at hg with hlt hle
    · linarith
    · linarith [mul_nonneg hA_pos.le (le_min (sq_nonneg (θ - θ₁)) (sq_nonneg (θ - θ₂)))]
    · linarith
  have hiff : ∀ θ : ℝ, biQuadraticPhiEnv d κ₀ θ_p f₀ μ θ =
      phiPotential d (biQuadraticPotential κ₀ θ_p f₀) μ θ ↔ θ ∉ Set.Ioo θ₁ θ₂ := by
    intro θ
    rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, hgap θ, Set.mem_Ioo, not_and_or, not_lt, not_lt]
    split_ifs with hlt hle
    · exact ⟨fun _ ↦ Or.inl hlt.le, fun _ ↦ rfl⟩
    · refine ⟨fun h0 ↦ ?_, ?_⟩
      · rcases min_eq_iff.mp ((mul_eq_zero.mp h0).resolve_left hA_pos.ne') with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)).le
        · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp h2)).ge
      · rintro (h1 | h2)
        · obtain rfl := le_antisymm h1 (not_lt.mp hlt); simp [min_eq_left (sq_nonneg (θ₁ - θ₂))]
        · obtain rfl := le_antisymm hle h2; simp [min_eq_right (sq_nonneg (θ₂ - θ₁))]
    · exact ⟨fun _ ↦ Or.inr (not_le.mp hle).le, fun _ ↦ rfl⟩
  refine ⟨⟨⟨by simpa only [convexHull_univ] using hg_conv, fun θ _ ↦ hg_le θ⟩, ?_⟩, hiff⟩
  intro h hm θ _
  by_cases hmem : θ ∈ Set.Ioo θ₁ θ₂
  · have hdiff_pos : 0 < θ₂ - θ₁ := sub_pos.mpr hθ12
    let w : ℝ := (θ₂ - θ) / (θ₂ - θ₁)
    have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr hmem.2.le) hdiff_pos.le
    have hw1 : w ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith [hmem.1])
    have h1w0 : 0 ≤ 1 - w := sub_nonneg.mpr hw1
    have hcomb : w * θ₁ + (1 - w) * θ₂ = θ := by dsimp only [w]; field_simp [hdiff_pos.ne']; ring
    have hg_on : ∀ t ∈ Set.Icc θ₁ θ₂, biQuadraticPhiEnv d κ₀ θ_p f₀ μ t = ℓ t := fun t ht ↦ by
      dsimp only [biQuadraticPhiEnv, ℓ]
      rw [max_eq_left (sub_nonpos.mpr ht.1), max_eq_left (sub_nonpos.mpr ht.2)]; ring
    have hg_aff : biQuadraticPhiEnv d κ₀ θ_p f₀ μ θ =
        w * biQuadraticPhiEnv d κ₀ θ_p f₀ μ θ₁ + (1 - w) * biQuadraticPhiEnv d κ₀ θ_p f₀ μ θ₂ := by
      rw [hg_on θ ⟨hmem.1.le, hmem.2.le⟩, hg_on θ₁ ⟨le_rfl, hθ12.le⟩,
        hg_on θ₂ ⟨hθ12.le, le_rfl⟩, ← hcomb]
      dsimp only [ℓ]; ring
    have hconv_h := hm.1.2 (by rw [convexHull_univ]; exact Set.mem_univ θ₁)
      (by rw [convexHull_univ]; exact Set.mem_univ θ₂) hw0 h1w0 (by ring)
    rw [smul_eq_mul, smul_eq_mul, hcomb] at hconv_h
    rw [hg_aff, (hiff θ₁).mpr fun h1 ↦ lt_irrefl _ h1.1, (hiff θ₂).mpr fun h2 ↦ lt_irrefl _ h2.2]
    exact hconv_h.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hm.2 θ₁ (Set.mem_univ θ₁)) hw0)
      (mul_le_mul_of_nonneg_left (hm.2 θ₂ (Set.mem_univ θ₂)) h1w0))
  · rw [(hiff θ).mpr hmem]; exact hm.2 θ (Set.mem_univ θ)

/-- **Corollary 2.2**:
For the bi-quadratic geometrically linearized Hadamard material ($d > 0$, $\kappa_0 > 0$,
$\theta_p > 0$, $\mu \ge 0$), the set of admissible displacement gradients is
$$\mathcal{A} = \{\mathbf{H} \in \mathbb{R}^{d \times d} :
\mathrm{Tr}\,\mathbf{H} \notin (\theta_1, \theta_2)\}.$$ -/
theorem admissibleGradientSet_hadamardLinearizedEnergy_biQuadratic {d : ℕ} (hd : 0 < d)
    {κ₀ θ_p f₀ μ : ℝ} (hκ : 0 < κ₀) (hθp : 0 < θ_p) (hμ : 0 ≤ μ)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    H ∈ admissibleGradientSet
        (hadamardLinearizedEnergy d (biQuadraticPotential κ₀ θ_p f₀) μ) ↔
      H.trace ∉ Set.Ioo (binodalLeft d κ₀ θ_p f₀ μ) (binodalRight d κ₀ θ_p f₀ μ) := by
  obtain ⟨henv, hiff⟩ := isConvexEnvelopeOf_biQuadraticPhiEnv (f₀ := f₀) hd hκ hθp hμ
  have hf_cont : Continuous (biQuadraticPotential κ₀ θ_p f₀) := by
    rw [show biQuadraticPotential κ₀ θ_p f₀ =
      fun θ ↦ min (κ₀ * θ ^ 2) (κ₀ * (θ - θ_p) ^ 2 + f₀) from
      funext fun θ ↦ biQuadraticPotential_def κ₀ θ_p f₀ θ]
    fun_prop
  have hf_bdd : BddBelow (Set.range (biQuadraticPotential κ₀ θ_p f₀)) := by
    refine ⟨min 0 f₀, ?_⟩
    rintro _ ⟨θ, rfl⟩
    rw [biQuadraticPotential_def]
    exact min_le_min (mul_nonneg hκ.le (sq_nonneg θ))
      (by linarith [mul_nonneg hκ.le (sq_nonneg (θ - θ_p))])
  rw [admissibleGradientSet, Set.mem_ofPred_eq, hadamardLinearizedEnergy_eq_phiPotential hd _ μ H,
    periodicQuasiconvexEnv_hadamardLinearizedEnergy hd hf_cont hf_bdd hμ henv H, ← hiff H.trace]
  exact ⟨fun heq ↦ by linarith, fun heq ↦ by rw [heq]⟩

/-- **Acoustic-Threshold Remark (Section 2, lines 910–924)**:
Along isotropic dilatations $\mathbf{H} = \varepsilon \mathbf{I}$, the quasiconvexified energy
density reduces to
$$QW_0(\varepsilon \mathbf{I}) = \Phi^{**}(d\varepsilon) - d(d - 1)\mu \varepsilon^2.$$ -/
theorem periodicQuasiconvexEnv_hadamardLinearizedEnergy_smul_one {d : ℕ} (hd : 0 < d)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : BddBelow (Set.range f))
    {μ : ℝ} (hμ : 0 ≤ μ)
    {phiEnv : ℝ → ℝ} (henv : Convex.IsConvexEnvelopeOf Set.univ (phiPotential d f μ) phiEnv)
    (ε : ℝ) :
    periodicQuasiconvexEnv (hadamardLinearizedEnergy d f μ)
        (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      phiEnv ((d : ℝ) * ε) - (d : ℝ) * ((d : ℝ) - 1) * μ * ε ^ 2 := by
  rw [periodicQuasiconvexEnv_hadamardLinearizedEnergy hd hf_cont hf_bdd hμ henv]
  have htr : (ε • (1 : Matrix (Fin d) (Fin d) ℝ)).trace = (d : ℝ) * ε := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; ring
  have hskew : (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) -
      (ε • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ = 0 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, sub_self]
  have hj2 : 2 * j2Invariant (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (d : ℝ) * ((d : ℝ) - 1) * ε ^ 2 := by
    rw [j2Invariant_def, htr, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]; ring
  rw [htr, hskew, Matrix.frobInner_zero_left]; linear_combination -μ * hj2

end BiQuadraticBinodal

end Papers.arxiv_2301_01870
