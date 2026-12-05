module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Fabian Taubert, "Nonlinear
   Approximation with Subsampled Rank-1 Lattices", arXiv:2303.17541v2,
   https://arxiv.org/abs/2303.17541v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17541/README.md.
-/

public import Papers.arxiv_2303_17541.LeastSquaresError
public import Papers.arxiv_2303_17541.ExactProjectedDetection

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Sparse Fourier Detection Guarantees for Subsampled Rank-1 Lattices

Formalizes measurability infrastructure and the single dimension-incremental frequency detection
guarantee (Theorem III.2, eq. 279–299) using least-squares approximated
projected Fourier coefficients on subsampled rank-1 lattices.

Theorem III.2 holds unconditionally as stated in the paper: combining Fubini–Parseval
(`l2NormSq_slice_tail_le_global`) and $L^2(\mathbb{T}^{d-t})$-Minkowski + Lemma A.1
(`measureReal_projFourierCoeff_sub_slice_detected` with `c = 4` and `τ = δ' + 2 * S_inf`)
with the subsampled least-squares estimate (Theorem II.2, `measureReal_lsqTrigApprox_error_le`)
allows the slicewise $L^2(\mathbb{T}^t)$ truncation remainder in the threshold to be absorbed
into the global $L^2(\mathbb{T}^d)$ tail norm `4 * ‖f - P_{I_δ} f‖_{L^2}`.

## Main declarations

- `Papers.arxiv_2303_17541.measurable_approxProjFourierCoeff_direct`: joint measurability of
  approximated projected Fourier coefficients.
- `Papers.arxiv_2303_17541.measurableSet_isReconstructingOn`: measurability of the
  reconstructing lattice event.
- `Papers.arxiv_2303_17541.measurableSet_lsqOk_bound` and
  `Papers.arxiv_2303_17541.measurableSet_lsqOk`: measurability of the slice-dependent
  least-squares error event.
- `Papers.arxiv_2303_17541.measureReal_approxProjFourierCoeff_detected`: unconditional
  single dimension-incremental frequency detection guarantee (Theorem III.2).
- `Papers.arxiv_2303_17541.measureReal_approxProjFourierCoeff_detected_self`: specialization
  to `I_t_M = I_t`.
- `Papers.arxiv_2303_17541.measureReal_approxProjFourierCoeff_detected_tsum`: corollary bounding
  the cylinder remainder supremum norm via the `tsum` tail over `m ∉ I_δ`.

## Source correspondence

- `paper_expand.tex` (`arXiv:2303.17541v2`):
  - Section 3 (`\label{thm:dinc}`, Theorem III.2, L279–299, proof L722–754):
    `Papers.arxiv_2303_17541.measureReal_approxProjFourierCoeff_detected`.

## Formalization notes

None. Theorem III.2 holds as stated via Fubini–Parseval and $L^2(\mathbb{T}^{d-t})$-Minkowski.
-/

public section

noncomputable section

open scoped ComplexConjugate BigOperators Matrix MatrixOrder ComplexOrder ENNReal

open MeasureTheory Finset ProbabilityTheory

namespace Papers.arxiv_2303_17541

/-- Local Haar measure space on `UnitAddCircle`. -/
local instance instMeasureSpaceUnitAddCircleSFD : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance instIsProbabilityMeasureUnitAddCircleSFD :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityMeasureTorusVolumeSFD (d : ℕ) :
    IsProbabilityMeasure (torusVolume d) :=
  Measure.pi.instIsProbabilityMeasure _

section DimensionIncrementalStep

variable {d : ℕ}

private lemma continuous_splitTorus_left {t : ℕ} (ht : t ≤ d) (ξ : UnitAddTorus (Fin (d - t))) :
    Continuous (fun x : UnitAddTorus (Fin t) ↦ splitTorus ht x ξ) := by
  refine continuous_pi fun j ↦ ?_; simp_rw [splitTorus_def]
  split_ifs <;> [exact (continuous_apply _).comp continuous_id; exact continuous_const]

private lemma continuous_splitTorus_prod {t : ℕ} (ht : t ≤ d) :
    Continuous (fun p : UnitAddTorus (Fin t) × UnitAddTorus (Fin (d - t)) ↦
      splitTorus ht p.1 p.2) := by
  refine continuous_pi fun j ↦ ?_; simp_rw [splitTorus_def]
  split_ifs <;>
    [exact (continuous_apply _).comp continuous_fst; exact (continuous_apply _).comp continuous_snd]

private lemma measurable_splitTorus_prod {t : ℕ} (ht : t ≤ d) :
    Measurable (fun p : UnitAddTorus (Fin t) × UnitAddTorus (Fin (d - t)) ↦
      splitTorus ht p.1 p.2) := (continuous_splitTorus_prod ht).measurable

private lemma measurable_mFourier {t : ℕ} (k : Fin t → ℤ) :
    Measurable (fun x : UnitAddTorus (Fin t) ↦ UnitAddTorus.mFourier k x) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply]
  exact Finset.measurable_prod _ fun j _ ↦
    measurable_subtype_coe.comp (AddCircle.continuous_toCircle.measurable.comp
      ((continuous_zsmul (k j)).measurable.comp (measurable_pi_apply j)))

private lemma norm_mFourierCoeff_sub_le_l2Norm {t : ℕ} {g₁ g₂ : UnitAddTorus (Fin t) → ℂ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (k : Fin t → ℤ) :
    ‖UnitAddTorus.mFourierCoeff g₁ k - UnitAddTorus.mFourierCoeff g₂ k‖ ≤
      l2Norm (fun x ↦ g₁ x - g₂ x) := by
  let h : C(UnitAddTorus (Fin t), ℂ) := ⟨fun x ↦ g₁ x - g₂ x, hg₁.sub hg₂⟩
  have hlin : UnitAddTorus.mFourierCoeff (fun x ↦ g₁ x - g₂ x) k =
      UnitAddTorus.mFourierCoeff g₁ k - UnitAddTorus.mFourierCoeff g₂ k := by
    simp only [UnitAddTorus.mFourierCoeff, smul_eq_mul, mul_sub]
    exact integral_sub
      (((UnitAddTorus.mFourier (-k)).continuous.mul hg₁).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((UnitAddTorus.mFourier (-k)).continuous.mul hg₂).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hs := (UnitAddTorus.hasSum_sq_mFourierCoeff
    (ContinuousMap.toLp 2 (torusVolume t) ℂ h)).congr_fun fun m ↦ by
      rw [UnitAddTorus.mFourierCoeff_toLp]
  have hL2 : (∫ x : UnitAddTorus (Fin t),
      ‖(ContinuousMap.toLp 2 (torusVolume t) ℂ h) x‖ ^ 2 ∂(torusVolume t)) =
      l2NormSq (fun x ↦ g₁ x - g₂ x) := by
    rw [l2NormSq_def]; refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := (2 : ℝ≥0∞)) (torusVolume t) h]
      with x hx; rw [hx]; rfl
  have hsq : ‖UnitAddTorus.mFourierCoeff g₁ k - UnitAddTorus.mFourierCoeff g₂ k‖ ^ 2 ≤
      l2NormSq (fun x ↦ g₁ x - g₂ x) := by
    rw [← hlin]; exact (hs.summable.le_tsum k fun _ _ ↦ sq_nonneg _).trans_eq (hs.tsum_eq.trans hL2)
  rw [← Real.sqrt_sq (norm_nonneg _), l2Norm_def]; exact Real.sqrt_le_sqrt hsq

private lemma lsq_rhs_le_sixteen {t : ℕ} {I_t I_t_M : Finset (Fin t → ℤ)} (hI_t : I_t.Nonempty)
    (hcard_diff : ((I_t_M \ I_t).card : ℝ) ≤ (9 / 2 : ℝ) * (I_t.card : ℝ))
    {S_L2 S_inf : ℝ} {f_s : UnitAddTorus (Fin t) → ℂ}
    (hL2 : l2Norm (fun x ↦ f_s x - fourierProj I_t f_s x) ≤ S_L2)
    (hinf : supNorm (fun x ↦ f_s x - fourierProj I_t_M f_s x) ≤ S_inf) :
    (3 + Real.sqrt (2 * ((I_t_M \ I_t).card : ℝ) / (9 * (I_t.card : ℝ)))) ^ 2 *
      l2NormSq (fun x ↦ f_s x - fourierProj I_t f_s x) +
      4 * supNorm (fun x ↦ f_s x - fourierProj I_t_M f_s x) ^ 2 ≤
        16 * S_L2 ^ 2 + 4 * S_inf ^ 2 := by
  have hIt_pos : (0 : ℝ) < (I_t.card : ℝ) := Nat.cast_pos.mpr hI_t.card_pos
  have hratio : 2 * ((I_t_M \ I_t).card : ℝ) / (9 * (I_t.card : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hsq1 : Real.sqrt (2 * ((I_t_M \ I_t).card : ℝ) / (9 * (I_t.card : ℝ))) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hratio
  have hcoeff_le :
      (3 + Real.sqrt (2 * ((I_t_M \ I_t).card : ℝ) / (9 * (I_t.card : ℝ)))) ^ 2 ≤ 16 := by
    nlinarith [Real.sqrt_nonneg (2 * ((I_t_M \ I_t).card : ℝ) / (9 * (I_t.card : ℝ)))]
  have hL2_sq : l2NormSq (fun x ↦ f_s x - fourierProj I_t f_s x) ≤ S_L2 ^ 2 := by
    rw [← l2Norm_sq]; exact pow_le_pow_left₀ (l2Norm_nonneg _) hL2 2
  have hinf_sq : supNorm (fun x ↦ f_s x - fourierProj I_t_M f_s x) ^ 2 ≤ S_inf ^ 2 :=
    pow_le_pow_left₀ (supNorm_nonneg _) hinf 2
  nlinarith [l2NormSq_nonneg (fun x ↦ f_s x - fourierProj I_t f_s x)]

private lemma measurable_lsqTrigApprox_direct {t n : ℕ} (ht : t ≤ d)
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f) (I_t : Finset (Fin t → ℤ)) :
    Measurable (fun q : ((Fin n → UnitAddTorus (Fin t)) × UnitAddTorus (Fin (d - t))) ×
        UnitAddTorus (Fin t) ↦
      lsqTrigApprox I_t q.1.1 (fun y ↦ f (splitTorus ht y q.1.2)) q.2) := by
  simp only [lsqTrigApprox_apply]
  refine Finset.measurable_sum _ fun k _ ↦ Measurable.mul ?_
    ((measurable_mFourier k.1).comp measurable_snd)
  refine Measurable.comp
    (g := fun p : (Fin n → UnitAddTorus (Fin t)) × UnitAddTorus (Fin (d - t)) ↦
      lsqFourierCoeff I_t p.1 (fun y ↦ f (splitTorus ht y p.2)) k) ?_ measurable_fst
  simp only [lsqFourierCoeff_def, Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun k' _ ↦ Measurable.mul ?_ ?_
  · have hmat : Measurable (fun p : (Fin n → UnitAddTorus (Fin t)) × UnitAddTorus (Fin (d - t)) ↦
        (fourierMatrix I_t p.1)ᴴ * fourierMatrix I_t p.1) := by
      refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierMatrix_apply]
      exact Finset.measurable_sum _ fun j _ ↦
        (continuous_star.measurable.comp ((measurable_mFourier a.1).comp
          ((measurable_pi_apply j).comp measurable_fst))).mul
          ((measurable_mFourier b.1).comp ((measurable_pi_apply j).comp measurable_fst))
    have hinv : Measurable (fun A : Matrix I_t I_t ℂ ↦ A⁻¹ k k') := by
      have hdet_cont : Continuous (fun A : Matrix I_t I_t ℂ ↦ A.det) := continuous_id.matrix_det
      have hri : Ring.inverse = fun z : ℂ ↦ if z = 0 then 0 else z⁻¹ := by
        ext z; by_cases hz : z = 0 <;> simp [hz]
      have hdet : Measurable (fun A : Matrix I_t I_t ℂ ↦ Ring.inverse A.det) := by
        rw [hri]; exact Measurable.ite (hdet_cont.measurable (measurableSet_singleton 0))
          measurable_const (measurable_inv.comp hdet_cont.measurable)
      have hadj : Continuous (fun A : Matrix I_t I_t ℂ ↦ A.adjugate k k') :=
        (continuous_apply k').comp ((continuous_apply k).comp continuous_id.matrix_adjugate)
      have hformula : (fun A : Matrix I_t I_t ℂ ↦ A⁻¹ k k') =
          fun A ↦ Ring.inverse A.det * A.adjugate k k' := by
        ext A; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
      rw [hformula]; exact hdet.mul hadj.measurable
    exact hinv.comp hmat
  · refine Finset.measurable_sum _ fun j _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, fourierMatrix_apply]
    exact (continuous_star.measurable.comp ((measurable_mFourier k'.1).comp
      ((measurable_pi_apply j).comp measurable_fst))).mul
      (hf_cont.measurable.comp (Measurable.comp
        (g := fun p : UnitAddTorus (Fin t) × UnitAddTorus (Fin (d - t)) ↦ splitTorus ht p.1 p.2)
        (f := fun p : (Fin n → UnitAddTorus (Fin t)) × UnitAddTorus (Fin (d - t)) ↦
          (p.1 j, p.2)) (measurable_splitTorus_prod ht)
        (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd)))

private lemma measurable_sliceTailL2Sq {t : ℕ} (ht : t ≤ d) (I_t : Finset (Fin t → ℤ))
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f) :
    Measurable (fun ξ : UnitAddTorus (Fin (d - t)) ↦
      l2NormSq (fun x ↦ f (splitTorus ht x ξ) -
        fourierProj I_t (fun y ↦ f (splitTorus ht y ξ)) x)) := by
  have hcont : Continuous (fun q : UnitAddTorus (Fin (d - t)) × UnitAddTorus (Fin t) ↦
      ‖f (splitTorus ht q.2 q.1) - projCylinder ht I_t f (splitTorus ht q.2 q.1)‖ ^ 2) :=
    ((hf_cont.sub (continuous_projCylinder ht I_t hf_cont)).comp
      ((continuous_splitTorus_prod ht).comp continuous_swap)).norm.pow 2
  have hmeas : Measurable (fun ξ : UnitAddTorus (Fin (d - t)) ↦
      ∫ x : UnitAddTorus (Fin t),
        ‖f (splitTorus ht x ξ) - projCylinder ht I_t f (splitTorus ht x ξ)‖ ^ 2
          ∂(torusVolume t)) :=
    (MeasureTheory.StronglyMeasurable.integral_prod_right'
      (hcont.measurable.stronglyMeasurable :
        MeasureTheory.StronglyMeasurable
          (Function.uncurry fun (ξ : UnitAddTorus (Fin (d - t))) (x : UnitAddTorus (Fin t)) ↦
            ‖f (splitTorus ht x ξ) - projCylinder ht I_t f (splitTorus ht x ξ)‖ ^ 2))).measurable
  have heq : (fun ξ : UnitAddTorus (Fin (d - t)) ↦
      l2NormSq (fun x ↦ f (splitTorus ht x ξ) -
        fourierProj I_t (fun y ↦ f (splitTorus ht y ξ)) x)) =
      fun ξ ↦ ∫ x : UnitAddTorus (Fin t),
        ‖f (splitTorus ht x ξ) - projCylinder ht I_t f (splitTorus ht x ξ)‖ ^ 2
          ∂(torusVolume t) := funext fun ξ ↦ by
    rw [l2NormSq_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [projCylinder_splitTorus])
  rw [heq]; exact hmeas

private lemma measurable_sliceTailL2 {t : ℕ} (ht : t ≤ d) (I_t : Finset (Fin t → ℤ))
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f) :
    Measurable (fun ξ : UnitAddTorus (Fin (d - t)) ↦
      l2Norm (fun x ↦ f (splitTorus ht x ξ) -
        fourierProj I_t (fun y ↦ f (splitTorus ht y ξ)) x)) := by
  simpa only [l2Norm_def] using (measurable_sliceTailL2Sq ht I_t hf_cont).sqrt

/-- Joint measurability of `approxProjFourierCoeff` in the lattice nodes and anchor coordinates. -/
lemma measurable_approxProjFourierCoeff_direct {t n : ℕ} (ht : t ≤ d)
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (I_t : Finset (Fin t → ℤ)) (k : Fin t → ℤ) :
    Measurable (fun p : (Fin n → UnitAddTorus (Fin t)) × UnitAddTorus (Fin (d - t)) ↦
      approxProjFourierCoeff ht I_t p.1 f k p.2) := by
  simp only [approxProjFourierCoeff_def, UnitAddTorus.mFourierCoeff]
  have hint_meas : Measurable (fun q : ((Fin n → UnitAddTorus (Fin t)) ×
      UnitAddTorus (Fin (d - t))) × UnitAddTorus (Fin t) ↦
    UnitAddTorus.mFourier (-k) q.2 •
      lsqTrigApprox I_t q.1.1 (fun y ↦ f (splitTorus ht y q.1.2)) q.2) :=
    ((measurable_mFourier (-k)).comp measurable_snd).smul
      (measurable_lsqTrigApprox_direct ht hf_cont I_t)
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
    hint_meas.stronglyMeasurable).measurable

/-- Measurability of the reconstructing property event `IsReconstructingOn xM I`. -/
lemma measurableSet_isReconstructingOn {t M : ℕ} (I : Finset (Fin t → ℤ)) :
    MeasurableSet {xM : Fin M → UnitAddTorus (Fin t) | IsReconstructingOn xM I} := by
  have heq : {xM : Fin M → UnitAddTorus (Fin t) | IsReconstructingOn xM I} =
      ⋂ m ∈ diffSet I, {xM | ((M : ℂ)⁻¹) * ∑ j : Fin M, UnitAddTorus.mFourier m (xM j) =
        if m = 0 then 1 else 0} := by ext xM; simp [isReconstructingOn_def]
  rw [heq]; exact Finset.measurableSet_biInter _ fun m _ ↦ measurableSet_eq_fun
    (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (measurable_mFourier m).comp (measurable_pi_apply j))) measurable_const

/-- Measurability of the slice-dependent least-squares error event for any measurable threshold
function `B : UnitAddTorus (Fin (d - t)) → ℝ`. -/
lemma measurableSet_lsqOk_bound {d t M n : ℕ} (ht : t ≤ d)
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (I_t : Finset (Fin t → ℤ)) (u : Fin n → Fin M)
    {B : UnitAddTorus (Fin (d - t)) → ℝ} (hB : Measurable B) :
    MeasurableSet {p : (Fin M → UnitAddTorus (Fin t)) × UnitAddTorus (Fin (d - t)) |
      l2NormSq (fun x ↦ f (splitTorus ht x p.2) -
        lsqTrigApprox I_t (fun j ↦ p.1 (u j)) (fun y ↦ f (splitTorus ht y p.2)) x) ≤ B p.2} := by
  simp only [l2NormSq_def]
  have hsel_meas : Measurable
      (fun p : (Fin M → UnitAddTorus (Fin t)) × UnitAddTorus (Fin (d - t)) ↦
        ((fun j : Fin n ↦ p.1 (u j)), p.2)) :=
    (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (u j)).comp measurable_fst).prodMk
      measurable_snd
  have hint_meas : Measurable
      (fun q : ((Fin n → UnitAddTorus (Fin t)) × UnitAddTorus (Fin (d - t))) ×
          UnitAddTorus (Fin t) ↦
        ‖f (splitTorus ht q.2 q.1.2) -
          lsqTrigApprox I_t q.1.1 (fun y ↦ f (splitTorus ht y q.1.2)) q.2‖ ^ 2) :=
    ((hf_cont.measurable.comp ((measurable_splitTorus_prod ht).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).sub
      (measurable_lsqTrigApprox_direct ht hf_cont I_t)).norm.pow_const 2
  have hmeas_aux : Measurable
      (fun p : (Fin n → UnitAddTorus (Fin t)) × UnitAddTorus (Fin (d - t)) ↦
        ∫ x : UnitAddTorus (Fin t),
          ‖f (splitTorus ht x p.2) -
            lsqTrigApprox I_t p.1 (fun y ↦ f (splitTorus ht y p.2)) x‖ ^ 2
          ∂torusVolume t) :=
    (MeasureTheory.StronglyMeasurable.integral_prod_right'
      (hint_meas.stronglyMeasurable :
        MeasureTheory.StronglyMeasurable
          (Function.uncurry fun (p : (Fin n → UnitAddTorus (Fin t)) × UnitAddTorus (Fin (d - t)))
            (x : UnitAddTorus (Fin t)) ↦
              ‖f (splitTorus ht x p.2) -
                lsqTrigApprox I_t p.1 (fun y ↦ f (splitTorus ht y p.2)) x‖ ^ 2))).measurable
  exact (measurableSet_le (hmeas_aux.comp hsel_meas) (hB.comp measurable_snd))

/-- Measurability of the slice-dependent least-squares error event with threshold
`16 * l2NormSq (f_s - fourierProj I_t f_s) + 4 * S_inf ^ 2`. -/
lemma measurableSet_lsqOk {d t M n : ℕ} (ht : t ≤ d)
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (I_t : Finset (Fin t → ℤ)) (u : Fin n → Fin M) (S_inf : ℝ) :
    MeasurableSet {p : (Fin M → UnitAddTorus (Fin t)) × UnitAddTorus (Fin (d - t)) |
      l2NormSq (fun x ↦ f (splitTorus ht x p.2) -
        lsqTrigApprox I_t (fun j ↦ p.1 (u j)) (fun y ↦ f (splitTorus ht y p.2)) x) ≤
        16 * l2NormSq (fun x ↦ f (splitTorus ht x p.2) -
          fourierProj I_t (fun y ↦ f (splitTorus ht y p.2)) x) + 4 * S_inf ^ 2} :=
  measurableSet_lsqOk_bound ht hf_cont I_t u
    ((measurable_const.mul (measurable_sliceTailL2Sq ht I_t hf_cont)).add measurable_const)

/-- Single dimension-incremental frequency detection guarantee using discrete least-squares
approximated projected Fourier coefficients. -/
theorem measureReal_approxProjFourierCoeff_detected {d t M n r : ℕ} (ht : t ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    {ε δ δ' : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    {I_δ : Finset (Fin d → ℤ)} (hI_δ : ∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖)
    {I_t I_t_M : Finset (Fin t → ℤ)} (hsub_proj : projFreqSet ht I_δ ⊆ I_t) (hsub_t : I_t ⊆ I_t_M)
    (hcard_diff : ((I_t_M \ I_t).card : ℝ) ≤ (9 / 2 : ℝ) * (I_t.card : ℝ))
    (hδ' : δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) -
      2 * supNorm (fun y ↦ f y - projCylinder ht I_t_M f y))
    (hr_bound : 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
        (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ))
    (hn_bound : 12 * (I_t.card : ℝ) *
      (Real.log (I_t.card : ℝ) + Real.log (2 * (r : ℝ) / ε)) ≤ (n : ℝ))
    {X_M : Ω → Fin M → UnitAddTorus (Fin t)} (hX_M_meas : Measurable X_M)
    (hrec : 1 - ε ≤ μ.real {ω | IsReconstructingOn (X_M ω) I_t_M})
    {ξ : Fin r → Ω → UnitAddTorus (Fin (d - t))}
    (hξ_meas : ∀ i : Fin r, Measurable (ξ i)) (hξ_ind : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_law : ∀ i : Fin r, ProbabilityTheory.HasLaw (ξ i) (torusVolume (d - t)) μ)
    {idx : Fin n → Ω → Fin M} (hind_idx : ProbabilityTheory.iIndepFun idx μ)
    (hunif_idx : ∀ j : Fin n, ProbabilityTheory.IsUniformFintype (idx j) μ)
    (hind_joint : ProbabilityTheory.IndepFun
      (fun ω ↦ (X_M ω, fun i ↦ ξ i ω)) (fun ω j ↦ idx j ω) μ) :
    1 - 3 * ε ≤ μ.real {ω | ∀ k ∈ projFreqSet ht I_δ,
      ∃ i : Fin r, δ' ≤
        ‖approxProjFourierCoeff ht I_t (fun j ↦ X_M ω (idx j ω)) f k (ξ i ω)‖} := by
  by_cases h3ε : 3 * ε < 1
  · have hε1 : ε < 1 := by linarith
    by_cases hproj_ne : (projFreqSet ht I_δ).Nonempty
    · have hIt_ne : I_t.Nonempty := hproj_ne.mono hsub_proj
      obtain ⟨k₀, hk₀⟩ := hproj_ne; obtain ⟨m₀, hm₀, _⟩ := (mem_projFreqSet_iff ht).mp hk₀
      have hI_pos : 0 < I_δ.card := Finset.card_pos.mpr ⟨m₀, hm₀⟩
      have hlog_sum_pos : 0 < Real.log (I_δ.card : ℝ) + Real.log (1 / ε) :=
        add_pos_of_nonneg_of_pos (Real.log_nonneg (Nat.one_le_cast.mpr hI_pos))
          (Real.log_pos (one_lt_one_div hε0 hε1))
      have hCr_pos : 0 < 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
          (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) := by
        have h1 : (0 : ℝ) < (I_δ.card : ℝ) := Nat.cast_pos.mpr hI_pos
        have h2 : 0 ≤ (1 / δ ^ 2) *
            (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2 :=
          mul_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
        linarith
      have hr_pos : 0 < r :=
        Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hCr_pos hlog_sum_pos) hr_bound)
      have hr_real_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
      have hτ_pos : 0 < Real.log (2 * (r : ℝ) / ε) := by
        refine Real.log_pos ?_; rw [one_lt_div hε0]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr_pos; linarith
      by_cases hδ'0 : 0 ≤ δ'
      · set S_inf := supNorm (fun y ↦ f y - projCylinder ht I_t_M f y)
        have hS_inf_nonneg : 0 ≤ S_inf := supNorm_nonneg _
        set τ := δ' + 2 * S_inf
        have hτ0 : 0 ≤ τ := by positivity
        have hτ_le : τ ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) := by
          dsimp only [τ, S_inf]; linarith
        let E_rec : Set Ω := {ω | IsReconstructingOn (X_M ω) I_t_M}
        have hE_rec_meas : MeasurableSet E_rec :=
          (measurableSet_isReconstructingOn I_t_M).preimage hX_M_meas
        let E_exact : Set Ω := {ω | ∀ k ∈ projFreqSet ht I_δ, ∃ i : Fin r,
          τ ≤ ‖projFourierCoeff ht f k (ξ i ω)‖ -
            4 * l2Norm (fun x ↦ f (splitTorus ht x (ξ i ω)) -
              fourierProj I_t (fun x' ↦ f (splitTorus ht x' (ξ i ω))) x)}
        have hE_exact_meas : MeasurableSet E_exact := by
          rw [show E_exact = ⋂ k ∈ projFreqSet ht I_δ, ⋃ i : Fin r,
              {ω | τ ≤ ‖projFourierCoeff ht f k (ξ i ω)‖ -
                4 * l2Norm (fun x ↦ f (splitTorus ht x (ξ i ω)) -
                  fourierProj I_t (fun x' ↦ f (splitTorus ht x' (ξ i ω))) x)} by
            ext ω; simp [E_exact]]
          exact Finset.measurableSet_biInter _ fun k _ ↦ MeasurableSet.iUnion fun i ↦
            measurableSet_le measurable_const
              (((continuous_projFourierCoeff ht hf_cont k).measurable.comp (hξ_meas i)).norm.sub
                (measurable_const.mul ((measurable_sliceTailL2 ht I_t hf_cont).comp (hξ_meas i))))
        have hE_exact_prob : 1 - ε ≤ μ.real E_exact :=
          measureReal_projFourierCoeff_sub_slice_detected ht hf_cont hf_sum hε0 hδ0
            (by norm_num) hτ0 hI_δ hτ_le hsub_proj hr_bound hξ_meas hξ_ind hξ_law
        let lsqOk : (Fin M → UnitAddTorus (Fin t)) → UnitAddTorus (Fin (d - t)) →
            (Fin n → Fin M) → Prop := fun xM ξ₀ u ↦
          l2NormSq (fun x ↦ f (splitTorus ht x ξ₀) -
            lsqTrigApprox I_t (fun j ↦ xM (u j)) (fun y ↦ f (splitTorus ht y ξ₀)) x) ≤
            16 * l2NormSq (fun x ↦ f (splitTorus ht x ξ₀) -
              fourierProj I_t (fun y ↦ f (splitTorus ht y ξ₀)) x) + 4 * S_inf ^ 2
        let B : Fin r → Set Ω := fun i ↦
          {ω | IsReconstructingOn (X_M ω) I_t_M ∧ ¬ lsqOk (X_M ω) (ξ i ω) (fun j ↦ idx j ω)}
        have hU_meas : Measurable (fun ω (j : Fin n) ↦ idx j ω) :=
          measurable_pi_iff.mpr fun j ↦ (hunif_idx j).measurable_of_discrete
        have hlsq_meas : ∀ u : Fin n → Fin M,
            MeasurableSet {p : (Fin M → UnitAddTorus (Fin t)) × UnitAddTorus (Fin (d - t)) |
              lsqOk p.1 p.2 u} := fun u ↦ measurableSet_lsqOk ht hf_cont I_t u S_inf
        have hB_meas : ∀ i : Fin r, MeasurableSet (B i) := fun i ↦ by
          rw [show B i = ⋃ u : Fin n → Fin M,
              ({ω | IsReconstructingOn (X_M ω) I_t_M ∧ ¬ lsqOk (X_M ω) (ξ i ω) u} ∩
                {ω | (fun j ↦ idx j ω) = u}) by ext ω; simp [B]]
          exact MeasurableSet.iUnion fun u ↦
            (hE_rec_meas.inter ((hlsq_meas u).compl.preimage (hX_M_meas.prodMk (hξ_meas i)))).inter
              (hU_meas (measurableSet_singleton u))
        have hcyl_bdd : BddAbove (Set.range fun y ↦ ‖f y - projCylinder ht I_t_M f y‖) :=
          bddAbove_norm_range_continuousMap ⟨fun y ↦ f y - projCylinder ht I_t_M f y,
            hf_cont.sub (continuous_projCylinder ht I_t_M hf_cont)⟩
        have hB_le : ∀ i : Fin r, μ.real (B i) ≤ ε / (r : ℝ) := fun i ↦ by
          have hind_i : IndepFun (fun ω ↦ (X_M ω, ξ i ω)) (fun ω j ↦ idx j ω) μ :=
            hind_joint.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
              measurable_id
          rw [show B i = ⋃ u ∈ (Finset.univ : Finset (Fin n → Fin M)),
              ({ω | IsReconstructingOn (X_M ω) I_t_M ∧ ¬ lsqOk (X_M ω) (ξ i ω) u} ∩
                {ω | (fun j ↦ idx j ω) = u}) by ext ω; simp [B]]
          refine (measureReal_biUnion_finset
            (fun u₁ _ u₂ _ hu ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
              rcases h₁ with ⟨_, h₁b⟩; rcases h₂ with ⟨_, h₂b⟩; exact hu (h₁b.symm.trans h₂b))
            (fun u _ ↦ (hE_rec_meas.inter ((hlsq_meas u).compl.preimage
              (hX_M_meas.prodMk (hξ_meas i)))).inter
                (hU_meas (measurableSet_singleton u)))).trans_le ?_
          have hterm : ∀ u : Fin n → Fin M,
              μ.real (E_rec ∩ (fun a ↦ (X_M a, ξ i a)) ⁻¹' {p | lsqOk p.1 p.2 u}ᶜ ∩
                  (fun ω j ↦ idx j ω) ⁻¹' {u}) =
                μ.real (E_rec ∩ (fun a ↦ (X_M a, ξ i a)) ⁻¹' {p | lsqOk p.1 p.2 u}ᶜ) *
                  μ.real ((fun ω j ↦ idx j ω) ⁻¹' {u}) := fun u ↦ by
            let S₁ : Set ((Fin M → UnitAddTorus (Fin t)) × UnitAddTorus (Fin (d - t))) :=
              {p | IsReconstructingOn p.1 I_t_M} ∩ {p | lsqOk p.1 p.2 u}ᶜ
            have hS₁ : MeasurableSet S₁ :=
              ((measurableSet_isReconstructingOn I_t_M).preimage measurable_fst).inter
                (hlsq_meas u).compl
            have hmul := hind_i.measure_inter_preimage_eq_mul S₁ {u} hS₁ (measurableSet_singleton u)
            change μ.real ((fun a ↦ (X_M a, ξ i a)) ⁻¹' S₁ ∩ (fun ω j ↦ idx j ω) ⁻¹' {u}) = _
            simp only [Measure.real, hmul, ENNReal.toReal_mul, S₁, E_rec]; rfl
          rw [Finset.sum_congr rfl fun u _ ↦ hterm u]
          have hsum_int : (∑ u : Fin n → Fin M,
              μ.real (E_rec ∩ (fun a ↦ (X_M a, ξ i a)) ⁻¹' {p | lsqOk p.1 p.2 u}ᶜ) *
                μ.real ((fun ω j ↦ idx j ω) ⁻¹' {u})) =
              ∫ ω, ∑ u : Fin n → Fin M,
                ((E_rec ∩ (fun a ↦ (X_M a, ξ i a)) ⁻¹' {p | lsqOk p.1 p.2 u}ᶜ).indicator
                  (fun _ ↦ (1 : ℝ)) ω) * μ.real ((fun ω' j ↦ idx j ω') ⁻¹' {u}) ∂μ := by
            rw [MeasureTheory.integral_finsetSum _ fun u _ ↦
              (MeasureTheory.Integrable.indicator (MeasureTheory.integrable_const _)
                (hE_rec_meas.inter ((hlsq_meas u).compl.preimage
                  (hX_M_meas.prodMk (hξ_meas i))))).mul_const _]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_indicator_const (1 : ℝ)
              (hE_rec_meas.inter ((hlsq_meas u).compl.preimage (hX_M_meas.prodMk (hξ_meas i)))),
              smul_eq_mul, mul_one]
          rw [hsum_int]
          refine (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
              measureReal_nonneg) (MeasureTheory.integrable_const (ε / (r : ℝ)))
            (Filter.Eventually.of_forall fun ω ↦ ?_)).trans (by simp [Measure.real])
          dsimp only
          by_cases hrec_ω : IsReconstructingOn (X_M ω) I_t_M
          · let f_s : UnitAddTorus (Fin t) → ℂ := fun x ↦ f (splitTorus ht x (ξ i ω))
            have hf_s_cont : Continuous f_s := hf_cont.comp (continuous_splitTorus_left ht (ξ i ω))
            have hslice_inf : supNorm (fun x ↦ f_s x - fourierProj I_t_M f_s x) ≤ S_inf := by
              refine supNorm_le fun x ↦ ?_
              rw [← projCylinder_splitTorus ht I_t_M f x (ξ i ω)]
              exact norm_apply_le_supNorm hcyl_bdd (splitTorus ht x (ξ i ω))
            have hlsq_prob := measureReal_lsqTrigApprox_error_le
              (hf_s_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (bddAbove_norm_range_continuousMap (⟨f_s, hf_s_cont⟩ - fourierProj I_t_M f_s))
              hrec_ω hsub_t hIt_ne hτ_pos hn_bound hind_idx hunif_idx
            let G_ω : Set Ω := (fun ω' j ↦ idx j ω') ⁻¹' {u : Fin n → Fin M |
              let X := fun j ↦ X_M ω (u j)
              l2NormSq (fun x ↦ f_s x - lsqTrigApprox I_t X f_s x) ≤
                (3 * l2Norm (fun x ↦ f_s x - fourierProj I_t f_s x) +
                  Real.sqrt (2 / (9 * (I_t.card : ℝ))) *
                    supNorm (fun x ↦ fourierProj I_t_M f_s x - fourierProj I_t f_s x)) ^ 2 +
                  4 * supNorm (fun x ↦ f_s x - fourierProj I_t_M f_s x) ^ 2 ∧
              l2NormSq (fun x ↦ f_s x - lsqTrigApprox I_t X f_s x) ≤
                (3 + Real.sqrt (2 * ((I_t_M \ I_t).card : ℝ) / (9 * (I_t.card : ℝ)))) ^ 2 *
                  l2NormSq (fun x ↦ f_s x - fourierProj I_t f_s x) +
                  4 * supNorm (fun x ↦ f_s x - fourierProj I_t_M f_s x) ^ 2}
            have hsub_fail :
                {ω' | ¬ lsqOk (X_M ω) (ξ i ω) (fun j ↦ idx j ω')} ⊆ G_ωᶜ := fun ω' hω' hg ↦
              hω' (hg.2.trans ((lsq_rhs_le_sixteen hIt_ne hcard_diff
                (le_rfl : l2Norm (fun x ↦ f_s x - fourierProj I_t f_s x) ≤ _)
                hslice_inf).trans_eq (by rw [l2Norm_sq])))
            have hfail_bound :
                μ.real {ω' | ¬ lsqOk (X_M ω) (ξ i ω) (fun j ↦ idx j ω')} ≤ ε / (r : ℝ) := by
              have h1 : μ.real {ω' | ¬ lsqOk (X_M ω) (ξ i ω) (fun j ↦ idx j ω')} ≤
                  1 - μ.real G_ω := by
                rw [← probReal_compl_eq_one_sub (hU_meas MeasurableSet.of_discrete)]
                exact measureReal_mono (μ := μ) hsub_fail
              have hexp : 2 * Real.exp (-Real.log (2 * (r : ℝ) / ε)) = ε / (r : ℝ) := by
                rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hε0)]
                field_simp [ne_of_gt hr_real_pos, ne_of_gt hε0]
              change 1 - 2 * Real.exp (-Real.log (2 * (r : ℝ) / ε)) ≤ μ.real G_ω at hlsq_prob
              linarith
            have hsum_eq : (∑ u : Fin n → Fin M, ((E_rec ∩ (fun a ↦ (X_M a, ξ i a)) ⁻¹'
                  {p | lsqOk p.1 p.2 u}ᶜ).indicator (fun _ ↦ (1 : ℝ)) ω) *
                  μ.real ((fun ω' j ↦ idx j ω') ⁻¹' {u})) =
                μ.real {ω' | ¬ lsqOk (X_M ω) (ξ i ω) (fun j ↦ idx j ω')} := by
              have hunion : {ω' | ¬ lsqOk (X_M ω) (ξ i ω) (fun j ↦ idx j ω')} =
                  ⋃ u ∈ Finset.univ.filter (fun u : Fin n → Fin M ↦ ¬ lsqOk (X_M ω) (ξ i ω) u),
                    (fun ω' j ↦ idx j ω') ⁻¹' {u} := by ext ω'; simp
              rw [hunion, measureReal_biUnion_finset
                (fun u _ v _ huv ↦ Set.disjoint_left.mpr fun ω' hω₁ hω₂ ↦ by
                  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω₁ hω₂
                  exact huv (hω₁.symm.trans hω₂))
                (fun u _ ↦ hU_meas (measurableSet_singleton u))
                (fun u _ ↦ measure_ne_top _ _), Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases hu : lsqOk (X_M ω) (ξ i ω) u <;> simp [E_rec, hrec_ω, hu]
            rw [hsum_eq]; exact hfail_bound
          · have hzero_sum : (∑ u : Fin n → Fin M, ((E_rec ∩ (fun a ↦ (X_M a, ξ i a)) ⁻¹'
                  {p | lsqOk p.1 p.2 u}ᶜ).indicator (fun _ ↦ (1 : ℝ)) ω) *
                  μ.real ((fun ω' j ↦ idx j ω') ⁻¹' {u})) = 0 :=
              Finset.sum_eq_zero fun u _ ↦ by
                simp [Set.indicator_of_notMem (fun h : ω ∈ E_rec ∩ _ ↦ hrec_ω h.1)]
            rw [hzero_sum]; exact div_nonneg (le_of_lt hε0) (Nat.cast_nonneg _)
        let G : Set Ω := {ω | ∀ k ∈ projFreqSet ht I_δ, ∃ i : Fin r,
          δ' ≤ ‖approxProjFourierCoeff ht I_t (fun j ↦ X_M ω (idx j ω)) f k (ξ i ω)‖}
        let U_bad : Set Ω := E_recᶜ ∪ (E_exactᶜ ∪ ⋃ i : Fin r, B i)
        have hU_bad_meas : MeasurableSet U_bad :=
          hE_rec_meas.compl.union (hE_exact_meas.compl.union (MeasurableSet.iUnion hB_meas))
        have hsub_compl : U_badᶜ ⊆ G := by
          intro ω hω k hk
          simp only [U_bad, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists,
            not_not] at hω
          obtain ⟨h1, h2, hallB⟩ := hω; obtain ⟨i, hi⟩ := h2 k hk
          refine ⟨i, ?_⟩
          let f_s : UnitAddTorus (Fin t) → ℂ := fun x ↦ f (splitTorus ht x (ξ i ω))
          have hf_s_cont : Continuous f_s := hf_cont.comp (continuous_splitTorus_left ht (ξ i ω))
          set L2_s := l2Norm (fun x ↦ f_s x - fourierProj I_t f_s x)
          have hL2_s_nonneg : 0 ≤ L2_s := l2Norm_nonneg _
          have hlsq_norm : l2Norm (fun x ↦ f_s x -
              lsqTrigApprox I_t (fun j ↦ X_M ω (idx j ω)) f_s x) ≤ 4 * L2_s + 2 * S_inf := by
            refine l2Norm_le_of_sq_le (by linarith) ?_
            calc l2NormSq (fun x ↦ f_s x - lsqTrigApprox I_t (fun j ↦ X_M ω (idx j ω)) f_s x)
                ≤ 16 * l2NormSq (fun x ↦ f_s x - fourierProj I_t f_s x) + 4 * S_inf ^ 2 := by
                  by_contra hnot; exact hallB i ⟨h1, hnot⟩
              _ = 16 * L2_s ^ 2 + 4 * S_inf ^ 2 := by rw [l2Norm_sq]
              _ ≤ (4 * L2_s + 2 * S_inf) ^ 2 := by
                  nlinarith [mul_nonneg hL2_s_nonneg hS_inf_nonneg]
          have hdiff_coeff : ‖projFourierCoeff ht f k (ξ i ω) -
              approxProjFourierCoeff ht I_t (fun j ↦ X_M ω (idx j ω)) f k (ξ i ω)‖ ≤
              4 * L2_s + 2 * S_inf := by
            rw [projFourierCoeff_def, approxProjFourierCoeff_def]
            exact (norm_mFourierCoeff_sub_le_l2Norm hf_s_cont
              (lsqTrigApprox I_t (fun j ↦ X_M ω (idx j ω)) f_s).continuous k).trans hlsq_norm
          have htri := norm_add_le
            (projFourierCoeff ht f k (ξ i ω) -
              approxProjFourierCoeff ht I_t (fun j ↦ X_M ω (idx j ω)) f k (ξ i ω))
            (approxProjFourierCoeff ht I_t (fun j ↦ X_M ω (idx j ω)) f k (ξ i ω))
          rw [sub_add_cancel] at htri
          change τ ≤ ‖projFourierCoeff ht f k (ξ i ω)‖ - 4 * L2_s at hi
          dsimp only [τ] at hi; linarith
        have hbad_le : μ.real U_bad ≤ 3 * ε := by
          have hrec_c : μ.real E_recᶜ ≤ ε := by rw [probReal_compl_eq_one_sub hE_rec_meas]; linarith
          have hexact_c : μ.real E_exactᶜ ≤ ε := by
            rw [probReal_compl_eq_one_sub hE_exact_meas]; linarith
          have hB_union : μ.real (⋃ i : Fin r, B i) ≤ ε :=
            (measureReal_iUnion_fintype_le B).trans ((Finset.sum_le_sum fun i _ ↦ hB_le i).trans_eq
              (by simp [mul_div_cancel₀ _ (ne_of_gt hr_real_pos)]))
          calc μ.real U_bad
              ≤ μ.real E_recᶜ + μ.real (E_exactᶜ ∪ ⋃ i : Fin r, B i) := measureReal_union_le _ _
            _ ≤ μ.real E_recᶜ + (μ.real E_exactᶜ + μ.real (⋃ i : Fin r, B i)) :=
                add_le_add le_rfl (measureReal_union_le _ _)
            _ ≤ ε + (ε + ε) := by linarith
            _ = 3 * ε := by ring
        calc 1 - 3 * ε ≤ 1 - μ.real U_bad := by linarith
          _ = μ.real U_badᶜ := (probReal_compl_eq_one_sub hU_bad_meas).symm
          _ ≤ μ.real G := measureReal_mono hsub_compl
      · push Not at hδ'0
        have hG_univ : {ω | ∀ k ∈ projFreqSet ht I_δ, ∃ i : Fin r,
            δ' ≤ ‖approxProjFourierCoeff ht I_t (fun j ↦ X_M ω (idx j ω)) f k (ξ i ω)‖} =
            Set.univ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro k _
          exact ⟨⟨0, hr_pos⟩, (le_of_lt hδ'0).trans (norm_nonneg _)⟩
        rw [hG_univ]; simp [Measure.real]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hproj_ne
      have hG_univ : {ω | ∀ k ∈ projFreqSet ht I_δ, ∃ i : Fin r,
          δ' ≤ ‖approxProjFourierCoeff ht I_t (fun j ↦ X_M ω (idx j ω)) f k (ξ i ω)‖} =
          Set.univ := by ext ω; simp [hproj_ne]
      rw [hG_univ]; simp [Measure.real]; linarith
  · push Not at h3ε; exact le_trans (by linarith) measureReal_nonneg

/-- Specialization of the dimension-incremental detection guarantee when the reconstructing lattice
`X_M` is constructed directly for `I_t` (`I_t_M = I_t`), dropping the subset and cardinality
difference hypotheses. -/
theorem measureReal_approxProjFourierCoeff_detected_self {d t M n r : ℕ} (ht : t ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    {ε δ δ' : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    {I_δ : Finset (Fin d → ℤ)} (hI_δ : ∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖)
    {I_t : Finset (Fin t → ℤ)} (hsub_proj : projFreqSet ht I_δ ⊆ I_t)
    (hδ' : δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) -
      2 * supNorm (fun y ↦ f y - projCylinder ht I_t f y))
    (hr_bound : 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
        (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ))
    (hn_bound : 12 * (I_t.card : ℝ) *
      (Real.log (I_t.card : ℝ) + Real.log (2 * (r : ℝ) / ε)) ≤ (n : ℝ))
    {X_M : Ω → Fin M → UnitAddTorus (Fin t)} (hX_M_meas : Measurable X_M)
    (hrec : 1 - ε ≤ μ.real {ω | IsReconstructingOn (X_M ω) I_t})
    {ξ : Fin r → Ω → UnitAddTorus (Fin (d - t))}
    (hξ_meas : ∀ i : Fin r, Measurable (ξ i)) (hξ_ind : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_law : ∀ i : Fin r, ProbabilityTheory.HasLaw (ξ i) (torusVolume (d - t)) μ)
    {idx : Fin n → Ω → Fin M} (hind_idx : ProbabilityTheory.iIndepFun idx μ)
    (hunif_idx : ∀ j : Fin n, ProbabilityTheory.IsUniformFintype (idx j) μ)
    (hind_joint : ProbabilityTheory.IndepFun
      (fun ω ↦ (X_M ω, fun i ↦ ξ i ω)) (fun ω j ↦ idx j ω) μ) :
    1 - 3 * ε ≤ μ.real {ω | ∀ k ∈ projFreqSet ht I_δ,
      ∃ i : Fin r, δ' ≤
        ‖approxProjFourierCoeff ht I_t (fun j ↦ X_M ω (idx j ω)) f k (ξ i ω)‖} :=
  measureReal_approxProjFourierCoeff_detected ht hf_cont hf_sum hε0 hδ0 hI_δ hsub_proj
    Finset.Subset.rfl (by simp) hδ' hr_bound hn_bound hX_M_meas hrec hξ_meas hξ_ind hξ_law
    hind_idx hunif_idx hind_joint

/-- Dimension-incremental detection guarantee bounding the cylinder remainder supremum norm via the
`tsum` tail `∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖mFourierCoeff f m.1‖`. -/
theorem measureReal_approxProjFourierCoeff_detected_tsum {d t M n r : ℕ} (ht : t ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : UnitAddTorus (Fin d) → ℂ} (hf_cont : Continuous f)
    (hf_sum : Summable (fun m ↦ UnitAddTorus.mFourierCoeff f m))
    {ε δ δ' : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    {I_δ : Finset (Fin d → ℤ)} (hI_δ : ∀ m, m ∈ I_δ ↔ δ ≤ ‖UnitAddTorus.mFourierCoeff f m‖)
    {I_t I_t_M : Finset (Fin t → ℤ)} (hsub_proj : projFreqSet ht I_δ ⊆ I_t) (hsub_t : I_t ⊆ I_t_M)
    (hcard_diff : ((I_t_M \ I_t).card : ℝ) ≤ (9 / 2 : ℝ) * (I_t.card : ℝ))
    (hδ' : δ' ≤ δ / Real.sqrt 2 - 4 * l2Norm (fun x ↦ f x - fourierProj I_δ f x) -
      2 * ∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖)
    (hr_bound : 4 * ((I_δ.card : ℝ) + (1 / δ ^ 2) *
        (∑' m : {m : Fin d → ℤ // m ∉ I_δ}, ‖UnitAddTorus.mFourierCoeff f m.1‖) ^ 2) *
        (Real.log (I_δ.card : ℝ) + Real.log (1 / ε)) ≤ (r : ℝ))
    (hn_bound : 12 * (I_t.card : ℝ) *
      (Real.log (I_t.card : ℝ) + Real.log (2 * (r : ℝ) / ε)) ≤ (n : ℝ))
    {X_M : Ω → Fin M → UnitAddTorus (Fin t)} (hX_M_meas : Measurable X_M)
    (hrec : 1 - ε ≤ μ.real {ω | IsReconstructingOn (X_M ω) I_t_M})
    {ξ : Fin r → Ω → UnitAddTorus (Fin (d - t))}
    (hξ_meas : ∀ i : Fin r, Measurable (ξ i)) (hξ_ind : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_law : ∀ i : Fin r, ProbabilityTheory.HasLaw (ξ i) (torusVolume (d - t)) μ)
    {idx : Fin n → Ω → Fin M} (hind_idx : ProbabilityTheory.iIndepFun idx μ)
    (hunif_idx : ∀ j : Fin n, ProbabilityTheory.IsUniformFintype (idx j) μ)
    (hind_joint : ProbabilityTheory.IndepFun
      (fun ω ↦ (X_M ω, fun i ↦ ξ i ω)) (fun ω j ↦ idx j ω) μ) :
    1 - 3 * ε ≤ μ.real {ω | ∀ k ∈ projFreqSet ht I_δ,
      ∃ i : Fin r, δ' ≤
        ‖approxProjFourierCoeff ht I_t (fun j ↦ X_M ω (idx j ω)) f k (ξ i ω)‖} :=
  measureReal_approxProjFourierCoeff_detected ht hf_cont hf_sum hε0 hδ0 hI_δ hsub_proj hsub_t
    hcard_diff
    (hδ'.trans (by
      linarith [supNorm_sub_projCylinder_le_tsum_tail ht hf_cont hf_sum (hsub_proj.trans hsub_t)]))
    hr_bound hn_bound hX_M_meas hrec hξ_meas hξ_ind hξ_law hind_idx hunif_idx hind_joint

end DimensionIncrementalStep

end Papers.arxiv_2303_17541
