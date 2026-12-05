module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bailey Rester, Anzhelika Vasilyeva, James
   V. Lambers, "Convergence Analysis of a Krylov Subspace Spectral Method for the 1-D Wave
   Equation in an Inhomogeneous Medium", arXiv:2301.08316 (v2),
   https://arxiv.org/abs/2301.08316. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08316.DiscreteWaveExp
public import TauCeti.Analysis.Sobolev.Circle.Multiplier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous Free and Inhomogeneous Wave Semigroups on Periodic Sobolev Spaces

Continuous free wave group $U_0(t)$ and full continuous wave propagator $S(t) = \exp(\tilde{L} t)$
on periodic Sobolev spaces `WaveState m`, built via Fourier multipliers and Duhamel Picard
iteration, with $C$-norm stability, $H^{m+1} \times H^m$ regularity preservation, and strong
time-derivative generator identities.

## Main declarations

* `stateInclusion`, `toEnergyState_eq_stateInclusion`, `norm_stateInclusion_le`: Sobolev state
  embeddings `WaveState s →L[ℂ] WaveState r`.
* `freeWaveGroup`, `freeWaveGen`, `cContNorm_freeWaveGroup`, `opNorm_freeWaveGroup_le`,
  `hasDerivAt_freeWaveGroup`: continuous free wave group $U_0(t)$ on `WaveState m` with exact
  $C$-isometry, uniform operator norm bound, and strong generator.
* `fluctMulWaveOp`, `waveGen`, `waveGroupIter`, `waveGroup`, `waveGroup_duhamel`,
  `cContNorm_waveGroup_le`, `norm_waveGroup_le`, `hasDerivAt_waveGroup`: full continuous wave
  propagator $S(t)$, $C$-norm stability, $H^{m+1}\times H^m$ regularity preservation, and ODE.

## Source correspondence

Corresponds to Sections 2.2 and 3.2 (`eqpdesysall`, `eqsolreg`, `thmconsist`, `thmconv`) of
`Rester_Vasilyeva_Lambers_ETNA.tex` (`arXiv:2301.08316v2`).

## Formalization notes

* Positive definiteness of $L$ and $C_N$ requires strictly positive mean potential $0 < \bar{q}$
  in addition to $q \ge 0$.
-/

public section

noncomputable section

open Complex Real MeasureTheory Filter Topology
open TauCeti (CircleSobolev)
open scoped ContDiff

namespace Papers.arxiv_2301_08316

local instance instFactTwoPiPosWave : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Private Scalar KSS Propagator and CLM Integral Helpers -/

section PrivateContinuousHelpers

private lemma hasDerivAt_kssFun11' {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    HasDerivAt (fun s ↦ kssFun11 s lam) (kssFun21 t lam) t := by
  rw [show (fun s ↦ kssFun11 s lam) = fun s ↦ Real.cos (Real.sqrt lam * s) from
      funext fun _ ↦ kssFun11_of_nonneg hlam, kssFun21_of_nonneg hlam]
  exact ((Real.hasDerivAt_cos (Real.sqrt lam * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul (Real.sqrt lam))).congr_deriv (by ring)

private lemma hasDerivAt_kssFun12' {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    HasDerivAt (fun s ↦ kssFun12 s lam) (kssFun11 t lam) t := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simpa only [show (fun s ↦ kssFun12 s 0) = id from funext kssFun12_zero, kssFun11_zero]
      using hasDerivAt_id t
  · rw [show (fun s ↦ kssFun12 s lam) = fun s ↦ Real.sin (Real.sqrt lam * s) / Real.sqrt lam
        from funext fun _ ↦ kssFun12_of_pos hpos, kssFun11_of_nonneg hlam]
    exact (((Real.hasDerivAt_sin (Real.sqrt lam * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (Real.sqrt lam))).div_const
      (Real.sqrt lam)).congr_deriv (mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hpos).ne')

private lemma hasDerivAt_kssFun21' {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    HasDerivAt (fun s ↦ kssFun21 s lam) (-lam * kssFun11 t lam) t := by
  simpa only [kssFun21_def] using (hasDerivAt_kssFun12' hlam t).const_mul (-lam)

private lemma hasDerivAt_kssFun22' {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    HasDerivAt (fun s ↦ kssFun22 s lam) (kssFun21 t lam) t := by
  simpa only [kssFun22_def] using hasDerivAt_kssFun11' hlam t

private lemma abs_kssFun11_le_one' {dt lam : ℝ} (hlam : 0 ≤ lam) : |kssFun11 dt lam| ≤ 1 := by
  rw [kssFun11_of_nonneg hlam]; exact Real.abs_cos_le_one _

private lemma abs_kssFun12_le_inv_sqrt {dt lam : ℝ} (hlam : 0 < lam) :
    |kssFun12 dt lam| ≤ (Real.sqrt lam)⁻¹ := by
  rw [kssFun12_of_pos hlam, abs_div, abs_of_pos (Real.sqrt_pos.mpr hlam), div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg lam)) (Real.abs_sin_le_one _)

private lemma abs_kssFun21_le_sqrt' {dt lam : ℝ} (hlam : 0 ≤ lam) :
    |kssFun21 dt lam| ≤ Real.sqrt lam := by
  rw [kssFun21_of_nonneg hlam, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg lam)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg lam) (Real.abs_sin_le_one _)

private lemma kssFun_add_11 {lam : ℝ} (hlam : 0 < lam) (s t : ℝ) : kssFun11 (s + t) lam =
    kssFun11 s lam * kssFun11 t lam + kssFun12 s lam * kssFun21 t lam := by
  simp only [kssFun11_of_nonneg hlam.le, kssFun12_of_pos hlam, kssFun21_of_nonneg hlam.le]
  rw [mul_add, Real.cos_add]; field_simp [(Real.sqrt_pos.mpr hlam).ne']; ring

private lemma kssFun_add_12 {lam : ℝ} (hlam : 0 < lam) (s t : ℝ) : kssFun12 (s + t) lam =
    kssFun11 s lam * kssFun12 t lam + kssFun12 s lam * kssFun22 t lam := by
  simp only [kssFun12_of_pos hlam, kssFun22_def, kssFun11_of_nonneg hlam.le]
  rw [mul_add, Real.sin_add]; field_simp [(Real.sqrt_pos.mpr hlam).ne']; ring

private lemma kssFun_add_21 {lam : ℝ} (hlam : 0 < lam) (s t : ℝ) : kssFun21 (s + t) lam =
    kssFun21 s lam * kssFun11 t lam + kssFun22 s lam * kssFun21 t lam := by
  simp only [kssFun21_of_nonneg hlam.le, kssFun22_def, kssFun11_of_nonneg hlam.le]
  rw [mul_add, Real.sin_add]; ring

private lemma kssFun_add_22 {lam : ℝ} (hlam : 0 < lam) (s t : ℝ) : kssFun22 (s + t) lam =
    kssFun21 s lam * kssFun12 t lam + kssFun22 s lam * kssFun22 t lam := by
  simp only [kssFun22_def, kssFun21_of_nonneg hlam.le, kssFun12_of_pos hlam,
    kssFun11_of_nonneg hlam.le]
  rw [mul_add, Real.cos_add]; field_simp [(Real.sqrt_pos.mpr hlam).ne']; ring

private lemma clm_integral_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℝ → E} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    L (∫ s in a..b, f s) = ∫ s in a..b, L (f s) :=
  ((L.restrictScalars ℝ).intervalIntegral_comp_comm hf).symm

end PrivateContinuousHelpers

/-! ### 1. Continuous Free Wave Group `freeWaveGroup` on `WaveState m` -/

section FreeWaveGroup

/-- Continuous Sobolev state inclusion `WaveState s →L[ℂ] WaveState r` for `r ≤ s`. -/
def stateInclusion {r s : ℝ} (hrs : r ≤ s) : WaveState s →L[ℂ] WaveState r :=
  ((CircleSobolev.inclusion (by linarith : r + 1 ≤ s + 1)).comp
      (ContinuousLinearMap.fst ℂ _ _)).prod
    ((CircleSobolev.inclusion hrs).comp (ContinuousLinearMap.snd ℂ _ _))

lemma stateInclusion_def {r s : ℝ} (hrs : r ≤ s) : stateInclusion hrs =
    ((CircleSobolev.inclusion (by linarith : r + 1 ≤ s + 1)).comp
        (ContinuousLinearMap.fst ℂ _ _)).prod
      ((CircleSobolev.inclusion hrs).comp (ContinuousLinearMap.snd ℂ _ _)) := by rfl

@[simp] lemma stateInclusion_fst {r s : ℝ} (hrs : r ≤ s) (w : WaveState s) :
    (stateInclusion hrs w).1 = CircleSobolev.inclusion (by linarith) w.1 := by
  simp [stateInclusion]

@[simp] lemma stateInclusion_snd {r s : ℝ} (hrs : r ≤ s) (w : WaveState s) :
    (stateInclusion hrs w).2 = CircleSobolev.inclusion hrs w.2 := by simp [stateInclusion]

lemma toEnergyState_eq_stateInclusion {m : ℝ} (hm : 0 ≤ m) (w : WaveState m) :
    toEnergyState hm w = stateInclusion hm w := by
  apply Prod.ext <;> apply CircleSobolev.ext <;> ext k <;> simp

lemma norm_stateInclusion_le {r s : ℝ} (hrs : r ≤ s) (w : WaveState s) :
    ‖stateInclusion hrs w‖ ≤ ‖w‖ :=
  max_le ((CircleSobolev.norm_inclusion_le _ w.1).trans (le_max_left _ _))
    ((CircleSobolev.norm_inclusion_le _ w.2).trans (le_max_right _ _))

private def fourierMulCLM {s₁ s₂ : ℝ} (f : ℤ → ℂ) (C : ℝ)
    (hC : ∀ k, CircleSobolev.weight s₂ k * ‖f k‖ ≤ C * CircleSobolev.weight s₁ k) :
    CircleSobolev s₁ ℂ →L[ℂ] CircleSobolev s₂ ℂ :=
  LinearMap.mkContinuous
    { toFun := fun (a : CircleSobolev s₁ ℂ) ↦
        ⟨fun k ↦ f k * a.coeff k, CircleSobolev.memℓp_of_forall_le (a := a) fun k ↦ by
          rw [norm_mul, ← mul_assoc]
          exact (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)⟩
      map_add' := fun _ _ ↦ CircleSobolev.ext (funext fun _ ↦ mul_add _ _ _)
      map_smul' := fun _ _ ↦ CircleSobolev.ext (funext fun _ ↦ by
        simp only [CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring) }
    C fun a ↦ CircleSobolev.norm_le_of_forall_le fun k ↦ by
      change CircleSobolev.weight s₂ k * ‖f k * a.coeff k‖ ≤ _
      rw [norm_mul, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)

@[simp] private lemma coeff_fourierMulCLM {s₁ s₂ : ℝ} (f : ℤ → ℂ) (C : ℝ)
    (hC : ∀ k, CircleSobolev.weight s₂ k * ‖f k‖ ≤ C * CircleSobolev.weight s₁ k)
    (a : CircleSobolev s₁ ℂ) (k : ℤ) :
    (fourierMulCLM f C hC a).coeff k = f k * a.coeff k := by simp [fourierMulCLM]

private lemma weight_one_add_abs_mul_inv_sqrt_kssNode {pbar qbar : ℝ} (hp : 0 < pbar)
    (hq : 0 < qbar) (k : ℤ) :
    (1 + |(k : ℝ)|) * (Real.sqrt (kssNode pbar qbar k))⁻¹ ≤
      (Real.sqrt qbar)⁻¹ + (Real.sqrt pbar)⁻¹ := by
  have h1 : 1 * (Real.sqrt (kssNode pbar qbar k))⁻¹ ≤ (Real.sqrt qbar)⁻¹ := by
    rw [one_mul]; refine inv_anti₀ (Real.sqrt_pos.mpr hq) (Real.sqrt_le_sqrt ?_)
    rw [kssNode_def]; nlinarith [sq_nonneg (k : ℝ)]
  have h2 : |(k : ℝ)| * (Real.sqrt (kssNode pbar qbar k))⁻¹ ≤ (Real.sqrt pbar)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr (kssNode_pos hp.le hq k)),
      le_inv_mul_iff₀ (Real.sqrt_pos.mpr hp), ← Real.sqrt_sq (abs_nonneg (k : ℝ)),
      ← Real.sqrt_mul hp.le, sq_abs]
    refine Real.sqrt_le_sqrt ?_; rw [kssNode_def]; linarith
  linarith

private lemma sqrt_kssNode_le {pbar qbar : ℝ} (hp : 0 < pbar) (hq : 0 < qbar) (k : ℤ) :
    Real.sqrt (kssNode pbar qbar k) ≤ (Real.sqrt pbar + Real.sqrt qbar) * (1 + |(k : ℝ)|) := by
  have hsq : kssNode pbar qbar k ≤ (Real.sqrt pbar * |(k : ℝ)| + Real.sqrt qbar) ^ 2 := by
    rw [kssNode_def, add_sq, mul_pow, Real.sq_sqrt hp.le, sq_abs, Real.sq_sqrt hq.le]
    nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg pbar) (abs_nonneg (k : ℝ)))
      (Real.sqrt_nonneg qbar)]
  calc Real.sqrt (kssNode pbar qbar k)
      ≤ Real.sqrt ((Real.sqrt pbar * |(k : ℝ)| + Real.sqrt qbar) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt pbar * |(k : ℝ)| + Real.sqrt qbar := Real.sqrt_sq (by positivity)
    _ ≤ (Real.sqrt pbar + Real.sqrt qbar) * (1 + |(k : ℝ)|) := by
        nlinarith [Real.sqrt_nonneg pbar, Real.sqrt_nonneg qbar, abs_nonneg (k : ℝ)]

private lemma weight_mul_kssFun12_le {pbar qbar : ℝ} (hp : 0 < pbar) (hq : 0 < qbar)
    (m t : ℝ) (k : ℤ) :
    CircleSobolev.weight (m + 1) k * |kssFun12 t (kssNode pbar qbar k)| ≤
      ((Real.sqrt qbar)⁻¹ + (Real.sqrt pbar)⁻¹) * CircleSobolev.weight m k := by
  rw [CircleSobolev.weight_add, CircleSobolev.weight_def 1, Real.rpow_one, mul_assoc]
  have h1 := (mul_le_mul_of_nonneg_left (abs_kssFun12_le_inv_sqrt (dt := t)
    (kssNode_pos hp.le hq k)) (by positivity : 0 ≤ 1 + |(k : ℝ)|)).trans
    (weight_one_add_abs_mul_inv_sqrt_kssNode hp hq k)
  exact (mul_le_mul_of_nonneg_left h1 (CircleSobolev.weight_nonneg _ _)).trans_eq (mul_comm _ _)

private lemma weight_mul_kssFun21_le {pbar qbar : ℝ} (hp : 0 < pbar) (hq : 0 < qbar)
    (m t : ℝ) (k : ℤ) :
    CircleSobolev.weight m k * |kssFun21 t (kssNode pbar qbar k)| ≤
      (Real.sqrt pbar + Real.sqrt qbar) * CircleSobolev.weight (m + 1) k := by
  rw [CircleSobolev.weight_add m 1, CircleSobolev.weight_def 1, Real.rpow_one]
  have h1 := (abs_kssFun21_le_sqrt' (dt := t) (kssNode_pos hp.le hq k).le).trans
    (sqrt_kssNode_le hp hq k)
  exact (mul_le_mul_of_nonneg_left h1 (CircleSobolev.weight_nonneg _ _)).trans_eq (by ring)

/-- Uniform operator-norm bound constant for `freeWaveGroup`. -/
def freeWaveGroupBound (pbar qbar : ℝ) : ℝ :=
  max (1 + (Real.sqrt qbar)⁻¹ + (Real.sqrt pbar)⁻¹) (Real.sqrt pbar + Real.sqrt qbar + 1)

lemma freeWaveGroupBound_nonneg (pbar qbar : ℝ) : 0 ≤ freeWaveGroupBound pbar qbar := by
  rw [freeWaveGroupBound]; positivity

/-- Continuous constant-coefficient free wave group $U_0(t)$ on `WaveState m`. -/
def freeWaveGroup (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar) (m t : ℝ) :
    WaveState m →L[ℂ] WaveState m :=
  let U₁₁ := fourierMulCLM (s₁ := m + 1) (s₂ := m + 1)
    (fun k ↦ (kssFun11 t (kssNode pbar qbar k) : ℂ)) 1 fun k ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact mul_le_of_le_one_right (CircleSobolev.weight_nonneg _ _)
        (abs_kssFun11_le_one' (kssNode_pos hp.le hq k).le)
  let U₁₂ := fourierMulCLM (s₁ := m) (s₂ := m + 1)
    (fun k ↦ (kssFun12 t (kssNode pbar qbar k) : ℂ)) ((Real.sqrt qbar)⁻¹ + (Real.sqrt pbar)⁻¹)
    fun k ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact weight_mul_kssFun12_le hp hq m t k
  let U₂₁ := fourierMulCLM (s₁ := m + 1) (s₂ := m)
    (fun k ↦ (kssFun21 t (kssNode pbar qbar k) : ℂ)) (Real.sqrt pbar + Real.sqrt qbar)
    fun k ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact weight_mul_kssFun21_le hp hq m t k
  let U₂₂ := fourierMulCLM (s₁ := m) (s₂ := m)
    (fun k ↦ (kssFun22 t (kssNode pbar qbar k) : ℂ)) 1 fun k ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, one_mul, kssFun22_def]
      exact mul_le_of_le_one_right (CircleSobolev.weight_nonneg _ _)
        (abs_kssFun11_le_one' (kssNode_pos hp.le hq k).le)
  (U₁₁.comp (ContinuousLinearMap.fst ℂ _ _) + U₁₂.comp (ContinuousLinearMap.snd ℂ _ _)).prod
    (U₂₁.comp (ContinuousLinearMap.fst ℂ _ _) + U₂₂.comp (ContinuousLinearMap.snd ℂ _ _))

@[simp] lemma coeff_freeWaveGroup_fst (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar)
    (m t : ℝ) (w : WaveState m) (k : ℤ) :
    ((freeWaveGroup pbar qbar hp hq m t w).1).coeff k =
      (kssFun11 t (kssNode pbar qbar k) : ℂ) * w.1.coeff k +
        (kssFun12 t (kssNode pbar qbar k) : ℂ) * w.2.coeff k := by simp [freeWaveGroup]

@[simp] lemma coeff_freeWaveGroup_snd (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar)
    (m t : ℝ) (w : WaveState m) (k : ℤ) :
    ((freeWaveGroup pbar qbar hp hq m t w).2).coeff k =
      (kssFun21 t (kssNode pbar qbar k) : ℂ) * w.1.coeff k +
        (kssFun22 t (kssNode pbar qbar k) : ℂ) * w.2.coeff k := by simp [freeWaveGroup]

@[simp] lemma freeWaveGroup_zero_apply (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar)
    (m : ℝ) (w : WaveState m) : freeWaveGroup pbar qbar hp hq m 0 w = w := by
  ext k <;> simp [kssFun21_def, kssFun22_def, (kssNode_pos hp.le hq k).le]

lemma freeWaveGroup_zero (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar) (m : ℝ) :
    freeWaveGroup pbar qbar hp hq m 0 = ContinuousLinearMap.id ℂ (WaveState m) :=
  ContinuousLinearMap.ext (freeWaveGroup_zero_apply pbar qbar hp hq m)

lemma freeWaveGroup_add_apply (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar)
    (m s t : ℝ) (w : WaveState m) :
    freeWaveGroup pbar qbar hp hq m (s + t) w =
      freeWaveGroup pbar qbar hp hq m s (freeWaveGroup pbar qbar hp hq m t w) := by
  ext k <;> simp only [coeff_freeWaveGroup_fst, coeff_freeWaveGroup_snd]
  · rw [kssFun_add_11 (kssNode_pos hp.le hq k), kssFun_add_12 (kssNode_pos hp.le hq k)]
    push_cast; ring
  · rw [kssFun_add_21 (kssNode_pos hp.le hq k), kssFun_add_22 (kssNode_pos hp.le hq k)]
    push_cast; ring

lemma freeWaveGroup_add (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar) (m s t : ℝ) :
    freeWaveGroup pbar qbar hp hq m (s + t) =
      (freeWaveGroup pbar qbar hp hq m s).comp (freeWaveGroup pbar qbar hp hq m t) :=
  ContinuousLinearMap.ext (freeWaveGroup_add_apply pbar qbar hp hq m s t)

private lemma norm_circleSobolev_coeff_mul_add_le {s s₁ s₂ : ℝ} (u : CircleSobolev s₁ ℂ)
    (v : CircleSobolev s₂ ℂ) (y : CircleSobolev s ℂ) {f g : ℤ → ℝ} {C₁ C₂ : ℝ}
    (hy : ∀ k, y.coeff k = (f k : ℂ) * u.coeff k + (g k : ℂ) * v.coeff k)
    (hf : ∀ k, CircleSobolev.weight s k * |f k| ≤ C₁ * CircleSobolev.weight s₁ k)
    (hg : ∀ k, CircleSobolev.weight s k * |g k| ≤ C₂ * CircleSobolev.weight s₂ k) :
    ‖y‖ ≤ C₁ * ‖u‖ + C₂ * ‖v‖ := by
  let u' := fourierMulCLM (fun k ↦ (f k : ℂ)) C₁ (fun k ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hf k) u
  let v' := fourierMulCLM (fun k ↦ (g k : ℂ)) C₂ (fun k ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hg k) v
  have hu' : ‖u'‖ ≤ C₁ * ‖u‖ := CircleSobolev.norm_le_of_forall_le fun k ↦ by
    change CircleSobolev.weight s k * ‖(f k : ℂ) * u.coeff k‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hf k) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hv' : ‖v'‖ ≤ C₂ * ‖v‖ := CircleSobolev.norm_le_of_forall_le fun k ↦ by
    change CircleSobolev.weight s k * ‖(g k : ℂ) * v.coeff k‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hg k) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  rw [show y = u' + v' from CircleSobolev.ext (funext fun k ↦ by simp [u', v', hy k])]
  exact (norm_add_le u' v').trans (add_le_add hu' hv')

lemma opNorm_freeWaveGroup_le_bound (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar)
    (m t : ℝ) : ‖freeWaveGroup pbar qbar hp hq m t‖ ≤ freeWaveGroupBound pbar qbar := by
  refine ContinuousLinearMap.opNorm_le_bound _ (freeWaveGroupBound_nonneg pbar qbar) fun w ↦ ?_
  have h1 := norm_circleSobolev_coeff_mul_add_le (C₁ := 1)
    (C₂ := (Real.sqrt qbar)⁻¹ + (Real.sqrt pbar)⁻¹) w.1 w.2 _
    (coeff_freeWaveGroup_fst pbar qbar hp hq m t w)
    (fun k ↦ by
      rw [one_mul]; exact mul_le_of_le_one_right (CircleSobolev.weight_nonneg _ _)
        (abs_kssFun11_le_one' (kssNode_pos hp.le hq k).le))
    (weight_mul_kssFun12_le hp hq m t)
  have h2 := norm_circleSobolev_coeff_mul_add_le (C₁ := Real.sqrt pbar + Real.sqrt qbar) (C₂ := 1)
    w.1 w.2 _ (coeff_freeWaveGroup_snd pbar qbar hp hq m t w)
    (weight_mul_kssFun21_le hp hq m t)
    (fun k ↦ by
      rw [one_mul, kssFun22_def]; exact mul_le_of_le_one_right (CircleSobolev.weight_nonneg _ _)
        (abs_kssFun11_le_one' (kssNode_pos hp.le hq k).le))
  refine max_le ?_ ?_
  · calc ‖(freeWaveGroup pbar qbar hp hq m t w).1‖
        ≤ 1 * ‖w‖ + ((Real.sqrt qbar)⁻¹ + (Real.sqrt pbar)⁻¹) * ‖w‖ :=
          h1.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_one)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
      _ ≤ freeWaveGroupBound pbar qbar * ‖w‖ := by
          rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
          rw [← add_assoc]; exact le_max_left _ _
  · calc ‖(freeWaveGroup pbar qbar hp hq m t w).2‖
        ≤ (Real.sqrt pbar + Real.sqrt qbar) * ‖w‖ + 1 * ‖w‖ :=
          h2.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_one))
      _ ≤ freeWaveGroupBound pbar qbar * ‖w‖ := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w)

/-- Uniform operator norm bound for `freeWaveGroup`. -/
lemma opNorm_freeWaveGroup_le (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖freeWaveGroup pbar qbar hp hq m t‖ ≤ C :=
  ⟨freeWaveGroupBound pbar qbar, freeWaveGroupBound_nonneg pbar qbar,
    fun t ↦ opNorm_freeWaveGroup_le_bound pbar qbar hp hq m t⟩

private lemma norm_freeWaveGroup_apply_le (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar)
    (m t : ℝ) (w : WaveState m) :
    ‖freeWaveGroup pbar qbar hp hq m t w‖ ≤ freeWaveGroupBound pbar qbar * ‖w‖ :=
  ((freeWaveGroup _ _ hp hq m t).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (opNorm_freeWaveGroup_le_bound _ _ hp hq m t) (norm_nonneg w))

/-- Exact continuous $C$-isometry of `freeWaveGroup` on `WaveState 0`. -/
lemma cContNorm_freeWaveGroup (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar) (t : ℝ)
    (w : WaveState 0) :
    cContNorm pbar qbar (freeWaveGroup pbar qbar hp hq 0 t w) = cContNorm pbar qbar w := by
  rw [cContNorm_def, cContNorm_def]; congr 1
  rw [cContNormSq_eq_tsum, cContNormSq_eq_tsum]; congr 1; refine tsum_congr fun k ↦ ?_
  set l := kssNode pbar qbar k; have hl : 0 < l := kssNode_pos hp.le hq k
  have hid : ∀ x y : ℝ, l * (kssFun11 t l * x + kssFun12 t l * y) ^ 2 +
      (kssFun21 t l * x + kssFun22 t l * y) ^ 2 = l * x ^ 2 + y ^ 2 := fun x y ↦ by
    rw [kssFun11_of_nonneg hl.le, kssFun12_of_pos hl, kssFun21_of_nonneg hl.le, kssFun22_def,
      kssFun11_of_nonneg hl.le]
    set s := Real.sqrt l; have hs : s ^ 2 = l := Real.sq_sqrt hl.le
    have hne : s ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
    calc l * (Real.cos (s * t) * x + Real.sin (s * t) / s * y) ^ 2 +
          (-(s * Real.sin (s * t)) * x + Real.cos (s * t) * y) ^ 2
        = (s ^ 2 * x ^ 2 + y ^ 2) * (Real.sin (s * t) ^ 2 + Real.cos (s * t) ^ 2) := by
          rw [← hs]; field_simp [hne]; ring
      _ = l * x ^ 2 + y ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one, hs]
  simp only [coeff_freeWaveGroup_fst, coeff_freeWaveGroup_snd, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linarith [hid (w.1.coeff k).re (w.2.coeff k).re, hid (w.1.coeff k).im (w.2.coeff k).im]

lemma stateInclusion_freeWaveGroup {pbar qbar : ℝ} (hp : 0 < pbar) (hq : 0 < qbar)
    {r s : ℝ} (hrs : r ≤ s) (t : ℝ) (w : WaveState s) :
    stateInclusion hrs (freeWaveGroup pbar qbar hp hq s t w) =
      freeWaveGroup pbar qbar hp hq r t (stateInclusion hrs w) := by ext k <;> simp

lemma toEnergyState_freeWaveGroup {pbar qbar : ℝ} (hp : 0 < pbar) (hq : 0 < qbar)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (w : WaveState m) :
    toEnergyState hm (freeWaveGroup pbar qbar hp hq m t w) =
      freeWaveGroup pbar qbar hp hq 0 t (toEnergyState hm w) := by
  rw [toEnergyState_eq_stateInclusion, toEnergyState_eq_stateInclusion,
    stateInclusion_freeWaveGroup]

private lemma tendsto_circleSobolev_two {s s₁ s₂ : ℝ} {α : Type*} {l : Filter α}
    (u : CircleSobolev s₁ ℂ) (v : CircleSobolev s₂ ℂ)
    (g : α → CircleSobolev s ℂ) (L : CircleSobolev s ℂ)
    (a b : α → ℤ → ℝ) (C₁ C₂ : ℝ)
    (hcoeff : ∀ k, Tendsto (fun x ↦ (g x).coeff k) l (𝓝 (L.coeff k)))
    (hdiff : ∀ x k, (g x).coeff k - L.coeff k =
      (a x k : ℂ) * u.coeff k + (b x k : ℂ) * v.coeff k)
    (ha : ∀ x k, CircleSobolev.weight s k * |a x k| ≤ C₁ * CircleSobolev.weight s₁ k)
    (hb : ∀ x k, CircleSobolev.weight s k * |b x k| ≤ C₂ * CircleSobolev.weight s₂ k) :
    Tendsto g l (𝓝 L) := by
  refine CircleSobolev.tendsto_of_tendsto_coeff (bound := fun k ↦
      2 * (C₁ ^ 2 * (CircleSobolev.weight s₁ k * ‖u.coeff k‖) ^ 2 +
        C₂ ^ 2 * (CircleSobolev.weight s₂ k * ‖v.coeff k‖) ^ 2)) ?_ hcoeff
    (Eventually.of_forall fun x k ↦ ?_)
  · exact (((CircleSobolev.hasSum_sq_weight_mul_norm_coeff u).summable.mul_left
      (C₁ ^ 2)).add
      ((CircleSobolev.hasSum_sq_weight_mul_norm_coeff v).summable.mul_left (C₂ ^ 2))).mul_left 2
  · have hw : CircleSobolev.weight s k * ‖(g x).coeff k - L.coeff k‖ ≤
        C₁ * (CircleSobolev.weight s₁ k * ‖u.coeff k‖) +
          C₂ * (CircleSobolev.weight s₂ k * ‖v.coeff k‖) := by
      rw [hdiff x k]
      calc CircleSobolev.weight s k * ‖(a x k : ℂ) * u.coeff k + (b x k : ℂ) * v.coeff k‖
          ≤ CircleSobolev.weight s k * (‖(a x k : ℂ) * u.coeff k‖ + ‖(b x k : ℂ) * v.coeff k‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (CircleSobolev.weight_nonneg _ _)
        _ = (CircleSobolev.weight s k * |a x k|) * ‖u.coeff k‖ +
              (CircleSobolev.weight s k * |b x k|) * ‖v.coeff k‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]; ring
        _ ≤ (C₁ * CircleSobolev.weight s₁ k) * ‖u.coeff k‖ +
              (C₂ * CircleSobolev.weight s₂ k) * ‖v.coeff k‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (ha x k) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hb x k) (norm_nonneg _))
        _ = _ := by ring
    have hnn := mul_nonneg (CircleSobolev.weight_nonneg s k)
      (norm_nonneg ((g x).coeff k - L.coeff k))
    nlinarith [sq_nonneg (C₁ * (CircleSobolev.weight s₁ k * ‖u.coeff k‖) -
      C₂ * (CircleSobolev.weight s₂ k * ‖v.coeff k‖))]

/-- Strong continuity of `t ↦ freeWaveGroup ... t w` in `WaveState m`. -/
lemma continuous_freeWaveGroup_apply (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar)
    (m : ℝ) (w : WaveState m) :
    Continuous (fun t : ℝ ↦ freeWaveGroup pbar qbar hp hq m t w) := by
  rw [continuous_iff_continuousAt]; intro t₀
  set C₁₂ := (Real.sqrt qbar)⁻¹ + (Real.sqrt pbar)⁻¹
  set C₂₁ := Real.sqrt pbar + Real.sqrt qbar
  have h1 : Tendsto (fun t ↦ (freeWaveGroup pbar qbar hp hq m t w).1) (𝓝 t₀)
      (𝓝 (freeWaveGroup pbar qbar hp hq m t₀ w).1) :=
    tendsto_circleSobolev_two w.1 w.2 _ _
      (fun t k ↦ kssFun11 t (kssNode pbar qbar k) - kssFun11 t₀ (kssNode pbar qbar k))
      (fun t k ↦ kssFun12 t (kssNode pbar qbar k) - kssFun12 t₀ (kssNode pbar qbar k))
      2 (2 * C₁₂)
      (fun k ↦ ((Complex.continuous_ofReal.continuousAt.comp
          (hasDerivAt_kssFun11' (kssNode_pos hp.le hq k).le t₀).continuousAt).mul_const
          (w.1.coeff k)).add ((Complex.continuous_ofReal.continuousAt.comp
          (hasDerivAt_kssFun12' (kssNode_pos hp.le hq k).le t₀).continuousAt).mul_const
          (w.2.coeff k)))
      (fun t k ↦ by simp only [coeff_freeWaveGroup_fst]; push_cast; ring)
      (fun t k ↦ (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
        (abs_kssFun11_le_one' (kssNode_pos hp.le hq k).le)
        (abs_kssFun11_le_one' (kssNode_pos hp.le hq k).le)))
        (CircleSobolev.weight_nonneg _ _)).trans_eq (by ring))
      (fun t k ↦ (mul_le_mul_of_nonneg_left (abs_sub _ _)
        (CircleSobolev.weight_nonneg _ _)).trans (by
          rw [mul_add]; linarith [weight_mul_kssFun12_le hp hq m t k,
            weight_mul_kssFun12_le hp hq m t₀ k]))
  have h2 : Tendsto (fun t ↦ (freeWaveGroup pbar qbar hp hq m t w).2) (𝓝 t₀)
      (𝓝 (freeWaveGroup pbar qbar hp hq m t₀ w).2) :=
    tendsto_circleSobolev_two w.1 w.2 _ _
      (fun t k ↦ kssFun21 t (kssNode pbar qbar k) - kssFun21 t₀ (kssNode pbar qbar k))
      (fun t k ↦ kssFun22 t (kssNode pbar qbar k) - kssFun22 t₀ (kssNode pbar qbar k))
      (2 * C₂₁) 2
      (fun k ↦ ((Complex.continuous_ofReal.continuousAt.comp
          (hasDerivAt_kssFun21' (kssNode_pos hp.le hq k).le t₀).continuousAt).mul_const
          (w.1.coeff k)).add ((Complex.continuous_ofReal.continuousAt.comp
          (hasDerivAt_kssFun22' (kssNode_pos hp.le hq k).le t₀).continuousAt).mul_const
          (w.2.coeff k)))
      (fun t k ↦ by simp only [coeff_freeWaveGroup_snd]; push_cast; ring)
      (fun t k ↦ (mul_le_mul_of_nonneg_left (abs_sub _ _)
        (CircleSobolev.weight_nonneg _ _)).trans (by
          rw [mul_add]; linarith [weight_mul_kssFun21_le hp hq m t k,
            weight_mul_kssFun21_le hp hq m t₀ k]))
      (fun t k ↦ by
        have hsub : |kssFun22 t (kssNode pbar qbar k) -
            kssFun22 t₀ (kssNode pbar qbar k)| ≤ 2 := by
          rw [kssFun22_def, kssFun22_def]
          linarith [abs_sub (kssFun11 t (kssNode pbar qbar k))
              (kssFun11 t₀ (kssNode pbar qbar k)),
            abs_kssFun11_le_one' (dt := t) (kssNode_pos hp.le hq k).le,
            abs_kssFun11_le_one' (dt := t₀) (kssNode_pos hp.le hq k).le]
        exact (mul_le_mul_of_nonneg_left hsub (CircleSobolev.weight_nonneg _ _)).trans_eq
          (by ring))
  exact h1.prodMk_nhds h2

/-- Free first-order wave generator $\tilde{L}_0(u, v) = (v, \bar{p}\partial_{xx}u - \bar{q}u)$
from `WaveState (m + 1)` to `WaveState m`. -/
def freeWaveGen (pbar qbar m : ℝ) : WaveState (m + 1) →L[ℂ] WaveState m :=
  (ContinuousLinearMap.snd ℂ _ _).prod
    ((pbar : ℂ) • ((CircleSobolev.derivative (2 * π) le_rfl).comp
        (CircleSobolev.derivative (2 * π) le_rfl)).comp (ContinuousLinearMap.fst ℂ _ _) -
     (qbar : ℂ) • (CircleSobolev.inclusion (by linarith : m ≤ m + 1 + 1)).comp
       (ContinuousLinearMap.fst ℂ _ _))

@[simp] lemma freeWaveGen_fst (pbar qbar m : ℝ) (w : WaveState (m + 1)) :
    (freeWaveGen pbar qbar m w).1 = w.2 := by simp [freeWaveGen]

@[simp] lemma freeWaveGen_snd (pbar qbar m : ℝ) (w : WaveState (m + 1)) :
    (freeWaveGen pbar qbar m w).2 =
      (pbar : ℂ) • CircleSobolev.derivative (2 * π) le_rfl
          (CircleSobolev.derivative (2 * π) le_rfl w.1) -
        (qbar : ℂ) • CircleSobolev.inclusion (by linarith) w.1 := by simp [freeWaveGen]

private lemma coeff_freeWaveGen_snd (pbar qbar m : ℝ) (w : WaveState (m + 1)) (k : ℤ) :
    ((freeWaveGen pbar qbar m w).2).coeff k = -(kssNode pbar qbar k : ℂ) * w.1.coeff k := by
  rw [freeWaveGen_snd, CircleSobolev.coeff_sub, Pi.sub_apply, CircleSobolev.coeff_smul,
    CircleSobolev.coeff_smul, Pi.smul_apply, Pi.smul_apply, CircleSobolev.coeff_derivative,
    CircleSobolev.coeff_derivative, CircleSobolev.coeff_inclusion]
  simp only [smul_eq_mul, kssNode_def]; push_cast
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [show 2 * (π : ℂ) * Complex.I * (k : ℂ) / (2 * (π : ℂ)) = Complex.I * (k : ℂ) by
    field_simp [hpi]]
  rw [show Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * w.1.coeff k) =
      Complex.I ^ 2 * (k : ℂ) ^ 2 * w.1.coeff k by ring, Complex.I_sq]; ring

private lemma hmvt_abs {f f' : ℝ → ℝ} {B : ℝ} (t h : ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hB : ∀ x, |f' x| ≤ B) : |h⁻¹ * (f (t + h) - f t) - f' t| ≤ 2 * B := by
  have hlip : |f (t + h) - f t| ≤ B * |h| := by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (x := t) (y := t + h) (fun x _ ↦ (hf x).hasDerivWithinAt)
      (fun x _ ↦ by simpa [Real.norm_eq_abs] using hB x) trivial trivial
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [_root_.inv_zero, zero_mul, zero_sub, abs_neg]; linarith [hB t, abs_nonneg (f' t)]
  · calc |h⁻¹ * (f (t + h) - f t) - f' t|
        ≤ |h⁻¹| * |f (t + h) - f t| + |f' t| := (abs_sub _ _).trans_eq (by rw [abs_mul])
      _ ≤ |h⁻¹| * (B * |h|) + B :=
          add_le_add (mul_le_mul_of_nonneg_left hlip (abs_nonneg _)) (hB t)
      _ = 2 * B := by rw [abs_inv, mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hh)]; ring

private lemma tendsto_ofReal_slope_add {f₁ f₂ : ℝ → ℝ} {f₁' f₂' t : ℝ} {c₁ c₂ : ℂ}
    (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) :
    Tendsto (fun h : ℝ ↦ ((h⁻¹ * (f₁ (t + h) - f₁ t) : ℝ) : ℂ) * c₁ +
        ((h⁻¹ * (f₂ (t + h) - f₂ t) : ℝ) : ℂ) * c₂)
      (𝓝[≠] 0) (𝓝 ((f₁' : ℂ) * c₁ + (f₂' : ℂ) * c₂)) :=
  (((Complex.continuous_ofReal.continuousAt.tendsto.comp h₁.tendsto_slope_zero).mul_const
    c₁).add ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    h₂.tendsto_slope_zero).mul_const c₂)).congr fun h ↦ by simp [smul_eq_mul]

/-- Strong time derivative of `freeWaveGroup` in `WaveState m` for data in `WaveState (m + 1)`. -/
lemma hasDerivAt_freeWaveGroup (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar) (m : ℝ)
    (w : WaveState (m + 1)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ stateInclusion (by linarith : m ≤ m + 1)
        (freeWaveGroup pbar qbar hp hq (m + 1) s w))
      (freeWaveGen pbar qbar m (freeWaveGroup pbar qbar hp hq (m + 1) t w)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set g : ℝ → WaveState m := fun s ↦
    stateInclusion (by linarith : m ≤ m + 1) (freeWaveGroup pbar qbar hp hq (m + 1) s w)
  set g' : WaveState m := freeWaveGen pbar qbar m (freeWaveGroup pbar qbar hp hq (m + 1) t w)
  set C₁ := Real.sqrt pbar + Real.sqrt qbar; set C₂ := pbar + qbar
  have h1 : Tendsto (fun h : ℝ ↦ (h⁻¹ • (g (t + h) - g t)).1) (𝓝[≠] 0) (𝓝 g'.1) :=
    tendsto_circleSobolev_two w.1 w.2 _ _
      (fun h k ↦ h⁻¹ * (kssFun11 (t + h) (kssNode pbar qbar k) - kssFun11 t (kssNode pbar qbar k))
        - kssFun21 t (kssNode pbar qbar k))
      (fun h k ↦ h⁻¹ * (kssFun12 (t + h) (kssNode pbar qbar k) - kssFun12 t (kssNode pbar qbar k))
        - kssFun22 t (kssNode pbar qbar k))
      (2 * C₁) 2
      (fun k ↦ by
        have hl := (kssNode_pos hp.le hq k).le
        have hlim := tendsto_ofReal_slope_add (c₁ := w.1.coeff k) (c₂ := w.2.coeff k)
          (hasDerivAt_kssFun11' hl t) (hasDerivAt_kssFun12' hl t)
        refine hlim.congr' (Eventually.of_forall fun h ↦ ?_) |>.trans_eq (by
          dsimp only [g']; simp [kssFun22_def])
        dsimp only [g]; simp [CircleSobolev.coeff_real_smul, real_smul]; ring)
      (fun h k ↦ by dsimp only [g, g']; simp [CircleSobolev.coeff_real_smul, real_smul]; ring)
      (fun h k ↦ by
        have hl := (kssNode_pos hp.le hq k).le
        rw [CircleSobolev.weight_add (m + 1) 1, CircleSobolev.weight_def 1, Real.rpow_one]
        have hbd := (hmvt_abs t h (hasDerivAt_kssFun11' hl)
          (fun _ ↦ abs_kssFun21_le_sqrt' hl)).trans
          (mul_le_mul_of_nonneg_left (sqrt_kssNode_le hp hq k) two_pos.le)
        exact (mul_le_mul_of_nonneg_left hbd (CircleSobolev.weight_nonneg _ _)).trans_eq
          (by dsimp only [C₁]; ring))
      (fun h k ↦ by
        have hl := (kssNode_pos hp.le hq k).le
        have hbd : |h⁻¹ * (kssFun12 (t + h) (kssNode pbar qbar k) -
            kssFun12 t (kssNode pbar qbar k)) - kssFun22 t (kssNode pbar qbar k)| ≤ 2 := by
          rw [kssFun22_def]
          exact (hmvt_abs t h (hasDerivAt_kssFun12' hl)
            (fun _ ↦ abs_kssFun11_le_one' hl)).trans_eq (mul_one 2)
        exact (mul_le_mul_of_nonneg_left hbd (CircleSobolev.weight_nonneg _ _)).trans_eq
          (by ring))
  have h2 : Tendsto (fun h : ℝ ↦ (h⁻¹ • (g (t + h) - g t)).2) (𝓝[≠] 0) (𝓝 g'.2) :=
    tendsto_circleSobolev_two w.1 w.2 _ _
      (fun h k ↦ h⁻¹ * (kssFun21 (t + h) (kssNode pbar qbar k) - kssFun21 t (kssNode pbar qbar k))
        - (-kssNode pbar qbar k * kssFun11 t (kssNode pbar qbar k)))
      (fun h k ↦ h⁻¹ * (kssFun22 (t + h) (kssNode pbar qbar k) - kssFun22 t (kssNode pbar qbar k))
        - kssFun21 t (kssNode pbar qbar k))
      (2 * C₂) (2 * C₁)
      (fun k ↦ by
        have hl := (kssNode_pos hp.le hq k).le
        have hlim := tendsto_ofReal_slope_add (c₁ := w.1.coeff k) (c₂ := w.2.coeff k)
          (hasDerivAt_kssFun21' hl t) (hasDerivAt_kssFun22' hl t)
        refine hlim.congr' (Eventually.of_forall fun h ↦ ?_) |>.trans_eq (by
          congr 1; dsimp only [g']
          rw [coeff_freeWaveGen_snd, coeff_freeWaveGroup_fst, kssFun21_def]
          push_cast; ring)
        dsimp only [g]; simp [CircleSobolev.coeff_real_smul, real_smul]; ring)
      (fun h k ↦ by
        dsimp only [g, g']; rw [coeff_freeWaveGen_snd, coeff_freeWaveGroup_fst]
        simp [kssFun21_def, CircleSobolev.coeff_real_smul, real_smul]; ring)
      (fun h k ↦ by
        have hl := (kssNode_pos hp.le hq k).le
        rw [CircleSobolev.weight_add (m + 1) 1, CircleSobolev.weight_add m 1,
          CircleSobolev.weight_def 1, Real.rpow_one]
        have hknode : kssNode pbar qbar k ≤ C₂ * (1 + |(k : ℝ)|) ^ 2 := by
          rw [kssNode_def]; nlinarith [sq_abs (k : ℝ), abs_nonneg (k : ℝ)]
        have hbd := (hmvt_abs t h (hasDerivAt_kssFun21' hl) fun s ↦ by
          rw [abs_mul, abs_neg, abs_of_nonneg hl]
          exact mul_le_of_le_one_right hl (abs_kssFun11_le_one' hl)).trans
            (mul_le_mul_of_nonneg_left hknode two_pos.le)
        exact (mul_le_mul_of_nonneg_left hbd (CircleSobolev.weight_nonneg _ _)).trans_eq
          (by dsimp only [C₂]; ring))
      (fun h k ↦ by
        have hl := (kssNode_pos hp.le hq k).le
        rw [CircleSobolev.weight_add m 1, CircleSobolev.weight_def 1, Real.rpow_one]
        have hbd := (hmvt_abs t h (hasDerivAt_kssFun22' hl)
          (fun _ ↦ abs_kssFun21_le_sqrt' hl)).trans
          (mul_le_mul_of_nonneg_left (sqrt_kssNode_le hp hq k) two_pos.le)
        exact (mul_le_mul_of_nonneg_left hbd (CircleSobolev.weight_nonneg _ _)).trans_eq
          (by dsimp only [C₁]; ring))
  simpa only [zero_add] using h1.prodMk_nhds h2

end FreeWaveGroup

/-! ### 2. Full Continuous Wave Group `waveGroup` on `WaveState m` -/

section FullWaveGroup

/-- Fluctuation multiplication operator $(u, v) \mapsto (0, -\tilde{q} u)$ on `WaveState m`. -/
def fluctMulWaveOp (q : AddCircle (2 * π) → ℝ) (m : ℝ) : WaveState m →L[ℂ] WaveState m :=
  (0 : WaveState m →L[ℂ] CircleSobolev (m + 1) ℂ).prod
    (-(CircleSobolev.mulFourierSeries
        (fourierCoeff fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ))).comp
      ((CircleSobolev.inclusion (by linarith : m ≤ m + 1)).comp (ContinuousLinearMap.fst ℂ _ _)))

lemma fluctMulWaveOp_def (q : AddCircle (2 * π) → ℝ) (m : ℝ) :
    fluctMulWaveOp q m = (0 : WaveState m →L[ℂ] CircleSobolev (m + 1) ℂ).prod
      (-(CircleSobolev.mulFourierSeries
          (fourierCoeff fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ))).comp
        ((CircleSobolev.inclusion (by linarith : m ≤ m + 1)).comp
          (ContinuousLinearMap.fst ℂ _ _))) := by rfl

@[simp] lemma fluctMulWaveOp_fst (q : AddCircle (2 * π) → ℝ) (m : ℝ) (w : WaveState m) :
    (fluctMulWaveOp q m w).1 = 0 := by simp [fluctMulWaveOp]

@[simp] lemma fluctMulWaveOp_snd (q : AddCircle (2 * π) → ℝ) (m : ℝ) (w : WaveState m) :
    (fluctMulWaveOp q m w).2 =
      -(CircleSobolev.mulFourierSeries
          (fourierCoeff fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ))
          (CircleSobolev.inclusion (by linarith : m ≤ m + 1) w.1)) := by simp [fluctMulWaveOp]

lemma stateInclusion_fluctMulWaveOp {q : AddCircle (2 * π) → ℝ}
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    {r s : ℝ} (hrs : r ≤ s) (w : WaveState s) :
    stateInclusion hrs (fluctMulWaveOp q s w) = fluctMulWaveOp q r (stateInclusion hrs w) := by
  have hqt : ContDiff ℝ ∞ fun x : ℝ ↦ (fluctPart q (x : AddCircle (2 * π)) : ℂ) := by
    simpa [fluctPart_apply] using hq_cont.sub contDiff_const
  ext k
  · simp
  · have hqs := CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff
      (f := fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ)) hqt
    simp only [stateInclusion_snd, fluctMulWaveOp_snd, stateInclusion_fst, map_neg,
      CircleSobolev.inclusion_mulFourierSeries hrs (hqs _) (hqs _),
      CircleSobolev.inclusion_inclusion]

lemma norm_fluctMulWaveOp_zero_snd_le {q : AddCircle (2 * π) → ℝ}
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ)) (w : WaveState 0) :
    ‖(fluctMulWaveOp q 0 w).2‖ ≤ sSup (Set.range fun x ↦ |fluctPart q x|) *
      ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) w.1‖ := by
  have hqc : Continuous fun x : AddCircle (2 * π) ↦ (q x : ℂ) :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hq_cont.continuous
  let f : C(AddCircle (2 * π), ℂ) := ⟨fun x ↦ (fluctPart q x : ℂ),
    Complex.continuous_ofReal.comp ((Complex.continuous_re.comp hqc).sub continuous_const)⟩
  have hqt : ContDiff ℝ ∞ fun x : ℝ ↦ f x := by
    simpa [f, fluctPart_apply] using hq_cont.sub contDiff_const
  rw [fluctMulWaveOp_snd, norm_neg, show (fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ)) =
      ⇑f from rfl,
    CircleSobolev.mulFourierSeries_fourierCoeff_eq_multiplicationOperator (T := 2 * π) hqt]
  have hbound : ‖ContinuousMap.toLp ⊤ (AddCircle.haarAddCircle (T := 2 * π)) ℂ f‖ ≤
      sSup (Set.range fun x ↦ |fluctPart q x|) := by
    have hle := Lp.norm_le_of_ae_bound
      (f := ContinuousMap.toLp ⊤ (AddCircle.haarAddCircle (T := 2 * π)) ℂ f)
      (Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)) (by
        filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ)
          (AddCircle.haarAddCircle (T := 2 * π)) f] with x hx
        rw [hx, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs]
        exact le_csSup (isCompact_range (continuous_abs.comp
          ((Complex.continuous_re.comp hqc).sub continuous_const))).bddAbove ⟨x, rfl⟩)
    simpa using hle
  exact (CircleSobolev.norm_multiplicationOperator_apply_le _ _).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

/-- Full continuous first-order wave generator $\tilde{L}(u, v) = (v, \bar{p}\partial_{xx}u - qu)$
from `WaveState (m + 1)` to `WaveState m`. -/
def waveGen (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (m : ℝ) :
    WaveState (m + 1) →L[ℂ] WaveState m :=
  freeWaveGen pbar (meanCoeff q) m +
    (fluctMulWaveOp q m).comp (stateInclusion (by linarith : m ≤ m + 1))

lemma waveGen_eq_freeWaveGen_add (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (m : ℝ)
    (w : WaveState (m + 1)) :
    waveGen pbar q m w =
      freeWaveGen pbar (meanCoeff q) m w +
        fluctMulWaveOp q m (stateInclusion (by linarith : m ≤ m + 1) w) := by rfl

@[simp] lemma waveGen_fst (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (m : ℝ)
    (w : WaveState (m + 1)) : (waveGen pbar q m w).1 = w.2 := by
  simp [waveGen_eq_freeWaveGen_add]

lemma waveGen_snd (pbar : ℝ) {q : AddCircle (2 * π) → ℝ}
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    (m : ℝ) (w : WaveState (m + 1)) :
    (waveGen pbar q m w).2 =
      (pbar : ℂ) • CircleSobolev.derivative (2 * π) le_rfl
          (CircleSobolev.derivative (2 * π) le_rfl w.1) -
        CircleSobolev.mulFourierSeries (fourierCoeff fun x : AddCircle (2 * π) ↦ (q x : ℂ))
          (CircleSobolev.inclusion (by linarith : m ≤ m + 1 + 1) w.1) := by
  have hqc : Continuous fun x : AddCircle (2 * π) ↦ (q x : ℂ) :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hq_cont.continuous
  have hqt : ContDiff ℝ ∞ fun x : ℝ ↦ (fluctPart q (x : AddCircle (2 * π)) : ℂ) := by
    simpa [fluctPart_apply] using hq_cont.sub contDiff_const
  have h1 : (meanCoeff q : ℂ) • CircleSobolev.inclusion (by linarith : m ≤ m + 1 + 1) w.1 =
      CircleSobolev.mulFourierSeries
        (fourierCoeff fun _ : AddCircle (2 * π) ↦ (meanCoeff q : ℂ))
        (CircleSobolev.inclusion (by linarith : m ≤ m + 1 + 1) w.1) := by
    have hcoeff : (fourierCoeff fun _ : AddCircle (2 * π) ↦ (meanCoeff q : ℂ)) =
        Pi.single 0 (meanCoeff q : ℂ) := by
      ext n; rcases eq_or_ne n 0 with rfl | hn <;> simp [fourierCoeff_const, *]
    rw [hcoeff, CircleSobolev.mulFourierSeries_single]; simp
  have hadd_f : (fourierCoeff fun x : AddCircle (2 * π) ↦ (q x : ℂ)) =
      (fourierCoeff fun _ : AddCircle (2 * π) ↦ (meanCoeff q : ℂ)) +
      (fourierCoeff fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ)) := by
    ext n; rcases eq_or_ne n 0 with rfl | hn
    · have hint : Integrable (fun x : AddCircle (2 * π) ↦ q x) AddCircle.haarAddCircle :=
        (Complex.continuous_re.comp hqc).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [Pi.add_apply, fourierCoeff_fluctPart_zero q (Complex.continuous_re.comp hqc),
        add_zero, fourierCoeff_const]
      simpa using (ofReal_meanCoeff_eq_fourierCoeff_zero q hint).symm
    · rw [Pi.add_apply, fourierCoeff_fluctPart_of_ne_zero q (Complex.continuous_re.comp hqc) hn,
        fourierCoeff_const, Pi.single_eq_of_ne hn, zero_add]
  have hmul_add := CircleSobolev.mulFourierSeries_add (s := m) (E := ℂ)
    (CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff
      (f := fun _ : AddCircle (2 * π) ↦ (meanCoeff q : ℂ)) contDiff_const |m|)
    (CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff
      (f := fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ)) hqt |m|)
  rw [waveGen_eq_freeWaveGen_add, Prod.snd_add, freeWaveGen_snd, fluctMulWaveOp_snd,
    stateInclusion_fst, CircleSobolev.inclusion_inclusion, h1, hadd_f, hmul_add, add_apply]
  abel

private lemma continuous_duhamel_integrand (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m t : ℝ) (g : ℝ → WaveState m) (hg : Continuous g) :
    Continuous (fun s : ℝ ↦ freeWaveGroup pbar (meanCoeff q) hp hqbar m (t - s) (g s)) := by
  rw [continuous_iff_continuousAt]; intro s₀
  have h1 : Tendsto (fun s ↦
      freeWaveGroup pbar (meanCoeff q) hp hqbar m (t - s) (g s - g s₀)) (𝓝 s₀) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun s ↦ norm_freeWaveGroup_apply_le _ _ hp hqbar m _ _)
      (by simpa using (((hg.tendsto s₀).sub_const (g s₀)).norm.const_mul
        (freeWaveGroupBound pbar (meanCoeff q)))))
  have h2 : ContinuousAt (fun s : ℝ ↦ freeWaveGroup pbar (meanCoeff q) hp hqbar m (t - s) (g s₀))
      s₀ := ((continuous_freeWaveGroup_apply _ _ hp hqbar m (g s₀)).comp
      (continuous_const.sub continuous_id)).continuousAt
  simpa [ContinuousAt] using h1.add h2

private lemma duhamel_integrable {pbar : ℝ} {q : AddCircle (2 * π) → ℝ} (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) {m : ℝ} {g : ℝ → WaveState m} (hg : Continuous g) (t a b : ℝ) :
    IntervalIntegrable (fun s ↦ freeWaveGroup pbar (meanCoeff q) hp hqbar m (t - s) (g s))
      volume a b :=
  (continuous_duhamel_integrand pbar q hp hqbar m t g hg).intervalIntegrable a b

private lemma duhamel_shift_add {pbar : ℝ} {q : AddCircle (2 * π) → ℝ} (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) {m : ℝ} {g : ℝ → WaveState m} (hg : Continuous g) (t h : ℝ) :
    ∫ s in (0 : ℝ)..(t + h), freeWaveGroup pbar (meanCoeff q) hp hqbar m (t + h - s) (g s) =
      freeWaveGroup pbar (meanCoeff q) hp hqbar m h
        (∫ s in (0 : ℝ)..t, freeWaveGroup pbar (meanCoeff q) hp hqbar m (t - s) (g s)) +
      ∫ s in t..(t + h), freeWaveGroup pbar (meanCoeff q) hp hqbar m (t + h - s) (g s) := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (duhamel_integrable hp hqbar hg (t + h) 0 t)
    (duhamel_integrable hp hqbar hg (t + h) t (t + h))
  have hpull : ∫ s in (0 : ℝ)..t, freeWaveGroup pbar (meanCoeff q) hp hqbar m (t + h - s) (g s) =
      freeWaveGroup pbar (meanCoeff q) hp hqbar m h
        (∫ s in (0 : ℝ)..t, freeWaveGroup pbar (meanCoeff q) hp hqbar m (t - s) (g s)) := by
    rw [show (fun s ↦ freeWaveGroup pbar (meanCoeff q) hp hqbar m (t + h - s) (g s)) =
        fun s ↦ freeWaveGroup pbar (meanCoeff q) hp hqbar m h
          (freeWaveGroup pbar (meanCoeff q) hp hqbar m (t - s) (g s)) from
        funext fun s ↦ by rw [show t + h - s = h + (t - s) by ring, freeWaveGroup_add_apply],
      clm_integral_comp _ (duhamel_integrable hp hqbar hg t 0 t)]
  rw [← hadd, hpull]

private lemma duhamel_pull_neg {pbar : ℝ} {q : AddCircle (2 * π) → ℝ} (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) {m : ℝ} {g : ℝ → WaveState m} (hg : Continuous g) (u : ℝ) :
    freeWaveGroup pbar (meanCoeff q) hp hqbar m (-u)
        (∫ v in (0 : ℝ)..u, freeWaveGroup pbar (meanCoeff q) hp hqbar m (u - v) (g v)) =
      ∫ v in (0 : ℝ)..u, freeWaveGroup pbar (meanCoeff q) hp hqbar m (-v) (g v) := by
  rw [clm_integral_comp _ (duhamel_integrable hp hqbar hg u 0 u)]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [← freeWaveGroup_add_apply, show -u + (u - v) = -v by ring]

private lemma abs_sub_le_of_mem_uIcc {t h s : ℝ} (hs : s ∈ Set.uIcc t (t + h)) :
    |s - t| ≤ |h| := by
  rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr
    ⟨by linarith [neg_abs_le h, le_abs_self h], by linarith [neg_abs_le h, le_abs_self h]⟩

private lemma continuous_duhamel_integral (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m : ℝ) (g : ℝ → WaveState m) (hg : Continuous g) :
    Continuous (fun t : ℝ ↦
      ∫ s in (0 : ℝ)..t, freeWaveGroup pbar (meanCoeff q) hp hqbar m (t - s) (g s)) := by
  set U₀ := freeWaveGroup pbar (meanCoeff q) hp hqbar m
  set C₀ := freeWaveGroupBound pbar (meanCoeff q)
  have hC₀ : 0 ≤ C₀ := freeWaveGroupBound_nonneg pbar (meanCoeff q)
  rw [continuous_iff_continuousAt]; intro t; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨M_loc, hM0, hM_loc⟩ : ∃ M_loc, 0 ≤ M_loc ∧ ∀ s ∈ Set.Icc (t - 1) (t + 1),
      ‖g s‖ ≤ M_loc := by
    obtain ⟨y, hy⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by linarith : t - 1 ≤ t + 1)) (continuous_norm.comp hg).continuousOn
    exact ⟨max ‖g y‖ 0, le_max_right _ _, fun s hs ↦ (hy.2 hs).trans (le_max_left _ _)⟩
  obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := Metric.continuousAt_iff.mp
    ((continuous_freeWaveGroup_apply _ _ hp hqbar m
      (∫ s in (0 : ℝ)..t, U₀ (t - s) (g s))).continuousAt (x := 0)) (ε / 2) (by linarith)
  refine ⟨min (min δ₁ 1) (ε / (2 * (C₀ * M_loc + 1))),
    lt_min (lt_min hδ₁ zero_lt_one) (by positivity), fun x hx ↦ ?_⟩
  set h := x - t; have hsh := duhamel_shift_add hp hqbar hg t h
  rw [dist_eq_norm, show x = t + h by ring, hsh, add_sub_right_comm]
  have hx' : |h| ≤ min (min δ₁ 1) (ε / (2 * (C₀ * M_loc + 1))) := by
    simpa [Real.dist_eq, h] using hx.le
  have ht1 : ‖U₀ h (∫ s in (0 : ℝ)..t, U₀ (t - s) (g s)) -
      (∫ s in (0 : ℝ)..t, U₀ (t - s) (g s))‖ < ε / 2 := by
    simpa [Real.dist_eq, freeWaveGroup_zero_apply, dist_eq_norm] using hδ₁_le (x := h)
      (by simpa [Real.dist_eq] using
        lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _)))
  have ht2 : ‖∫ s in t..(t + h), U₀ (t + h - s) (g s)‖ ≤ ε / 2 := by
    have hh1 : |h| ≤ 1 := (hx'.trans (min_le_left _ _)).trans (min_le_right _ _)
    have hh2 : |h| ≤ ε / (2 * (C₀ * M_loc + 1)) := hx'.trans (min_le_right _ _)
    have hsub : ∀ s ∈ Set.uIcc t (t + h), ‖U₀ (t + h - s) (g s)‖ ≤ C₀ * M_loc := fun s hs ↦ by
      have hs_icc : s ∈ Set.Icc (t - 1) (t + 1) :=
        ⟨by linarith [abs_le.mp ((abs_sub_le_of_mem_uIcc hs).trans hh1)],
          by linarith [abs_le.mp ((abs_sub_le_of_mem_uIcc hs).trans hh1)]⟩
      exact (norm_freeWaveGroup_apply_le _ _ hp hqbar m _ _).trans
        (mul_le_mul_of_nonneg_left (hM_loc s hs_icc) hC₀)
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      hsub s (Set.uIoc_subset_uIcc hs); rw [add_sub_cancel_left] at hni
    calc ‖∫ s in t..(t + h), U₀ (t + h - s) (g s)‖ ≤ (C₀ * M_loc) * |h| := hni
      _ ≤ (C₀ * M_loc + 1) * |h| := by gcongr; linarith
      _ ≤ (C₀ * M_loc + 1) * (ε / (2 * (C₀ * M_loc + 1))) := by gcongr
      _ = ε / 2 := by field_simp [(by positivity : 0 < C₀ * M_loc + 1).ne']
  exact (norm_add_le _ _).trans_lt (by linarith)

private def waveGroupIterFun (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m : ℝ) : ℕ → ℝ → WaveState m → WaveState m
  | 0, t, w => freeWaveGroup pbar (meanCoeff q) hp hqbar m t w
  | n + 1, t, w => ∫ s in (0 : ℝ)..t, freeWaveGroup pbar (meanCoeff q) hp hqbar m (t - s)
      (fluctMulWaveOp q m (waveGroupIterFun pbar q hp hqbar m n s w))

private lemma continuous_waveGroupIterFun (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m : ℝ) :
    ∀ n (w : WaveState m), Continuous (fun t ↦ waveGroupIterFun pbar q hp hqbar m n t w)
  | 0, w => continuous_freeWaveGroup_apply pbar (meanCoeff q) hp hqbar m w
  | n + 1, w => continuous_duhamel_integral pbar q hp hqbar m
      (fun s ↦ fluctMulWaveOp q m (waveGroupIterFun pbar q hp hqbar m n s w))
      ((fluctMulWaveOp q m).continuous.comp (continuous_waveGroupIterFun pbar q hp hqbar m n w))

private lemma waveGroupIterFun_add (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m : ℝ) :
    ∀ n t (u v : WaveState m), waveGroupIterFun pbar q hp hqbar m n t (u + v) =
      waveGroupIterFun pbar q hp hqbar m n t u + waveGroupIterFun pbar q hp hqbar m n t v
  | 0, _, u, v => map_add _ u v
  | n + 1, t, u, v => by
    simp only [waveGroupIterFun, waveGroupIterFun_add _ _ hp hqbar m n, map_add]
    exact intervalIntegral.integral_add
      (duhamel_integrable hp hqbar ((fluctMulWaveOp q m).continuous.comp
        (continuous_waveGroupIterFun _ _ hp hqbar m n u)) t 0 t)
      (duhamel_integrable hp hqbar ((fluctMulWaveOp q m).continuous.comp
        (continuous_waveGroupIterFun _ _ hp hqbar m n v)) t 0 t)

private lemma waveGroupIterFun_smul (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m : ℝ) :
    ∀ n t (c : ℂ) (w : WaveState m), waveGroupIterFun pbar q hp hqbar m n t (c • w) =
      c • waveGroupIterFun pbar q hp hqbar m n t w
  | 0, _, c, w => map_smul _ c w
  | n + 1, t, c, w => by
    simp only [waveGroupIterFun, waveGroupIterFun_smul _ _ hp hqbar m n, map_smul]
    exact intervalIntegral.integral_smul c _

private lemma norm_waveGroupIterFun_le (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m : ℝ) :
    ∀ n t (w : WaveState m), ‖waveGroupIterFun pbar q hp hqbar m n t w‖ ≤
      freeWaveGroupBound pbar (meanCoeff q) *
        ((freeWaveGroupBound pbar (meanCoeff q) * ‖fluctMulWaveOp q m‖ * |t|) ^ n /
          (n.factorial : ℝ)) * ‖w‖
  | 0, t, w => by simpa [waveGroupIterFun] using norm_freeWaveGroup_apply_le _ _ hp hqbar m t w
  | n + 1, t, w => by
    set U₀ := freeWaveGroup pbar (meanCoeff q) hp hqbar m; set B := fluctMulWaveOp q m
    set C₀ := freeWaveGroupBound pbar (meanCoeff q)
    have hC₀ : 0 ≤ C₀ := freeWaveGroupBound_nonneg pbar (meanCoeff q)
    have hcont := continuous_duhamel_integrand pbar q hp hqbar m t
      (fun s ↦ B (waveGroupIterFun pbar q hp hqbar m n s w))
      (B.continuous.comp (continuous_waveGroupIterFun pbar q hp hqbar m n w))
    have hpt : ∀ s ∈ Set.uIoc 0 t,
        ‖U₀ (t - s) (B (waveGroupIterFun pbar q hp hqbar m n s w))‖ ≤
          C₀ * ‖B‖ * (C₀ * ((C₀ * ‖B‖) ^ n / (n.factorial : ℝ)) * ‖w‖) * |s| ^ n :=
      fun s _ ↦ by
        have h1 : ‖U₀ (t - s) (B (waveGroupIterFun pbar q hp hqbar m n s w))‖ ≤
            C₀ * ‖B (waveGroupIterFun pbar q hp hqbar m n s w)‖ :=
          norm_freeWaveGroup_apply_le _ _ hp hqbar m _ _
        have h2 := (h1.trans (mul_le_mul_of_nonneg_left (B.le_opNorm _) hC₀)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (norm_waveGroupIterFun_le pbar q hp hqbar m n s w) (norm_nonneg B)) hC₀)
        refine h2.trans_eq ?_; rw [mul_pow]; ring
    have hnorm_le : ‖∫ s in (0 : ℝ)..t,
          U₀ (t - s) (B (waveGroupIterFun pbar q hp hqbar m n s w))‖ ≤
        ∫ s in Set.uIoc 0 t,
          C₀ * ‖B‖ * (C₀ * ((C₀ * ‖B‖) ^ n / (n.factorial : ℝ)) * ‖w‖) * |s| ^ n :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
        (MeasureTheory.setIntegral_mono_on (hcont.norm.integrableOn_uIcc.mono_set
          Set.uIoc_subset_uIcc) ((continuous_const.mul (continuous_abs.pow
          n)).integrableOn_uIcc.mono_set Set.uIoc_subset_uIcc) measurableSet_uIoc hpt)
    have hint_abs : ∫ s in Set.uIoc 0 t, |s| ^ n = |t| ^ (n + 1) / (n + 1 : ℝ) := by
      simpa [sub_zero] using integral_pow_abs_sub_uIoc (a := 0) (b := t) (n := n)
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    calc ‖waveGroupIterFun pbar q hp hqbar m (n + 1) t w‖
        ≤ ∫ s in Set.uIoc 0 t, C₀ * ‖B‖ *
            (C₀ * ((C₀ * ‖B‖) ^ n / (n.factorial : ℝ)) * ‖w‖) * |s| ^ n := hnorm_le
      _ = C₀ * ‖B‖ * (C₀ * ((C₀ * ‖B‖) ^ n / (n.factorial : ℝ)) * ‖w‖) *
            (|t| ^ (n + 1) / (n + 1 : ℝ)) := by rw [MeasureTheory.integral_const_mul, hint_abs]
      _ = C₀ * ((C₀ * ‖B‖ * |t|) ^ (n + 1) / ((n + 1).factorial : ℝ)) * ‖w‖ := by
          rw [Nat.factorial_succ]; push_cast; rw [mul_pow]; field_simp [hfn]; ring

/-- Duhamel Picard iterate $W_n(t) : \mathrm{WaveState}(m) \to \mathrm{WaveState}(m)$. -/
def waveGroupIter (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m : ℝ) (n : ℕ) (t : ℝ) : WaveState m →L[ℂ] WaveState m :=
  LinearMap.mkContinuous
    { toFun := waveGroupIterFun pbar q hp hqbar m n t
      map_add' := waveGroupIterFun_add pbar q hp hqbar m n t
      map_smul' := waveGroupIterFun_smul pbar q hp hqbar m n t }
    (freeWaveGroupBound pbar (meanCoeff q) *
      ((freeWaveGroupBound pbar (meanCoeff q) * ‖fluctMulWaveOp q m‖ * |t|) ^ n /
        (n.factorial : ℝ)))
    (norm_waveGroupIterFun_le pbar q hp hqbar m n t)

lemma waveGroupIter_zero (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m t : ℝ) :
    waveGroupIter pbar q hp hqbar m 0 t = freeWaveGroup pbar (meanCoeff q) hp hqbar m t :=
  ContinuousLinearMap.ext fun _ ↦ rfl

lemma waveGroupIter_succ (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m : ℝ) (n : ℕ) (t : ℝ) (w : WaveState m) :
    waveGroupIter pbar q hp hqbar m (n + 1) t w =
      ∫ s in (0 : ℝ)..t, freeWaveGroup pbar (meanCoeff q) hp hqbar m (t - s)
        (fluctMulWaveOp q m (waveGroupIter pbar q hp hqbar m n s w)) := by rfl

lemma continuous_waveGroupIter_apply (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m : ℝ) (n : ℕ) (w : WaveState m) :
    Continuous (fun t : ℝ ↦ waveGroupIter pbar q hp hqbar m n t w) :=
  continuous_waveGroupIterFun pbar q hp hqbar m n w

lemma norm_waveGroupIter_le (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m : ℝ) (n : ℕ) (t : ℝ) :
    ‖waveGroupIter pbar q hp hqbar m n t‖ ≤ freeWaveGroupBound pbar (meanCoeff q) *
      ((freeWaveGroupBound pbar (meanCoeff q) * ‖fluctMulWaveOp q m‖ * |t|) ^ n /
        (n.factorial : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (freeWaveGroupBound_nonneg _ _) (div_nonneg
    (pow_nonneg (mul_nonneg (mul_nonneg (freeWaveGroupBound_nonneg _ _) (norm_nonneg _))
      (abs_nonneg _)) _) (Nat.cast_nonneg _))) _

lemma stateInclusion_waveGroupIter {pbar : ℝ} {q : AddCircle (2 * π) → ℝ} (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q)
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    {r s : ℝ} (hrs : r ≤ s) (n : ℕ) (t : ℝ) (w : WaveState s) :
    stateInclusion hrs (waveGroupIter pbar q hp hqbar s n t w) =
      waveGroupIter pbar q hp hqbar r n t (stateInclusion hrs w) := by
  induction n generalizing t with
  | zero => simp [waveGroupIter_zero, stateInclusion_freeWaveGroup]
  | succ n ih =>
    have hc := clm_integral_comp (stateInclusion hrs) (duhamel_integrable hp hqbar
      ((fluctMulWaveOp q s).continuous.comp (continuous_waveGroupIter_apply _ _ hp hqbar s n w))
      t 0 t)
    simp only [Function.comp_def] at hc; rw [waveGroupIter_succ, waveGroupIter_succ, hc]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [stateInclusion_freeWaveGroup hp hqbar hrs, stateInclusion_fluctMulWaveOp hq_cont hrs,
      ih u]

private lemma summable_norm_waveGroupIter (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m t : ℝ) :
    Summable (fun n ↦ ‖waveGroupIter pbar q hp hqbar m n t‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_waveGroupIter_le pbar q hp hqbar m · t)
    ((Real.summable_pow_div_factorial _).mul_left (freeWaveGroupBound pbar (meanCoeff q)))

private lemma summable_waveGroupIter (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m t : ℝ) :
    Summable (fun n ↦ waveGroupIter pbar q hp hqbar m n t) :=
  (summable_norm_waveGroupIter pbar q hp hqbar m t).of_norm

/-- Exact continuous wave propagator $S(t) = \exp(\tilde{L} t)$ on `WaveState m`. -/
def waveGroup (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m t : ℝ) : WaveState m →L[ℂ] WaveState m :=
  ∑' n : ℕ, waveGroupIter pbar q hp hqbar m n t

lemma waveGroup_def (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m t : ℝ) :
    waveGroup pbar q hp hqbar m t = ∑' n : ℕ, waveGroupIter pbar q hp hqbar m n t := by rfl

lemma waveGroup_apply_eq_tsum (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m t : ℝ) (w : WaveState m) :
    waveGroup pbar q hp hqbar m t w = ∑' n : ℕ, waveGroupIter pbar q hp hqbar m n t w :=
  ((summable_waveGroupIter pbar q hp hqbar m t).hasSum.mapL
    (ContinuousLinearMap.apply ℂ (WaveState m) w)).tsum_eq.symm

/-- Regularity-preserving operator norm bound on `waveGroup` in `WaveState m`. -/
lemma norm_waveGroup_le (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m t : ℝ) (w : WaveState m) :
    ‖waveGroup pbar q hp hqbar m t w‖ ≤
      freeWaveGroupBound pbar (meanCoeff q) *
        Real.exp (freeWaveGroupBound pbar (meanCoeff q) * ‖fluctMulWaveOp q m‖ * |t|) * ‖w‖ := by
  refine ((waveGroup pbar q hp hqbar m t).le_opNorm w).trans (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg w)); have hsn := summable_norm_waveGroupIter pbar q hp hqbar m t
  refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum
    (norm_waveGroupIter_le pbar q hp hqbar m · t)
    ((Real.summable_pow_div_factorial _).mul_left _)).trans_eq ?_)
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, congr_fun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) _]

/-- Strong continuity of `t ↦ waveGroup ... t w` in `WaveState m`. -/
lemma continuous_waveGroup_apply (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m : ℝ) (w : WaveState m) :
    Continuous (fun t : ℝ ↦ waveGroup pbar q hp hqbar m t w) := by
  rw [continuous_iff_continuousAt]; intro t₀; set R := |t₀| + 1
  have hcontOn : ContinuousOn (fun t : ℝ ↦ waveGroup pbar q hp hqbar m t w) (Set.Icc (-R) R) := by
    simp_rw [waveGroup_apply_eq_tsum]
    refine continuousOn_tsum
      (fun n ↦ (continuous_waveGroupIter_apply _ _ hp hqbar m n w).continuousOn)
      (((Real.summable_pow_div_factorial
        (freeWaveGroupBound pbar (meanCoeff q) * ‖fluctMulWaveOp q m‖ * R)).mul_left
        (freeWaveGroupBound pbar (meanCoeff q))).mul_right ‖w‖) fun n t ht ↦ ?_
    have htR : |t| ≤ R := abs_le.mpr ht
    have hnn1 : 0 ≤ freeWaveGroupBound pbar (meanCoeff q) * ‖fluctMulWaveOp q m‖ :=
      mul_nonneg (freeWaveGroupBound_nonneg _ _) (norm_nonneg _)
    calc ‖waveGroupIter pbar q hp hqbar m n t w‖
        ≤ ‖waveGroupIter pbar q hp hqbar m n t‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (freeWaveGroupBound pbar (meanCoeff q) * ((freeWaveGroupBound pbar (meanCoeff q) *
            ‖fluctMulWaveOp q m‖ * |t|) ^ n / (n.factorial : ℝ))) * ‖w‖ := by
          gcongr; exact norm_waveGroupIter_le _ _ hp hqbar m n t
      _ ≤ (freeWaveGroupBound pbar (meanCoeff q) * ((freeWaveGroupBound pbar (meanCoeff q) *
            ‖fluctMulWaveOp q m‖ * R) ^ n / (n.factorial : ℝ))) * ‖w‖ := by
          gcongr; exact freeWaveGroupBound_nonneg _ _
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t₀])
    (by linarith [le_abs_self t₀]))

/-- Duhamel integral equation for `waveGroup`. -/
lemma waveGroup_duhamel (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m t : ℝ) (w : WaveState m) :
    waveGroup pbar q hp hqbar m t w =
      freeWaveGroup pbar (meanCoeff q) hp hqbar m t w +
        ∫ s in (0 : ℝ)..t, freeWaveGroup pbar (meanCoeff q) hp hqbar m (t - s)
          (fluctMulWaveOp q m (waveGroup pbar q hp hqbar m s w)) := by
  set U₀ := freeWaveGroup pbar (meanCoeff q) hp hqbar m; set B := fluctMulWaveOp q m
  set C₀ := freeWaveGroupBound pbar (meanCoeff q)
  have hC₀ := freeWaveGroupBound_nonneg pbar (meanCoeff q)
  set S : ℕ → ℝ → WaveState m :=
    fun N s ↦ ∑ n ∈ Finset.range N, waveGroupIter pbar q hp hqbar m n s w
  have hS_lim : ∀ s, Tendsto (fun N ↦ S N s) atTop (𝓝 (waveGroup pbar q hp hqbar m s w)) :=
    fun s ↦ by
      have h := (((summable_waveGroupIter pbar q hp hqbar m s).hasSum.mapL
        (ContinuousLinearMap.apply ℂ (WaveState m) w))).tendsto_sum_nat
      simpa only [S, ContinuousLinearMap.apply_apply, ← waveGroup_def] using h
  have hS_eq : ∀ N, ∫ s in (0 : ℝ)..t, U₀ (t - s) (B (S N s)) = S (N + 1) t - U₀ t w :=
    fun N ↦ by
      simp_rw [S, map_sum]
      rw [intervalIntegral.integral_finsetSum
        (f := fun n s ↦ U₀ (t - s) (B (waveGroupIter pbar q hp hqbar m n s w))) fun n _ ↦
        duhamel_integrable hp hqbar (B.continuous.comp
          (continuous_waveGroupIter_apply _ _ hp hqbar m n w)) t 0 t]
      simp_rw [U₀, B, ← waveGroupIter_succ]
      rw [Finset.sum_range_succ', waveGroupIter_zero]; abel
  have hLHS : Tendsto (fun N ↦ ∫ s in (0 : ℝ)..t, U₀ (t - s) (B (S N s))) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, U₀ (t - s) (B (waveGroup pbar q hp hqbar m s w)))) := by
    have hUnif : TendstoUniformlyOn (fun N s ↦ S N s)
        (fun s ↦ waveGroup pbar q hp hqbar m s w) atTop (Set.uIcc 0 t) := by
      simp_rw [waveGroup_apply_eq_tsum]
      refine tendstoUniformlyOn_tsum_nat (((Real.summable_pow_div_factorial
        (C₀ * ‖B‖ * |t|)).mul_left C₀).mul_right ‖w‖) fun n s hs ↦ ?_
      have hs_le : |s| ≤ |t| := by
        simpa using abs_sub_le_of_mem_uIcc (t := 0) (h := t) (by simpa using hs)
      calc ‖waveGroupIter pbar q hp hqbar m n s w‖
          ≤ ‖waveGroupIter pbar q hp hqbar m n s‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₀ * ((C₀ * ‖B‖ * |s|) ^ n / (n.factorial : ℝ)) * ‖w‖ := by
            gcongr; exact norm_waveGroupIter_le _ _ hp hqbar m n s
        _ ≤ C₀ * ((C₀ * ‖B‖ * |t|) ^ n / (n.factorial : ℝ)) * ‖w‖ := by gcongr
    rw [Metric.tendsto_atTop]; intro ε hε; rw [Metric.tendstoUniformlyOn_iff] at hUnif
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hUnif (ε / (C₀ * ‖B‖ * |t| + 1)) (by positivity))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hint_S : IntervalIntegrable (fun s ↦ U₀ (t - s) (B (S N s))) volume 0 t := by
      simpa [S, Function.comp_def] using duhamel_integrable hp hqbar (B.continuous.comp
        (continuous_finsetSum _ fun n _ ↦
          continuous_waveGroupIter_apply _ _ hp hqbar m n w)) t 0 t
    have hint_W : IntervalIntegrable
        (fun s ↦ U₀ (t - s) (B (waveGroup pbar q hp hqbar m s w))) volume 0 t := by
      simpa [Function.comp_def] using duhamel_integrable hp hqbar
        (B.continuous.comp (continuous_waveGroup_apply _ _ hp hqbar m w)) t 0 t
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_S hint_W]
    have hpt : ∀ s ∈ Set.uIcc 0 t,
        ‖U₀ (t - s) (B (S N s)) - U₀ (t - s) (B (waveGroup pbar q hp hqbar m s w))‖ ≤
          (C₀ * ‖B‖) * (ε / (C₀ * ‖B‖ * |t| + 1)) := fun s hs ↦ by
      rw [← map_sub, ← map_sub]
      calc ‖U₀ (t - s) (B (S N s - waveGroup pbar q hp hqbar m s w))‖
          ≤ C₀ * ‖B (S N s - waveGroup pbar q hp hqbar m s w)‖ :=
            norm_freeWaveGroup_apply_le _ _ hp hqbar m _ _
        _ ≤ C₀ * (‖B‖ * ‖S N s - waveGroup pbar q hp hqbar m s w‖) :=
            mul_le_mul_of_nonneg_left (B.le_opNorm _) hC₀
        _ ≤ C₀ * (‖B‖ * (ε / (C₀ * ‖B‖ * |t| + 1))) := by
            gcongr; simpa [dist_eq_norm, norm_sub_rev] using (hN₀ N hN s hs).le
        _ = (C₀ * ‖B‖) * (ε / (C₀ * ‖B‖ * |t| + 1)) := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      hpt s (Set.uIoc_subset_uIcc hs)).trans_lt ?_
    rw [sub_zero]; have hnn : 0 ≤ C₀ * ‖B‖ * |t| := by positivity
    have hlt : C₀ * ‖B‖ * |t| / (C₀ * ‖B‖ * |t| + 1) < 1 := (div_lt_one (by positivity)).mpr
      (by linarith)
    calc (C₀ * ‖B‖) * (ε / (C₀ * ‖B‖ * |t| + 1)) * |t|
        = ε * (C₀ * ‖B‖ * |t| / (C₀ * ‖B‖ * |t| + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left hlt hε
      _ = ε := mul_one ε
  have hRHS : Tendsto (fun N ↦ S (N + 1) t - U₀ t w) atTop
      (𝓝 (waveGroup pbar q hp hqbar m t w - U₀ t w)) :=
    ((hS_lim t).comp (tendsto_add_atTop_nat 1)).sub_const _
  simp_rw [hS_eq] at hLHS; exact (eq_add_of_sub_eq (tendsto_nhds_unique hRHS hLHS)).trans
    (add_comm _ _)

@[simp] lemma waveGroup_zero_apply (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m : ℝ) (w : WaveState m) :
    waveGroup pbar q hp hqbar m 0 w = w := by
  rw [waveGroup_duhamel, freeWaveGroup_zero_apply, intervalIntegral.integral_same, add_zero]

lemma waveGroup_zero (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m : ℝ) :
    waveGroup pbar q hp hqbar m 0 = ContinuousLinearMap.id ℂ (WaveState m) :=
  ContinuousLinearMap.ext (waveGroup_zero_apply pbar q hp hqbar m)

lemma stateInclusion_waveGroup {pbar : ℝ} {q : AddCircle (2 * π) → ℝ} (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q)
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    {r s : ℝ} (hrs : r ≤ s) (t : ℝ) (w : WaveState s) :
    stateInclusion hrs (waveGroup pbar q hp hqbar s t w) =
      waveGroup pbar q hp hqbar r t (stateInclusion hrs w) := by
  rw [waveGroup_def, waveGroup_apply_eq_tsum]
  have hsum := ((summable_waveGroupIter pbar q hp hqbar s t).hasSum.mapL
    (ContinuousLinearMap.apply ℂ (WaveState s) w)).mapL (stateInclusion hrs)
  have hsum_eq := hsum.tsum_eq
  simp only [ContinuousLinearMap.apply_apply] at hsum_eq; rw [← hsum_eq]
  exact tsum_congr fun n ↦ stateInclusion_waveGroupIter hp hqbar hq_cont hrs n t w

lemma toEnergyState_waveGroup {pbar : ℝ} {q : AddCircle (2 * π) → ℝ} (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q)
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (w : WaveState m) :
    toEnergyState hm (waveGroup pbar q hp hqbar m t w) =
      waveGroup pbar q hp hqbar 0 t (toEnergyState hm w) := by
  rw [toEnergyState_eq_stateInclusion, toEnergyState_eq_stateInclusion,
    stateInclusion_waveGroup hp hqbar hq_cont]

/-- Semigroup property $S(s + t) = S(s) S(t)$ for `waveGroup`. -/
lemma waveGroup_add_apply (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m s t : ℝ) (w : WaveState m) :
    waveGroup pbar q hp hqbar m (s + t) w =
      waveGroup pbar q hp hqbar m t (waveGroup pbar q hp hqbar m s w) := by
  set U₀ := freeWaveGroup pbar (meanCoeff q) hp hqbar m; set B := fluctMulWaveOp q m
  set C₀ := freeWaveGroupBound pbar (meanCoeff q)
  have hC₀ : 0 ≤ C₀ := freeWaveGroupBound_nonneg pbar (meanCoeff q)
  set ws := waveGroup pbar q hp hqbar m s w
  set F₁ : ℝ → WaveState m := fun u ↦ waveGroup pbar q hp hqbar m (s + u) w
  set F₂ : ℝ → WaveState m := fun u ↦ waveGroup pbar q hp hqbar m u ws
  have hF₁ : Continuous F₁ :=
    (continuous_waveGroup_apply pbar q hp hqbar m w).comp (continuous_const.add continuous_id)
  have hF₂ : Continuous F₂ := continuous_waveGroup_apply pbar q hp hqbar m ws
  have hD_eq : ∀ u : ℝ, F₁ u - F₂ u =
      ∫ v in (0 : ℝ)..u, U₀ (u - v) (B (F₁ v - F₂ v)) := fun u ↦ by
    have hsplit : ∫ r in (0 : ℝ)..(s + u), U₀ (s + u - r) (B (waveGroup pbar q hp hqbar m r w)) =
        U₀ u (∫ r in (0 : ℝ)..s, U₀ (s - r) (B (waveGroup pbar q hp hqbar m r w))) +
          ∫ r in s..(s + u), U₀ (s + u - r) (B (waveGroup pbar q hp hqbar m r w)) := by
      simpa [U₀, B, Function.comp_def] using duhamel_shift_add hp hqbar
        (B.continuous.comp (continuous_waveGroup_apply _ _ hp hqbar m w)) s u
    have hsecond : ∫ r in s..(s + u), U₀ (s + u - r) (B (waveGroup pbar q hp hqbar m r w)) =
        ∫ v in (0 : ℝ)..u, U₀ (u - v) (B (F₁ v)) := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun r ↦ U₀ (s + u - r) (B (waveGroup pbar q hp hqbar m r w))) s (a := 0) (b := u)
      rw [add_zero] at hcomp; rw [← hcomp]
      exact intervalIntegral.integral_congr fun v _ ↦ by simp [F₁, add_sub_add_left_eq_sub]
    have hF1_eq : F₁ u = U₀ u ws + ∫ v in (0 : ℝ)..u, U₀ (u - v) (B (F₁ v)) := by
      change waveGroup pbar q hp hqbar m (s + u) w = _
      rw [waveGroup_duhamel pbar q hp hqbar m (s + u) w, hsplit, hsecond,
        show s + u = u + s by ring, freeWaveGroup_add_apply]
      dsimp only [ws]; rw [waveGroup_duhamel pbar q hp hqbar m s w, map_add]; abel
    have hint1 : IntervalIntegrable (fun v ↦ U₀ (u - v) (B (F₁ v))) volume 0 u := by
      simpa [U₀, B, Function.comp_def] using
        duhamel_integrable hp hqbar (B.continuous.comp hF₁) u 0 u
    have hint2 : IntervalIntegrable (fun v ↦ U₀ (u - v) (B (F₂ v))) volume 0 u := by
      simpa [U₀, B, Function.comp_def] using
        duhamel_integrable hp hqbar (B.continuous.comp hF₂) u 0 u
    change F₁ u - F₂ u = _
    rw [hF1_eq, show F₂ u = U₀ u ws + ∫ v in (0 : ℝ)..u, U₀ (u - v) (B (F₂ v)) from
        waveGroup_duhamel pbar q hp hqbar m u ws, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hint1 hint2]
    exact intervalIntegral.integral_congr fun v _ ↦ by rw [← map_sub, ← map_sub]
  have hzero : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ r : ℝ, 0 ≤ r →
      U₀ (-(σ * r)) (F₁ (σ * r) - F₂ (σ * r)) = 0 := fun σ hσ r hr ↦ by
    set Y : ℝ → WaveState m := fun u ↦ ∫ v in (0 : ℝ)..(σ * u), U₀ (-v) (B (F₁ v - F₂ v))
    have hY_eq : ∀ u, U₀ (-(σ * u)) (F₁ (σ * u) - F₂ (σ * u)) = Y u := fun u ↦ by
      rw [hD_eq (σ * u)]
      exact duhamel_pull_neg hp hqbar (B.continuous.comp (hF₁.sub hF₂)) (σ * u)
    have hg_cont : Continuous (fun v ↦ U₀ (-v) (B (F₁ v - F₂ v))) := by
      simpa using continuous_duhamel_integrand pbar q hp hqbar m 0
        (fun v ↦ B (F₁ v - F₂ v)) (B.continuous.comp (hF₁.sub hF₂))
    have hY_deriv : ∀ u, HasDerivAt Y (σ • (U₀ (-(σ * u)) (B (F₁ (σ * u) - F₂ (σ * u))))) u :=
      fun u ↦ ((intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (σ * u))
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).scomp u
        ((hasDerivAt_id u).const_mul σ)).congr_deriv (by simp)
    have hY_cont : Continuous Y :=
      continuous_iff_continuousAt.mpr fun u ↦ (hY_deriv u).continuousAt
    have hY_bound : ∀ u ∈ Set.Ico 0 r,
        ‖σ • (U₀ (-(σ * u)) (B (F₁ (σ * u) - F₂ (σ * u))))‖ ≤ (C₀ ^ 2 * ‖B‖) * ‖Y u‖ :=
      fun u _ ↦ by
        have hs1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have hinv : F₁ (σ * u) - F₂ (σ * u) = U₀ (σ * u) (Y u) := by
          rw [← hY_eq u, ← freeWaveGroup_add_apply, add_neg_cancel, freeWaveGroup_zero_apply]
        rw [norm_smul, Real.norm_eq_abs, hs1, one_mul, hinv]
        calc ‖U₀ (-(σ * u)) (B (U₀ (σ * u) (Y u)))‖
            ≤ C₀ * ‖B (U₀ (σ * u) (Y u))‖ := norm_freeWaveGroup_apply_le _ _ hp hqbar m _ _
          _ ≤ C₀ * (‖B‖ * ‖U₀ (σ * u) (Y u)‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) hC₀
          _ ≤ C₀ * (‖B‖ * (C₀ * ‖Y u‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (norm_freeWaveGroup_apply_le _ _ hp hqbar m _ _) (norm_nonneg B)) hC₀
          _ = (C₀ ^ 2 * ‖B‖) * ‖Y u‖ := by ring
    exact (hY_eq r).trans (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hY_cont.continuousOn (fun u _ ↦ (hY_deriv u).hasDerivWithinAt) (by simp [Y]) hY_bound r
      ⟨hr, le_rfl⟩)
  have hD0 : U₀ (-t) (F₁ t - F₂ t) = 0 := by
    rcases le_total 0 t with ht | ht
    · simpa using hzero 1 (Or.inl rfl) t ht
    · simpa using hzero (-1) (Or.inr rfl) (-t) (neg_nonneg.mpr ht)
  have hdiff0 : F₁ t - F₂ t = 0 := by
    calc F₁ t - F₂ t = U₀ t (U₀ (-t) (F₁ t - F₂ t)) := by
          rw [← freeWaveGroup_add_apply, add_neg_cancel, freeWaveGroup_zero_apply]
      _ = 0 := by rw [hD0, map_zero]
  exact sub_eq_zero.mp hdiff0

lemma waveGroup_add (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (hp : 0 < pbar)
    (hqbar : 0 < meanCoeff q) (m s t : ℝ) :
    waveGroup pbar q hp hqbar m (s + t) =
      (waveGroup pbar q hp hqbar m t).comp (waveGroup pbar q hp hqbar m s) :=
  ContinuousLinearMap.ext (waveGroup_add_apply pbar q hp hqbar m s t)

/-- Continuous $C$-norm stability bound for `waveGroup`:
$\|S(t) w\|_C \le \exp(\|\tilde{q}\|_\infty / \sqrt{\bar{q}}\, |t|) \|w\|_C$. -/
lemma cContNorm_waveGroup_le {pbar : ℝ} (hp : 0 < pbar) {q : AddCircle (2 * π) → ℝ}
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    (hqbar : 0 < meanCoeff q) {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (w : WaveState m) :
    cContNorm pbar (meanCoeff q) (toEnergyState hm (waveGroup pbar q hp hqbar m t w)) ≤
      Real.exp ((sSup (Set.range fun x ↦ |fluctPart q x|) / Real.sqrt (meanCoeff q)) * |t|) *
        cContNorm pbar (meanCoeff q) (toEnergyState hm w) := by
  rw [toEnergyState_waveGroup hp hqbar hq_cont hm]; set w₀ := toEnergyState hm w
  set qbar := meanCoeff q; set qInf := sSup (Set.range fun x ↦ |fluctPart q x|)
  set R := qInf / Real.sqrt qbar; set U₀ := freeWaveGroup pbar qbar hp hqbar 0
  set B := fluctMulWaveOp q 0; set c₀ : ℂ := (Real.sqrt (2 * π * pbar) : ℂ)
  set c₁ : ℂ := (Real.sqrt (2 * π * qbar) : ℂ); set c₂ : ℂ := (Real.sqrt (2 * π) : ℂ)
  let φ : WaveState 0 →ₗ[ℂ] PiLp 2 (fun _ : Fin 3 ↦ CircleSobolev 0 ℂ) :=
    { toFun x := WithLp.toLp 2 ![c₀ • CircleSobolev.derivative (2 * π) le_rfl x.1,
          c₁ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) x.1, c₂ • x.2]
      map_add' x y := WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [map_add, smul_add])
      map_smul' a x := WithLp.ofLp_injective 2 (by
        ext i; fin_cases i <;> simp [map_smul, smul_comm a]) }
  have hφ_norm : ∀ x : WaveState 0, ‖φ x‖ = cContNorm pbar qbar x := fun x ↦ by
    have hsq : ‖φ x‖ ^ 2 = cContNormSq pbar qbar x := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, cContNormSq_def]
      change ‖c₀ • CircleSobolev.derivative (2 * π) le_rfl x.1‖ ^ 2 +
          ‖c₁ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1) x.1‖ ^ 2 +
          ‖c₂ • x.2‖ ^ 2 = _
      simp only [norm_smul, c₀, c₁, c₂, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 2 * π * pbar),
        Real.sq_sqrt (by positivity : 0 ≤ 2 * π * qbar), Real.sq_sqrt (by positivity : 0 ≤ 2 * π)]
      ring
    rw [cContNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  let Φ : WaveState 0 →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ CircleSobolev 0 ℂ) :=
    φ.mkContinuous (Real.sqrt (2 * π) * (Real.sqrt pbar + Real.sqrt qbar + 1)) fun x ↦ by
      rw [hφ_norm x, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 * π) *
        (Real.sqrt pbar + Real.sqrt qbar + 1) * ‖x‖), cContNorm_def]
      refine Real.sqrt_le_sqrt ?_
      have hd := CircleSobolev.norm_derivative_le (T := 2 * π) (le_rfl : (0 : ℝ) + 1 ≤ 0 + 1) x.1
      rw [div_self Real.two_pi_pos.ne', one_mul] at hd
      have hi := CircleSobolev.norm_inclusion_le (by norm_num : (0 : ℝ) ≤ 0 + 1) x.1
      rw [cContNormSq_def, show (Real.sqrt (2 * π) * (Real.sqrt pbar + Real.sqrt qbar + 1) *
          ‖x‖) ^ 2 = 2 * π * ((Real.sqrt pbar + Real.sqrt qbar + 1) ^ 2 * ‖x‖ ^ 2) by
        rw [mul_pow, mul_pow, Real.sq_sqrt Real.two_pi_pos.le]; ring]
      refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
      calc pbar * ‖CircleSobolev.derivative (2 * π) le_rfl x.1‖ ^ 2 +
            qbar * ‖CircleSobolev.inclusion _ x.1‖ ^ 2 + ‖x.2‖ ^ 2
          ≤ pbar * ‖x‖ ^ 2 + qbar * ‖x‖ ^ 2 + ‖x‖ ^ 2 := by
            gcongr <;> [exact hd.trans (le_max_left _ _); exact hi.trans (le_max_left _ _);
              exact le_max_right _ _]
        _ = (Real.sqrt pbar ^ 2 + Real.sqrt qbar ^ 2 + 1 ^ 2) * ‖x‖ ^ 2 := by
            rw [Real.sq_sqrt hp.le, Real.sq_sqrt hqbar.le]; ring
        _ ≤ (Real.sqrt pbar + Real.sqrt qbar + 1) ^ 2 * ‖x‖ ^ 2 := by
            gcongr; nlinarith [Real.sqrt_nonneg pbar, Real.sqrt_nonneg qbar]
  have hΦ : ∀ x : WaveState 0, ‖Φ x‖ = cContNorm pbar qbar x := hφ_norm
  have hmain : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ r : ℝ, 0 ≤ r →
      cContNorm pbar qbar (waveGroup pbar q hp hqbar 0 (σ * r) w₀) ≤
        Real.exp (R * r) * cContNorm pbar qbar w₀ := fun σ hσ r hr ↦ by
    set y : ℝ → WaveState 0 := fun u ↦
      w₀ + ∫ v in (0 : ℝ)..(σ * u), U₀ (-v) (B (waveGroup pbar q hp hqbar 0 v w₀))
    have hy_eq : ∀ u, y u = U₀ (-(σ * u)) (waveGroup pbar q hp hqbar 0 (σ * u) w₀) := fun u ↦ by
      have happ := congrArg (U₀ (-(σ * u))) (waveGroup_duhamel pbar q hp hqbar 0 (σ * u) w₀)
      dsimp only [U₀, B, qbar] at happ ⊢
      have hpull : freeWaveGroup pbar (meanCoeff q) hp hqbar 0 (-(σ * u))
          (∫ s in (0 : ℝ)..(σ * u), freeWaveGroup pbar (meanCoeff q) hp hqbar 0 (σ * u - s)
            (fluctMulWaveOp q 0 (waveGroup pbar q hp hqbar 0 s w₀))) =
          ∫ v in (0 : ℝ)..(σ * u), freeWaveGroup pbar (meanCoeff q) hp hqbar 0 (-v)
            (fluctMulWaveOp q 0 (waveGroup pbar q hp hqbar 0 v w₀)) := by
        simpa [Function.comp_def] using duhamel_pull_neg hp hqbar
          ((fluctMulWaveOp q 0).continuous.comp (continuous_waveGroup_apply _ _ hp hqbar 0 w₀))
          (σ * u)
      rw [map_add, ← freeWaveGroup_add_apply, neg_add_cancel, freeWaveGroup_zero_apply, hpull]
        at happ
      exact happ.symm
    have hg_cont : Continuous (fun v ↦ U₀ (-v) (B (waveGroup pbar q hp hqbar 0 v w₀))) := by
      simpa using continuous_duhamel_integrand pbar q hp hqbar 0 0
        (fun v ↦ B (waveGroup pbar q hp hqbar 0 v w₀))
        (B.continuous.comp (continuous_waveGroup_apply _ _ hp hqbar 0 w₀))
    have hy_deriv : ∀ u, HasDerivAt (fun v ↦ Φ (y v))
          (Φ (σ • U₀ (-(σ * u)) (B (waveGroup pbar q hp hqbar 0 (σ * u) w₀)))) u := fun u ↦ by
      have h1 := ((intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 (σ * u)) (hg_cont.stronglyMeasurableAtFilter _ _)
        hg_cont.continuousAt).scomp u ((hasDerivAt_id u).const_mul σ)).const_add w₀
      exact (Φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (by simpa [y, map_smul] using h1)
    have hy_cont : Continuous (fun v ↦ Φ (y v)) :=
      continuous_iff_continuousAt.mpr fun u ↦ (hy_deriv u).continuousAt
    have hbound : ∀ u ∈ Set.Ico 0 r,
        ‖Φ (σ • U₀ (-(σ * u)) (B (waveGroup pbar q hp hqbar 0 (σ * u) w₀)))‖ ≤
          R * ‖Φ (y u)‖ + 0 := fun u _ ↦ by
      rw [add_zero]; have hs1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      set x := waveGroup pbar q hp hqbar 0 (σ * u) w₀
      change ‖(Φ.restrictScalars ℝ) (σ • U₀ (-(σ * u)) (B x))‖ ≤ _
      rw [(Φ.restrictScalars ℝ).map_smul, norm_smul, Real.norm_eq_abs, hs1, one_mul]
      change ‖Φ (U₀ (-(σ * u)) (B x))‖ ≤ _
      rw [hΦ, cContNorm_freeWaveGroup, hy_eq u, hΦ, cContNorm_freeWaveGroup]
      have hBx : cContNorm pbar qbar (B x) = Real.sqrt (2 * π) * ‖(B x).2‖ := by
        simp only [cContNorm_def, cContNormSq_def, B, fluctMulWaveOp_fst, map_zero, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
        rw [Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_sq (norm_nonneg _)]
      have hinc : Real.sqrt (2 * π) * ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1)
          x.1‖ ≤ (Real.sqrt qbar)⁻¹ * cContNorm pbar qbar x := by
        rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hqbar), ← mul_assoc, ← Real.sqrt_mul hqbar.le,
          cContNorm_def, ← Real.sqrt_sq (by positivity :
            0 ≤ Real.sqrt (qbar * (2 * π)) * ‖CircleSobolev.inclusion _ x.1‖)]
        refine Real.sqrt_le_sqrt ?_
        rw [cContNormSq_def, show (Real.sqrt (qbar * (2 * π)) *
            ‖CircleSobolev.inclusion _ x.1‖) ^ 2 =
            2 * π * (qbar * ‖CircleSobolev.inclusion _ x.1‖ ^ 2) by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring]
        refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
        linarith [mul_nonneg hp.le (sq_nonneg
          ‖CircleSobolev.derivative (2 * π) le_rfl x.1‖), sq_nonneg ‖x.2‖]
      calc cContNorm pbar qbar (B x) = Real.sqrt (2 * π) * ‖(B x).2‖ := hBx
        _ ≤ Real.sqrt (2 * π) * (qInf * ‖CircleSobolev.inclusion _ x.1‖) :=
            mul_le_mul_of_nonneg_left (norm_fluctMulWaveOp_zero_snd_le hq_cont x) (by positivity)
        _ = qInf * (Real.sqrt (2 * π) * ‖CircleSobolev.inclusion _ x.1‖) := by ring
        _ ≤ qInf * ((Real.sqrt qbar)⁻¹ * cContNorm pbar qbar x) := mul_le_mul_of_nonneg_left hinc
            (Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _))
        _ = R * cContNorm pbar qbar x := by dsimp only [R]; rw [div_eq_mul_inv]; ring
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := cContNorm pbar qbar w₀)
      (ε := 0) hy_cont.continuousOn (fun u _ ↦ (hy_deriv u).hasDerivWithinAt) (by simp [y, hΦ])
      hbound r ⟨hr, le_rfl⟩
    rw [sub_zero, gronwallBound_ε0, hy_eq r, hΦ, cContNorm_freeWaveGroup,
      mul_comm (cContNorm pbar qbar w₀)] at hgr; exact hgr
  rcases le_total 0 t with ht | ht
  · simpa [abs_of_nonneg ht] using hmain 1 (Or.inl rfl) t ht
  · simpa [abs_of_nonpos ht] using hmain (-1) (Or.inr rfl) (-t) (neg_nonneg.mpr ht)

/-- Strong time derivative of `waveGroup` in `WaveState m` for data in `WaveState (m + 1)`. -/
lemma hasDerivAt_waveGroup {pbar : ℝ} (hp : 0 < pbar) {q : AddCircle (2 * π) → ℝ}
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    (hqbar : 0 < meanCoeff q) (m : ℝ) (w : WaveState (m + 1)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ stateInclusion (by linarith : m ≤ m + 1)
        (waveGroup pbar q hp hqbar (m + 1) s w))
      (waveGen pbar q m (waveGroup pbar q hp hqbar (m + 1) t w)) t := by
  set ι := stateInclusion (by linarith : m ≤ m + 1)
  set U₀₁ := freeWaveGroup pbar (meanCoeff q) hp hqbar (m + 1)
  set U₀ := freeWaveGroup pbar (meanCoeff q) hp hqbar m; set B₁ := fluctMulWaveOp q (m + 1)
  set C₀ := freeWaveGroupBound pbar (meanCoeff q)
  have hC₀ : 0 ≤ C₀ := freeWaveGroupBound_nonneg pbar (meanCoeff q)
  set g : ℝ → WaveState (m + 1) := fun s ↦ B₁ (waveGroup pbar q hp hqbar (m + 1) s w)
  have hg_cont : Continuous g :=
    B₁.continuous.comp (continuous_waveGroup_apply pbar q hp hqbar (m + 1) w)
  set J : ℝ → WaveState (m + 1) := fun r ↦ ∫ s in (0 : ℝ)..r, U₀₁ (r - s) (g s)
  have hJ_deriv : HasDerivAt (fun r ↦ ι (J r))
      (freeWaveGen pbar (meanCoeff q) m (J t) + ι (g t)) t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsplit : ∀ h : ℝ, ι (J (t + h)) - ι (J t) = (ι (U₀₁ h (J t)) - ι (U₀₁ 0 (J t))) +
        ∫ s in t..(t + h), ι (U₀₁ (t + h - s) (g s)) := fun h ↦ by
      rw [show J (t + h) = U₀₁ h (J t) + ∫ s in t..(t + h), U₀₁ (t + h - s) (g s) from
          duhamel_shift_add hp hqbar hg_cont t h, map_add,
        clm_integral_comp ι (duhamel_integrable hp hqbar hg_cont (t + h) t (t + h)),
        freeWaveGroup_zero_apply]; abel
    have hterm1 : Tendsto (fun h : ℝ ↦ h⁻¹ • (ι (U₀₁ h (J t)) - ι (U₀₁ 0 (J t))))
        (𝓝[≠] 0) (𝓝 (freeWaveGen pbar (meanCoeff q) m (J t))) := by
      simpa only [ι, U₀₁, zero_add, freeWaveGroup_zero_apply] using
        (hasDerivAt_freeWaveGroup pbar (meanCoeff q) hp hqbar m (J t) 0).tendsto_slope_zero
    have hterm2 : Tendsto (fun h : ℝ ↦ h⁻¹ • ∫ s in t..(t + h), ι (U₀₁ (t + h - s) (g s)))
        (𝓝[≠] 0) (𝓝 (ι (g t))) := by
      rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := Metric.continuousAt_iff.mp
        ((ι.continuous.comp hg_cont).continuousAt (x := t)) (ε / (4 * (C₀ + 1))) (by positivity)
      obtain ⟨δ₂, hδ₂, hδ₂_le⟩ := Metric.continuousAt_iff.mp
        ((continuous_freeWaveGroup_apply pbar (meanCoeff q) hp hqbar m (ι (g t))).continuousAt
          (x := 0)) (ε / 4) (by linarith)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh0 hhδ ↦ ?_⟩
      have hne : h ≠ 0 := by simpa using hh0
      have hconst : h⁻¹ • ∫ _ in t..(t + h), ι (g t) = ι (g t) := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hne, one_smul]
      have hint1 : IntervalIntegrable (fun s ↦ ι (U₀₁ (t + h - s) (g s))) volume t (t + h) :=
        (ι.continuous.comp (continuous_duhamel_integrand pbar q hp hqbar (m + 1) (t + h) g
          hg_cont)).intervalIntegrable t (t + h)
      rw [dist_eq_norm, ← hconst, ← smul_sub, ← intervalIntegral.integral_sub hint1
        (continuous_const.intervalIntegrable t (t + h))]
      have hbound : ∀ s ∈ Set.uIcc t (t + h),
          ‖ι (U₀₁ (t + h - s) (g s)) - ι (g t)‖ ≤ ε / 2 := fun s hs ↦ by
        have habs2 : |t + h - s| ≤ |h| := by
          rcases Set.mem_uIcc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;> exact abs_le.mpr
            ⟨by linarith [neg_abs_le h, le_abs_self h], by linarith [neg_abs_le h, le_abs_self h]⟩
        have hhδ' : |h| < min δ₁ δ₂ := by simpa [Real.dist_eq] using hhδ
        have hst1 : |s - t| < δ₁ := (abs_sub_le_of_mem_uIcc hs).trans_lt
          (lt_of_lt_of_le hhδ' (min_le_left _ _))
        have hd1 : dist (ι (g s)) (ι (g t)) < ε / (4 * (C₀ + 1)) :=
          hδ₁_le (by simpa [Real.dist_eq] using hst1)
        have hst2 : dist (t + h - s) 0 < δ₂ := by
          simpa [Real.dist_eq] using habs2.trans_lt (hhδ'.trans_le (min_le_right _ _))
        have hd2 : dist (U₀ (t + h - s) (ι (g t))) (ι (g t)) < ε / 4 := by
          simpa [freeWaveGroup_zero_apply] using hδ₂_le hst2
        rw [show ι (U₀₁ (t + h - s) (g s)) = U₀ (t + h - s) (ι (g s)) from
          stateInclusion_freeWaveGroup hp hqbar _ (t + h - s) (g s)]
        calc ‖U₀ (t + h - s) (ι (g s)) - ι (g t)‖
            = ‖U₀ (t + h - s) (ι (g s) - ι (g t)) + (U₀ (t + h - s) (ι (g t)) - ι (g t))‖ := by
              rw [map_sub, sub_add_sub_cancel]
          _ ≤ ‖U₀ (t + h - s) (ι (g s) - ι (g t))‖ + ‖U₀ (t + h - s) (ι (g t)) - ι (g t)‖ :=
              norm_add_le _ _
          _ ≤ C₀ * ‖ι (g s) - ι (g t)‖ + ε / 4 := by
              refine add_le_add (norm_freeWaveGroup_apply_le _ _ hp hqbar m _ _) ?_
              rw [← dist_eq_norm]; exact hd2.le
          _ ≤ C₀ * (ε / (4 * (C₀ + 1))) + ε / 4 :=
              add_le_add_left (mul_le_mul_of_nonneg_left
                (by rw [← dist_eq_norm]; exact hd1.le) hC₀) _
          _ ≤ (C₀ + 1) * (ε / (4 * (C₀ + 1))) + ε / 4 := by gcongr; linarith
          _ = ε / 2 := by field_simp [(by positivity : 0 < C₀ + 1).ne']; ring
      have hni := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
        hbound s (Set.uIoc_subset_uIcc hs)
      rw [add_sub_cancel_left] at hni; rw [norm_smul, Real.norm_eq_abs, abs_inv]
      refine (mul_le_mul_of_nonneg_left hni (inv_nonneg.mpr (abs_nonneg _))).trans_lt ?_
      rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hne), mul_one]; exact half_lt_self hε
    exact (hterm1.add hterm2).congr' (Eventually.of_forall fun h ↦ by
      simp only [hsplit h, smul_add])
  have heq : (fun s : ℝ ↦ stateInclusion (by linarith : m ≤ m + 1)
      (waveGroup pbar q hp hqbar (m + 1) s w)) = fun r ↦ ι (U₀₁ r w) + ι (J r) :=
    funext fun r ↦ by
      change ι (waveGroup pbar q hp hqbar (m + 1) r w) = _
      rw [waveGroup_duhamel pbar q hp hqbar (m + 1) r w, map_add]
  rw [heq]
  convert (hasDerivAt_freeWaveGroup pbar (meanCoeff q) hp hqbar m w t).add hJ_deriv using 1
  rw [waveGen_eq_freeWaveGen_add]
  conv_lhs => arg 1; rw [waveGroup_duhamel pbar q hp hqbar (m + 1) t w, map_add]
  rw [add_assoc]; congr 1; congr 1; exact (stateInclusion_fluctMulWaveOp hq_cont _ _).symm

end FullWaveGroup

end Papers.arxiv_2301_08316
