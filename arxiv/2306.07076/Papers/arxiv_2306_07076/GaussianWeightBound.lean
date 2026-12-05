module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07076.CriticalTime

import PaperLib.Analysis.HarmonicAnalysis.ConvMaximal.LayerCake
import TauCeti.Analysis.PDE.HeatKernel.Smoothing
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Two-Parameter Gaussian-Weight Blow-Up Bound $T^*_{c_1}$

Formalizes Corollary 2.1 (`corapplica0`, `\eqref{app0}`) and its finiteness remark in Section 2
of Patrick Maheux, *"Upper bounds for the blow-up time of the 2-d parabolic-elliptic
Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`): the two-parameter stretched-exponential convolution
upper bound $T^* \le T^*_c(n_0) \le T^*_{c_1}(n_0) < \infty$ via Young's inequality, together with
radial decreasing preservation and origin attainment of $\|\omega_{q, \lambda} \star n_0\|_\infty$.

## Main declarations

* `Papers.arxiv_2306_07076.pksGaussianBoundKernel`,
  `Papers.arxiv_2306_07076.pksUpperBoundOne`:
  stretched-exponential kernel $\omega_{q, \lambda}$ and two-parameter blow-up upper bound
  $T^*_{c_1}(n_0)$.
* `Papers.arxiv_2306_07076.isRadiallyDecreasing_pksGaussianBoundKernel_conv`,
  `Papers.arxiv_2306_07076.norm_pksGaussianBoundKernel_conv_eq_origin`:
  preservation of radial decreasing monotonicity and origin reduction
  $\|\omega_{q, \lambda} \star n_0\|_\infty = (\omega_{q, \lambda} \star n_0)(0)$.
* `Papers.arxiv_2306_07076.pksUpperBoundOne_lt_top`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_pksUpperBoundOne`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksUpperBoundOne`:
  finiteness $T^*_{c_1}(n_0) < \infty$ and upper bounds $T^* \le T^*_c(n_0) \le T^*_{c_1}(n_0)$.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * `corapplica0`, `\eqref{app0}`, and finiteness remark (`lines 845–908`):
    `pksGaussianBoundKernel`, `pksUpperBoundOne`, `pksUpperBoundOne_lt_top`,
    `pksCriticalTime_le_pksUpperBoundOne`, `maximalExistenceTime_le_pksUpperBoundOne`,
    `isRadiallyDecreasing_pksGaussianBoundKernel_conv`,
    `norm_pksGaussianBoundKernel_conv_eq_origin`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
  PaperLib.MeasureTheory
open scoped Convolution ENNReal NNReal RealInnerProductSpace

/-! ### Two-Parameter Gaussian-Weight Bound `T^*_{c_1}` -/

section UpperBoundOne

/-- The stretched-exponential weight kernel
$\omega_{q, \lambda}(x) := \exp\bigl(-\frac{q-1}{q}(4\lambda)^{-q/(q-1)} \|x\|^{2q/(q-1)}\bigr)$. -/
@[expose]
def pksGaussianBoundKernel (q lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(((q - 1) / q) * (4 * lam) ^ (-(q / (q - 1)))) * ‖x‖ ^ (2 * q / (q - 1)))

theorem pksGaussianBoundKernel_def (q lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pksGaussianBoundKernel q lam x =
      Real.exp (-(((q - 1) / q) * (4 * lam) ^ (-(q / (q - 1)))) * ‖x‖ ^ (2 * q / (q - 1))) :=
  rfl

/-- Positivity of `pksGaussianBoundKernel`. -/
theorem pksGaussianBoundKernel_pos (q lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < pksGaussianBoundKernel q lam x :=
  Real.exp_pos _

/-- Nonnegativity of `pksGaussianBoundKernel`. -/
theorem pksGaussianBoundKernel_nonneg (q lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ pksGaussianBoundKernel q lam x :=
  (pksGaussianBoundKernel_pos q lam x).le

/-- Evenness of `pksGaussianBoundKernel`. -/
@[simp, grind =]
theorem pksGaussianBoundKernel_neg_arg (q lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pksGaussianBoundKernel q lam (-x) = pksGaussianBoundKernel q lam x := by
  simp [pksGaussianBoundKernel_def]

/-- Pointwise upper bound `pksGaussianBoundKernel q lam x ≤ 1` for `q > 1` and `lam > 0`. -/
theorem pksGaussianBoundKernel_le_one {q lam : ℝ} (hq : 1 < q) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2)) : pksGaussianBoundKernel q lam x ≤ 1 := by
  rw [pksGaussianBoundKernel_def, Real.exp_le_one_iff]
  have hc : 0 < ((q - 1) / q) * (4 * lam) ^ (-(q / (q - 1))) :=
    mul_pos (div_pos (sub_pos.mpr hq) (zero_lt_one.trans hq))
      (Real.rpow_pos_of_pos (by positivity) _)
  have hpow : 0 ≤ ‖x‖ ^ (2 * q / (q - 1)) := Real.rpow_nonneg (norm_nonneg x) _
  nlinarith

/-- Continuity of `pksGaussianBoundKernel q lam` for `q > 1`. -/
theorem continuous_pksGaussianBoundKernel {q lam : ℝ} (hq : 1 < q) :
    Continuous (pksGaussianBoundKernel q lam) := by
  have hexp_pos : 0 < 2 * q / (q - 1) := div_pos (by positivity) (sub_pos.mpr hq)
  unfold pksGaussianBoundKernel
  fun_prop (disch := exact hexp_pos.ne')

/-- Radial decreasing monotonicity of `pksGaussianBoundKernel q lam` for `q > 1` and `lam > 0`. -/
theorem isRadiallyDecreasing_pksGaussianBoundKernel {q lam : ℝ} (hq : 1 < q) (hlam : 0 < lam) :
    IsRadiallyDecreasing (pksGaussianBoundKernel q lam) := by
  rw [isRadiallyDecreasing_def]
  intro x y hxy
  rw [pksGaussianBoundKernel_def, pksGaussianBoundKernel_def, Real.exp_le_exp]
  have hc : 0 < ((q - 1) / q) * (4 * lam) ^ (-(q / (q - 1))) :=
    mul_pos (div_pos (sub_pos.mpr hq) (zero_lt_one.trans hq))
      (Real.rpow_pos_of_pos (by positivity) _)
  have hexp_nn : 0 ≤ 2 * q / (q - 1) :=
    div_nonneg (by positivity) (sub_nonneg.mpr hq.le)
  have hpow : ‖x‖ ^ (2 * q / (q - 1)) ≤ ‖y‖ ^ (2 * q / (q - 1)) :=
    Real.rpow_le_rpow (norm_nonneg x) hxy hexp_nn
  nlinarith

/-- Existence of the convolution `pksGaussianBoundKernel q lam ⋆ n₀` for integrable `n₀`. -/
theorem convolutionExistsAt_pksGaussianBoundKernel {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) {q lam : ℝ} (hq : 1 < q) (hlam : 0 < lam)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ConvolutionExistsAt (pksGaussianBoundKernel q lam) n₀ z
      (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  rw [MeasureTheory.convolutionExistsAt_iff_integrable_swap]
  have hmeas : AEStronglyMeasurable (fun t : EuclideanSpace ℝ (Fin 2) ↦
      pksGaussianBoundKernel q lam (z - t) * n₀ t) volume :=
    ((continuous_pksGaussianBoundKernel hq).comp (continuous_const.sub continuous_id)
      ).aestronglyMeasurable.mul hn₀_int.aestronglyMeasurable
  refine hn₀_int.norm.mono' hmeas ?_
  filter_upwards with t
  rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul,
    Real.norm_of_nonneg (pksGaussianBoundKernel_nonneg q lam _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pksGaussianBoundKernel_le_one hq hlam _)

/-- Explicit integral formula for `(pksGaussianBoundKernel q lam ⋆ n₀) z`. -/
theorem pksGaussianBoundKernel_conv_eq_integral {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (q lam : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (pksGaussianBoundKernel q lam ⋆ n₀) z =
      ∫ x : EuclideanSpace ℝ (Fin 2), pksGaussianBoundKernel q lam (x - z) * n₀ x := by
  rw [convolution_lsmul_swap]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul]
  rw [← pksGaussianBoundKernel_neg_arg q lam (z - x), neg_sub]

/-- Nonnegativity of `(pksGaussianBoundKernel q lam ⋆ n₀) z` for a.e. nonnegative `n₀`. -/
theorem pksGaussianBoundKernel_conv_nonneg {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (q lam : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (pksGaussianBoundKernel q lam ⋆ n₀) z := by
  rw [pksGaussianBoundKernel_conv_eq_integral]
  exact integral_nonneg_of_ae (hn₀_nn.mono fun x hx ↦
    mul_nonneg (pksGaussianBoundKernel_nonneg q lam _) hx)

/-- Upper bound `(pksGaussianBoundKernel q lam ⋆ n₀) z ≤ ∫ n₀` for `q > 1` and `lam > 0`. -/
theorem pksGaussianBoundKernel_conv_le_integral {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) {q lam : ℝ} (hq : 1 < q)
    (hlam : 0 < lam) (z : EuclideanSpace ℝ (Fin 2)) :
    (pksGaussianBoundKernel q lam ⋆ n₀) z ≤ ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := by
  rw [pksGaussianBoundKernel_conv_eq_integral]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      pksGaussianBoundKernel q lam (x - z) * n₀ x) := by
    have hce := (convolutionExistsAt_pksGaussianBoundKernel hn₀_int hq hlam z).integrable_swap
    refine hce.congr (.of_forall fun x ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← pksGaussianBoundKernel_neg_arg q lam (z - x), neg_sub]
  refine integral_mono_ae hint hn₀_int ?_
  filter_upwards [hn₀_nn] with x hx
  exact mul_le_of_le_one_left hx (pksGaussianBoundKernel_le_one hq hlam _)

/-- Uniform boundedness of `z ↦ ‖(pksGaussianBoundKernel q lam ⋆ n₀) z‖`. -/
theorem bddAbove_norm_pksGaussianBoundKernel_conv {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀) {q lam : ℝ} (hq : 1 < q)
    (hlam : 0 < lam) :
    BddAbove (Set.range fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖(pksGaussianBoundKernel q lam ⋆ n₀) z‖) := by
  refine ⟨∫ x : EuclideanSpace ℝ (Fin 2), n₀ x, ?_⟩
  rintro _ ⟨z, rfl⟩
  dsimp only
  rw [Real.norm_of_nonneg (pksGaussianBoundKernel_conv_nonneg hn₀_nn q lam z)]
  exact pksGaussianBoundKernel_conv_le_integral hn₀_int hn₀_nn hq hlam z

/-- Superlevel set decomposition helper for radially decreasing functions on `ℝ²`. -/
private lemma superlevel_radiallyDecreasing_cases {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsRadiallyDecreasing ψ) (s : ℝ) :
    {z : EuclideanSpace ℝ (Fin 2) | s < ψ z} = ∅ ∨
      {z : EuclideanSpace ℝ (Fin 2) | s < ψ z} = Set.univ ∨
      ∃ R ≥ 0, {z : EuclideanSpace ℝ (Fin 2) | s < ψ z} = Metric.ball 0 R ∨
        {z : EuclideanSpace ℝ (Fin 2) | s < ψ z} = Metric.closedBall 0 R := by
  have hψ' : ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄, ‖x‖ ≤ ‖y‖ → ψ y ≤ ψ x :=
    (isRadiallyDecreasing_def ψ).mp hψ
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | s < ψ z}
  by_cases hempty : S = ∅
  · exact Or.inl hempty
  have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
  by_cases hbdd : BddAbove (norm '' S)
  · right; right
    set R : ℝ := sSup (norm '' S)
    have hS_ne : (norm '' S).Nonempty := hne.image norm
    have hR_nn : 0 ≤ R := by
      obtain ⟨z₀, hz₀⟩ := hne
      exact (norm_nonneg z₀).trans (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ S := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      obtain ⟨_, ⟨z, hz, rfl⟩, hwz⟩ := exists_lt_of_lt_csSup hS_ne hw
      exact lt_of_lt_of_le (show s < ψ z from hz) (hψ' hwz.le)
    have hsub_closed : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := fun w hw ↦ by
      rw [mem_closedBall_zero_iff]; exact le_csSup hbdd ⟨w, hw, rfl⟩
    refine ⟨R, hR_nn, ?_⟩
    by_cases hsph : ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R, w ∈ S
    · right
      obtain ⟨w₀, hw₀_sph, hw₀_S⟩ := hsph
      refine Subset.antisymm hsub_closed fun w hw ↦ ?_
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_sphere_zero_iff_norm] at hw₀_sph
      exact lt_of_lt_of_le (show s < ψ w₀ from hw₀_S) (hψ' (hw.trans_eq hw₀_sph.symm))
    · left
      push Not at hsph
      refine Subset.antisymm (fun w hw ↦ ?_) hball_sub
      have hle : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp (hsub_closed hw)
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_ne hle fun heq ↦ hsph w (mem_sphere_zero_iff_norm.mpr heq) hw
  · right; left
    rw [not_bddAbove_iff] at hbdd
    exact eq_univ_of_forall fun w ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hwz⟩ := hbdd ‖w‖
      exact lt_of_lt_of_le (show s < ψ z from hz) (hψ' hwz.le)

private lemma measure_preimage_sub_inter_anti {x x' : EuclideanSpace ℝ (Fin 2)} (hxx' : ‖x‖ ≤ ‖x'‖)
    {S T : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S = ∅ ∨ S = Set.univ ∨ ∃ R ≥ 0, S = Metric.ball 0 R ∨ S = Metric.closedBall 0 R)
    (hT : T = ∅ ∨ T = Set.univ ∨ ∃ r ≥ 0, T = Metric.ball 0 r ∨ T = Metric.closedBall 0 r) :
    volume (((fun z : EuclideanSpace ℝ (Fin 2) ↦ x' - z) ⁻¹' S) ∩ T) ≤
      volume (((fun z : EuclideanSpace ℝ (Fin 2) ↦ x - z) ⁻¹' S) ∩ T) := by
  have hpre_ball (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
      (fun z ↦ c - z) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R = Metric.ball c R := by
    ext z; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have hpre_closed (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
      (fun z ↦ c - z) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R =
        Metric.closedBall c R := by
    ext z; simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hae_closed (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
      Metric.closedBall c r =ᵐ[volume] Metric.ball c r :=
    Measure.addHaar_closedBall_ae_eq_ball volume c r
  rcases hS with rfl | rfl | ⟨R, _, rfl | rfl⟩
  · simp
  · simp
  · rw [hpre_ball, hpre_ball]
    rcases hT with rfl | rfl | ⟨r, _, rfl | rfl⟩
    · simp
    · simp [volume.addHaar_ball_center x', volume.addHaar_ball_center x]
    · exact measure_ball_inter_ball_anti volume hxx' R r
    · rw [measure_congr (EventuallyEqSet.inter (.refl _ _) (hae_closed 0 r)),
        measure_congr (EventuallyEqSet.inter (.refl _ _) (hae_closed 0 r))]
      exact measure_ball_inter_ball_anti volume hxx' R r
  · rw [hpre_closed, hpre_closed,
      measure_congr (EventuallyEqSet.inter (hae_closed x' R) (.refl _ _)),
      measure_congr (EventuallyEqSet.inter (hae_closed x R) (.refl _ _))]
    rcases hT with rfl | rfl | ⟨r, _, rfl | rfl⟩
    · simp
    · simp [volume.addHaar_ball_center x', volume.addHaar_ball_center x]
    · exact measure_ball_inter_ball_anti volume hxx' R r
    · rw [measure_congr (EventuallyEqSet.inter (.refl _ _) (hae_closed 0 r)),
        measure_congr (EventuallyEqSet.inter (.refl _ _) (hae_closed 0 r))]
      exact measure_ball_inter_ball_anti volume hxx' R r

/-- **Preservation of radial decreasing monotonicity under `pksGaussianBoundKernel` convolution.**
If `n₀ ∈ L¹(ℝ²)` is a.e. nonnegative and radially non-increasing around `0`, then
`pksGaussianBoundKernel q lam ⋆ n₀` is radially decreasing for every `1 < q` and `0 < lam`. -/
theorem isRadiallyDecreasing_pksGaussianBoundKernel_conv {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hrd : IsRadiallyNonincreasingAt n₀ 0) {q lam : ℝ} (hq : 1 < q) (hlam : 0 < lam) :
    IsRadiallyDecreasing (pksGaussianBoundKernel q lam ⋆ n₀) := by
  have hnn : ∀ y, 0 ≤ n₀ y := nonneg_of_ae_nonneg_of_isRadiallyNonincreasingAt hn₀_nn hrd
  have hrd' : IsRadiallyDecreasing n₀ := by simpa [isRadiallyNonincreasingAt_def] using hrd
  have hker_rd := isRadiallyDecreasing_pksGaussianBoundKernel hq hlam
  rw [isRadiallyDecreasing_def]
  intro x x' hxx'
  have hval (c : EuclideanSpace ℝ (Fin 2)) :
      ENNReal.ofReal ((pksGaussianBoundKernel q lam ⋆ n₀) c) =
        ∫⁻ y : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (n₀ y) * ENNReal.ofReal (pksGaussianBoundKernel q lam (c - y)) := by
    rw [convolution_lsmul_swap]
    simp only [smul_eq_mul]
    have hint : Integrable fun y : EuclideanSpace ℝ (Fin 2) ↦
        pksGaussianBoundKernel q lam (c - y) * n₀ y := by
      simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        (convolutionExistsAt_pksGaussianBoundKernel hn₀_int hq hlam c).integrable_swap
    have hmul_nn : ∀ y : EuclideanSpace ℝ (Fin 2),
        0 ≤ pksGaussianBoundKernel q lam (c - y) * n₀ y := fun y ↦
      mul_nonneg (pksGaussianBoundKernel_nonneg q lam _) (hnn y)
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hmul_nn)]
    refine lintegral_congr fun y ↦ ?_
    rw [mul_comm, ENNReal.ofReal_mul (hnn y)]
  have hconv_nn (c : EuclideanSpace ℝ (Fin 2)) : 0 ≤ (pksGaussianBoundKernel q lam ⋆ n₀) c :=
    pksGaussianBoundKernel_conv_nonneg hn₀_nn q lam c
  rw [← ENNReal.ofReal_le_ofReal_iff (hconv_nn x), hval x', hval x]
  have hu_meas : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (n₀ y)) :=
    hrd'.measurable.ennreal_ofReal
  have hK_meas (c : EuclideanSpace ℝ (Fin 2)) :
      Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (pksGaussianBoundKernel q lam (c - y))) :=
    ((continuous_pksGaussianBoundKernel hq).measurable.comp
      (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [lintegral_mul_eq_lintegral_lintegral_measure_inter volume
      hu_meas.aemeasurable (hK_meas x').aemeasurable,
    lintegral_mul_eq_lintegral_lintegral_measure_inter volume
      hu_meas.aemeasurable (hK_meas x).aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
  refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
  have hset_u : {y : EuclideanSpace ℝ (Fin 2) | ENNReal.ofReal r < ENNReal.ofReal (n₀ y)} =
      {y : EuclideanSpace ℝ (Fin 2) | r < n₀ y} := by
    ext y; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le
  have hset_K (c : EuclideanSpace ℝ (Fin 2)) :
      {y : EuclideanSpace ℝ (Fin 2) |
          ENNReal.ofReal s < ENNReal.ofReal (pksGaussianBoundKernel q lam (c - y))} =
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ c - z) ⁻¹'
          {w : EuclideanSpace ℝ (Fin 2) | s < pksGaussianBoundKernel q lam w} := by
    ext y; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le
  rw [hset_u, hset_K x', hset_K x, Set.inter_comm, Set.inter_comm {y | r < n₀ y}]
  exact measure_preimage_sub_inter_anti hxx'
    (superlevel_radiallyDecreasing_cases hker_rd s)
    (superlevel_radiallyDecreasing_cases hrd' r)

/-- **Radial simplification of the supremum norm:** if `n₀ ∈ L¹(ℝ²)` is a.e. nonnegative and
radially non-increasing around `0`, then
`‖ω_{q, λ} ⋆ n₀‖_∞ = (ω_{q, λ} ⋆ n₀)(0) = ∫ x, ω_{q, λ}(x) n₀(x) dx`. -/
theorem norm_pksGaussianBoundKernel_conv_eq_origin {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hrd : IsRadiallyNonincreasingAt n₀ 0) {q lam : ℝ} (hq : 1 < q) (hlam : 0 < lam) :
    sSup (Set.range fun z : EuclideanSpace ℝ (Fin 2) ↦
        ‖(pksGaussianBoundKernel q lam ⋆ n₀) z‖) =
        (pksGaussianBoundKernel q lam ⋆ n₀) 0 ∧
      (pksGaussianBoundKernel q lam ⋆ n₀) 0 =
        ∫ x : EuclideanSpace ℝ (Fin 2), pksGaussianBoundKernel q lam x * n₀ x := by
  have hrd_conv := isRadiallyDecreasing_pksGaussianBoundKernel_conv hn₀_int hn₀_nn hrd hq hlam
  have hmax : ∀ z : EuclideanSpace ℝ (Fin 2),
      (pksGaussianBoundKernel q lam ⋆ n₀) z ≤ (pksGaussianBoundKernel q lam ⋆ n₀) 0 := fun z ↦
    (isRadiallyDecreasing_def _).mp hrd_conv (by simp [norm_nonneg])
  have hsup : sSup (Set.range fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖(pksGaussianBoundKernel q lam ⋆ n₀) z‖) = (pksGaussianBoundKernel q lam ⋆ n₀) 0 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨z, rfl⟩
      dsimp only
      rw [Real.norm_of_nonneg (pksGaussianBoundKernel_conv_nonneg hn₀_nn q lam z)]
      exact hmax z
    · refine le_csSup (bddAbove_norm_pksGaussianBoundKernel_conv hn₀_int hn₀_nn hq hlam) ?_
      refine ⟨0, ?_⟩
      dsimp only
      rw [Real.norm_of_nonneg (pksGaussianBoundKernel_conv_nonneg hn₀_nn q lam 0)]
  refine ⟨hsup, ?_⟩
  rw [pksGaussianBoundKernel_conv_eq_integral]
  simp only [sub_zero]

/-- Two-parameter Gaussian-weight upper bound
$T^*_{c_1}(n_0) := \inf_{q > 1, \lambda > 0} \lambda q^{-1/q}
\left[\ln_+\left(\frac{\|\omega_{q,\lambda} \star n_0\|_\infty}{L(M)}\right)\right]^{-1/q}$
in `ℝ≥0∞` (taking `⊤` where the threshold ratio inside `ln_+` is `≤ 1`). -/
@[expose]
def pksUpperBoundOne (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ≥0∞ :=
  ⨅ (q : Set.Ioi (1 : ℝ)) (lam : Set.Ioi (0 : ℝ)),
    if pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) <
        sSup (Set.range fun z : EuclideanSpace ℝ (Fin 2) ↦
          ‖(pksGaussianBoundKernel q.1 lam.1 ⋆ n₀) z‖) then
      ENNReal.ofReal (lam.1 * q.1 ^ (-(1 / q.1)) *
        (Real.log (sSup (Set.range fun z : EuclideanSpace ℝ (Fin 2) ↦
          ‖(pksGaussianBoundKernel q.1 lam.1 ⋆ n₀) z‖) /
          pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x))) ^ (-(1 / q.1)))
    else ⊤

theorem pksUpperBoundOne_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pksUpperBoundOne n₀ =
      ⨅ (q : Set.Ioi (1 : ℝ)) (lam : Set.Ioi (0 : ℝ)),
        if pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) <
            sSup (Set.range fun z : EuclideanSpace ℝ (Fin 2) ↦
              ‖(pksGaussianBoundKernel q.1 lam.1 ⋆ n₀) z‖) then
          ENNReal.ofReal (lam.1 * q.1 ^ (-(1 / q.1)) *
            (Real.log (sSup (Set.range fun z : EuclideanSpace ℝ (Fin 2) ↦
              ‖(pksGaussianBoundKernel q.1 lam.1 ⋆ n₀) z‖) /
              pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x))) ^ (-(1 / q.1)))
        else ⊤ := rfl

@[simp, grind =]
theorem pksUpperBoundOne_zero_fun : pksUpperBoundOne 0 = ⊤ := by
  simp [pksUpperBoundOne_def]

/-- Pointwise Young inequality used in the stretched-exponential kernel bound:
`‖x - z‖² / (4 s) ≤ c_{q, λ} ‖x - z‖^{2q/(q-1)} + λ^q / (q s^q)`. -/
private lemma young_heat_kernel_exponent {q lam s : ℝ} (hq : 1 < q) (hlam : 0 < lam)
    (hs : 0 < s) (r : ℝ) (hr : 0 ≤ r) :
    r ^ 2 / (4 * s) ≤
      ((q - 1) / q) * (4 * lam) ^ (-(q / (q - 1))) * r ^ (2 * q / (q - 1)) +
        lam ^ q / (q * s ^ q) := by
  set p : ℝ := q / (q - 1)
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hconj : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · dsimp only [p]
      rw [one_lt_div hq1_pos]
      linarith
    · dsimp only [p]
      have hq0 : q ≠ 0 := hq_pos.ne'
      have hq1 : q - 1 ≠ 0 := hq1_pos.ne'
      field_simp
      ring
  set a : ℝ := r ^ 2 / (4 * lam)
  set b : ℝ := lam / s
  have ha : 0 ≤ a := div_nonneg (sq_nonneg r) (by positivity)
  have hb : 0 ≤ b := div_nonneg hlam.le hs.le
  have hyoung := Real.young_inequality_of_nonneg ha hb hconj
  have hleft : a * b = r ^ 2 / (4 * s) := by
    dsimp only [a, b]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp
  have hfirst : a ^ p / p =
      ((q - 1) / q) * (4 * lam) ^ (-(q / (q - 1))) * r ^ (2 * q / (q - 1)) := by
    dsimp only [a, p]
    rw [Real.div_rpow (sq_nonneg r) (by positivity), Real.rpow_neg (by positivity)]
    have hrpow : (r ^ 2) ^ (q / (q - 1)) = r ^ (2 * q / (q - 1)) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]
      congr 1; ring
    rw [hrpow, div_eq_mul_inv, inv_div]
    ring
  have hsecond : b ^ q / q = lam ^ q / (q * s ^ q) := by
    dsimp only [b]
    rw [Real.div_rpow hlam.le hs.le]
    ring
  linarith [hyoung, hleft, hfirst, hsecond]

/-- **Finiteness of `T^*_{c_1}`:** for every a.e. nonnegative `n₀ ∈ L¹(ℝ²)` with supercritical
mass `M > 8π`, `pksUpperBoundOne n₀ < ⊤`. -/
theorem pksUpperBoundOne_lt_top {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    pksUpperBoundOne n₀ < ⊤ := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  set L : ℝ := pksThresholdMass M
  have hL_lt : L < M := pksThresholdMass_lt_self hM
  have hq2 : (1 : ℝ) < 2 := one_lt_two
  have hlim : Tendsto (fun lam : ℝ ↦ (pksGaussianBoundKernel 2 lam ⋆ n₀) 0) atTop (𝓝 M) := by
    have hfun : (fun lam : ℝ ↦ (pksGaussianBoundKernel 2 lam ⋆ n₀) 0) =
        fun lam : ℝ ↦
          ∫ x : EuclideanSpace ℝ (Fin 2), pksGaussianBoundKernel 2 lam x * n₀ x := by
      ext lam
      rw [pksGaussianBoundKernel_conv_eq_integral]
      simp only [sub_zero]
    rw [hfun]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun lam x ↦ pksGaussianBoundKernel 2 lam x * n₀ x) (f := n₀)
      (bound := fun x ↦ ‖n₀ x‖) ?_ ?_ hn₀_int.norm ?_
    · filter_upwards [Ioi_mem_atTop 0] with lam _
      exact (continuous_pksGaussianBoundKernel hq2).aestronglyMeasurable.mul
        hn₀_int.aestronglyMeasurable
    · filter_upwards [Ioi_mem_atTop 0] with lam (hlam : 0 < lam)
      filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (pksGaussianBoundKernel_nonneg 2 lam x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pksGaussianBoundKernel_le_one hq2 hlam x)
    · filter_upwards with x
      have hdiv : Tendsto (fun lam : ℝ ↦ (4 * lam) ^ (-(2 / (2 - 1 : ℝ)))) atTop (𝓝 0) := by
        have hexp : -(2 / (2 - 1 : ℝ)) = (-2 : ℝ) := by norm_num
        rw [hexp]
        have h4 : Tendsto (fun lam : ℝ ↦ 4 * lam) atTop atTop :=
          Tendsto.const_mul_atTop (by positivity) tendsto_id
        exact (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 2)).comp h4
      have harg : Tendsto (fun lam : ℝ ↦
          -(((2 - 1 : ℝ) / 2) * (4 * lam) ^ (-(2 / (2 - 1 : ℝ)))) *
            ‖x‖ ^ (2 * 2 / (2 - 1 : ℝ))) atTop (𝓝 0) := by
        have h0 : -(((2 - 1 : ℝ) / 2) * (0 : ℝ)) * ‖x‖ ^ (2 * 2 / (2 - 1 : ℝ)) = 0 := by ring
        rw [← h0]
        exact (((tendsto_const_nhds.mul hdiv).neg).mul tendsto_const_nhds)
      have hexp : Tendsto (fun lam : ℝ ↦ pksGaussianBoundKernel 2 lam x) atTop (𝓝 1) := by
        rw [← Real.exp_zero]
        exact (Real.continuous_exp.tendsto 0).comp harg
      simpa only [one_mul] using hexp.mul (tendsto_const_nhds (x := n₀ x))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds hL_lt))
  set lam : ℝ := max R 1
  have hlam_gt1 : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hlam_val : L < (pksGaussianBoundKernel 2 lam ⋆ n₀) 0 := hR lam (le_max_left R 1)
  have hS_gt : L < sSup (Set.range fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖(pksGaussianBoundKernel 2 lam ⋆ n₀) z‖) := by
    refine hlam_val.trans_le ?_
    refine le_trans ?_ (le_csSup
      (bddAbove_norm_pksGaussianBoundKernel_conv hn₀_int hn₀_nn hq2 hlam_gt1) ⟨0, rfl⟩)
    dsimp only
    rw [Real.norm_of_nonneg (pksGaussianBoundKernel_conv_nonneg hn₀_nn 2 lam 0)]
  rw [pksUpperBoundOne_def]
  refine lt_of_le_of_lt (iInf_le _ ⟨2, hq2⟩) ?_
  refine lt_of_le_of_lt (iInf_le _ ⟨lam, hlam_gt1⟩) ?_
  split_ifs with hcond
  · exact ENNReal.ofReal_lt_top
  · exact absurd hS_gt hcond

/-- **Critical-time upper bound `T^*_c(n_0) ≤ T^*_{c_1}`** via the Gaussian-weight infimum. -/
theorem pksCriticalTime_le_pksUpperBoundOne {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    pksCriticalTime n₀ ≤ (pksUpperBoundOne n₀).toReal ∧
      ENNReal.ofReal (pksCriticalTime n₀) ≤ pksUpperBoundOne n₀ := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  set L : ℝ := pksThresholdMass M
  set T : ℝ := pksCriticalTime n₀
  have hL_pos : 0 < L := pksThresholdMass_pos hM
  have hT_pos : 0 < T := pksCriticalTime_pos hn₀_int hn₀_nn hM
  have hbound : ENNReal.ofReal T ≤ pksUpperBoundOne n₀ := by
    rw [pksUpperBoundOne_def]
    refine le_iInf fun q ↦ le_iInf fun lam ↦ ?_
    have hq : 1 < q.1 := q.2
    have hlam : 0 < lam.1 := lam.2
    set S : ℝ := sSup (Set.range fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖(pksGaussianBoundKernel q.1 lam.1 ⋆ n₀) z‖)
    split_ifs with hLS
    · refine ENNReal.ofReal_le_ofReal ?_
      change L < S at hLS
      have hconv_le : ∀ z : EuclideanSpace ℝ (Fin 2),
          Real.exp (-lam.1 ^ q.1 / (q.1 * T ^ q.1)) *
            (pksGaussianBoundKernel q.1 lam.1 ⋆ n₀) z ≤ L := by
        intro z
        have hhw_T : pksHeatWeight n₀ z T ≤ L := by
          have hT_le := pksCriticalTime_le_at hn₀_int hn₀_nn hM z
          exact (pksHeatWeight_mono hn₀_int hn₀_nn z hT_pos hT_le).trans_eq
            (pksHeatWeight_pksCriticalTimeAt hn₀_int hn₀_nn hM z)
        have hint_ker : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
            pksGaussianBoundKernel q.1 lam.1 (x - z) * n₀ x) := by
          have hce :=
            (convolutionExistsAt_pksGaussianBoundKernel hn₀_int hq hlam z).integrable_swap
          refine hce.congr (.of_forall fun x ↦ ?_)
          simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          rw [← pksGaussianBoundKernel_neg_arg q.1 lam.1 (z - x), neg_sub]
        have hconv_int :
            Real.exp (-lam.1 ^ q.1 / (q.1 * T ^ q.1)) *
                (pksGaussianBoundKernel q.1 lam.1 ⋆ n₀) z ≤
              pksHeatWeight n₀ z T := by
          rw [pksGaussianBoundKernel_conv_eq_integral, ← integral_const_mul, pksHeatWeight_def]
          refine integral_mono_ae (hint_ker.const_mul _)
            (integrable_exp_neg_sq_div_mul n₀ hn₀_int z hT_pos) ?_
          filter_upwards [hn₀_nn] with x hx
          have hy := young_heat_kernel_exponent hq hlam hT_pos ‖x - z‖ (norm_nonneg _)
          have hexp_le :
              Real.exp (-lam.1 ^ q.1 / (q.1 * T ^ q.1)) *
                  pksGaussianBoundKernel q.1 lam.1 (x - z) ≤
                Real.exp (-‖x - z‖ ^ 2 / (4 * T)) := by
            rw [pksGaussianBoundKernel_def, ← Real.exp_add, Real.exp_le_exp]
            have hneg_l : -‖x - z‖ ^ 2 / (4 * T) = -(‖x - z‖ ^ 2 / (4 * T)) := by ring
            have hneg_r : -lam.1 ^ q.1 / (q.1 * T ^ q.1) +
                -((q.1 - 1) / q.1 * (4 * lam.1) ^ (-(q.1 / (q.1 - 1)))) *
                  ‖x - z‖ ^ (2 * q.1 / (q.1 - 1)) =
                -(((q.1 - 1) / q.1 * (4 * lam.1) ^ (-(q.1 / (q.1 - 1)))) *
                    ‖x - z‖ ^ (2 * q.1 / (q.1 - 1)) +
                  lam.1 ^ q.1 / (q.1 * T ^ q.1)) := by ring
            rw [hneg_l, hneg_r]
            exact neg_le_neg hy
          have hmul :
              Real.exp (-lam.1 ^ q.1 / (q.1 * T ^ q.1)) *
                  (pksGaussianBoundKernel q.1 lam.1 (x - z) * n₀ x) =
                (Real.exp (-lam.1 ^ q.1 / (q.1 * T ^ q.1)) *
                  pksGaussianBoundKernel q.1 lam.1 (x - z)) * n₀ x := by ring
          rw [hmul]
          exact mul_le_mul_of_nonneg_right hexp_le hx
        exact hconv_int.trans hhw_T
      have hS_mul_le : Real.exp (-lam.1 ^ q.1 / (q.1 * T ^ q.1)) * S ≤ L := by
        have hexp_pos : 0 < Real.exp (-lam.1 ^ q.1 / (q.1 * T ^ q.1)) := Real.exp_pos _
        rw [← le_div_iff₀' hexp_pos]
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨z, rfl⟩
        dsimp only
        rw [Real.norm_of_nonneg (pksGaussianBoundKernel_conv_nonneg hn₀_nn q.1 lam.1 z)]
        exact (le_div_iff₀' hexp_pos).mpr (hconv_le z)
      have hlog_pos : 0 < Real.log (S / L) := Real.log_pos ((one_lt_div hL_pos).mpr hLS)
      have hS_div_le : S / L ≤ Real.exp (lam.1 ^ q.1 / (q.1 * T ^ q.1)) := by
        rw [div_le_iff₀ hL_pos]
        calc S = Real.exp (lam.1 ^ q.1 / (q.1 * T ^ q.1)) *
              (Real.exp (-lam.1 ^ q.1 / (q.1 * T ^ q.1)) * S) := by
                have hcancel :
                    lam.1 ^ q.1 / (q.1 * T ^ q.1) + -lam.1 ^ q.1 / (q.1 * T ^ q.1) = 0 := by ring
                rw [← mul_assoc, ← Real.exp_add, hcancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp (lam.1 ^ q.1 / (q.1 * T ^ q.1)) * L :=
                mul_le_mul_of_nonneg_left hS_mul_le (Real.exp_pos _).le
      have hlog_le : Real.log (S / L) ≤ lam.1 ^ q.1 / (q.1 * T ^ q.1) := by
        have hS_div_pos : 0 < S / L := div_pos (hL_pos.trans hLS) hL_pos
        calc Real.log (S / L) ≤ Real.log (Real.exp (lam.1 ^ q.1 / (q.1 * T ^ q.1))) :=
              Real.log_le_log hS_div_pos hS_div_le
          _ = lam.1 ^ q.1 / (q.1 * T ^ q.1) := Real.log_exp _
      have hq_pos : 0 < q.1 := zero_lt_one.trans hq
      have hTq_pos : 0 < T ^ q.1 := Real.rpow_pos_of_pos hT_pos q.1
      have hTq_le : T ^ q.1 ≤ lam.1 ^ q.1 * q.1⁻¹ * (Real.log (S / L))⁻¹ := by
        have h1 : Real.log (S / L) * (q.1 * T ^ q.1) ≤ lam.1 ^ q.1 :=
          (le_div_iff₀ (mul_pos hq_pos hTq_pos)).mp hlog_le
        calc T ^ q.1 ≤ lam.1 ^ q.1 / (q.1 * Real.log (S / L)) := by
              rw [le_div_iff₀ (mul_pos hq_pos hlog_pos)]
              linarith
          _ = lam.1 ^ q.1 * q.1⁻¹ * (Real.log (S / L))⁻¹ := by
              rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
      have hinvq_pos : 0 < 1 / q.1 := one_div_pos.mpr hq_pos
      calc T = (T ^ q.1) ^ (1 / q.1) := by
            rw [← Real.rpow_mul hT_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
        _ ≤ (lam.1 ^ q.1 * q.1⁻¹ * (Real.log (S / L))⁻¹) ^ (1 / q.1) :=
            Real.rpow_le_rpow hTq_pos.le hTq_le hinvq_pos.le
        _ = (lam.1 ^ q.1) ^ (1 / q.1) * (q.1⁻¹) ^ (1 / q.1) *
              ((Real.log (S / L))⁻¹) ^ (1 / q.1) := by
            rw [Real.mul_rpow
                (mul_nonneg (Real.rpow_nonneg hlam.le _) (inv_nonneg.mpr hq_pos.le))
                (inv_nonneg.mpr hlog_pos.le),
              Real.mul_rpow (Real.rpow_nonneg hlam.le _) (inv_nonneg.mpr hq_pos.le)]
        _ = lam.1 * q.1 ^ (-(1 / q.1)) * (Real.log (S / L)) ^ (-(1 / q.1)) := by
            rw [← Real.rpow_mul hlam.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
              Real.inv_rpow hq_pos.le, Real.inv_rpow hlog_pos.le,
              Real.rpow_neg hq_pos.le, Real.rpow_neg hlog_pos.le]
    · exact le_top
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (pksUpperBoundOne_lt_top hn₀_int hn₀_nn hM).ne).mp
    hbound, hbound⟩

/-- **Maximal existence time upper bound `T^* ≤ T^*_{c_1}`:** every nonnegative mild solution up
to `T_star` with supercritical integrable initial datum satisfies `T_star ≤ pksUpperBoundOne n₀`. -/
theorem maximalExistenceTime_le_pksUpperBoundOne {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T_star : ℝ≥0∞} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo n₀ T_star n)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    T_star ≤ pksUpperBoundOne n₀ ∧ T_star.toReal ≤ (pksUpperBoundOne n₀).toReal := by
  have htc := maximalExistenceTime_le_pksCriticalTime hn hM
  have hc1 := pksCriticalTime_le_pksUpperBoundOne hn.integrable_initial hn.nonneg_initial hM
  exact ⟨htc.2.trans hc1.2, htc.1.trans hc1.1⟩

end UpperBoundOne

end Papers.arxiv_2306_07076

end
