module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_02502.AsymptoticConeMoments

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Subcubic Asymptotic Mean-Value Orders (`1 < p < 3`)

Pointwise Taylor/Hölder approximations and local/nonlocal principal-value asymptotic expansion
rates for the classical and fractional `p`-Laplacians in the subcubic regimes `2 ≤ p ≤ 3`
(global `O(‖y‖^{p-2})`), `2 < p < 3` (`O(r^{1+β})` for `0 < β < p - 2` away from critical
points), and `1 < p < 2` (`O(r^β)` for `0 < β < p - 1` away from critical points) over any
finite-dimensional real inner product space `E`.

## Main declarations

* `measure_uniformSphereMeasure_inner_eq_zero`,
  `measure_volume_inner_eq_zero`,
  `integrableOn_and_pv_sub_classicalPLaplacian_le_of_dirWeight`,
  `asympExpPLap_sub_classicalPLaplacian_le_of_dirWeight`: nullity of orthogonal
  hyperplanes on `S^{d-1}` and `E`, and directional-weight error bridges.
* `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_two_le_three_uniform`,
  `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_two_le_three`,
  `asympExp_pv_and_local_error_le_of_two_le_three`: uniform `O(‖y‖^{p-2})` pointwise
  bound and uniform local/PV expansions for `2 ≤ p ≤ 3`.
* `exists_abs_symmSecondDiffPLap_sub_hessian_ne_zero_le_of_two_lt_three`,
  `exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_two_lt_three`,
  `asympExp_pv_and_local_error_le_of_two_lt_three`,
  `asympExp_pv_and_local_error_le_of_two_lt_three_noncrit`: directional `O(‖y‖^{1+β})`
  bounds and `O(r^{1+β})` / `O(r^{1+β+p(1-s)})` expansions for `2 < p < 3` and `0 < β < p - 2`.
* `exists_abs_symmSecondDiffPLap_sub_hessian_ne_zero_le_of_one_lt_two_unif`,
  `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_one_lt_two`,
  `asympExp_pv_and_local_error_le_of_one_lt_two`: singular `1 < p < 2` directional
  `O(‖y‖^β)` bounds and `O(r^β)` / `O(r^{β+p(1-s)})` expansions for `0 < β < p - 1`.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  * Lemma 3.8 (lines 957–962), Lemma 3.9 (lines 985–992), and Theorem 3.10 (lines 1014–1024):
    `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_two_le_three`,
    `exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_two_lt_three`,
    `asympExp_pv_and_local_error_le_of_two_lt_three_noncrit`.
  * Lemma 3.11 (lines 1038–1047) and Theorem 3.12 (lines 1073–1083):
    `exists_abs_symmSecondDiffPLap_sub_hessian_le_of_one_lt_two`,
    `asympExp_pv_and_local_error_le_of_one_lt_two`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal Gradient InnerProductSpace Real Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Section 1: Orthogonal Hyperplane Nullity and Directional-Weight Bridges -/

section DirectionalWeightBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `1 ≤ dim E` and `v ≠ 0`, the equatorial hyperplane `{u ∈ S^{d-1} : ⟪v, u⟫ = 0}` has
`uniformSphereMeasure E` measure zero. -/
theorem measure_uniformSphereMeasure_inner_eq_zero (hd : 1 ≤ Module.finrank ℝ E) {v : E}
    (hv : v ≠ 0) :
    (uniformSphereMeasure E) {u : Metric.sphere (0 : E) 1 | ⟪v, (u : E)⟫_ℝ = 0} = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have hle := measureReal_uniformSphereMeasure_abs_inner_le hd hv (le_rfl : (0 : ℝ) ≤ 0)
    (by positivity)
  have hset : {u : Metric.sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ| ≤ (0 : ℝ) * ‖v‖} =
      {u : Metric.sphere (0 : E) 1 | ⟪v, (u : E)⟫_ℝ = 0} := by ext u; simp
  rw [hset, mul_zero] at hle
  exact (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp
    (le_antisymm hle measureReal_nonneg)

/-- For `1 ≤ dim E` and `v ≠ 0`, the orthogonal hyperplane `{y ∈ E : ⟪v, y⟫ = 0}` has Lebesgue
`volume` measure zero. -/
theorem measure_volume_inner_eq_zero (hd : 1 ≤ Module.finrank ℝ E) {v : E} (hv : v ≠ 0) :
    (volume : Measure E) {y : E | ⟪v, y⟫_ℝ = 0} = 0 := by
  have hball : ∀ n : ℕ,
      (volume : Measure E) (Metric.ball (0 : E) (n + 1 : ℝ) ∩ {y : E | ⟪v, y⟫_ℝ = 0}) = 0 := by
    intro n
    have hr : (0 : ℝ) < n + 1 := by positivity
    have hle := integral_norm_rpow_ball_sdiff_gradQuadCone_le hd
      (neg_lt_zero.mpr (Nat.cast_pos.mpr hd)) (le_rfl : (0 : ℝ) ≤ 0) hr hv
      (by simp only [zero_mul]; positivity)
    have hset : Metric.ball (0 : E) (n + 1 : ℝ) \ gradQuadCone 0 v =
        Metric.ball (0 : E) (n + 1 : ℝ) ∩ {y : E | ⟪v, y⟫_ℝ = 0} := by ext y; simp
    simp only [hset, Real.rpow_zero, zero_div, mul_zero, zero_mul, setIntegral_const,
      smul_eq_mul, mul_one] at hle
    have hfin : (volume : Measure E)
        (Metric.ball (0 : E) (n + 1 : ℝ) ∩ {y : E | ⟪v, y⟫_ℝ = 0}) ≠ ∞ :=
      ((measure_mono Set.inter_subset_left).trans_lt isBounded_ball.measure_lt_top).ne
    exact (measureReal_eq_zero_iff (h := hfin)).mp (le_antisymm hle measureReal_nonneg)
  have hcov : {y : E | ⟪v, y⟫_ℝ = 0} =
      ⋃ n : ℕ, Metric.ball (0 : E) (n + 1 : ℝ) ∩ {y : E | ⟪v, y⟫_ℝ = 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_ball, dist_zero_right]
    refine ⟨fun hy ↦ ?_, fun ⟨_, _, hy⟩ ↦ hy⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
    exact ⟨n, ⟨hn.trans (by linarith), hy⟩⟩
  rw [hcov]; exact measure_iUnion_null hball

private lemma integrableOn_ball_neg_pLaplaceVec_sub_dir {p : ℝ} (hp : 1 < p) {x₀ : E} {R : ℝ}
    {φ : E → ℝ} (hφ1 : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ) {x : E}
    (hx : x ∈ Metric.ball x₀ (R / 2)) {r : ℝ} (hrR : r < R / 2) :
    IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x - y) - φ x)) (Metric.ball (0 : E) r) volume := by
  have hmp : MeasurePreserving (fun y : E ↦ -y) volume volume := Measure.measurePreserving_neg _
  have hpre : (fun y : E ↦ -y) ⁻¹' Metric.ball (0 : E) r = Metric.ball (0 : E) r := by ext y; simp
  have hn := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg E).measurableEmbedding).mpr
    (integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp hφ1 hx hrR)
  rw [hpre] at hn
  exact hn.congr_fun (fun y _ ↦ by simp [sub_eq_add_neg]) isOpen_ball.measurableSet

private lemma integrable_sphere_neg_pLaplaceVec_sub_dir {p : ℝ} (hp : 1 < p) {x₀ : E} {R : ℝ}
    {φ : E → ℝ} (hφ1 : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ) {x : E}
    (hx : x ∈ Metric.ball x₀ (R / 2)) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R / 2) :
    Integrable (fun u : Metric.sphere (0 : E) 1 ↦
        pLaplaceVec p (φ (x - r • (u : E)) - φ x)) (uniformSphereMeasure E) := by
  let negS : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ) fun z hz ↦ by simpa using hz
  have hmp : MeasurePreserving negS (uniformSphereMeasure E) (uniformSphereMeasure E) :=
    ⟨(LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _,
      (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure⟩
  exact (hmp.integrable_comp_emb (Homeomorph.neg (Metric.sphere (0 : E) 1)
    |>.measurableEmbedding)).mpr
      (integrable_sphere_pLaplaceVec_sub_of_isBoundedContDiffOn hp hφ1 hx hr0 hrR) |>.congr
      (ae_of_all _ fun u ↦ by
        dsimp only [Function.comp_apply, negS]; rw [Subtype.map_coe]; simp [sub_eq_add_neg])

/-- Directional-weight pointwise-to-nonlocal bridge: if `∇ φ x ≠ 0` and the symmetric difference
remainder is bounded off `⟪∇ φ x, y⟫ ≠ 0` by `B * Ψ (‖y‖⁻¹ • y) * ‖y‖ ^ γ` with
`-(1 - s) * p < γ` and `∫_{S^{d-1}} Ψ ≤ K_dir`, then the symmetrized fractional kernel is
integrable on `ball 0 r`, the principal-value annulus integral converges as `ε → 0⁺`, and its
error against `(2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s))`
is `O(r ^ (γ + p * (1 - s)))`. -/
theorem integrableOn_and_pv_sub_classicalPLaplacian_le_of_dirWeight
    (hd : 1 ≤ Module.finrank ℝ E) {s p γ B K_dir : ℝ} (hs₁ : s < 1) (hp : 1 < p)
    (hγ : -((1 - s) * p) < γ) (hB : 0 ≤ B) {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ1 : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ) {x : E}
    (hx : x ∈ Metric.ball x₀ (R / 2)) (hv0 : ∇ φ x ≠ 0) {r : ℝ} (hr0 : 0 < r)
    (hrR : r < R / 2) {Ψ : E → ℝ} (hΨ_meas : Measurable Ψ)
    (hΨ_int : Integrable (fun u : Metric.sphere (0 : E) 1 ↦ Ψ (u : E)) (uniformSphereMeasure E))
    (hΨ_le : (∫ u : Metric.sphere (0 : E) 1, Ψ (u : E) ∂uniformSphereMeasure E) ≤ K_dir)
    (hpt : ∀ y ∈ Metric.ball (0 : E) r \ {0}, ⟪∇ φ x, y⟫_ℝ ≠ 0 →
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
        B * Ψ (‖y‖⁻¹ • y) * ‖y‖ ^ γ) :
    IntegrableOn (fun y : E ↦
        symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
      (Metric.ball (0 : E) r) volume ∧
      Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
          pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
        (𝓝[>] 0)
        (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
      |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
          (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s))| ≤
        (B * ((volume : Measure E).toSphere.real Set.univ / (2 * (γ + p * (1 - s)))) * K_dir) *
          r ^ (γ + p * (1 - s)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  set d : ℕ := Module.finrank ℝ E
  set α : ℝ := (d : ℝ) - (1 - s) * p
  let g : E → ℝ := fun y ↦ symmSecondDiffPLap p φ x y / ‖y‖ ^ α
  let h : E → ℝ := fun y ↦
    ((p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p) / ‖y‖ ^ α
  let W : E → ℝ := fun y ↦ B * (Ψ (‖y‖⁻¹ • y) * ‖y‖ ^ (γ - α))
  have hpow_ae : ∀ᵐ y ∂(volume : Measure E),
      ‖y‖ ^ p * ‖y‖ ^ α = ‖y‖ ^ ((d : ℝ) + s * p) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
    rw [← Real.rpow_add (norm_pos_iff.mpr hy)]; congr 1; dsimp [α]; ring
  have hint_h : IntegrableOn h (Metric.ball (0 : E) r) volume := by
    refine (integrableOn_ball_pLaplace_hessian_div_norm hd hs₁ hp (∇ φ x)
      (hessianOperator φ x) (fun _ ↦ hv0) hr0).congr (ae_restrict_of_ae ?_)
    filter_upwards [hpow_ae] with y hy; dsimp only [h]; rw [div_div, hy]
  have hint_J_pos := integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp hφ1 hx hrR
  have hint_J_neg := integrableOn_ball_neg_pLaplaceVec_sub_dir hp hφ1 hx hrR
  have hg_asm : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : E) r)) := by
    have hsym_asm : AEStronglyMeasurable (symmSecondDiffPLap p φ x)
        (volume.restrict (Metric.ball (0 : E) r)) :=
      ((hint_J_pos.add hint_J_neg).aestronglyMeasurable.mul
        (measurable_norm.pow_const p).inv.aestronglyMeasurable.restrict).congr
        (ae_of_all _ fun y ↦ by simp [symmSecondDiffPLap_def, div_eq_mul_inv])
    exact (hsym_asm.mul
      (measurable_norm.pow_const α).inv.aestronglyMeasurable.restrict).congr
      (ae_of_all _ fun y ↦ (div_eq_mul_inv _ _).symm)
  have hβ : -(d : ℝ) < γ - α := by dsimp [α]; linarith
  have hint_W : IntegrableOn W (Metric.ball (0 : E) r) volume :=
    (integrableOn_ball_radial_mul_unit hd hΨ_meas hΨ_int hr0 hβ).const_mul B
  have h_hyper_ae : ∀ᵐ y ∂(volume : Measure E), ⟪∇ φ x, y⟫_ℝ ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_volume_inner_eq_zero hd hv0)
  have hdiff_ae : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) r), ‖g y - h y‖ ≤ W y := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E))),
      ae_restrict_of_ae h_hyper_ae] with y hyr hy0 hy_in
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    dsimp only [g, h]
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
    calc |symmSecondDiffPLap p φ x y -
            (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| /
          ‖y‖ ^ α
        ≤ (B * Ψ (‖y‖⁻¹ • y) * ‖y‖ ^ γ) / ‖y‖ ^ α :=
          div_le_div_of_nonneg_right (hpt y ⟨hyr, hy0⟩ hy_in) (Real.rpow_nonneg hy_pos.le _)
      _ = W y := by dsimp only [W]; rw [mul_div_assoc, mul_assoc, ← Real.rpow_sub hy_pos]
  have hint_diff : IntegrableOn (fun y : E ↦ g y - h y) (Metric.ball (0 : E) r) volume :=
    hint_W.mono' (hg_asm.sub hint_h.aestronglyMeasurable) hdiff_ae
  have hint_g : IntegrableOn g (Metric.ball (0 : E) r) volume :=
    (hint_diff.add hint_h).congr_fun (fun y _ ↦ sub_add_cancel _ _) isOpen_ball.measurableSet
  refine ⟨hint_g, ?_, ?_⟩
  · refine ((tendsto_integral_annulus_of_integrableOn hint_g).const_mul (1 / 2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integral_annulus_pLaplaceVec_div_norm_eq_half_symm hp hφ1 hx hε hrR).symm
  · have hhess_val : (1 / 2) * (∫ y in Metric.ball (0 : E) r, h y) =
        (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s)) := by
      have heq : (∫ y in Metric.ball (0 : E) r, h y) =
          ∫ y in Metric.ball (0 : E) r,
            (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ /
              ‖y‖ ^ ((d : ℝ) + s * p) :=
        setIntegral_congr_ae isOpen_ball.measurableSet
          (hpow_ae.mono fun y hy _ ↦ by dsimp only [h]; rw [div_div, hy])
      rw [heq, integral_ball_hessian_div_norm_eq_classicalPLaplacian hd hs₁ hp φ x
        (fun _ ↦ hv0) hr0]; ring
    rw [← hhess_val, ← mul_sub, ← integral_sub hint_g hint_h, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), ← Real.norm_eq_abs]
    have hle := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hint_diff.norm hint_W hdiff_ae)
    have hden_pos : 0 < γ + p * (1 - s) := by linarith
    have hsig_pos : 0 < (volume : Measure E).toSphere.real Set.univ := toSphere_real_univ_pos hd
    have hW_le : (∫ y in Metric.ball (0 : E) r, W y) ≤
        B * ((volume : Measure E).toSphere.real Set.univ *
          (r ^ (γ + p * (1 - s)) / (γ + p * (1 - s))) * K_dir) := by
      dsimp only [W]
      rw [integral_const_mul, integral_ball_radial_mul_unit hd hΨ_meas hΨ_int hr0 hβ,
        show (d : ℝ) + (γ - α) = γ + p * (1 - s) by dsimp [α]; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΨ_le (by positivity)) hB
    calc (1 / 2 : ℝ) * ‖∫ y in Metric.ball (0 : E) r, g y - h y‖
        ≤ (1 / 2 : ℝ) * (B * ((volume : Measure E).toSphere.real Set.univ *
            (r ^ (γ + p * (1 - s)) / (γ + p * (1 - s))) * K_dir)) :=
          mul_le_mul_of_nonneg_left (hle.trans hW_le) (by positivity)
      _ = (B * ((volume : Measure E).toSphere.real Set.univ / (2 * (γ + p * (1 - s)))) * K_dir) *
            r ^ (γ + p * (1 - s)) := by field_simp [hden_pos.ne']

/-- Directional-weight pointwise-to-local bridge: if `∇ φ x ≠ 0` and the symmetric difference
remainder is bounded off `⟪∇ φ x, y⟫ ≠ 0` on `closedBall 0 r \ {0}` by
`B * Ψ (‖y‖⁻¹ • y) * ‖y‖ ^ γ` with `-dim E < p + γ` and `∫_{S^{d-1}} Ψ ≤ K_dir`, then both
`asympExpPLapSphere` and `asympExpPLapBall` approximate `classicalPLaplacian p φ x` to order
`O(r ^ γ)`. -/
theorem asympExpPLap_sub_classicalPLaplacian_le_of_dirWeight
    (hd : 1 ≤ Module.finrank ℝ E) {p γ B K_dir : ℝ} (hp : 1 < p)
    (hγ : -(Module.finrank ℝ E : ℝ) < p + γ) (hB : 0 ≤ B)
    {x₀ : E} {R : ℝ} {φ : E → ℝ} (hφ1 : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ)
    {x : E} (hx : x ∈ Metric.ball x₀ (R / 2)) (hv0 : ∇ φ x ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hrR : r < R / 2) {Ψ : E → ℝ} (hΨ_meas : Measurable Ψ)
    (hΨ_int : Integrable (fun u : Metric.sphere (0 : E) 1 ↦ Ψ (u : E)) (uniformSphereMeasure E))
    (hΨ_le : (∫ u : Metric.sphere (0 : E) 1, Ψ (u : E) ∂uniformSphereMeasure E) ≤ K_dir)
    (hpt : ∀ y ∈ Metric.closedBall (0 : E) r \ {0}, ⟪∇ φ x, y⟫_ℝ ≠ 0 →
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
        B * Ψ (‖y‖⁻¹ • y) * ‖y‖ ^ γ) :
    |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤
        (asympExpPLapConst p E * B * K_dir) * r ^ γ ∧
      |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤
        ((((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) /
            ((Module.finrank ℝ E : ℝ) + p + γ)) * B * K_dir) * r ^ γ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  set d : ℕ := Module.finrank ℝ E
  have ha_pos : 0 < asympExpPLapConst p E := asympExpPLapConst_pos hd (by linarith)
  constructor
  · have hint_sph_pos := integrable_sphere_pLaplaceVec_sub_of_isBoundedContDiffOn
      hp hφ1 hx hr0.le hrR
    have hint_sph_neg := integrable_sphere_neg_pLaplaceVec_sub_dir hp hφ1 hx hr0.le hrR
    have hint_sym_sph : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
        symmSecondDiffPLap p φ x (r • (u : E))) (uniformSphereMeasure E) := by
      refine ((hint_sph_pos.add hint_sph_neg).div_const (r ^ p)).congr (ae_of_all _ fun u ↦ ?_)
      simp [symmSecondDiffPLap_def, norm_smul, norm_eq_of_mem_sphere u,
        Real.norm_of_nonneg hr0.le]
    have hint_hess_sph : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
        (p - 1) * |⟪∇ φ x, r • (u : E)⟫_ℝ| ^ (p - 2) *
          ⟪hessianOperator φ x (r • (u : E)), r • (u : E)⟫_ℝ / ‖r • (u : E)‖ ^ p)
        (uniformSphereMeasure E) := by
      refine (integrable_pLaplace_hessian_uniformSphereMeasure hd hp (∇ φ x)
        (hessianOperator φ x) fun _ ↦ hv0).congr (ae_of_all _ fun u ↦ ?_)
      dsimp only
      have hnorm : ‖r • (u : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
      rw [hnorm, real_inner_smul_right, abs_mul, abs_of_nonneg hr0.le,
        Real.mul_rpow hr0.le (abs_nonneg _), map_smul, real_inner_smul_left,
        real_inner_smul_right]
      have hrp : r ^ (p - 2) * r ^ 2 = r ^ p := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]; congr 1; push_cast; ring
      symm
      rw [show (p - 1) * (r ^ (p - 2) * |⟪∇ φ x, (u : E)⟫_ℝ| ^ (p - 2)) *
            (r * (r * ⟪hessianOperator φ x (u : E), (u : E)⟫_ℝ)) =
          (r ^ (p - 2) * r ^ 2) * ((p - 1) * |⟪∇ φ x, (u : E)⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x (u : E), (u : E)⟫_ℝ) by ring, hrp,
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hr0 p).ne']
    rw [asympExpPLapSphere_eq_half_symm hr0 x hint_sph_pos,
      ← asympExpPLapConst_mul_sphere_hessian_div_eq_classicalPLaplacian hd hp φ x
        (fun _ ↦ hv0) hr0,
      ← mul_sub, ← integral_sub hint_sym_sph hint_hess_sph, abs_mul, abs_of_nonneg ha_pos.le,
      ← Real.norm_eq_abs]
    have h_sph_ae : ∀ᵐ (u : Metric.sphere (0 : E) 1) ∂(uniformSphereMeasure E),
        ⟪∇ φ x, (u : E)⟫_ℝ ≠ 0 :=
      compl_mem_ae_iff.mpr (measure_uniformSphereMeasure_inner_eq_zero hd hv0)
    have hbd_sph : ∀ᵐ (u : Metric.sphere (0 : E) 1) ∂(uniformSphereMeasure E),
        ‖symmSecondDiffPLap p φ x (r • (u : E)) -
            (p - 1) * |⟪∇ φ x, r • (u : E)⟫_ℝ| ^ (p - 2) *
              ⟪hessianOperator φ x (r • (u : E)), r • (u : E)⟫_ℝ / ‖r • (u : E)‖ ^ p‖ ≤
          (B * r ^ γ) * Ψ (u : E) := by
      filter_upwards [h_sph_ae] with u hu_in
      have hnorm : ‖r • (u : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
      have hdir : ‖r • (u : E)‖⁻¹ • (r • (u : E)) = (u : E) := by
        rw [hnorm, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      have hmem : r • (u : E) ∈ Metric.closedBall (0 : E) r \ {0} :=
        ⟨by simp [hnorm], by intro h0; rw [h0, norm_zero] at hnorm; linarith⟩
      have hru_in : ⟪∇ φ x, r • (u : E)⟫_ℝ ≠ 0 := by
        rw [real_inner_smul_right]; exact mul_ne_zero hr0.ne' hu_in
      rw [Real.norm_eq_abs]
      exact (hpt _ hmem hru_in).trans_eq (by rw [hdir, hnorm]; ring)
    have hle := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hint_sym_sph.sub hint_hess_sph).norm (hΨ_int.const_mul _) hbd_sph)
    rw [integral_const_mul] at hle
    have hle2 : (B * r ^ γ) * (∫ u, Ψ (u : E) ∂uniformSphereMeasure E) ≤ (B * r ^ γ) * K_dir :=
      mul_le_mul_of_nonneg_left hΨ_le (mul_nonneg hB (Real.rpow_nonneg hr0.le _))
    exact (mul_le_mul_of_nonneg_left (hle.trans hle2) ha_pos.le).trans_eq (by ring)
  · have hint_ball_pos := integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp hφ1 hx hrR
    have hint_ball_neg := integrableOn_ball_neg_pLaplaceVec_sub_dir hp hφ1 hx hrR
    let G₁ : E → ℝ := fun y ↦ ‖y‖ ^ p * symmSecondDiffPLap p φ x y
    let G₂ : E → ℝ := fun y ↦ (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ
    let V : E → ℝ := fun y ↦ B * (Ψ (‖y‖⁻¹ • y) * ‖y‖ ^ (p + γ))
    have hint_G₁ : IntegrableOn G₁ (Metric.ball (0 : E) r) volume := by
      refine (hint_ball_pos.add hint_ball_neg).congr (ae_restrict_of_ae ?_)
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
      dsimp only [G₁]; rw [Pi.add_apply, symmSecondDiffPLap_def]
      exact (mul_div_cancel₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) p).ne').symm
    have hint_G₂ : IntegrableOn G₂ (Metric.ball (0 : E) r) volume :=
      integrableOn_ball_pLaplace_hessian hd hp (∇ φ x) (hessianOperator φ x) (fun _ ↦ hv0) hr0
    have hint_V : IntegrableOn V (Metric.ball (0 : E) r) volume :=
      (integrableOn_ball_radial_mul_unit hd hΨ_meas hΨ_int hr0 hγ).const_mul B
    have h_hyper_ae : ∀ᵐ y ∂(volume : Measure E), ⟪∇ φ x, y⟫_ℝ ≠ 0 :=
      compl_mem_ae_iff.mpr (measure_volume_inner_eq_zero hd hv0)
    have hdiff_ae : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) r), ‖G₁ y - G₂ y‖ ≤ V y := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E))),
        ae_restrict_of_ae h_hyper_ae] with y hyr hy0 hy_in
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hG₂_eq : G₂ y = ‖y‖ ^ p * (G₂ y / ‖y‖ ^ p) :=
        (mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy_pos p).ne').symm
      rw [Real.norm_eq_abs, hG₂_eq]; dsimp only [G₁, G₂]
      rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
      calc ‖y‖ ^ p * |symmSecondDiffPLap p φ x y -
              (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p|
          ≤ ‖y‖ ^ p * (B * Ψ (‖y‖⁻¹ • y) * ‖y‖ ^ γ) := mul_le_mul_of_nonneg_left
            (hpt y ⟨Metric.ball_subset_closedBall hyr, hy0⟩ hy_in) (Real.rpow_nonneg hy_pos.le _)
        _ = V y := by
            dsimp only [V]
            rw [show ‖y‖ ^ p * (B * Ψ (‖y‖⁻¹ • y) * ‖y‖ ^ γ) =
                B * (Ψ (‖y‖⁻¹ • y) * (‖y‖ ^ p * ‖y‖ ^ γ)) by ring, ← Real.rpow_add hy_pos]
    set C_pre : ℝ := ((p + (d : ℝ)) * asympExpPLapConst p E) / ((d : ℝ) * r ^ p)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hC_pos : 0 < C_pre := div_pos (mul_pos (by linarith) ha_pos)
      (mul_pos hd_pos (Real.rpow_pos_of_pos hr0 p))
    have hvol_r := volume_real_ball_eq_toSphere_mul_rpow hd hr0
    have hvol_pos : 0 < (volume : Measure E).real (Metric.ball (0 : E) r) := by
      rw [hvol_r]
      exact mul_pos (div_pos (Real.rpow_pos_of_pos hr0 _) hd_pos) (toSphere_real_univ_pos hd)
    rw [asympExpPLapBall_eq_half_symm x hint_ball_pos,
      ← asympExpPLapBall_hessian_div_rpow_eq_classicalPLaplacian hd hp φ x (fun _ ↦ hv0) hr0]
    change |C_pre * (⨍ y in Metric.ball (0 : E) r, G₁ y) -
        C_pre * (⨍ y in Metric.ball (0 : E) r, G₂ y)| ≤ _
    rw [← mul_sub, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← integral_sub hint_G₁ hint_G₂, abs_mul, abs_mul, abs_of_nonneg hC_pos.le,
      abs_of_nonneg (inv_nonneg.mpr hvol_pos.le), ← Real.norm_eq_abs]
    have hle := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hint_G₁.sub hint_G₂).norm hint_V hdiff_ae)
    have hden_pos : 0 < (d : ℝ) + p + γ := by linarith
    have hden_pos' : 0 < (d : ℝ) + (p + γ) := by linarith
    have hsig_pos : 0 < (volume : Measure E).toSphere.real Set.univ := toSphere_real_univ_pos hd
    have hV_le : (∫ y in Metric.ball (0 : E) r, V y) ≤
        B * ((volume : Measure E).toSphere.real Set.univ *
          (r ^ ((d : ℝ) + (p + γ)) / ((d : ℝ) + (p + γ))) * K_dir) := by
      dsimp only [V]
      rw [integral_const_mul, integral_ball_radial_mul_unit hd hΨ_meas hΨ_int hr0 hγ]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΨ_le (by positivity)) hB
    calc C_pre * (((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
            ‖∫ y in Metric.ball (0 : E) r, G₁ y - G₂ y‖)
        ≤ C_pre * (((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
            (B * ((volume : Measure E).toSphere.real Set.univ *
              (r ^ ((d : ℝ) + (p + γ)) / ((d : ℝ) + (p + γ))) * K_dir))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hle.trans hV_le) (inv_nonneg.mpr hvol_pos.le)) hC_pos.le
      _ = ((((p + (d : ℝ)) * asympExpPLapConst p E) / ((d : ℝ) + p + γ)) * B * K_dir) * r ^ γ := by
          rw [hvol_r]; dsimp only [C_pre, d]
          dsimp only [d] at hd_pos hden_pos
          have hrd : r ^ (Module.finrank ℝ E : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
          have hrp : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr0 p).ne'
          have hr_split : r ^ ((Module.finrank ℝ E : ℝ) + (p + γ)) =
              r ^ (Module.finrank ℝ E : ℝ) * (r ^ p * r ^ γ) := by
            rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
          rw [hr_split, show (Module.finrank ℝ E : ℝ) + (p + γ) =
            (Module.finrank ℝ E : ℝ) + p + γ by ring]
          field_simp [hd_pos.ne', hsig_pos.ne', hrd, hrp, hden_pos.ne']

end DirectionalWeightBridges

/-! ### Shared Subcubic Taylor Helpers -/

section SubcubicHelpers

private lemma rpow_mul_pow_of_nonneg_subcubic {t q : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≠ 0)
    (hqk : 0 < q + (k : ℝ)) : t ^ q * t ^ k = t ^ (q + (k : ℝ)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_pow hk, mul_zero, Real.zero_rpow hqk.ne']
  · rw [← Real.rpow_natCast t k, ← Real.rpow_add ht_pos]

private lemma quad_rpow_le_of_le_mul_sq {M y q α : ℝ} (hM0 : 0 ≤ M) (hy0 : 0 < y)
    (hα0 : 0 ≤ α) (hq : |q| ≤ M * y ^ 2) :
    |q| ^ α ≤ M ^ α * y ^ (2 * α) := by
  calc |q| ^ α ≤ (M * y ^ 2) ^ α := Real.rpow_le_rpow (abs_nonneg q) hq hα0
    _ = M ^ α * (y ^ (2 : ℝ)) ^ α := by rw [Real.mul_rpow hM0 (sq_nonneg y), Real.rpow_two]
    _ = M ^ α * y ^ (2 * α) := by rw [← Real.rpow_mul hy0.le]

private lemma fourthOrderTaylor_subcubic_decomp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {M : ℝ}
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hM : boundedContDiffNorm 4 (Metric.ball x₀ R) φ ≤ M)
    {x y : E} (hx : x ∈ Metric.ball x₀ (R / 2)) (hy : y ∈ Metric.ball (0 : E) (R / 2) \ {0}) :
    ∃ B c e₁ e₂ : ℝ, 2 * B = ⟪hessianOperator φ x y, y⟫_ℝ ∧
      φ (x + y) - φ x = ⟪∇ φ x, y⟫_ℝ + (B + c + e₁) ∧
      φ (x - y) - φ x = -⟪∇ φ x, y⟫_ℝ + (B - c + e₂) ∧
      0 < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ |⟪∇ φ x, y⟫_ℝ| ≤ M * ‖y‖ ∧ |e₁| + |e₂| ≤ (1 / 12) * M * ‖y‖ ^ 4 ∧
      |2 * B + e₁ + e₂| ≤ 2 * M * ‖y‖ ^ 2 ∧ |2 * c + e₁ - e₂| ≤ M * ‖y‖ ^ 3 ∧
      |B + c + e₁| ≤ M * ‖y‖ ^ 2 ∧ |B - c + e₂| ≤ M * ‖y‖ ^ 2 := by
  have hy_lt : ‖y‖ < R / 2 := by simpa [mem_ball_zero_iff] using hy.1
  obtain ⟨hpos_eq, hneg_eq, _, hy1, ha, he_sum, h2B, h2c, hBce1, hBce2⟩ :=
    fourthOrderTaylor_bounds hR hφ hM hx hy_lt
  exact ⟨(1 / 2 : ℝ) * ⟪hessianOperator φ x y, y⟫_ℝ, cubicTerm φ x y,
    φ (x + y) - φ x - ⟪∇ φ x, y⟫_ℝ - (1 / 2 : ℝ) * ⟪hessianOperator φ x y, y⟫_ℝ - cubicTerm φ x y,
    φ (x - y) - φ x - -⟪∇ φ x, y⟫_ℝ - (1 / 2 : ℝ) * ⟪hessianOperator φ x y, y⟫_ℝ -
      -cubicTerm φ x y,
    by ring, hpos_eq, hneg_eq, norm_pos_iff.mpr hy.2, hy1, ha, he_sum, h2B, h2c, hBce1, hBce2⟩

private lemma two_le_fourth_remainder_le {p M a y esum : ℝ} (hp2 : 2 ≤ p) (hM0 : 0 ≤ M)
    (hy0 : 0 < y) (ha : |a| ≤ M * y) (he : 0 ≤ esum) (hesum : esum ≤ (1 / 12) * M * y ^ 4) :
    (p - 1) * |a| ^ (p - 2) * esum ≤ ((p - 1) / 12) * M ^ (p - 1) * y ^ (p + 2) := by
  have ha2 := Real.rpow_le_rpow (abs_nonneg a) ha (by linarith : 0 ≤ p - 2)
  calc (p - 1) * |a| ^ (p - 2) * esum = (p - 1) * (|a| ^ (p - 2) * esum) := by ring
    _ ≤ (p - 1) * ((M * y) ^ (p - 2) * ((1 / 12) * M * y ^ 4)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul ha2 hesum he (Real.rpow_nonneg (mul_nonneg hM0 hy0.le) _)) (by linarith)
    _ = ((p - 1) / 12) * (M ^ (p - 2) * M ^ 1) * (y ^ (p - 2) * y ^ 4) := by
        rw [Real.mul_rpow hM0 hy0.le, pow_one]; ring
    _ = ((p - 1) / 12) * M ^ (p - 1) * y ^ (p + 2) := by
        rw [rpow_mul_pow_of_nonneg_subcubic hM0 one_ne_zero (by push_cast; linarith),
          rpow_mul_pow_of_nonneg_subcubic hy0.le (by norm_num) (by push_cast; linarith)]
        push_cast; ring_nf

private lemma combine_pv_and_local_ball {α : Type*} {S : Set α} {P_int P_tendsto : ℝ → α → Prop}
    {E_pv E_sph E_ball : ℝ → α → ℝ} {γ s p R : ℝ}
    (hpv : ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : α}, x ∈ S →
      P_int r x ∧ P_tendsto r x ∧ E_pv r x ≤ C * r ^ (γ + p * (1 - s)))
    (hloc : ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : α}, x ∈ S →
      E_sph r x ≤ C * r ^ γ ∧ E_ball r x ≤ C * r ^ γ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : α}, x ∈ S →
      P_tendsto r x ∧ E_pv r x ≤ C * r ^ (γ + p * (1 - s)) ∧
        E_sph r x ≤ C * r ^ γ ∧ E_ball r x ≤ C * r ^ γ := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hpv; obtain ⟨C₂, _, hC₂⟩ := hloc
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, fun {r} hr0 hrR {x} hx ↦ ?_⟩
  obtain ⟨_, ht, he⟩ := hC₁ hr0 hrR hx; obtain ⟨hs, hb⟩ := hC₂ hr0 hrR hx
  exact ⟨ht, he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)),
    hs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _)),
    hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _))⟩

end SubcubicHelpers

/-! ### Section 2: Uniform `O(‖y‖^{p-2})` Regime `2 ≤ p ≤ 3` -/

section TwoLeThreeUniform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Uniform-in-`(p, M)` global `O(‖y‖^{p-2})` Taylor bound on `symmSecondDiffPLap p φ x y` for
`2 ≤ p ≤ 3` and `boundedContDiffNorm 4 (ball x₀ R) φ ≤ M`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_le_of_two_le_three_uniform
    {p M : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (hM0 : 0 ≤ M) :
    ∃ C > 0, ∀ {x₀ : E} {R : ℝ}, R < 1 →
      ∀ {φ : E → ℝ}, IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ →
        boundedContDiffNorm 4 (Metric.ball x₀ R) φ ≤ M →
        ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) → y ∈ Metric.ball (0 : E) (R / 2) \ {0} →
          |symmSecondDiffPLap p φ x y -
              (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
                ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤ C * ‖y‖ ^ (p - 2) := by
  obtain ⟨C₀, hC₀_pos, hsym₀⟩ := abs_pLaplaceVec_symmPair_le_of_two_le_three hp2 hp3
  have hp1_nn : 0 ≤ p - 1 := by linarith
  let C : ℝ := ((p - 1) / 12 + 2 * C₀) * M ^ (p - 1) + 1
  refine ⟨C, by dsimp [C]; positivity, fun {x₀ R} hR {φ} hφ hM {x y} hx hy ↦ ?_⟩
  obtain ⟨B, c, e₁, e₂, h2B_eq, hpos_eq, hneg_eq, hy_pos, hy1, ha, he_sum, _, _, hBce1, hBce2⟩ :=
    fourthOrderTaylor_subcubic_decomp hR hφ hM hx hy
  set a := ⟪∇ φ x, y⟫_ℝ
  have hsym := hsym₀ a B c e₁ e₂
  rw [← hpos_eq, ← hneg_eq] at hsym
  nth_rw 1 [h2B_eq] at hsym
  have hy_exp : ‖y‖ ^ (p + 2) ≤ ‖y‖ ^ (2 * p - 2) :=
    Real.rpow_le_rpow_of_exponent_ge hy_pos hy1 (by linarith)
  have ht1 : (p - 1) * |a| ^ (p - 2) * (|e₁| + |e₂|) ≤
      ((p - 1) / 12) * M ^ (p - 1) * ‖y‖ ^ (2 * p - 2) :=
    (two_le_fourth_remainder_le hp2 hM0 hy_pos ha (by positivity) he_sum).trans
      (mul_le_mul_of_nonneg_left hy_exp (by positivity))
  have ht2 : C₀ * (|B + c + e₁| ^ (p - 1) + |B - c + e₂| ^ (p - 1)) ≤
      2 * C₀ * M ^ (p - 1) * ‖y‖ ^ (2 * p - 2) := by
    have h1 := quad_rpow_le_of_le_mul_sq hM0 hy_pos hp1_nn hBce1
    have h2 := quad_rpow_le_of_le_mul_sq hM0 hy_pos hp1_nn hBce2
    rw [show 2 * (p - 1) = 2 * p - 2 by ring] at h1 h2
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₀_pos.le).trans_eq (by ring)
  have hnum : |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
        (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ| ≤
      C * ‖y‖ ^ (2 * p - 2) := by
    have hC_ge : ((p - 1) / 12 + 2 * C₀) * M ^ (p - 1) ≤ C := by dsimp only [C]; linarith
    exact (hsym.trans (add_le_add ht1 ht2)).trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hy_pos.le _)))
  rw [symmSecondDiffPLap_def, ← sub_div, abs_div, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
  exact (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hy_pos.le _)).trans_eq
    (by rw [mul_div_assoc, ← Real.rpow_sub hy_pos, show 2 * p - 2 - p = p - 2 by ring])

/-- Global `O(‖y‖^{p-2})` Taylor bound on `symmSecondDiffPLap p φ x y` for `2 ≤ p ≤ 3` and
`φ ∈ C_b^4(ball x₀ R)` (`R < 1`). -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_le_of_two_le_three
    {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) → y ∈ Metric.ball (0 : E) (R / 2) \ {0} →
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤ C * ‖y‖ ^ (p - 2) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_symmSecondDiffPLap_sub_hessian_le_of_two_le_three_uniform
    (E := E) hp2 hp3 (boundedContDiffNorm_nonneg 4 (Metric.ball x₀ R) φ)
  exact ⟨C, hC_pos, fun hx hy ↦ hC hR hφ le_rfl hx hy⟩

/-- Center specialization (`x = x₀`) of
`exists_abs_symmSecondDiffPLap_sub_hessian_le_of_two_le_three`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_le_of_two_le_three_center
    {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) {x : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x R) φ) :
    ∃ C > 0, ∀ y ∈ Metric.ball (0 : E) (R / 2) \ {0},
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤ C * ‖y‖ ^ (p - 2) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_le_of_two_le_three hp2 hp3 hR hφ
  refine ⟨C, hC_pos, fun y hy ↦ ?_⟩
  have hR2_pos : 0 < R / 2 := (norm_nonneg y).trans_lt (by simpa [mem_ball_zero_iff] using hy.1)
  exact hC (Metric.mem_ball_self hR2_pos) hy

end TwoLeThreeUniform

section TwoLeThreeUniformAsymptotic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform nonlocal principal-value expansion of order `O(r^{p - 2 + p(1-s)})` for `2 ≤ p ≤ 3`
without gradient non-vanishing hypotheses. -/
theorem exists_pv_integral_ball_sub_classicalPLaplacian_le_of_two_le_three
    (hd : 1 ≤ Module.finrank ℝ E) {s p : ℝ} (hs₁ : s < 1) (hp2 : 2 ≤ p) (hp3 : p ≤ 3)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      IntegrableOn (fun y : E ↦
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
        (Metric.ball (0 : E) r) volume ∧
        Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
            pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
          (𝓝[>] 0)
          (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
        |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
            (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
              r ^ (p * (1 - s))| ≤ C * r ^ (p - 2 + p * (1 - s)) := by
  obtain ⟨B, hB_pos, hB⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_le_of_two_le_three hp2 hp3 hR hφ
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hp1 : 1 < p := by linarith
  have hγ : -((1 - s) * p) < p - 2 := by nlinarith
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hd
  have hv1_pos : 0 < (volume : Measure E).real (Metric.ball (0 : E) 1) := by
    rw [volume_real_ball_eq_toSphere_mul_rpow hd one_pos]
    exact mul_pos (div_pos (by positivity) hd_pos) (toSphere_real_univ_pos hd)
  have hden : 0 < p - 2 + p * (1 - s) := by nlinarith
  refine ⟨(((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (Metric.ball (0 : E) 1)) /
      (2 * (p - 2 + p * (1 - s)))) * B, by positivity, fun {r} hr0 hrR {x} hx ↦ ?_⟩
  exact integrableOn_and_pv_sub_classicalPLaplacian_le_of_pointwise hd hs₁ hp1 hγ
    (hφ.of_le (by norm_num)) hx hr0 hrR (fun hp_lt ↦ absurd hp_lt (by linarith)) fun y hy ↦
      hB hx ⟨Metric.ball_subset_ball hrR.le hy.1, hy.2⟩

/-- Uniform local sphere and ball expansions of order `O(r^{p - 2})` for `2 ≤ p ≤ 3` without
gradient non-vanishing hypotheses. -/
theorem exists_asympExpPLap_sub_classicalPLaplacian_le_of_two_le_three
    (hd : 1 ≤ Module.finrank ℝ E) {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (p - 2) ∧
        |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (p - 2) := by
  obtain ⟨B, hB_pos, hB⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_le_of_two_le_three hp2 hp3 hR hφ
  have hp1 : 1 < p := by linarith
  have ha_pos : 0 < asympExpPLapConst p E := asympExpPLapConst_pos hd (by linarith)
  let C₁ : ℝ := asympExpPLapConst p E * B
  let C₂ : ℝ := (((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) /
      ((Module.finrank ℝ E : ℝ) + p + (p - 2))) * B
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun {r} hr0 hrR {x} hx ↦ ?_⟩
  obtain ⟨hsph, hball⟩ := asympExpPLap_sub_classicalPLaplacian_le_of_pointwise (γ := p - 2)
    hd hp1 (by linarith) (hφ.of_le (by norm_num)) hx hr0 hrR
    (fun hp_lt ↦ absurd hp_lt (by linarith)) fun y hy ↦ by
      have hy_lt : ‖y‖ < R / 2 := (mem_closedBall_zero_iff.mp hy.1).trans_lt hrR
      exact hB hx ⟨by simpa [mem_ball_zero_iff] using hy_lt, hy.2⟩
  exact ⟨hsph.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)),
    hball.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _))⟩

/-- Combined uniform nonlocal PV and local sphere/ball expansions of order `p - 2` for
`2 ≤ p ≤ 3`. -/
theorem asympExp_pv_and_local_error_le_of_two_le_three
    (hd : 1 ≤ Module.finrank ℝ E) {s p : ℝ} (hs₁ : s < 1) (hp2 : 2 ≤ p) (hp3 : p ≤ 3)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
          pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
        (𝓝[>] 0)
        (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
        |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
            (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
              r ^ (p * (1 - s))| ≤ C * r ^ (p - 2 + p * (1 - s)) ∧
        |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (p - 2) ∧
        |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (p - 2) :=
  combine_pv_and_local_ball
    (exists_pv_integral_ball_sub_classicalPLaplacian_le_of_two_le_three hd hs₁ hp2 hp3 hR hφ)
    (exists_asympExpPLap_sub_classicalPLaplacian_le_of_two_le_three hd hp2 hp3 hR hφ)

end TwoLeThreeUniformAsymptotic

/-! ### Section 3: Non-Critical Subcubic Regime `2 < p < 3` -/

section TwoLtThreePointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Uniform-in-`(p, β, M)` directional `(1 + β)`-order Taylor bound on `symmSecondDiffPLap p φ x y`
for `2 < p < 3` and `0 < β < p - 2`, valid for every `y ∈ ball 0 (R / 2) \ {0}` with
`⟪∇ φ x, y⟫ ≠ 0`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_ne_zero_le_of_two_lt_three_unif
    {p β M : ℝ} (hp2 : 2 < p) (hp3 : p < 3) (hβ0 : 0 < β) (hβ2 : β < p - 2) (hM0 : 0 ≤ M) :
    ∃ C > 0, ∀ {x₀ : E} {R : ℝ}, R < 1 →
      ∀ {φ : E → ℝ}, IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ →
        boundedContDiffNorm 4 (Metric.ball x₀ R) φ ≤ M →
        ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) → y ∈ Metric.ball (0 : E) (R / 2) \ {0} →
          ⟪∇ φ x, y⟫_ℝ ≠ 0 →
          |symmSecondDiffPLap p φ x y -
              (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
                ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
            C * (1 + |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3) +
              |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3 - β)) * ‖y‖ ^ (1 + β) := by
  obtain ⟨C₂, hC₂_pos, hhom⟩ := abs_pLaplaceVec_homog_secondTaylor_le hp2 hp3 hβ0 hβ2
  have hp2_nn : 0 ≤ p - 2 := by linarith
  have hp1_nn : 0 ≤ p - 1 := by linarith
  let C : ℝ := max (((p - 1) / 12) * M ^ (p - 1))
    (max ((p - 1) * (p - 2) * M ^ 2) (2 * C₂ * M ^ (2 + β))) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max (((p - 1) / 12) * M ^ (p - 1))
        (max ((p - 1) * (p - 2) * M ^ 2) (2 * C₂ * M ^ (2 + β))) :=
      le_max_of_le_left (by positivity)
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun {x₀ R} hR {φ} hφ hM {x y} hx hy ha_ne ↦ ?_⟩
  obtain ⟨B, c, e₁, e₂, h2B_eq, hpos_eq, hneg_eq, hy_pos, hy1, ha, he_sum, h2B, h2c, hBce1,
    hBce2⟩ := fourthOrderTaylor_subcubic_decomp hR hφ hM hx hy
  set a := ⟪∇ φ x, y⟫_ℝ
  have hrem_pos := hhom a (B + c + e₁) ha_ne
  have hrem_neg := hhom (-a) (B - c + e₂) (neg_ne_zero.mpr ha_ne)
  rw [pLaplaceVec_neg, abs_neg, ← hneg_eq] at hrem_neg
  rw [← hpos_eq] at hrem_pos
  set R₁ := pLaplaceVec p (φ (x + y) - φ x) - pLaplaceVec p a -
    (p - 1) * |a| ^ (p - 2) * (B + c + e₁) -
    ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a * (B + c + e₁) ^ 2
  set R₂ := pLaplaceVec p (φ (x - y) - φ x) - -pLaplaceVec p a -
    (p - 1) * |a| ^ (p - 2) * (B - c + e₂) -
    ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * (-a) * (B - c + e₂) ^ 2
  have hident : pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
      (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ =
      (p - 1) * |a| ^ (p - 2) * (e₁ + e₂) +
        ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a *
          ((2 * B + e₁ + e₂) * (2 * c + e₁ - e₂)) + (R₁ + R₂) := by
    rw [← h2B_eq]; dsimp only [R₁, R₂]; ring
  have hy_decomp : y = ‖y‖ • (‖y‖⁻¹ • y) := by
    rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
  have ha_dir : ∀ q : ℝ, |a| ^ q = |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ q * ‖y‖ ^ q := fun q ↦ by
    conv_lhs => rw [show a = ⟪∇ φ x, y⟫_ℝ from rfl, hy_decomp, real_inner_smul_right,
      abs_mul, abs_of_nonneg hy_pos.le]
    rw [Real.mul_rpow hy_pos.le (abs_nonneg _), mul_comm]
  have hy_exp : ‖y‖ ^ (p + 2) ≤ ‖y‖ ^ (p + 1 + β) :=
    Real.rpow_le_rpow_of_exponent_ge hy_pos hy1 (by linarith)
  have ht1 : |(p - 1) * |a| ^ (p - 2) * (e₁ + e₂)| ≤
      (((p - 1) / 12) * M ^ (p - 1)) * ‖y‖ ^ (p + 1 + β) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp1_nn,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
    exact (two_le_fourth_remainder_le hp2.le hM0 hy_pos ha (abs_nonneg _)
      ((abs_add_le _ _).trans he_sum)).trans (mul_le_mul_of_nonneg_left hy_exp (by positivity))
  have ht2 : |((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a *
        ((2 * B + e₁ + e₂) * (2 * c + e₁ - e₂))| ≤
      ((p - 1) * (p - 2) * M ^ 2) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3) * ‖y‖ ^ (p + 1 + β) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
    have ha41 : |a| ^ (p - 4) * |a| = |a| ^ (p - 3) := by
      rw [← Real.rpow_add_one (abs_pos.mpr ha_ne).ne', show p - 4 + 1 = p - 3 by ring]
    have hprod_Bc : |2 * B + e₁ + e₂| * |2 * c + e₁ - e₂| ≤ (2 * M * ‖y‖ ^ 2) * (M * ‖y‖ ^ 3) :=
      mul_le_mul h2B h2c (abs_nonneg _) (by positivity)
    calc ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * |a| *
            (|2 * B + e₁ + e₂| * |2 * c + e₁ - e₂|)
        = ((p - 1) * (p - 2) / 2) * |a| ^ (p - 3) *
            (|2 * B + e₁ + e₂| * |2 * c + e₁ - e₂|) := by
          rw [mul_assoc ((p - 1) * (p - 2) / 2), ha41]
      _ ≤ ((p - 1) * (p - 2) / 2) * |a| ^ (p - 3) * ((2 * M * ‖y‖ ^ 2) * (M * ‖y‖ ^ 3)) :=
          mul_le_mul_of_nonneg_left hprod_Bc (by positivity)
      _ = ((p - 1) * (p - 2) * M ^ 2) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3) *
            (‖y‖ ^ (p - 3) * ‖y‖ ^ 5) := by rw [ha_dir (p - 3)]; ring
      _ = ((p - 1) * (p - 2) * M ^ 2) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3) * ‖y‖ ^ (p + 2) := by
          rw [rpow_mul_pow_of_nonneg_subcubic hy_pos.le (by norm_num) (by push_cast; linarith)]
          push_cast; ring_nf
      _ ≤ ((p - 1) * (p - 2) * M ^ 2) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3) * ‖y‖ ^ (p + 1 + β) :=
          mul_le_mul_of_nonneg_left hy_exp (by positivity)
  have ht3 : |R₁ + R₂| ≤
      (2 * C₂ * M ^ (2 + β)) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3 - β) * ‖y‖ ^ (p + 1 + β) := by
    have hq1 := quad_rpow_le_of_le_mul_sq hM0 hy_pos (by linarith : 0 ≤ 2 + β) hBce1
    have hq2 := quad_rpow_le_of_le_mul_sq hM0 hy_pos (by linarith : 0 ≤ 2 + β) hBce2
    rw [show 2 * (2 + β) = 4 + 2 * β by ring] at hq1 hq2
    calc |R₁ + R₂| ≤ |R₁| + |R₂| := abs_add_le _ _
      _ ≤ C₂ * |a| ^ (p - 3 - β) * |B + c + e₁| ^ (2 + β) +
            C₂ * |a| ^ (p - 3 - β) * |B - c + e₂| ^ (2 + β) := add_le_add hrem_pos hrem_neg
      _ = (C₂ * |a| ^ (p - 3 - β)) * (|B + c + e₁| ^ (2 + β) + |B - c + e₂| ^ (2 + β)) := by ring
      _ ≤ (C₂ * |a| ^ (p - 3 - β)) *
            (M ^ (2 + β) * ‖y‖ ^ (4 + 2 * β) + M ^ (2 + β) * ‖y‖ ^ (4 + 2 * β)) :=
          mul_le_mul_of_nonneg_left (add_le_add hq1 hq2) (by positivity)
      _ = (2 * C₂ * M ^ (2 + β)) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3 - β) *
            (‖y‖ ^ (p - 3 - β) * ‖y‖ ^ (4 + 2 * β)) := by rw [ha_dir (p - 3 - β)]; ring
      _ = (2 * C₂ * M ^ (2 + β)) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3 - β) * ‖y‖ ^ (p + 1 + β) := by
          rw [← Real.rpow_add hy_pos]; congr 2; ring
  have hC1 : ((p - 1) / 12) * M ^ (p - 1) ≤ C := by
    dsimp [C]; linarith [le_max_left (((p - 1) / 12) * M ^ (p - 1))
      (max ((p - 1) * (p - 2) * M ^ 2) (2 * C₂ * M ^ (2 + β)))]
  have hC2 : (p - 1) * (p - 2) * M ^ 2 ≤ C := by
    have h1 := le_max_left ((p - 1) * (p - 2) * M ^ 2) (2 * C₂ * M ^ (2 + β))
    have h2 := le_max_right (((p - 1) / 12) * M ^ (p - 1))
      (max ((p - 1) * (p - 2) * M ^ 2) (2 * C₂ * M ^ (2 + β)))
    dsimp [C]; linarith
  have hC3 : 2 * C₂ * M ^ (2 + β) ≤ C := by
    have h1 := le_max_right ((p - 1) * (p - 2) * M ^ 2) (2 * C₂ * M ^ (2 + β))
    have h2 := le_max_right (((p - 1) / 12) * M ^ (p - 1))
      (max ((p - 1) * (p - 2) * M ^ 2) (2 * C₂ * M ^ (2 + β)))
    dsimp [C]; linarith
  have hnum : |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
        (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ| ≤
      C * (1 + |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3) +
        |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3 - β)) * ‖y‖ ^ (p + 1 + β) := by
    rw [hident]
    calc |(p - 1) * |a| ^ (p - 2) * (e₁ + e₂) +
            ((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a *
              ((2 * B + e₁ + e₂) * (2 * c + e₁ - e₂)) + (R₁ + R₂)|
        ≤ (|(p - 1) * |a| ^ (p - 2) * (e₁ + e₂)| +
            |((p - 1) * (p - 2) / 2) * |a| ^ (p - 4) * a *
              ((2 * B + e₁ + e₂) * (2 * c + e₁ - e₂))|) + |R₁ + R₂| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ (((p - 1) / 12) * M ^ (p - 1)) * ‖y‖ ^ (p + 1 + β) +
            ((p - 1) * (p - 2) * M ^ 2) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3) * ‖y‖ ^ (p + 1 + β) +
            (2 * C₂ * M ^ (2 + β)) * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3 - β) *
              ‖y‖ ^ (p + 1 + β) := by linarith
      _ ≤ C * ‖y‖ ^ (p + 1 + β) + C * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3) * ‖y‖ ^ (p + 1 + β) +
            C * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3 - β) * ‖y‖ ^ (p + 1 + β) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hy_pos.le _))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (by positivity))
              (Real.rpow_nonneg hy_pos.le _)))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 (by positivity))
              (Real.rpow_nonneg hy_pos.le _))
      _ = C * (1 + |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3) +
            |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3 - β)) * ‖y‖ ^ (p + 1 + β) := by ring
  rw [symmSecondDiffPLap_def, ← sub_div, abs_div, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
  exact (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hy_pos.le _)).trans_eq
    (by rw [mul_div_assoc, ← Real.rpow_sub hy_pos, show p + 1 + β - p = 1 + β by ring])

/-- Directional `(1 + β)`-order Taylor bound on `symmSecondDiffPLap p φ x y` for `2 < p < 3`,
`0 < β < p - 2`, and `φ ∈ C_b^4(ball x₀ R)` (`R < 1`) whenever `⟪∇ φ x, y⟫ ≠ 0`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_ne_zero_le_of_two_lt_three
    {p β : ℝ} (hp2 : 2 < p) (hp3 : p < 3) (hβ0 : 0 < β) (hβ2 : β < p - 2)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) → y ∈ Metric.ball (0 : E) (R / 2) \ {0} →
      ⟪∇ φ x, y⟫_ℝ ≠ 0 →
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
        C * (1 + |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3) +
          |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3 - β)) * ‖y‖ ^ (1 + β) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_ne_zero_le_of_two_lt_three_unif
      (E := E) hp2 hp3 hβ0 hβ2 (boundedContDiffNorm_nonneg 4 (Metric.ball x₀ R) φ)
  exact ⟨C, hC_pos, fun hx hy ha ↦ hC hR hφ le_rfl hx hy ha⟩

/-- Uniform-in-`(p, β, M)` `(1 + β)`-order Taylor bound inside the non-singular cone
`gradQuadCone (iteratedFDerivSupNorm 2 (ball x₀ R) φ) (∇ φ x)` for `2 < p < 3` and
`0 < β < p - 2`. -/
theorem exists_symmSecondDiffPLap_sub_hessian_cone_le_of_two_lt_three_unif
    {p β M : ℝ} (hp2 : 2 < p) (hp3 : p < 3) (hβ0 : 0 < β) (hβ2 : β < p - 2) (hM0 : 0 ≤ M) :
    ∃ C > 0, ∀ {x₀ : E} {R : ℝ}, R < 1 →
      ∀ {φ : E → ℝ}, IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ →
        boundedContDiffNorm 4 (Metric.ball x₀ R) φ ≤ M →
        ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) →
          y ∈ (Metric.ball (0 : E) (R / 2) \ {0}) ∩
              gradQuadCone (iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ) (∇ φ x) →
          |symmSecondDiffPLap p φ x y -
              (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
                ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
            C * (1 + |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3) +
              |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3 - β)) * ‖y‖ ^ (1 + β) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_ne_zero_le_of_two_lt_three_unif
      (E := E) hp2 hp3 hβ0 hβ2 hM0
  exact ⟨C, hC_pos, fun {_ _} hR {_} hφ hM {_ _} hx ⟨hy, hy_cone⟩ ↦
    hC hR hφ hM hx hy
      (inner_ne_zero_of_mem_gradQuadCone (iteratedFDerivSupNorm_nonneg 2 _ _) hy_cone)⟩

/-- Cone `(1 + β)`-order Taylor bound on `symmSecondDiffPLap p φ x y` in
`gradQuadCone (iteratedFDerivSupNorm 2 (ball x₀ R) φ) (∇ φ x)` for `2 < p < 3` and
`0 < β < p - 2`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_two_lt_three
    {p β : ℝ} (hp2 : 2 < p) (hp3 : p < 3) (hβ0 : 0 < β) (hβ2 : β < p - 2)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) →
      y ∈ (Metric.ball (0 : E) (R / 2) \ {0}) ∩
          gradQuadCone (iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ) (∇ φ x) →
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
        C * (1 + |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3) +
          |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3 - β)) * ‖y‖ ^ (1 + β) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_symmSecondDiffPLap_sub_hessian_cone_le_of_two_lt_three_unif
    (E := E) hp2 hp3 hβ0 hβ2 (boundedContDiffNorm_nonneg 4 (Metric.ball x₀ R) φ)
  exact ⟨C, hC_pos, fun hx hy ↦ hC hR hφ le_rfl hx hy⟩

/-- Center specialization (`x = x₀`) of
`exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_two_lt_three`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_two_lt_three_center
    {p β : ℝ} (hp2 : 2 < p) (hp3 : p < 3) (hβ0 : 0 < β) (hβ2 : β < p - 2)
    {x : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x R) φ) :
    ∃ C > 0, ∀ y ∈ (Metric.ball (0 : E) (R / 2) \ {0}) ∩
        gradQuadCone (iteratedFDerivSupNorm 2 (Metric.ball x R) φ) (∇ φ x),
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
        C * (1 + |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3) +
          |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 3 - β)) * ‖y‖ ^ (1 + β) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_cone_le_of_two_lt_three hp2 hp3 hβ0 hβ2 hR hφ
  refine ⟨C, hC_pos, fun y hy ↦ ?_⟩
  have hR2_pos : 0 < R / 2 :=
    (norm_nonneg y).trans_lt (by simpa [mem_ball_zero_iff] using hy.1.1)
  exact hC (Metric.mem_ball_self hR2_pos) hy

end TwoLtThreePointwise

section TwoLtThreeAsymptotic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma exists_sphere_dirWeight_two_lt_three (hd : 1 ≤ Module.finrank ℝ E)
    {p β m : ℝ} (hp3 : p < 3) (hβ0 : 0 < β) (hβ2 : β < p - 2) (hm : 0 < m) :
    ∃ K_dir > 0, ∀ {v : E}, m ≤ ‖v‖ →
      Measurable (fun z : E ↦ 1 + |⟪v, z⟫_ℝ| ^ (p - 3) + |⟪v, z⟫_ℝ| ^ (p - 3 - β)) ∧
        Integrable (fun u : Metric.sphere (0 : E) 1 ↦
            1 + |⟪v, (u : E)⟫_ℝ| ^ (p - 3) + |⟪v, (u : E)⟫_ℝ| ^ (p - 3 - β))
          (uniformSphereMeasure E) ∧
        (∫ u : Metric.sphere (0 : E) 1,
            (1 + |⟪v, (u : E)⟫_ℝ| ^ (p - 3) + |⟪v, (u : E)⟫_ℝ| ^ (p - 3 - β))
            ∂uniformSphereMeasure E) ≤ K_dir := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have hm1_pos := unitSphereProjMoment_pos hd (by linarith : -1 < p - 3)
  have hm2_pos := unitSphereProjMoment_pos hd (by linarith : -1 < p - 3 - β)
  let K_dir : ℝ := 1 + unitSphereProjMoment E (p - 3) * m ^ (p - 3) +
    unitSphereProjMoment E (p - 3 - β) * m ^ (p - 3 - β)
  have hK_pos : 0 < K_dir := by
    have := Real.rpow_pos_of_pos hm (p - 3); have := Real.rpow_pos_of_pos hm (p - 3 - β)
    dsimp [K_dir]; positivity
  refine ⟨K_dir, hK_pos, fun {v} hv ↦ ?_⟩
  have hv0 : v ≠ 0 := norm_pos_iff.mp (hm.trans_le hv)
  have hint1 := integrable_abs_inner_rpow_uniformSphereMeasure (α := p - 3) hd
    (by linarith) fun _ ↦ hv0
  have hint2 := integrable_abs_inner_rpow_uniformSphereMeasure (α := p - 3 - β) hd
    (by linarith) fun _ ↦ hv0
  refine ⟨(measurable_const.add ((continuous_const.inner continuous_id).abs.measurable.pow_const
    _)).add ((continuous_const.inner continuous_id).abs.measurable.pow_const _),
    ((integrable_const 1).add hint1).add hint2, ?_⟩
  have hadd12 := integral_add ((integrable_const (1 : ℝ)).add hint1) hint2
  have hadd1 := integral_add (integrable_const (1 : ℝ)) hint1
  dsimp only [Pi.add_apply] at hadd12 hadd1
  rw [hadd12, hadd1, integral_const, probReal_univ, one_smul,
    integral_abs_inner_rpow_uniformSphereMeasure hd (by linarith) fun _ ↦ hv0,
    integral_abs_inner_rpow_uniformSphereMeasure hd (by linarith) fun _ ↦ hv0]
  dsimp only [K_dir]
  linarith [mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hm hv (by linarith : p - 3 ≤ 0)) hm1_pos.le,
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hm hv (by linarith : p - 3 - β ≤ 0)) hm2_pos.le]

/-- Nonlocal principal-value expansion of order `O(r ^ (1 + β + p * (1 - s)))` for `2 < p < 3` and
`0 < β < p - 2` away from critical points (`0 < gradInfNorm (ball x₀ R) φ`), valid on all
`0 < r < R / 2`. -/
theorem exists_pv_integral_ball_sub_classicalPLaplacian_le_of_two_lt_three
    (hd : 1 ≤ Module.finrank ℝ E) {s p β : ℝ} (hs₁ : s < 1) (hp2 : 2 < p) (hp3 : p < 3)
    (hβ0 : 0 < β) (hβ2 : β < p - 2) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      IntegrableOn (fun y : E ↦
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
        (Metric.ball (0 : E) r) volume ∧
        Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
            pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
          (𝓝[>] 0)
          (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
        |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
            (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
              r ^ (p * (1 - s))| ≤ C * r ^ (1 + β + p * (1 - s)) := by
  obtain ⟨B, hB_pos, hB⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_ne_zero_le_of_two_lt_three hp2 hp3 hβ0 hβ2 hR hφ
  obtain ⟨K_dir, hK_dir_pos, hK_dir⟩ := exists_sphere_dirWeight_two_lt_three hd hp3 hβ0 hβ2 hgrad
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hden : 0 < 1 + β + p * (1 - s) := by nlinarith
  have hsig : 0 < (volume : Measure E).toSphere.real Set.univ := toSphere_real_univ_pos hd
  refine ⟨B * ((volume : Measure E).toSphere.real Set.univ /
      (2 * (1 + β + p * (1 - s)))) * K_dir, by positivity, fun {r} hr0 hrR {x} hx ↦ ?_⟩
  have hmv : gradInfNorm (Metric.ball x₀ R) φ ≤ ‖∇ φ x‖ :=
    gradInfNorm_le (Metric.ball_subset_ball (by linarith) hx)
  obtain ⟨hΨ_meas, hΨ_int, hΨ_le⟩ := hK_dir hmv
  exact integrableOn_and_pv_sub_classicalPLaplacian_le_of_dirWeight hd hs₁ (by linarith)
    (by nlinarith) hB_pos.le (hφ.of_le (by norm_num)) hx (norm_pos_iff.mp (hgrad.trans_le hmv))
    hr0 hrR hΨ_meas hΨ_int hΨ_le fun y hy hy_in ↦
      hB hx ⟨Metric.ball_subset_ball hrR.le hy.1, hy.2⟩ hy_in

/-- Local sphere and ball expansions of order `O(r ^ (1 + β))` for `2 < p < 3` and `0 < β < p - 2`
away from critical points, valid on all `0 < r < R / 2`. -/
theorem exists_asympExpPLap_sub_classicalPLaplacian_le_of_two_lt_three
    (hd : 1 ≤ Module.finrank ℝ E) {p β : ℝ} (hp2 : 2 < p) (hp3 : p < 3)
    (hβ0 : 0 < β) (hβ2 : β < p - 2) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (1 + β) ∧
        |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (1 + β) := by
  obtain ⟨B, hB_pos, hB⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_ne_zero_le_of_two_lt_three hp2 hp3 hβ0 hβ2 hR hφ
  obtain ⟨K_dir, hK_dir_pos, hK_dir⟩ := exists_sphere_dirWeight_two_lt_three hd hp3 hβ0 hβ2 hgrad
  have ha_pos : 0 < asympExpPLapConst p E := asympExpPLapConst_pos hd (by linarith)
  let C₁ : ℝ := asympExpPLapConst p E * B * K_dir
  let C₂ : ℝ := (((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) /
      ((Module.finrank ℝ E : ℝ) + p + (1 + β))) * B * K_dir
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun {r} hr0 hrR {x} hx ↦ ?_⟩
  have hmv : gradInfNorm (Metric.ball x₀ R) φ ≤ ‖∇ φ x‖ :=
    gradInfNorm_le (Metric.ball_subset_ball (by linarith) hx)
  obtain ⟨hΨ_meas, hΨ_int, hΨ_le⟩ := hK_dir hmv
  obtain ⟨hsph, hball⟩ := asympExpPLap_sub_classicalPLaplacian_le_of_dirWeight
    (p := p) (γ := 1 + β) hd (by linarith) (by linarith) hB_pos.le (hφ.of_le (by norm_num)) hx
    (norm_pos_iff.mp (hgrad.trans_le hmv)) hr0 hrR hΨ_meas hΨ_int hΨ_le fun y hy hy_in ↦ by
      have hy_lt : ‖y‖ < R / 2 := (mem_closedBall_zero_iff.mp hy.1).trans_lt hrR
      exact hB hx ⟨by simpa [mem_ball_zero_iff] using hy_lt, hy.2⟩ hy_in
  exact ⟨hsph.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)),
    hball.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _))⟩

/-- Combined nonlocal principal-value and local sphere/ball expansion rates for `2 < p < 3` and
`0 < β < p - 2` on `0 < r < R / 2`. -/
theorem asympExp_pv_and_local_error_le_of_two_lt_three
    (hd : 1 ≤ Module.finrank ℝ E) {s p β : ℝ} (hs₁ : s < 1) (hp2 : 2 < p) (hp3 : p < 3)
    (hβ0 : 0 < β) (hβ2 : β < p - 2) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
          pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
        (𝓝[>] 0)
        (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
        |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
            (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
              r ^ (p * (1 - s))| ≤ C * r ^ (1 + β + p * (1 - s)) ∧
        |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (1 + β) ∧
        |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (1 + β) :=
  combine_pv_and_local_ball
    (exists_pv_integral_ball_sub_classicalPLaplacian_le_of_two_lt_three
      hd hs₁ hp2 hp3 hβ0 hβ2 hR hφ hgrad)
    (exists_asympExpPLap_sub_classicalPLaplacian_le_of_two_lt_three hd hp2 hp3 hβ0 hβ2 hR hφ hgrad)

/-- `noncritRadius` specialization of `asympExp_pv_and_local_error_le_of_two_lt_three` on
`0 < r < noncritRadius x₀ R φ`. -/
theorem asympExp_pv_and_local_error_le_of_two_lt_three_noncrit
    (hd : 1 ≤ Module.finrank ℝ E) {s p β : ℝ} (hs₁ : s < 1) (hp2 : 2 < p) (hp3 : p < 3)
    (hβ0 : 0 < β) (hβ2 : β < p - 2) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius x₀ R φ →
      ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
        Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
            pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
          (𝓝[>] 0)
          (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
          |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
                symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
              (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
                r ^ (p * (1 - s))| ≤ C * r ^ (1 + β + p * (1 - s)) ∧
          |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (1 + β) ∧
          |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (1 + β) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    asympExp_pv_and_local_error_le_of_two_lt_three hd hs₁ hp2 hp3 hβ0 hβ2 hR hφ hgrad
  exact ⟨C, hC_pos, fun {_} hr0 hr_nc {_} hx ↦
    hC hr0 (hr_nc.trans_le (noncritRadius_le_half x₀ R φ)) hx⟩

/-- Closure non-vanishing gradient corollary for `2 < p < 3` and `0 < β < p - 2`. -/
theorem asympExp_pv_and_local_error_le_of_two_lt_three_closure
    (hd : 1 ≤ Module.finrank ℝ E) {s p β : ℝ} (hs₁ : s < 1) (hp2 : 2 < p) (hp3 : p < 3)
    (hβ0 : 0 < β) (hβ2 : β < p - 2) {x₀ : E} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hcont : ContinuousOn (∇ φ) (closure (Metric.ball x₀ R)))
    (hne : ∀ z ∈ closure (Metric.ball x₀ R), ∇ φ z ≠ 0) :
    0 < noncritRadius x₀ R φ ∧
      ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < noncritRadius x₀ R φ →
        ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
          Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
              pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
            (𝓝[>] 0)
            (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
            |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
                  symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
                (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
                  r ^ (p * (1 - s))| ≤ C * r ^ (1 + β + p * (1 - s)) ∧
            |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (1 + β) ∧
            |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ (1 + β) := by
  have hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ :=
    gradInfNorm_pos_of_continuousOn_closure Metric.isBounded_ball
      (Metric.nonempty_ball.mpr hR0) hcont hne
  exact ⟨noncritRadius_pos hR0 hgrad,
    asympExp_pv_and_local_error_le_of_two_lt_three_noncrit hd hs₁ hp2 hp3 hβ0 hβ2 hR1 hφ hgrad⟩

end TwoLtThreeAsymptotic

/-! ### Section 4: Singular Subquadratic Regime `1 < p < 2` -/

section OneLtTwoPointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pure-direction uniform-in-`(p, β, M)` `O(|⟪∇ φ x, ‖y‖⁻¹ • y⟫|^{p-2-β} ‖y‖^β)` bound on
`symmSecondDiffPLap p φ x y` for `1 < p < 2` and `0 < β < p - 1`, valid for every
`y ∈ ball 0 (R / 2) \ {0}` with `⟪∇ φ x, y⟫ ≠ 0`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_ne_zero_le_of_one_lt_two_unif
    {p β M : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hβ0 : 0 < β) (hβ1 : β < p - 1) :
    ∃ C > 0, ∀ {x₀ : E} {R : ℝ}, R < 1 →
      ∀ {φ : E → ℝ}, IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ →
        boundedContDiffNorm 4 (Metric.ball x₀ R) φ ≤ M →
        ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) → y ∈ Metric.ball (0 : E) (R / 2) \ {0} →
          ⟪∇ φ x, y⟫_ℝ ≠ 0 →
          |symmSecondDiffPLap p φ x y -
              (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
                ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
            C * |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2 - β) * ‖y‖ ^ β := by
  obtain ⟨C₁, hC₁_pos, hhom⟩ := abs_pLaplaceVec_homog_firstTaylor_le hp1 hp2 hβ0 hβ1
  let M₁ : ℝ := max M 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_right M 1)
  let C : ℝ := ((p - 1) / 12 + 2 * C₁) * M₁ ^ (1 + β) + 1
  have hC_pos : 0 < C := by have : 0 < p - 1 := sub_pos.mpr hp1; dsimp [C]; positivity
  refine ⟨C, hC_pos, fun {x₀ R} hR {φ} hφ hM {x y} hx hy ha_ne ↦ ?_⟩
  obtain ⟨B, c, e₁, e₂, h2B_eq, hpos_eq, hneg_eq, hy_pos, hy1, ha, he_sum, _, _, hBce1, hBce2⟩ :=
    fourthOrderTaylor_subcubic_decomp hR hφ (hM.trans (le_max_left M 1)) hx hy
  set a := ⟪∇ φ x, y⟫_ℝ
  set d₁ := B + c + e₁
  set d₂ := B - c + e₂
  have hQ1 := hhom a d₁ ha_ne
  have hQ2 := hhom (-a) d₂ (neg_ne_zero.mpr ha_ne)
  rw [pLaplaceVec_neg, abs_neg, ← hneg_eq] at hQ2
  rw [← hpos_eq] at hQ1
  set Q₁ := pLaplaceVec p (φ (x + y) - φ x) - pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * d₁
  set Q₂ := pLaplaceVec p (φ (x - y) - φ x) - -pLaplaceVec p a - (p - 1) * |a| ^ (p - 2) * d₂
  have hident : pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
      (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ =
      (p - 1) * |a| ^ (p - 2) * (e₁ + e₂) + (Q₁ + Q₂) := by
    rw [← h2B_eq]; dsimp only [Q₁, Q₂, d₁, d₂]; ring
  set u : E := ‖y‖⁻¹ • y
  have hy_decomp : y = ‖y‖ • u := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
  have ha_eq : |a| = ‖y‖ * |⟪∇ φ x, u⟫_ℝ| := by
    conv_lhs => rw [show a = ⟪∇ φ x, y⟫_ℝ from rfl, hy_decomp, real_inner_smul_right,
      abs_mul, abs_of_nonneg hy_pos.le]
  have hu_pos : 0 < |⟪∇ φ x, u⟫_ℝ| := by
    have ha_pos : 0 < |a| := abs_pos.mpr ha_ne
    rw [ha_eq] at ha_pos; exact pos_of_mul_pos_right ha_pos hy_pos.le
  have hu_le : |⟪∇ φ x, u⟫_ℝ| ≤ M₁ := by
    rw [ha_eq, mul_comm] at ha; exact le_of_mul_le_mul_right ha hy_pos
  have ha_dir : ∀ q : ℝ, |a| ^ q = |⟪∇ φ x, u⟫_ℝ| ^ q * ‖y‖ ^ q := fun q ↦ by
    rw [ha_eq, Real.mul_rpow hy_pos.le (abs_nonneg _), mul_comm]
  have ht1 : |(p - 1) * |a| ^ (p - 2) * (e₁ + e₂)| ≤
      (((p - 1) / 12) * M₁ ^ (1 + β)) * |⟪∇ φ x, u⟫_ℝ| ^ (p - 2 - β) * ‖y‖ ^ (p + β) := by
    have hp1_nn : 0 ≤ p - 1 := (sub_pos.mpr hp1).le
    rw [abs_mul, abs_mul, abs_of_nonneg hp1_nn,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _), ha_dir (p - 2)]
    have hu_split : |⟪∇ φ x, u⟫_ℝ| ^ (p - 2) ≤ M₁ ^ β * |⟪∇ φ x, u⟫_ℝ| ^ (p - 2 - β) := by
      conv_lhs => rw [show p - 2 = β + (p - 2 - β) by ring, Real.rpow_add hu_pos]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu_pos.le hu_le hβ0.le)
        (Real.rpow_nonneg hu_pos.le _)
    have he12 : |e₁ + e₂| ≤ (1 / 12) * M₁ * ‖y‖ ^ 4 := (abs_add_le _ _).trans he_sum
    have hy_exp : ‖y‖ ^ (p + 2) ≤ ‖y‖ ^ (p + β) :=
      Real.rpow_le_rpow_of_exponent_ge hy_pos hy1 (by linarith)
    calc (p - 1) * (|⟪∇ φ x, u⟫_ℝ| ^ (p - 2) * ‖y‖ ^ (p - 2)) * |e₁ + e₂|
        ≤ (p - 1) * ((M₁ ^ β * |⟪∇ φ x, u⟫_ℝ| ^ (p - 2 - β)) * ‖y‖ ^ (p - 2)) *
            ((1 / 12) * M₁ * ‖y‖ ^ 4) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hu_split (Real.rpow_nonneg hy_pos.le _)) hp1_nn)
            he12 (abs_nonneg _) (by positivity)
      _ = ((p - 1) / 12) * (M₁ ^ β * M₁ ^ 1) * |⟪∇ φ x, u⟫_ℝ| ^ (p - 2 - β) *
            (‖y‖ ^ (p - 2) * ‖y‖ ^ 4) := by rw [pow_one]; ring
      _ = (((p - 1) / 12) * M₁ ^ (1 + β)) * |⟪∇ φ x, u⟫_ℝ| ^ (p - 2 - β) * ‖y‖ ^ (p + 2) := by
          rw [rpow_mul_pow_of_nonneg_subcubic hM₁_pos.le one_ne_zero (by push_cast; linarith),
            rpow_mul_pow_of_nonneg_subcubic hy_pos.le (by norm_num) (by push_cast; linarith),
            show β + (1 : ℕ) = 1 + β by push_cast; ring]
          push_cast; ring_nf
      _ ≤ (((p - 1) / 12) * M₁ ^ (1 + β)) * |⟪∇ φ x, u⟫_ℝ| ^ (p - 2 - β) * ‖y‖ ^ (p + β) :=
          mul_le_mul_of_nonneg_left hy_exp (by positivity)
  have ht2 : |Q₁ + Q₂| ≤
      (2 * C₁ * M₁ ^ (1 + β)) * |⟪∇ φ x, u⟫_ℝ| ^ (p - 2 - β) * ‖y‖ ^ (p + β) := by
    have hd1 := quad_rpow_le_of_le_mul_sq hM₁_pos.le hy_pos (by linarith : 0 ≤ 1 + β) hBce1
    have hd2 := quad_rpow_le_of_le_mul_sq hM₁_pos.le hy_pos (by linarith : 0 ≤ 1 + β) hBce2
    rw [show 2 * (1 + β) = 2 + 2 * β by ring] at hd1 hd2
    calc |Q₁ + Q₂| ≤ |Q₁| + |Q₂| := abs_add_le _ _
      _ ≤ C₁ * |a| ^ (p - 2 - β) * |d₁| ^ (1 + β) +
            C₁ * |a| ^ (p - 2 - β) * |d₂| ^ (1 + β) := add_le_add hQ1 hQ2
      _ = (C₁ * |a| ^ (p - 2 - β)) * (|d₁| ^ (1 + β) + |d₂| ^ (1 + β)) := by ring
      _ ≤ (C₁ * |a| ^ (p - 2 - β)) *
            (M₁ ^ (1 + β) * ‖y‖ ^ (2 + 2 * β) + M₁ ^ (1 + β) * ‖y‖ ^ (2 + 2 * β)) :=
          mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) (by positivity)
      _ = (2 * C₁ * M₁ ^ (1 + β)) * |⟪∇ φ x, u⟫_ℝ| ^ (p - 2 - β) *
            (‖y‖ ^ (p - 2 - β) * ‖y‖ ^ (2 + 2 * β)) := by rw [ha_dir (p - 2 - β)]; ring
      _ = (2 * C₁ * M₁ ^ (1 + β)) * |⟪∇ φ x, u⟫_ℝ| ^ (p - 2 - β) * ‖y‖ ^ (p + β) := by
          rw [← Real.rpow_add hy_pos]; congr 2; ring
  have hnum : |pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) -
        (p - 1) * |a| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ| ≤
      C * |⟪∇ φ x, u⟫_ℝ| ^ (p - 2 - β) * ‖y‖ ^ (p + β) := by
    rw [hident]
    have hsum := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hC_ge : ((p - 1) / 12 + 2 * C₁) * M₁ ^ (1 + β) ≤ C := by dsimp only [C]; linarith
    have hlin : (((p - 1) / 12) * M₁ ^ (1 + β)) * |⟪∇ φ x, u⟫_ℝ| ^ (p - 2 - β) * ‖y‖ ^ (p + β) +
          (2 * C₁ * M₁ ^ (1 + β)) * |⟪∇ φ x, u⟫_ℝ| ^ (p - 2 - β) * ‖y‖ ^ (p + β) =
        (((p - 1) / 12 + 2 * C₁) * M₁ ^ (1 + β)) * |⟪∇ φ x, u⟫_ℝ| ^ (p - 2 - β) * ‖y‖ ^ (p + β) :=
      by ring
    exact (hsum.trans_eq hlin).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hu_pos.le _))
      (Real.rpow_nonneg hy_pos.le _))
  rw [symmSecondDiffPLap_def, ← sub_div, abs_div, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
  exact (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hy_pos.le _)).trans_eq
    (by rw [mul_div_assoc, ← Real.rpow_sub hy_pos, show p + β - p = β by ring])

/-- Uniform-in-`(p, β, M)` directional `O(‖y‖ ^ β)` bound for `1 < p < 2`, `0 < β < p - 1`, and
`|⟪∇ φ x, y⟫| ≥ η > 0` with explicit Hessian-shifted directional weight and constant independent of
`η`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_le_of_one_lt_two_uniform
    {p β M : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hβ0 : 0 < β) (hβ1 : β < p - 1) :
    ∃ C > 0, ∀ {η : ℝ}, 0 < η → ∀ {x₀ : E} {R : ℝ}, R < 1 →
      ∀ {φ : E → ℝ}, IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ →
        boundedContDiffNorm 4 (Metric.ball x₀ R) φ ≤ M →
        ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) → y ∈ Metric.ball (0 : E) (R / 2) \ {0} →
          η ≤ |⟪∇ φ x, y⟫_ℝ| →
          |symmSecondDiffPLap p φ x y -
              (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
                ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
            C * (|⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ +
                  ‖y‖ * ⟪hessianOperator φ x (‖y‖⁻¹ • y), ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2 - β) +
                |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2 - β)) * ‖y‖ ^ β := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_ne_zero_le_of_one_lt_two_unif
      (E := E) (M := M) hp1 hp2 hβ0 hβ1
  refine ⟨C, hC_pos, fun {η} hη {x₀ R} hR {φ} hφ hM {x y} hx hy hη_le ↦ ?_⟩
  have ha_ne : ⟪∇ φ x, y⟫_ℝ ≠ 0 := abs_pos.mp (hη.trans_le hη_le)
  have hfirst_nn : 0 ≤ |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ +
      ‖y‖ * ⟪hessianOperator φ x (‖y‖⁻¹ • y), ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2 - β) :=
    Real.rpow_nonneg (abs_nonneg _) _
  exact (hC hR hφ hM hx hy ha_ne).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hfirst_nn) hC_pos.le)
    (Real.rpow_nonneg (norm_nonneg y) _))

/-- Pointwise `β`-order bound away from the orthogonal slab `|⟪∇ φ x, y⟫| ≥ η` (`η > 0`) for
`1 < p < 2`, `0 < β < p - 1`, and `φ ∈ C_b^4(ball x₀ R)` (`R < 1`). -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_le_of_one_lt_two
    {p β : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hβ0 : 0 < β) (hβ1 : β < p - 1)
    {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {η : ℝ}, 0 < η →
      ∀ {x y : E}, x ∈ Metric.ball x₀ (R / 2) → y ∈ Metric.ball (0 : E) (R / 2) \ {0} →
        η ≤ |⟪∇ φ x, y⟫_ℝ| →
        |symmSecondDiffPLap p φ x y -
            (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
              ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
          C * (|⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ +
                ‖y‖ * ⟪hessianOperator φ x (‖y‖⁻¹ • y), ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2 - β) +
              |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2 - β)) * ‖y‖ ^ β := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_symmSecondDiffPLap_sub_hessian_le_of_one_lt_two_uniform
    (E := E) (M := boundedContDiffNorm 4 (Metric.ball x₀ R) φ) hp1 hp2 hβ0 hβ1
  exact ⟨C, hC_pos, fun {_} hη {_ _} hx hy hη_le ↦ hC hη hR hφ le_rfl hx hy hη_le⟩

/-- Center specialization (`x = x₀`) of
`exists_abs_symmSecondDiffPLap_sub_hessian_le_of_one_lt_two`. -/
theorem exists_abs_symmSecondDiffPLap_sub_hessian_le_of_one_lt_two_center
    {p β η : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hβ0 : 0 < β) (hβ1 : β < p - 1) (hη : 0 < η)
    {x : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x R) φ) :
    ∃ C > 0, ∀ y ∈ Metric.ball (0 : E) (R / 2) \ {0}, η ≤ |⟪∇ φ x, y⟫_ℝ| →
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
        C * (|⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ +
              ‖y‖ * ⟪hessianOperator φ x (‖y‖⁻¹ • y), ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2 - β) +
            |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2 - β)) * ‖y‖ ^ β := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_le_of_one_lt_two hp1 hp2 hβ0 hβ1 hR hφ
  refine ⟨C, hC_pos, fun y hy hη_le ↦ ?_⟩
  have hR2_pos : 0 < R / 2 := (norm_nonneg y).trans_lt (by simpa [mem_ball_zero_iff] using hy.1)
  exact hC hη (Metric.mem_ball_self hR2_pos) hy hη_le

end OneLtTwoPointwise

section OneLtTwoAsymptotic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma exists_sphere_dirWeight_one_lt_two (hd : 1 ≤ Module.finrank ℝ E)
    {p β m : ℝ} (hp2 : p < 2) (hβ0 : 0 < β) (hβ1 : β < p - 1) (hm : 0 < m) :
    ∃ K_dir > 0, ∀ {v : E}, m ≤ ‖v‖ →
      Measurable (fun z : E ↦ |⟪v, z⟫_ℝ| ^ (p - 2 - β)) ∧
        Integrable (fun u : Metric.sphere (0 : E) 1 ↦ |⟪v, (u : E)⟫_ℝ| ^ (p - 2 - β))
          (uniformSphereMeasure E) ∧
        (∫ u : Metric.sphere (0 : E) 1, |⟪v, (u : E)⟫_ℝ| ^ (p - 2 - β)
            ∂uniformSphereMeasure E) ≤ K_dir := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have hmom_pos := unitSphereProjMoment_pos hd (by linarith : -1 < p - 2 - β)
  refine ⟨unitSphereProjMoment E (p - 2 - β) * m ^ (p - 2 - β),
    mul_pos hmom_pos (Real.rpow_pos_of_pos hm _), fun {v} hv ↦ ?_⟩
  have hv0 : v ≠ 0 := norm_pos_iff.mp (hm.trans_le hv)
  refine ⟨(continuous_const.inner continuous_id).abs.measurable.pow_const _,
    integrable_abs_inner_rpow_uniformSphereMeasure hd (by linarith) fun _ ↦ hv0, ?_⟩
  rw [integral_abs_inner_rpow_uniformSphereMeasure hd (by linarith) fun _ ↦ hv0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm hv (by linarith)) hmom_pos.le

/-- Nonlocal principal-value expansion of order `O(r ^ (β + p * (1 - s)))` for `1 < p < 2` and
`0 < β < p - 1` away from critical points (`0 < gradInfNorm (ball x₀ R) φ`), valid on all
`0 < r < R / 2`. -/
theorem exists_pv_integral_ball_sub_classicalPLaplacian_le_of_one_lt_two
    (hd : 1 ≤ Module.finrank ℝ E) {s p β : ℝ} (hs₁ : s < 1) (hp1 : 1 < p) (hp2 : p < 2)
    (hβ0 : 0 < β) (hβ1 : β < p - 1) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      IntegrableOn (fun y : E ↦
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
        (Metric.ball (0 : E) r) volume ∧
        Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
            pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
          (𝓝[>] 0)
          (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
        |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
            (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
              r ^ (p * (1 - s))| ≤ C * r ^ (β + p * (1 - s)) := by
  obtain ⟨B, hB_pos, hB⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_ne_zero_le_of_one_lt_two_unif
      (E := E) (M := boundedContDiffNorm 4 (Metric.ball x₀ R) φ) hp1 hp2 hβ0 hβ1
  obtain ⟨K_dir, hK_dir_pos, hK_dir⟩ := exists_sphere_dirWeight_one_lt_two hd hp2 hβ0 hβ1 hgrad
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hden : 0 < β + p * (1 - s) := by nlinarith
  have hsig : 0 < (volume : Measure E).toSphere.real Set.univ := toSphere_real_univ_pos hd
  refine ⟨B * ((volume : Measure E).toSphere.real Set.univ /
      (2 * (β + p * (1 - s)))) * K_dir, by positivity, fun {r} hr0 hrR {x} hx ↦ ?_⟩
  have hmv : gradInfNorm (Metric.ball x₀ R) φ ≤ ‖∇ φ x‖ :=
    gradInfNorm_le (Metric.ball_subset_ball (by linarith) hx)
  obtain ⟨hΨ_meas, hΨ_int, hΨ_le⟩ := hK_dir hmv
  exact integrableOn_and_pv_sub_classicalPLaplacian_le_of_dirWeight hd hs₁ hp1
    (by nlinarith) hB_pos.le (hφ.of_le (by norm_num)) hx (norm_pos_iff.mp (hgrad.trans_le hmv))
    hr0 hrR hΨ_meas hΨ_int hΨ_le fun y hy hy_in ↦
      hB hR hφ le_rfl hx ⟨Metric.ball_subset_ball hrR.le hy.1, hy.2⟩ hy_in

/-- Local sphere and ball expansions of order `O(r ^ β)` for `1 < p < 2` and `0 < β < p - 1` away
from critical points, valid on all `0 < r < R / 2`. -/
theorem exists_asympExpPLap_sub_classicalPLaplacian_le_of_one_lt_two
    (hd : 1 ≤ Module.finrank ℝ E) {p β : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hβ0 : 0 < β) (hβ1 : β < p - 1) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ β ∧
        |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ β := by
  obtain ⟨B, hB_pos, hB⟩ :=
    exists_abs_symmSecondDiffPLap_sub_hessian_ne_zero_le_of_one_lt_two_unif
      (E := E) (M := boundedContDiffNorm 4 (Metric.ball x₀ R) φ) hp1 hp2 hβ0 hβ1
  obtain ⟨K_dir, hK_dir_pos, hK_dir⟩ := exists_sphere_dirWeight_one_lt_two hd hp2 hβ0 hβ1 hgrad
  have ha_pos : 0 < asympExpPLapConst p E := asympExpPLapConst_pos hd (by linarith)
  let C₁ : ℝ := asympExpPLapConst p E * B * K_dir
  let C₂ : ℝ := (((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) /
      ((Module.finrank ℝ E : ℝ) + p + β)) * B * K_dir
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun {r} hr0 hrR {x} hx ↦ ?_⟩
  have hmv : gradInfNorm (Metric.ball x₀ R) φ ≤ ‖∇ φ x‖ :=
    gradInfNorm_le (Metric.ball_subset_ball (by linarith) hx)
  obtain ⟨hΨ_meas, hΨ_int, hΨ_le⟩ := hK_dir hmv
  obtain ⟨hsph, hball⟩ := asympExpPLap_sub_classicalPLaplacian_le_of_dirWeight
    (p := p) (γ := β) hd hp1 (by linarith) hB_pos.le (hφ.of_le (by norm_num)) hx
    (norm_pos_iff.mp (hgrad.trans_le hmv)) hr0 hrR hΨ_meas hΨ_int hΨ_le fun y hy hy_in ↦ by
      have hy_lt : ‖y‖ < R / 2 := (mem_closedBall_zero_iff.mp hy.1).trans_lt hrR
      exact hB hR hφ le_rfl hx ⟨by simpa [mem_ball_zero_iff] using hy_lt, hy.2⟩ hy_in
  exact ⟨hsph.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)),
    hball.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _))⟩

/-- Combined nonlocal principal-value and local sphere/ball expansion rates for `1 < p < 2` and
`0 < β < p - 1` away from critical points. -/
theorem asympExp_pv_and_local_error_le_of_one_lt_two
    (hd : 1 ≤ Module.finrank ℝ E) {s p β : ℝ} (hs₁ : s < 1) (hp1 : 1 < p) (hp2 : p < 2)
    (hβ0 : 0 < β) (hβ1 : β < p - 1) {x₀ : E} {R : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hgrad : 0 < gradInfNorm (Metric.ball x₀ R) φ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
          pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
        (𝓝[>] 0)
        (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
        |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
            (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
              r ^ (p * (1 - s))| ≤ C * r ^ (β + p * (1 - s)) ∧
        |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ β ∧
        |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ β :=
  combine_pv_and_local_ball
    (exists_pv_integral_ball_sub_classicalPLaplacian_le_of_one_lt_two
      hd hs₁ hp1 hp2 hβ0 hβ1 hR hφ hgrad)
    (exists_asympExpPLap_sub_classicalPLaplacian_le_of_one_lt_two hd hp1 hp2 hβ0 hβ1 hR hφ hgrad)

/-- Closure non-vanishing gradient corollary for `1 < p < 2` and `0 < β < p - 1`. -/
theorem asympExp_pv_and_local_error_le_of_one_lt_two_closure
    (hd : 1 ≤ Module.finrank ℝ E) {s p β : ℝ} (hs₁ : s < 1) (hp1 : 1 < p) (hp2 : p < 2)
    (hβ0 : 0 < β) (hβ1 : β < p - 1) {x₀ : E} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hcont : ContinuousOn (∇ φ) (closure (Metric.ball x₀ R)))
    (hne : ∀ z ∈ closure (Metric.ball x₀ R), ∇ φ z ≠ 0) :
    ∃ C > 0, ∀ {r : ℝ}, 0 < r → r < R / 2 → ∀ {x : E}, x ∈ Metric.ball x₀ (R / 2) →
      Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
          pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
        (𝓝[>] 0)
        (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
        |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
              symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
            (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x *
              r ^ (p * (1 - s))| ≤ C * r ^ (β + p * (1 - s)) ∧
        |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ β ∧
        |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤ C * r ^ β :=
  asympExp_pv_and_local_error_le_of_one_lt_two hd hs₁ hp1 hp2 hβ0 hβ1 hR1 hφ
    (gradInfNorm_pos_of_continuousOn_closure Metric.isBounded_ball
      (Metric.nonempty_ball.mpr hR0) hcont hne)

end OneLtTwoAsymptotic

end Papers.arxiv_2303_02502
end
