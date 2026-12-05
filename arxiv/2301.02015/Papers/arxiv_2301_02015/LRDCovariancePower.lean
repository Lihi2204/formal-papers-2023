module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.LRDExponents

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2301_02015.DirichletKernel
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Rescaled Covariance and Non-Logarithmic LRD Limits

Formalizes the rescaled spectral covariance identity and the partial-sum covariance limits
`\eqref{Rlim}` for the well-balanced regime $\gamma = \gamma_0$ and the non-logarithmic
supercritical regimes $\upsilon_1 < 1$ and $\upsilon_1 > 1$ ($\gamma > \gamma_0$) in Theorem 1
of Donatas Surgailis, *Scaling transition for singular linear random fields on $\mathbb{Z}^2$:
spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `rescaledCovIntegrand`, `rescaledCovIntegrand_def`, `scaledCov_eq_rescale`,
  `exists_bound_f_div_anisoRadial`, `norm_dirichlet_pair_prod_le`.
- `tendsto_scaledCov_lrd_eq`, `tendsto_scaledCov_lrd_gt_of_lt_one`,
  `tendsto_scaledCov_lrd_gt_of_gt_one`.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\eqref{Rlim}`, Theorem 1.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

section RescaleHelpers

/-- Rescaled spectral covariance integrand on $\mathbb{R}^2$ under
$(v_1, v_2) = (u_1 / s_1, u_2 / s_2)$. -/
noncomputable def rescaledCovIntegrand (f : ℝ × ℝ → ℝ) (lam gamma s₁ s₂ scale : ℝ)
    (x y : PosQuad) (u : ℝ × ℝ) : ℝ :=
  (Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
    Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi)).indicator
    (fun u ↦
      ((((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / s₁) *
          starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / s₁))) *
        (((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / s₂) *
          starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / s₂)))).re) *
        (scale * f (u.1 / s₁, u.2 / s₂))) u

/-- Definitional unfolding of `rescaledCovIntegrand`. -/
theorem rescaledCovIntegrand_def (f : ℝ × ℝ → ℝ) (lam gamma s₁ s₂ scale : ℝ)
    (x y : PosQuad) (u : ℝ × ℝ) :
    rescaledCovIntegrand f lam gamma s₁ s₂ scale x y u =
      (Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
        Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi)).indicator
        (fun u ↦
          ((((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / s₁) *
              starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / s₁))) *
            (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / s₂) *
              starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
                dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / s₂)))).re) *
            (scale * f (u.1 / s₁, u.2 / s₂))) u := by
  unfold rescaledCovIntegrand; rfl

theorem volume_singleton_zero_prod : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := by
  rw [show ({(0, 0)} : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) by
    ext; simp [Prod.ext_iff]]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem volume_axes_union_zero : volume {u : ℝ × ℝ | u.1 = 0 ∨ u.2 = 0} = 0 := by
  rw [show {u : ℝ × ℝ | u.1 = 0 ∨ u.2 = 0} =
      (({0} : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set ℝ)) by ext; simp]
  exact measure_union_null
    (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul])
    (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero])

theorem div_mem_piBox_of_mem_rescaled {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {u : ℝ × ℝ}
    (hu : u ∈ Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
      Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi)) :
    (u.1 / s₁, u.2 / s₂) ∈ piBox := by
  rw [mem_piBox_iff]
  exact ⟨⟨(le_div_iff₀ hs₁).mpr (by linarith [hu.1.1]),
      (div_le_iff₀ hs₁).mpr (by linarith [hu.1.2])⟩,
    ⟨(le_div_iff₀ hs₂).mpr (by linarith [hu.2.1]),
      (div_le_iff₀ hs₂).mpr (by linarith [hu.2.2])⟩⟩

theorem eventually_mem_rescaled_box {s₁ s₂ : ℝ → ℝ}
    (hs₁ : Tendsto s₁ atTop atTop) (hs₂ : Tendsto s₂ atTop atTop) (u : ℝ × ℝ) :
    ∀ᶠ lam : ℝ in atTop,
      u ∈ Set.Icc (-s₁ lam * Real.pi) (s₁ lam * Real.pi) ×ˢ
        Set.Icc (-s₂ lam * Real.pi) (s₂ lam * Real.pi) := by
  filter_upwards [hs₁.eventually (eventually_ge_atTop (|u.1| / Real.pi)),
    hs₂.eventually (eventually_ge_atTop (|u.2| / Real.pi))] with lam h1 h2
  have ha1 := abs_le.mp ((div_le_iff₀ Real.pi_pos).mp h1)
  have ha2 := abs_le.mp ((div_le_iff₀ Real.pi_pos).mp h2)
  exact ⟨⟨by linarith [ha1.1], ha1.2⟩, ⟨by linarith [ha2.1], ha2.2⟩⟩

/-- Global spectral upper bound $f(\mathbf{v}) \le C / \rho(\mathbf{v})$ on $\Pi^2 \setminus \{0\}$
under `AssumptionFLRD`. -/
theorem exists_bound_f_div_anisoRadial {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L f) (_ : ∀ u, 0 ≤ f u) :
    ∃ C > 0, ∀ v ∈ piBox, v ≠ (0, 0) → f v ≤ C / anisoRadial v₁ v₂ v := by
  obtain ⟨M_L, _, hM_L⟩ := IsGeneralizedInvariant.bdd_of_continuousOn hF.inv_L hF.cont_L
    hF.v₁_pos hF.v₂_pos
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.tendsto_nhdsWithin_nhds.mp hF.asymp_f 1 zero_lt_one
  have hδ2 : 0 < δ / 2 := by linarith
  obtain ⟨M_f, hM_f⟩ := hF.bdd_away (δ / 2) hδ2
  let R : ℝ := Real.pi ^ v₁ + Real.pi ^ v₂
  have hR_pos : 0 < R :=
    add_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos Real.pi_pos _)
  refine ⟨max (2 * M_L) (max M_f 0 * R), by positivity, fun v hv hv0 ↦ ?_⟩
  have hrho_pos : 0 < anisoRadial v₁ v₂ v := anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hv0
  by_cases hnorm : l1Norm2 v ≤ δ / 2
  · have hdist : dist v (0, 0) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, sub_zero]
      have hl1 : |v.1| + |v.2| ≤ δ / 2 := by simpa [l1Norm2_def] using hnorm
      refine ⟨?_, ?_⟩
      · calc |v.1| ≤ |v.1| + |v.2| := le_add_of_nonneg_right (abs_nonneg v.2)
          _ ≤ δ / 2 := hl1
          _ < δ := by linarith
      · calc |v.2| ≤ |v.1| + |v.2| := le_add_of_nonneg_left (abs_nonneg v.1)
          _ ≤ δ / 2 := hl1
          _ < δ := by linarith
    have has := hδ_prop hv0 hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at has
    have hL_pos : 0 < L v := hF.pos_L v hv0
    have hL_le : L v ≤ M_L := le_trans (le_abs_self _) (hM_L v hv0)
    have hmul : f v * anisoRadial v₁ v₂ v < 2 * L v := (div_lt_iff₀ hL_pos).mp (by linarith)
    have hdiv : f v ≤ 2 * M_L / anisoRadial v₁ v₂ v := (le_div_iff₀ hrho_pos).mpr (by nlinarith)
    exact hdiv.trans (div_le_div_of_nonneg_right (le_max_left _ _) hrho_pos.le)
  · have hfv : f v ≤ max M_f 0 := (hM_f v hv (not_le.mp hnorm)).trans (le_max_left _ _)
    have hpi := mem_piBox_iff.mp hv
    have hrho_le : anisoRadial v₁ v₂ v ≤ R := by
      rw [anisoRadial_def]
      exact add_le_add
        (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hpi.1) hF.v₁_pos.le)
        (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hpi.2) hF.v₂_pos.le)
    have hdiv : f v ≤ max M_f 0 * R / anisoRadial v₁ v₂ v :=
      (le_div_iff₀ hrho_pos).mpr (by
        calc f v * anisoRadial v₁ v₂ v ≤ max M_f 0 * anisoRadial v₁ v₂ v :=
              mul_le_mul_of_nonneg_right hfv hrho_pos.le
          _ ≤ max M_f 0 * R := mul_le_mul_of_nonneg_left hrho_le (le_max_right _ _))
    exact hdiv.trans (div_le_div_of_nonneg_right (le_max_right _ _) hrho_pos.le)

/-- Dominated product bound on pairs of normalized Dirichlet sums. -/
theorem norm_dirichlet_pair_prod_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ C > 0, ∀ {beta lam u : ℝ}, 0 < beta → max 1 (max (2 / x) (2 / y)) ≤ lam ^ beta →
      |u| ≤ lam ^ beta * Real.pi →
      ‖(((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta)) *
        starRingEnd ℂ
          (((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta))‖ ≤
        C * (1 + u ^ 2)⁻¹ := by
  obtain ⟨Cx, _, hbx⟩ := norm_dirichlet_pair_le hx
  obtain ⟨Cy, _, hby⟩ := norm_dirichlet_pair_le hy
  refine ⟨(Cx + Cy) / 2, by positivity, fun {beta lam u} hbeta hlam hu ↦ ?_⟩
  have hx' : max 1 (2 / x) ≤ lam ^ beta :=
    (max_le_max le_rfl (le_max_left _ _)).trans hlam
  have hy' : max 1 (2 / y) ≤ lam ^ beta :=
    (max_le_max le_rfl (le_max_right _ _)).trans hlam
  have h1 : ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
      dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta)‖ ^ 2 ≤ Cx / (1 + u ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact hbx hbeta hx' hu
  have h2 : ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
      dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta)‖ ^ 2 ≤ Cy / (1 + u ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact hby hbeta hy' hu
  rw [norm_mul, RCLike.norm_conj]
  have ham : ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta)‖ *
      ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta)‖ ≤
      (‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta)‖ ^ 2 +
        ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta)‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta)‖ -
      ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta)‖)]
  refine ham.trans ?_
  rw [div_eq_mul_inv Cx] at h1
  rw [div_eq_mul_inv Cy] at h2
  have hsum : (Cx * (1 + u ^ 2)⁻¹ + Cy * (1 + u ^ 2)⁻¹) / 2 =
      (Cx + Cy) / 2 * (1 + u ^ 2)⁻¹ := by ring
  linarith

private lemma measurable_dirichlet_pair_factor (n₁ n₂ m₁ m₂ : ℕ) (lam gamma s₁ s₂ : ℝ) :
    Measurable fun u : ℝ × ℝ ↦
      ((((lam : ℂ)⁻¹ * dirichletSum n₁ (u.1 / s₁) *
          starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum n₂ (u.1 / s₁))) *
        (((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum m₁ (u.2 / s₂) *
          starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum m₂ (u.2 / s₂)))).re) := by
  have hd : ∀ (k : ℕ) (s : ℝ),
      Measurable fun t : ℝ ↦ dirichletSum k (t / s) := fun k s ↦ by
    have hfun : (fun t : ℝ ↦ dirichletSum k (t / s)) =
        fun t : ℝ ↦ ∑ j ∈ Finset.Icc (1 : ℤ) k,
          Complex.exp (Complex.I * (j : ℂ) * ((t / s : ℝ) : ℂ)) :=
      funext fun t ↦ dirichletSum_def k (t / s)
    rw [hfun]
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (continuous_id.div_const s).measurable))
  have hm1 : Measurable fun u : ℝ × ℝ ↦
      (lam : ℂ)⁻¹ * dirichletSum n₁ (u.1 / s₁) *
        starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum n₂ (u.1 / s₁)) :=
    (measurable_const.mul ((hd n₁ s₁).comp measurable_fst)).mul
      (Complex.continuous_conj.measurable.comp
        (measurable_const.mul ((hd n₂ s₁).comp measurable_fst)))
  have hm2 : Measurable fun u : ℝ × ℝ ↦
      ((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum m₁ (u.2 / s₂) *
        starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum m₂ (u.2 / s₂)) :=
    (measurable_const.mul ((hd m₁ s₂).comp measurable_snd)).mul
      (Complex.continuous_conj.measurable.comp
        (measurable_const.mul ((hd m₂ s₂).comp measurable_snd)))
  exact Complex.continuous_re.measurable.comp (hm1.mul hm2)

private lemma integrable_rescale_indicator {f : ℝ × ℝ → ℝ} (hf_int : IntegrableOn f piBox volume)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    Integrable ((Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
      Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi)).indicator
        fun u : ℝ × ℝ ↦ f (u.1 / s₁, u.2 / s₂)) volume := by
  let T : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun u ↦ (u.1 / s₁, u.2 / s₂)
      invFun := fun v ↦ (s₁ * v.1, s₂ * v.2)
      left_inv := fun u ↦ Prod.ext (mul_div_cancel₀ u.1 hs₁.ne') (mul_div_cancel₀ u.2 hs₂.ne')
      right_inv := fun v ↦ Prod.ext (mul_div_cancel_left₀ v.1 hs₁.ne')
        (mul_div_cancel_left₀ v.2 hs₂.ne')
      measurable_toFun := (measurable_fst.div_const s₁).prodMk (measurable_snd.div_const s₂)
      measurable_invFun := (measurable_const.mul measurable_fst).prodMk
        (measurable_const.mul measurable_snd) }
  have hT_map : Measure.map T (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (s₁ * s₂) • (volume : Measure (ℝ × ℝ)) := by
    have h1 : Measure.map (fun u₁ : ℝ ↦ u₁ / s₁) (volume : Measure ℝ) =
        ENNReal.ofReal s₁ • (volume : Measure ℝ) := by
      have hsm := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hs₁.ne')
      simpa [div_eq_inv_mul, smul_eq_mul, abs_of_pos hs₁] using hsm
    have h2 : Measure.map (fun u₂ : ℝ ↦ u₂ / s₂) (volume : Measure ℝ) =
        ENNReal.ofReal s₂ • (volume : Measure ℝ) := by
      have hsm := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hs₂.ne')
      simpa [div_eq_inv_mul, smul_eq_mul, abs_of_pos hs₂] using hsm
    have hm₁ : Measurable fun u₁ : ℝ ↦ u₁ / s₁ := measurable_id.div_const s₁
    have hm₂ : Measurable fun u₂ : ℝ ↦ u₂ / s₂ := measurable_id.div_const s₂
    have hmp : (Prod.map (fun u₁ : ℝ ↦ u₁ / s₁) (fun u₂ : ℝ ↦ u₂ / s₂) :
        ℝ × ℝ → ℝ × ℝ) = T := rfl
    rw [Measure.volume_eq_prod, ← hmp, ← Measure.map_prod_map volume volume hm₁ hm₂,
      h1, h2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul hs₁.le]
  let S : Set (ℝ × ℝ) :=
    Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi)
  have hpi_meas : MeasurableSet piBox := measurableSet_Icc.prod measurableSet_Icc
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hF_int : Integrable (piBox.indicator f) (Measure.map T volume) := by
    rw [hT_map]
    exact (hf_int.integrable_indicator hpi_meas).smul_measure ENNReal.ofReal_ne_top
  have hFT : Integrable ((piBox.indicator f) ∘ T) volume :=
    (integrable_map_measure hF_int.aestronglyMeasurable T.measurable.aemeasurable).mp hF_int
  refine (hFT.indicator hS_meas).congr (.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ S
  · have hmem : T u ∈ piBox := div_mem_piBox_of_mem_rescaled hs₁ hs₂ hu
    change S.indicator (piBox.indicator f ∘ T) u = S.indicator (fun u ↦ f (u.1 / s₁, u.2 / s₂)) u
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Function.comp_apply,
      Set.indicator_of_mem hmem]
    rfl
  · change S.indicator (piBox.indicator f ∘ T) u = S.indicator (fun u ↦ f (u.1 / s₁, u.2 / s₂)) u
    rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]

/-- Rescaled integral formula and integrability for `scaledCov`. -/
theorem scaledCov_eq_rescale {f : ℝ × ℝ → ℝ} (hf_int : IntegrableOn f piBox volume)
    (d : ℝ → ℝ → ℝ) (lam gamma s₁ s₂ pre scale : ℝ)
    (hlam : 0 < lam) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hw : (d lam gamma) ^ (-2 : ℤ) * lam ^ 2 * (lam ^ gamma) ^ 2 * (s₁ * s₂)⁻¹ = pre * scale)
    (x y : PosQuad) :
    scaledCov f d lam gamma x y =
      pre * ∫ u : ℝ × ℝ, rescaledCovIntegrand f lam gamma s₁ s₂ scale x y u ∧
    Integrable (rescaledCovIntegrand f lam gamma s₁ s₂ scale x y) volume := by
  let S : Set (ℝ × ℝ) :=
    Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi)
  let Ker : ℝ × ℝ → ℝ := fun u ↦
    ((((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / s₁) *
        starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / s₁))) *
      (((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / s₂) *
        starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / s₂)))).re)
  let g : ℝ × ℝ → ℝ := fun v ↦
    (dirichletSum ⌊lam * x.1.1⌋.toNat v.1 *
      starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat v.1) *
      dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat v.2 *
      starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat v.2) * (f v : ℂ)).re
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hKer_meas : Measurable Ker :=
    measurable_dirichlet_pair_factor ⌊lam * x.1.1⌋.toNat ⌊lam * y.1.1⌋.toNat
      ⌊lam ^ gamma * x.1.2⌋.toNat ⌊lam ^ gamma * y.1.2⌋.toNat lam gamma s₁ s₂
  have hKer_bd : ∀ u : ℝ × ℝ, |Ker u| ≤ x.1.1 * y.1.1 * (x.1.2 * y.1.2) := fun u ↦ by
    have h1 := norm_dirichlet_super_le (beta := 1) (alpha := 1) hlam x.2.1 (u.1 / s₁ * lam)
    have h2 := norm_dirichlet_super_le (beta := 1) (alpha := 1) hlam y.2.1 (u.1 / s₁ * lam)
    have h3 := norm_dirichlet_super_le (beta := gamma) (alpha := 1) hlam x.2.2 (u.2 / s₂ * lam)
    have h4 := norm_dirichlet_super_le (beta := gamma) (alpha := 1) hlam y.2.2 (u.2 / s₂ * lam)
    simp only [Real.rpow_one, mul_div_cancel_right₀ _ hlam.ne'] at h1 h2 h3 h4
    have h12 : ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / s₁) *
        starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / s₁))‖ ≤
        x.1.1 * y.1.1 := by
      rw [norm_mul _ (starRingEnd ℂ _), RCLike.norm_conj]
      exact mul_le_mul h1 h2 (norm_nonneg _) x.2.1.le
    have h34 : ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / s₂) *
        starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / s₂))‖ ≤
        x.1.2 * y.1.2 := by
      rw [norm_mul _ (starRingEnd ℂ _), RCLike.norm_conj]
      exact mul_le_mul h3 h4 (norm_nonneg _) x.2.2.le
    refine (Complex.abs_re_le_norm _).trans ((norm_mul _ _).trans_le ?_)
    exact mul_le_mul h12 h34 (norm_nonneg _) (mul_nonneg x.2.1.le y.2.1.le)
  have hf_res := (integrable_rescale_indicator hf_int hs₁ hs₂).const_mul scale
  have hint : Integrable (rescaledCovIntegrand f lam gamma s₁ s₂ scale x y) volume := by
    have hbdd := hf_res.bdd_mul hKer_meas.aestronglyMeasurable
      (.of_forall fun u ↦ (Real.norm_eq_abs _).le.trans (hKer_bd u))
    refine hbdd.congr (.of_forall fun u ↦ ?_)
    simp only [rescaledCovIntegrand_def]
    by_cases hu : u ∈ S
    · change Ker u * (scale * S.indicator (fun u ↦ f (u.1 / s₁, u.2 / s₂)) u) =
        S.indicator (fun u ↦ Ker u * (scale * f (u.1 / s₁, u.2 / s₂))) u
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
    · change Ker u * (scale * S.indicator (fun u ↦ f (u.1 / s₁, u.2 / s₂)) u) =
        S.indicator (fun u ↦ Ker u * (scale * f (u.1 / s₁, u.2 / s₂))) u
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero, mul_zero]
  refine ⟨?_, hint⟩
  have hres := integral_piBox_rescale hs₁ hs₂ g
  have hpi_eq : ∫ v in piBox, g v =
      (s₁ * s₂)⁻¹ * ∫ u in S, g (u.1 / s₁, u.2 / s₂) := by
    rw [← hres, ← mul_assoc, inv_mul_cancel₀ (mul_pos hs₁ hs₂).ne', one_mul]
  have h_fac : ∀ u : ℝ × ℝ, g (u.1 / s₁, u.2 / s₂) =
      (lam ^ 2 * (lam ^ gamma) ^ 2) * (Ker u * f (u.1 / s₁, u.2 / s₂)) := fun u ↦ by
    dsimp only [g, Ker]
    have hre : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := fun z r ↦ by
      simp [Complex.mul_re]
    rw [hre]
    have hmul : (lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / s₁) *
          starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / s₁)) *
        (((lam ^ gamma : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / s₂) *
          starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / s₂))) =
        (((lam ^ 2 * (lam ^ gamma) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          (dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / s₁) *
            starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / s₁)) *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / s₂) *
            starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / s₂))) := by
      simp only [map_mul, map_inv₀, Complex.conj_ofReal]
      push_cast
      ring
    rw [hmul, Complex.re_ofReal_mul]
    have hl : (lam ^ 2 * (lam ^ gamma) ^ 2) ≠ 0 := by
      have : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam gamma
      positivity
    field_simp [hl]
  rw [scaledCov_def, hpi_eq]
  have hset : ∫ u in S, g (u.1 / s₁, u.2 / s₂) =
      (lam ^ 2 * (lam ^ gamma) ^ 2) *
        ∫ u : ℝ × ℝ, S.indicator (fun u ↦ Ker u * f (u.1 / s₁, u.2 / s₂)) u := by
    rw [← integral_indicator hS_meas]
    have hset_eq : S.indicator (fun u ↦ g (u.1 / s₁, u.2 / s₂)) =
        fun u ↦ (lam ^ 2 * (lam ^ gamma) ^ 2) *
          S.indicator (fun u ↦ Ker u * f (u.1 / s₁, u.2 / s₂)) u := by
      ext u
      by_cases hu : u ∈ S <;> simp [hu, h_fac]
    rw [hset_eq, integral_const_mul]
  rw [hset]
  have h_scale_int : (pre * scale) * ∫ u : ℝ × ℝ,
        S.indicator (fun u ↦ Ker u * f (u.1 / s₁, u.2 / s₂)) u =
      pre * ∫ u : ℝ × ℝ, rescaledCovIntegrand f lam gamma s₁ s₂ scale x y u := by
    rw [mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    simp only [rescaledCovIntegrand_def]
    by_cases hu : u ∈ S
    · simp only [S, Set.indicator_of_mem hu]; ring
    · simp only [S, Set.indicator_of_notMem hu, mul_zero]
  calc (d lam gamma) ^ (-2 : ℤ) *
        ((s₁ * s₂)⁻¹ * ((lam ^ 2 * (lam ^ gamma) ^ 2) *
          ∫ u : ℝ × ℝ, S.indicator (fun u ↦ Ker u * f (u.1 / s₁, u.2 / s₂)) u))
      = ((d lam gamma) ^ (-2 : ℤ) * lam ^ 2 * (lam ^ gamma) ^ 2 * (s₁ * s₂)⁻¹) *
          ∫ u : ℝ × ℝ, S.indicator (fun u ↦ Ker u * f (u.1 / s₁, u.2 / s₂)) u := by ring
    _ = (pre * scale) * ∫ u : ℝ × ℝ,
          S.indicator (fun u ↦ Ker u * f (u.1 / s₁, u.2 / s₂)) u := by rw [hw]
    _ = _ := h_scale_int

end RescaleHelpers

section LRDCovariancePowerLimits

/-- Well-balanced covariance limit ($\gamma = \gamma_0 = \upsilon_1 / \upsilon_2$) in Theorem 1. -/
theorem tendsto_scaledCov_lrd_eq {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L f) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov f (fun l _ ↦ lrdNorm v₁ v₂ (v₁ / v₂) l) lam (v₁ / v₂) x y) atTop
      (𝓝 (spectralKernel2D (fun u ↦ L u / anisoRadial v₁ v₂ u) x y)) := by
  have hgamma : 0 < v₁ / v₂ := div_pos hF.v₁_pos hF.v₂_pos
  obtain ⟨Cf, _, hf_bd⟩ := exists_bound_f_div_anisoRadial hF hf_nn
  obtain ⟨Cx, _, hbx⟩ := norm_dirichlet_pair_prod_le x.2.1 y.2.1
  obtain ⟨Cy, _, hby⟩ := norm_dirichlet_pair_prod_le x.2.2 y.2.2
  let bound : ℝ × ℝ → ℝ := fun u ↦
    (Cx * Cy * Cf) * ((1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹)
  have hbound_int : Integrable bound volume :=
    (integrable_anisoRadial_inv_mul_sinc_bound hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one).const_mul _
  let G : ℝ → ℝ × ℝ → ℝ := fun lam ↦
    rescaledCovIntegrand f lam (v₁ / v₂) lam (lam ^ (v₁ / v₂)) (lam ^ (-v₁)) x y
  have hw_eq : ∀ {lam : ℝ}, 0 < lam →
      (lrdNorm v₁ v₂ (v₁ / v₂) lam) ^ (-2 : ℤ) * lam ^ 2 * (lam ^ (v₁ / v₂)) ^ 2 *
        (lam * lam ^ (v₁ / v₂))⁻¹ = 1 * lam ^ (-v₁) := fun {lam} hlam ↦ by
    rw [lrdNorm_def]
    simp only [lt_irrefl, false_and, or_self, ↓reduceIte, mul_one, lrdH_of_le le_rfl,
      (lrdH_gamma0 hF.v₁_pos hF.v₂_pos).1]
    have hgp : 0 < lam ^ (v₁ / v₂) := Real.rpow_pos_of_pos hlam _
    rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, mul_inv,
      ← Real.rpow_two lam, ← Real.rpow_two (lam ^ (v₁ / v₂)), ← Real.rpow_mul hlam.le,
      ← Real.rpow_neg_one lam, ← Real.rpow_neg_one (lam ^ (v₁ / v₂)),
      ← Real.rpow_mul hlam.le, one_mul]
    simp only [← Real.rpow_add hlam]
    congr 1; push_cast; ring
  have hG_meas : ∀ᶠ lam in atTop, AEStronglyMeasurable (G lam) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (scaledCov_eq_rescale hf_int (fun l _ ↦ lrdNorm v₁ v₂ (v₁ / v₂) l) lam (v₁ / v₂) lam
      (lam ^ (v₁ / v₂)) 1 (lam ^ (-v₁)) hlam hlam (Real.rpow_pos_of_pos hlam _)
      (hw_eq hlam) x y).2.aestronglyMeasurable
  let Mx := max 1 (max (2 / x.1.1) (2 / y.1.1))
  let My := max 1 (max (2 / x.1.2) (2 / y.1.2))
  have hG_bd : ∀ᶠ lam in atTop, ∀ᵐ u ∂volume, ‖G lam u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop (max 1 Mx),
      (tendsto_rpow_atTop hgamma).eventually (eventually_ge_atTop My)] with lam hlam1 hlam2
    have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlam1)
    have hlam_x : Mx ≤ lam ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact le_trans (le_max_right _ _) hlam1
    filter_upwards [compl_mem_ae_iff.mpr volume_singleton_zero_prod] with u hu
    by_cases hmem : u ∈ Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
        Set.Icc (-lam ^ (v₁ / v₂) * Real.pi) (lam ^ (v₁ / v₂) * Real.pi)
    · have hu1 : |u.1| ≤ lam ^ (1 : ℝ) * Real.pi := by
        rw [Real.rpow_one]; exact abs_le.mpr ⟨by linarith [hmem.1.1], hmem.1.2⟩
      have hu2 : |u.2| ≤ lam ^ (v₁ / v₂) * Real.pi :=
        abs_le.mpr ⟨by linarith [hmem.2.1], hmem.2.2⟩
      have h1 := hbx zero_lt_one hlam_x hu1
      have h2 := hby hgamma hlam2 hu2
      simp only [Real.rpow_one] at h1
      have hgp : 0 < lam ^ (v₁ / v₂) := Real.rpow_pos_of_pos hlam _
      have hv_mem := div_mem_piBox_of_mem_rescaled hlam hgp hmem
      have hv_ne : (u.1 / lam, u.2 / lam ^ (v₁ / v₂)) ≠ (0, 0) := fun hv0 ↦ hu (Prod.ext
        (div_eq_zero_iff.mp (congrArg Prod.fst hv0) |>.resolve_right hlam.ne')
        (div_eq_zero_iff.mp (congrArg Prod.snd hv0) |>.resolve_right hgp.ne'))
      have hrho : anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ (v₁ / v₂)) =
          lam ^ (-v₁) * anisoRadial v₁ v₂ u := by
        rw [anisoRadial_apply, anisoRadial_def, abs_div, abs_div, abs_of_pos hlam, abs_of_pos hgp,
          Real.div_rpow (abs_nonneg _) hlam.le, Real.div_rpow (abs_nonneg _) hgp.le,
          ← Real.rpow_mul hlam.le, div_mul_cancel₀ _ hF.v₂_pos.ne', Real.rpow_neg hlam.le]
        ring
      have hf_le : lam ^ (-v₁) * f (u.1 / lam, u.2 / lam ^ (v₁ / v₂)) ≤
          Cf * (anisoRadial v₁ v₂ u)⁻¹ := by
        have hfv := hf_bd _ hv_mem hv_ne
        rw [hrho] at hfv
        have hpos_lam : 0 < lam ^ (-v₁) := Real.rpow_pos_of_pos hlam _
        have hpos_rho : 0 < anisoRadial v₁ v₂ u :=
          anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu
        calc lam ^ (-v₁) * f (u.1 / lam, u.2 / lam ^ (v₁ / v₂))
            ≤ lam ^ (-v₁) * (Cf / (lam ^ (-v₁) * anisoRadial v₁ v₂ u)) :=
              mul_le_mul_of_nonneg_left hfv hpos_lam.le
          _ = Cf * (anisoRadial v₁ v₂ u)⁻¹ := by field_simp [hpos_lam.ne', hpos_rho.ne']
      simp only [G, rescaledCovIntegrand_def, Set.indicator_of_mem hmem]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hlam.le _) (hf_nn _))]
      have hker : |((((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
            starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam))) *
          (((lam ^ (v₁ / v₂) : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ (v₁ / v₂) * x.1.2⌋.toNat (u.2 / lam ^ (v₁ / v₂)) *
            starRingEnd ℂ (((lam ^ (v₁ / v₂) : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ (v₁ / v₂) * y.1.2⌋.toNat (u.2 / lam ^ (v₁ / v₂))))).re)| ≤
          Cx * (1 + u.1 ^ 2)⁻¹ * (Cy * (1 + u.2 ^ 2)⁻¹) :=
        (Complex.abs_re_le_norm _).trans ((norm_mul _ _).trans_le (mul_le_mul h1 h2
          (norm_nonneg _) (by positivity)))
      calc _ ≤ (Cx * (1 + u.1 ^ 2)⁻¹ * (Cy * (1 + u.2 ^ 2)⁻¹)) *
              (Cf * (anisoRadial v₁ v₂ u)⁻¹) :=
            mul_le_mul hker hf_le (mul_nonneg (Real.rpow_nonneg hlam.le _) (hf_nn _))
              (by positivity)
        _ = bound u := by dsimp only [bound]; ring
    · simp only [G, rescaledCovIntegrand_def, Set.indicator_of_notMem hmem, norm_zero]
      have : 0 ≤ anisoRadial v₁ v₂ u := anisoRadial_nonneg v₁ v₂ u
      dsimp only [bound]; positivity
  have hG_lim : ∀ᵐ u ∂volume, Tendsto (fun lam ↦ G lam u) atTop
      (𝓝 ((pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
        (L u / anisoRadial v₁ v₂ u))) := by
    filter_upwards [compl_mem_ae_iff.mpr volume_axes_union_zero] with u
      (hu_axes : ¬ (u.1 = 0 ∨ u.2 = 0))
    rw [not_or] at hu_axes
    have hu : u ≠ (0, 0) := fun h0 ↦ hu_axes.1 (congrArg Prod.fst h0)
    have hD1 := tendsto_dirichlet_pair_complex zero_lt_one x.2.1 y.2.1 hu_axes.1
    have hD2 := tendsto_dirichlet_pair_complex hgamma x.2.2 y.2.2 hu_axes.2
    simp only [Real.rpow_one] at hD1
    have hker_lim : Tendsto (fun lam : ℝ ↦
        ((((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
            starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam))) *
          (((lam ^ (v₁ / v₂) : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ (v₁ / v₂) * x.1.2⌋.toNat (u.2 / lam ^ (v₁ / v₂)) *
            starRingEnd ℂ (((lam ^ (v₁ / v₂) : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ (v₁ / v₂) * y.1.2⌋.toNat (u.2 / lam ^ (v₁ / v₂))))).re))
        atTop (𝓝 (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re) :=
      (Complex.continuous_re.tendsto _).comp (hD1.mul hD2)
    have hv_lim : Tendsto (fun lam : ℝ ↦ (u.1 / lam, u.2 / lam ^ (v₁ / v₂))) atTop
        (nhdsWithin (0, 0) {x : ℝ × ℝ | x ≠ (0, 0)}) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · rw [nhds_prod_eq]
        exact (tendsto_const_nhds.div_atTop tendsto_id).prodMk
          (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hgamma))
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam h0
        exact hu_axes.1 (div_eq_zero_iff.mp (congrArg Prod.fst h0) |>.resolve_right hlam.ne')
    have hf_lim : Tendsto (fun lam : ℝ ↦ lam ^ (-v₁) * f (u.1 / lam, u.2 / lam ^ (v₁ / v₂)))
        atTop (𝓝 (L u / anisoRadial v₁ v₂ u)) := by
      have h1 := ((hF.asymp_f.comp hv_lim).mul_const (L u / anisoRadial v₁ v₂ u))
      rw [one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hgp : 0 < lam ^ (v₁ / v₂) := Real.rpow_pos_of_pos hlam _
      have hL_eq : L (u.1 / lam, u.2 / lam ^ (v₁ / v₂)) = L u := by
        have hi := hF.inv_L (lam ^ (-v₁)) (Real.rpow_pos_of_pos hlam _) u hu
        have h1' : (lam ^ (-v₁)) ^ (1 / v₁) * u.1 = u.1 / lam := by
          rw [← Real.rpow_mul hlam.le, neg_mul, mul_one_div_cancel hF.v₁_pos.ne',
            Real.rpow_neg_one, inv_mul_eq_div]
        have h2' : (lam ^ (-v₁)) ^ (1 / v₂) * u.2 = u.2 / lam ^ (v₁ / v₂) := by
          rw [← Real.rpow_mul hlam.le, neg_mul, Real.rpow_neg hlam.le, inv_mul_eq_div]
          congr 2; ring
        rwa [h1', h2'] at hi
      have hrho : anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ (v₁ / v₂)) =
          lam ^ (-v₁) * anisoRadial v₁ v₂ u := by
        rw [anisoRadial_apply, anisoRadial_def, abs_div, abs_div, abs_of_pos hlam, abs_of_pos hgp,
          Real.div_rpow (abs_nonneg _) hlam.le, Real.div_rpow (abs_nonneg _) hgp.le,
          ← Real.rpow_mul hlam.le, div_mul_cancel₀ _ hF.v₂_pos.ne', Real.rpow_neg hlam.le]
        ring
      have hL_ne : L u ≠ 0 := (hF.pos_L u hu).ne'
      have hrho_ne : anisoRadial v₁ v₂ u ≠ 0 :=
        (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu).ne'
      dsimp only [Function.comp_apply]
      rw [hL_eq, hrho]
      field_simp [hL_ne, hrho_ne]
    refine (hker_lim.mul hf_lim).congr' ?_
    filter_upwards [eventually_mem_rescaled_box (tendsto_id : Tendsto (fun l : ℝ ↦ l) atTop atTop)
      (tendsto_rpow_atTop hgamma) u] with lam hmem
    dsimp only [id_eq] at hmem
    simp only [G, rescaledCovIntegrand_def]
    rw [Set.indicator_of_mem hmem]
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hG_meas hG_bd hbound_int
    hG_lim
  rw [spectralKernel2D_def]
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hsc := (scaledCov_eq_rescale hf_int (fun l _ ↦ lrdNorm v₁ v₂ (v₁ / v₂) l) lam (v₁ / v₂) lam
    (lam ^ (v₁ / v₂)) 1 (lam ^ (-v₁)) hlam hlam (Real.rpow_pos_of_pos hlam _)
    (hw_eq hlam) x y).1
  simpa [G] using hsc.symm

/-- Supercritical covariance limit for $\upsilon_1 < 1$ and $\gamma > \gamma_0$ in Theorem 1. -/
theorem tendsto_scaledCov_lrd_gt_of_lt_one {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L f) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hv₁ : v₁ < 1) (hgamma : v₁ / v₂ < gamma)
    (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov f (fun l _ ↦ lrdNorm v₁ v₂ gamma l) lam gamma x y) atTop
      (𝓝 (lrdKappaPlusSq v₁ v₂ gamma L * fbsKernel2D (lrdHp1 v₁) (1 / 2) x y)) := by
  have hgp : 0 < gamma := lt_trans (div_pos hF.v₁_pos hF.v₂_pos) hgamma
  obtain ⟨Cf, hCf, hf_bd⟩ := exists_bound_f_div_anisoRadial hF hf_nn
  obtain ⟨Cx, _, hbx⟩ := norm_dirichlet_pair_prod_le x.2.1 y.2.1
  obtain ⟨Cy, _, hby⟩ := norm_dirichlet_pair_prod_le x.2.2 y.2.2
  let bound : ℝ × ℝ → ℝ := fun u ↦
    (Cx * Cy * Cf) * ((1 + u.1 ^ 2)⁻¹ * |u.1| ^ (-v₁) * (1 + u.2 ^ 2)⁻¹)
  have hbound_int : Integrable bound volume := by
    have h1 := integrable_rpow_mul_one_add_sq_inv (p := -v₁) (by linarith) (by linarith [hF.v₁_pos])
    rw [Measure.volume_eq_prod]
    refine ((h1.mul_prod integrable_inv_one_add_sq).const_mul (Cx * Cy * Cf)).congr
      (.of_forall fun u ↦ ?_)
    dsimp only [bound]
    ring
  let G : ℝ → ℝ × ℝ → ℝ := fun lam ↦
    rescaledCovIntegrand f lam gamma lam (lam ^ gamma) (lam ^ (-v₁)) x y
  have hw_eq : ∀ {lam : ℝ}, 0 < lam →
      (lrdNorm v₁ v₂ gamma lam) ^ (-2 : ℤ) * lam ^ 2 * (lam ^ gamma) ^ 2 *
        (lam * lam ^ gamma)⁻¹ = 1 * lam ^ (-v₁) := fun {lam} hlam ↦ by
    have hnot : ¬ ((v₁ / v₂ < gamma ∧ v₁ = 1) ∨ (gamma < v₁ / v₂ ∧ v₂ = 1)) := by
      rintro (⟨_, rfl⟩ | ⟨hgt, _⟩)
      · exact hv₁.ne rfl
      · linarith
    rw [lrdNorm_def]
    simp only [hnot, ↓reduceIte, mul_one, lrdH_of_le hgamma.le, lrdHp1_of_le_one hv₁.le,
      lrdHp2_of_le_one hv₁.le]
    have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam _
    rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, mul_inv,
      ← Real.rpow_two lam, ← Real.rpow_two (lam ^ gamma), ← Real.rpow_mul hlam.le,
      ← Real.rpow_neg_one lam, ← Real.rpow_neg_one (lam ^ gamma),
      ← Real.rpow_mul hlam.le, one_mul]
    simp only [← Real.rpow_add hlam]
    congr 1; push_cast; ring
  have hG_meas : ∀ᶠ lam in atTop, AEStronglyMeasurable (G lam) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (scaledCov_eq_rescale hf_int (fun l _ ↦ lrdNorm v₁ v₂ gamma l) lam gamma lam
      (lam ^ gamma) 1 (lam ^ (-v₁)) hlam hlam (Real.rpow_pos_of_pos hlam _)
      (hw_eq hlam) x y).2.aestronglyMeasurable
  let Mx := max 1 (max (2 / x.1.1) (2 / y.1.1))
  let My := max 1 (max (2 / x.1.2) (2 / y.1.2))
  have hG_bd : ∀ᶠ lam in atTop, ∀ᵐ u ∂volume, ‖G lam u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop (max 1 Mx),
      (tendsto_rpow_atTop hgp).eventually (eventually_ge_atTop My)] with lam hlam1 hlam2
    have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlam1)
    have hlam_x : Mx ≤ lam ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact le_trans (le_max_right _ _) hlam1
    filter_upwards [compl_mem_ae_iff.mpr volume_axes_union_zero] with u
      (hu_axes : ¬ (u.1 = 0 ∨ u.2 = 0))
    rw [not_or] at hu_axes
    by_cases hmem : u ∈ Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
        Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi)
    · have hu1 : |u.1| ≤ lam ^ (1 : ℝ) * Real.pi := by
        rw [Real.rpow_one]; exact abs_le.mpr ⟨by linarith [hmem.1.1], hmem.1.2⟩
      have hu2 : |u.2| ≤ lam ^ gamma * Real.pi :=
        abs_le.mpr ⟨by linarith [hmem.2.1], hmem.2.2⟩
      have h1 := hbx zero_lt_one hlam_x hu1
      have h2 := hby hgp hlam2 hu2
      simp only [Real.rpow_one] at h1
      have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam _
      have hv_mem := div_mem_piBox_of_mem_rescaled hlam hlg hmem
      have hv_ne : (u.1 / lam, u.2 / lam ^ gamma) ≠ (0, 0) := fun hv0 ↦
        hu_axes.1 (div_eq_zero_iff.mp (congrArg Prod.fst hv0) |>.resolve_right hlam.ne')
      have hrho_lo : lam ^ (-v₁) * |u.1| ^ v₁ ≤
          anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma) := by
        rw [anisoRadial_apply, abs_div, abs_of_pos hlam, Real.div_rpow (abs_nonneg _) hlam.le,
          Real.rpow_neg hlam.le, div_eq_inv_mul]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
      have hrho_pos : 0 < lam ^ (-v₁) * |u.1| ^ v₁ :=
        mul_pos (Real.rpow_pos_of_pos hlam _) (Real.rpow_pos_of_pos (abs_pos.mpr hu_axes.1) _)
      have hf_le : lam ^ (-v₁) * f (u.1 / lam, u.2 / lam ^ gamma) ≤ Cf * |u.1| ^ (-v₁) := by
        have hfv := hf_bd _ hv_mem hv_ne
        have hfv' := hfv.trans (div_le_div_of_nonneg_left hCf.le hrho_pos hrho_lo)
        have hpos_lam : 0 < lam ^ (-v₁) := Real.rpow_pos_of_pos hlam _
        rw [Real.rpow_neg (abs_nonneg u.1)]
        calc lam ^ (-v₁) * f (u.1 / lam, u.2 / lam ^ gamma)
            ≤ lam ^ (-v₁) * (Cf / (lam ^ (-v₁) * |u.1| ^ v₁)) :=
              mul_le_mul_of_nonneg_left hfv' hpos_lam.le
          _ = Cf * (|u.1| ^ v₁)⁻¹ := by
              field_simp [hpos_lam.ne', (Real.rpow_pos_of_pos (abs_pos.mpr hu_axes.1) _).ne']
      simp only [G, rescaledCovIntegrand_def, Set.indicator_of_mem hmem]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hlam.le _) (hf_nn _))]
      have hker : |((((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
            starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam))) *
          (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
            starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)))).re)| ≤
          Cx * (1 + u.1 ^ 2)⁻¹ * (Cy * (1 + u.2 ^ 2)⁻¹) :=
        (Complex.abs_re_le_norm _).trans ((norm_mul _ _).trans_le (mul_le_mul h1 h2
          (norm_nonneg _) (by positivity)))
      calc _ ≤ (Cx * (1 + u.1 ^ 2)⁻¹ * (Cy * (1 + u.2 ^ 2)⁻¹)) * (Cf * |u.1| ^ (-v₁)) :=
            mul_le_mul hker hf_le (mul_nonneg (Real.rpow_nonneg hlam.le _) (hf_nn _))
              (by positivity)
        _ = bound u := by dsimp only [bound]; ring
    · simp only [G, rescaledCovIntegrand_def, Set.indicator_of_notMem hmem, norm_zero]
      dsimp only [bound]
      have hpow_nn : 0 ≤ |u.1| ^ (-v₁) := Real.rpow_nonneg (abs_nonneg _) _
      positivity
  have hG_lim : ∀ᵐ u ∂volume, Tendsto (fun lam ↦ G lam u) atTop
      (𝓝 ((pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
        (L (1, 0) * |u.1| ^ (-v₁)))) := by
    filter_upwards [compl_mem_ae_iff.mpr volume_axes_union_zero] with u
      (hu_axes : ¬ (u.1 = 0 ∨ u.2 = 0))
    rw [not_or] at hu_axes
    have hD1 := tendsto_dirichlet_pair_complex zero_lt_one x.2.1 y.2.1 hu_axes.1
    have hD2 := tendsto_dirichlet_pair_complex hgp x.2.2 y.2.2 hu_axes.2
    simp only [Real.rpow_one] at hD1
    have hker_lim : Tendsto (fun lam : ℝ ↦
        ((((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam) *
            starRingEnd ℂ ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam))) *
          (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
            starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)))).re))
        atTop (𝓝 (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re) :=
      (Complex.continuous_re.tendsto _).comp (hD1.mul hD2)
    have hv_lim : Tendsto (fun lam : ℝ ↦ (u.1 / lam, u.2 / lam ^ gamma)) atTop
        (nhdsWithin (0, 0) {x : ℝ × ℝ | x ≠ (0, 0)}) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · rw [nhds_prod_eq]
        exact (tendsto_const_nhds.div_atTop tendsto_id).prodMk
          (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hgp))
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam h0
        exact hu_axes.1 (div_eq_zero_iff.mp (congrArg Prod.fst h0) |>.resolve_right hlam.ne')
    have hL_10 : L (u.1, 0) = L (1, 0) := by
      have hi := hF.inv_L (|u.1| ^ (-v₁)) (Real.rpow_pos_of_pos (abs_pos.mpr hu_axes.1) _)
        (u.1, 0) (fun h0 ↦ hu_axes.1 (congrArg Prod.fst h0))
      rw [mul_zero] at hi
      rcases lt_or_gt_of_ne hu_axes.1 with hn | hp
      · have h1' : (|u.1| ^ (-v₁)) ^ (1 / v₁) * u.1 = -1 := by
          rw [← Real.rpow_mul (abs_nonneg u.1), neg_mul, mul_one_div_cancel hF.v₁_pos.ne',
            Real.rpow_neg_one, abs_of_neg hn, inv_neg, neg_mul, inv_mul_cancel₀ hn.ne]
        rw [← hi, h1']
        simpa using (hF.even_L (1, 0))
      · have h1' : (|u.1| ^ (-v₁)) ^ (1 / v₁) * u.1 = 1 := by
          rw [← Real.rpow_mul (abs_nonneg u.1), neg_mul, mul_one_div_cancel hF.v₁_pos.ne',
            Real.rpow_neg_one, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
        rw [← hi, h1']
    have hL_lim : Tendsto (fun lam : ℝ ↦ L (u.1 / lam, u.2 / lam ^ gamma)) atTop
        (𝓝 (L (1, 0))) := by
      have harg_lim : Tendsto (fun lam : ℝ ↦ (u.1, lam ^ (v₁ / v₂ - gamma) * u.2)) atTop
          (𝓝 (u.1, 0)) := by
        have hneg : 0 < -(v₁ / v₂ - gamma) := neg_pos.mpr (sub_neg.mpr hgamma)
        have hp0 : Tendsto (fun lam : ℝ ↦ lam ^ (v₁ / v₂ - gamma) * u.2) atTop (𝓝 0) := by
          have ht := (tendsto_rpow_neg_atTop hneg).mul_const u.2
          rw [zero_mul] at ht
          exact ht.congr fun lam ↦ by rw [neg_neg]
        rw [nhds_prod_eq]
        exact tendsto_const_nhds.prodMk hp0
      have hcont_at := hF.cont_L.continuousAt (x := (u.1, 0))
        (isClosed_singleton.isOpen_compl.mem_nhds (fun h0 ↦ hu_axes.1 (congrArg Prod.fst h0)))
      have htL : Tendsto (fun lam : ℝ ↦ L (u.1 / lam, u.2 / lam ^ gamma))
          atTop (𝓝 (L (u.1, 0))) := by
        refine (hcont_at.tendsto.comp harg_lim).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        have hi := hF.inv_L (lam ^ v₁) (Real.rpow_pos_of_pos hlam _) (u.1 / lam, u.2 / lam ^ gamma)
          (fun h0 ↦ hu_axes.1 (div_eq_zero_iff.mp (congrArg Prod.fst h0) |>.resolve_right hlam.ne'))
        have h1' : (lam ^ v₁) ^ (1 / v₁) * (u.1 / lam) = u.1 := by
          rw [← Real.rpow_mul hlam.le, mul_one_div_cancel hF.v₁_pos.ne', Real.rpow_one,
            mul_div_cancel₀ _ hlam.ne']
        have h2' : (lam ^ v₁) ^ (1 / v₂) * (u.2 / lam ^ gamma) =
            lam ^ (v₁ / v₂ - gamma) * u.2 := by
          rw [← Real.rpow_mul hlam.le, mul_one_div, div_eq_mul_inv (u.2),
            mul_left_comm, ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam, ← sub_eq_add_neg,
            mul_comm]
        rw [h1', h2'] at hi
        exact hi
      exact hL_10 ▸ htL
    have hrho_lim : Tendsto (fun lam : ℝ ↦
        lam ^ v₁ * anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma)) atTop (𝓝 (|u.1| ^ v₁)) := by
      have hneg : 0 < -(v₁ - gamma * v₂) := by
        have := (div_lt_iff₀ hF.v₂_pos).mp hgamma
        linarith
      have hp0 : Tendsto (fun lam : ℝ ↦ |u.1| ^ v₁ + lam ^ (v₁ - gamma * v₂) * |u.2| ^ v₂)
          atTop (𝓝 (|u.1| ^ v₁)) := by
        have ht := (tendsto_const_nhds (x := |u.1| ^ v₁)).add
          ((tendsto_rpow_neg_atTop hneg).mul_const (|u.2| ^ v₂))
        simp only [zero_mul, add_zero] at ht
        exact ht.congr fun lam ↦ by rw [neg_neg]
      refine hp0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam _
      rw [anisoRadial_apply, abs_div, abs_div, abs_of_pos hlam, abs_of_pos hlg,
        Real.div_rpow (abs_nonneg _) hlam.le, Real.div_rpow (abs_nonneg _) hlg.le,
        ← Real.rpow_mul hlam.le, mul_add, ← mul_div_assoc,
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hlam _).ne',
        div_eq_mul_inv, ← Real.rpow_neg hlam.le, mul_left_comm, ← Real.rpow_add hlam,
        ← sub_eq_add_neg, mul_comm (|u.2| ^ v₂)]
    have hf_lim : Tendsto (fun lam : ℝ ↦ lam ^ (-v₁) * f (u.1 / lam, u.2 / lam ^ gamma))
        atTop (𝓝 (L (1, 0) * |u.1| ^ (-v₁))) := by
      have hdiv := ((hF.asymp_f.comp hv_lim).mul hL_lim).div hrho_lim
        (Real.rpow_pos_of_pos (abs_pos.mpr hu_axes.1) _).ne'
      rw [one_mul] at hdiv
      rw [Real.rpow_neg (abs_nonneg u.1), ← div_eq_mul_inv]
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hv_ne : (u.1 / lam, u.2 / lam ^ gamma) ≠ (0, 0) := fun h0 ↦
        hu_axes.1 (div_eq_zero_iff.mp (congrArg Prod.fst h0) |>.resolve_right hlam.ne')
      have hL_ne : L (u.1 / lam, u.2 / lam ^ gamma) ≠ 0 := (hF.pos_L _ hv_ne).ne'
      have hrho_ne : anisoRadial v₁ v₂ (u.1 / lam, u.2 / lam ^ gamma) ≠ 0 :=
        (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hv_ne).ne'
      simp only [Function.comp_apply, Pi.div_apply]
      rw [Real.rpow_neg hlam.le]
      field_simp [hL_ne, hrho_ne, (Real.rpow_pos_of_pos hlam v₁).ne']
    refine (hker_lim.mul hf_lim).congr' ?_
    filter_upwards [eventually_mem_rescaled_box (tendsto_id : Tendsto (fun l : ℝ ↦ l) atTop atTop)
      (tendsto_rpow_atTop hgp) u] with lam hmem
    dsimp only [id_eq] at hmem
    simp only [G, rescaledCovIntegrand_def]
    rw [Set.indicator_of_mem hmem]
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hG_meas hG_bd hbound_int
    hG_lim
  have hlim_eq : (∫ u : ℝ × ℝ, (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
        (L (1, 0) * |u.1| ^ (-v₁))) =
      lrdKappaPlusSq v₁ v₂ gamma L * fbsKernel2D (lrdHp1 v₁) (1 / 2) x y := by
    have hH0 : 0 < lrdHp1 v₁ := by linarith [lrdHp1_pos_half_lt hF.v₁_pos]
    have hH1 : lrdHp1 v₁ < 1 := by rw [lrdHp1_of_le_one hv₁.le]; linarith
    have hexp : -v₁ = 1 - 2 * lrdHp1 v₁ := by rw [lrdHp1_of_le_one hv₁.le]; ring
    have hfac : (fun u : ℝ × ℝ ↦
        (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
          (L (1, 0) * |u.1| ^ (-v₁))) =
        fun u : ℝ × ℝ ↦ L (1, 0) *
          ((pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re *
            |u.1| ^ (1 - 2 * lrdHp1 v₁)) := by
      ext u; rw [hexp]; ring
    rw [hfac, integral_const_mul, ← spectralKernel2D_def,
      spectralKernel2D_rpow_half_right hH0 hH1, lrdKappaPlusSq_def]
    simp only [hv₁, ↓reduceIte]
    ring
  rw [hlim_eq] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hsc := (scaledCov_eq_rescale hf_int (fun l _ ↦ lrdNorm v₁ v₂ gamma l) lam gamma lam
    (lam ^ gamma) 1 (lam ^ (-v₁)) hlam hlam (Real.rpow_pos_of_pos hlam _)
    (hw_eq hlam) x y).1
  simpa [G] using hsc.symm

/-- Supercritical covariance limit for $\upsilon_1 > 1$ and $\gamma > \gamma_0$ in Theorem 1. -/
theorem tendsto_scaledCov_lrd_gt_of_gt_one {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L f) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hv₁ : 1 < v₁) (hgamma : v₁ / v₂ < gamma)
    (x y : PosQuad) :
    Tendsto (fun lam ↦ scaledCov f (fun l _ ↦ lrdNorm v₁ v₂ gamma l) lam gamma x y) atTop
      (𝓝 (lrdKappaPlusSq v₁ v₂ gamma L * fbsKernel2D 1 (lrdHp2 v₁ v₂) x y)) := by
  have hgp : 0 < gamma := lt_trans (div_pos hF.v₁_pos hF.v₂_pos) hgamma
  let alpha : ℝ := gamma * v₂ / v₁
  have halpha : 1 < alpha := by
    dsimp only [alpha]
    rw [one_lt_div hF.v₁_pos]
    exact (div_lt_iff₀ hF.v₂_pos).mp hgamma
  obtain ⟨Cf, hCf, hf_bd⟩ := exists_bound_f_div_anisoRadial hF hf_nn
  obtain ⟨Cy, hCy, hby⟩ := norm_dirichlet_pair_prod_le x.2.2 y.2.2
  let bound : ℝ × ℝ → ℝ := fun u ↦
    (x.1.1 * y.1.1 * Cy * Cf) * ((1 + u.2 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹)
  have hbound_int : Integrable bound volume :=
    (integrable_one_add_sq_inv_div_anisoRadial hv₁ hF.v₂_pos hF.upsilon_gt_one).const_mul _
  let G : ℝ → ℝ × ℝ → ℝ := fun lam ↦
    rescaledCovIntegrand f lam gamma (lam ^ alpha) (lam ^ gamma) (lam ^ (-(gamma * v₂))) x y
  have hw_eq : ∀ {lam : ℝ}, 0 < lam →
      (lrdNorm v₁ v₂ gamma lam) ^ (-2 : ℤ) * lam ^ 2 * (lam ^ gamma) ^ 2 *
        (lam ^ alpha * lam ^ gamma)⁻¹ = 1 * lam ^ (-(gamma * v₂)) := fun {lam} hlam ↦ by
    have hnot : ¬ ((v₁ / v₂ < gamma ∧ v₁ = 1) ∨ (gamma < v₁ / v₂ ∧ v₂ = 1)) := by
      rintro (⟨_, rfl⟩ | ⟨hgt, _⟩)
      · exact hv₁.ne' rfl
      · linarith
    rw [lrdNorm_def]
    simp only [hnot, ↓reduceIte, mul_one, lrdH_of_le hgamma.le, lrdHp1_of_one_le hv₁.le,
      lrdHp2_of_one_le hv₁.le]
    have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam _
    have hla : 0 < lam ^ alpha := Real.rpow_pos_of_pos hlam _
    rw [← Real.rpow_intCast, ← Real.rpow_mul hlam.le, mul_inv,
      ← Real.rpow_two lam, ← Real.rpow_two (lam ^ gamma), ← Real.rpow_mul hlam.le,
      ← Real.rpow_neg_one (lam ^ alpha), ← Real.rpow_neg_one (lam ^ gamma),
      ← Real.rpow_mul hlam.le, ← Real.rpow_mul hlam.le, one_mul]
    simp only [← Real.rpow_add hlam]
    congr 1; push_cast; dsimp only [alpha]; ring
  have hG_meas : ∀ᶠ lam in atTop, AEStronglyMeasurable (G lam) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (scaledCov_eq_rescale hf_int (fun l _ ↦ lrdNorm v₁ v₂ gamma l) lam gamma
      (lam ^ alpha) (lam ^ gamma) 1 (lam ^ (-(gamma * v₂))) hlam (Real.rpow_pos_of_pos hlam _)
      (Real.rpow_pos_of_pos hlam _) (hw_eq hlam) x y).2.aestronglyMeasurable
  let My := max 1 (max (2 / x.1.2) (2 / y.1.2))
  have hG_bd : ∀ᶠ lam in atTop, ∀ᵐ u ∂volume, ‖G lam u‖ ≤ bound u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_rpow_atTop hgp).eventually (eventually_ge_atTop My)] with lam hlam hlam2
    filter_upwards [compl_mem_ae_iff.mpr volume_singleton_zero_prod] with u hu
    by_cases hmem : u ∈ Set.Icc (-lam ^ alpha * Real.pi) (lam ^ alpha * Real.pi) ×ˢ
        Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi)
    · have hu2 : |u.2| ≤ lam ^ gamma * Real.pi :=
        abs_le.mpr ⟨by linarith [hmem.2.1], hmem.2.2⟩
      have h1x : ‖(lam : ℂ)⁻¹ *
          dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam ^ alpha)‖ ≤ x.1.1 := by
        simpa [Real.rpow_one] using norm_dirichlet_super_le (beta := 1) hlam x.2.1 u.1
      have h1y : ‖(lam : ℂ)⁻¹ *
          dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam ^ alpha)‖ ≤ y.1.1 := by
        simpa [Real.rpow_one] using norm_dirichlet_super_le (beta := 1) hlam y.2.1 u.1
      have h1 : ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam ^ alpha) *
          starRingEnd ℂ ((lam : ℂ)⁻¹ *
            dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam ^ alpha))‖ ≤ x.1.1 * y.1.1 := by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul h1x h1y (norm_nonneg _) x.2.1.le
      have h2 := hby hgp hlam2 hu2
      have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam _
      have hla : 0 < lam ^ alpha := Real.rpow_pos_of_pos hlam _
      have hv_mem := div_mem_piBox_of_mem_rescaled hla hlg hmem
      have hv_ne : (u.1 / lam ^ alpha, u.2 / lam ^ gamma) ≠ (0, 0) := fun hv0 ↦ hu (Prod.ext
        (div_eq_zero_iff.mp (congrArg Prod.fst hv0) |>.resolve_right hla.ne')
        (div_eq_zero_iff.mp (congrArg Prod.snd hv0) |>.resolve_right hlg.ne'))
      have hrho : anisoRadial v₁ v₂ (u.1 / lam ^ alpha, u.2 / lam ^ gamma) =
          lam ^ (-(gamma * v₂)) * anisoRadial v₁ v₂ u := by
        rw [anisoRadial_apply, anisoRadial_def, abs_div, abs_div, abs_of_pos hla, abs_of_pos hlg,
          Real.div_rpow (abs_nonneg _) hla.le, Real.div_rpow (abs_nonneg _) hlg.le,
          ← Real.rpow_mul hlam.le, ← Real.rpow_mul hlam.le,
          show alpha * v₁ = gamma * v₂ by dsimp only [alpha]; field_simp [hF.v₁_pos.ne'],
          Real.rpow_neg hlam.le]
        ring
      have hf_le : lam ^ (-(gamma * v₂)) * f (u.1 / lam ^ alpha, u.2 / lam ^ gamma) ≤
          Cf * (anisoRadial v₁ v₂ u)⁻¹ := by
        have hfv := hf_bd _ hv_mem hv_ne
        rw [hrho] at hfv
        have hpos_lam : 0 < lam ^ (-(gamma * v₂)) := Real.rpow_pos_of_pos hlam _
        have hpos_rho : 0 < anisoRadial v₁ v₂ u :=
          anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu
        calc lam ^ (-(gamma * v₂)) * f (u.1 / lam ^ alpha, u.2 / lam ^ gamma)
            ≤ lam ^ (-(gamma * v₂)) * (Cf / (lam ^ (-(gamma * v₂)) * anisoRadial v₁ v₂ u)) :=
              mul_le_mul_of_nonneg_left hfv hpos_lam.le
          _ = Cf * (anisoRadial v₁ v₂ u)⁻¹ := by field_simp [hpos_lam.ne', hpos_rho.ne']
      simp only [G, rescaledCovIntegrand_def, Set.indicator_of_mem hmem]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hlam.le _) (hf_nn _))]
      have hker : |((((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam ^ alpha) *
            starRingEnd ℂ ((lam : ℂ)⁻¹ *
              dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam ^ alpha))) *
          (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
            starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)))).re)| ≤
          (x.1.1 * y.1.1) * (Cy * (1 + u.2 ^ 2)⁻¹) :=
        (Complex.abs_re_le_norm _).trans ((norm_mul _ _).trans_le (mul_le_mul h1 h2
          (norm_nonneg _) (mul_nonneg x.2.1.le y.2.1.le)))
      calc _ ≤ (x.1.1 * y.1.1 * (Cy * (1 + u.2 ^ 2)⁻¹)) * (Cf * (anisoRadial v₁ v₂ u)⁻¹) :=
            mul_le_mul hker hf_le (mul_nonneg (Real.rpow_nonneg hlam.le _) (hf_nn _))
              (mul_nonneg (mul_nonneg x.2.1.le y.2.1.le)
                (mul_nonneg hCy.le (inv_nonneg.mpr (by positivity))))
        _ = bound u := by dsimp only [bound]; ring
    · simp only [G, rescaledCovIntegrand_def, Set.indicator_of_notMem hmem, norm_zero]
      have hrho_nn : 0 ≤ (anisoRadial v₁ v₂ u)⁻¹ := inv_nonneg.mpr (anisoRadial_nonneg v₁ v₂ u)
      dsimp only [bound]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg x.2.1.le y.2.1.le) hCy.le) hCf.le)
        (mul_nonneg (inv_nonneg.mpr (by positivity)) hrho_nn)
  have hG_lim : ∀ᵐ u ∂volume, Tendsto (fun lam ↦ G lam u) atTop
      (𝓝 ((x.1.1 * y.1.1) * ((pairKernel1D x.1.2 y.1.2 u.2).re *
        (L u / anisoRadial v₁ v₂ u)))) := by
    filter_upwards [compl_mem_ae_iff.mpr volume_axes_union_zero] with u
      (hu_axes : ¬ (u.1 = 0 ∨ u.2 = 0))
    rw [not_or] at hu_axes
    have hu : u ≠ (0, 0) := fun h0 ↦ hu_axes.1 (congrArg Prod.fst h0)
    have hD1 := tendsto_dirichlet_super_pair zero_lt_one halpha x.2.1 y.2.1 u.1
    simp only [Real.rpow_one] at hD1
    have hD2 := tendsto_dirichlet_pair_complex hgp x.2.2 y.2.2 hu_axes.2
    have hker_lim : Tendsto (fun lam : ℝ ↦
        ((((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam ^ alpha) *
            starRingEnd ℂ ((lam : ℂ)⁻¹ *
              dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam ^ alpha))) *
          (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma) *
            starRingEnd ℂ (((lam ^ gamma : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)))).re))
        atTop (𝓝 ((x.1.1 * y.1.1) * (pairKernel1D x.1.2 y.1.2 u.2).re)) := by
      have hm := (Complex.continuous_re.tendsto _).comp (hD1.mul hD2)
      rw [Complex.re_ofReal_mul] at hm
      exact hm
    have hv_lim : Tendsto (fun lam : ℝ ↦ (u.1 / lam ^ alpha, u.2 / lam ^ gamma)) atTop
        (nhdsWithin (0, 0) {x : ℝ × ℝ | x ≠ (0, 0)}) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · rw [nhds_prod_eq]
        exact (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))).prodMk
          (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hgp))
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam h0
        exact hu_axes.2 (div_eq_zero_iff.mp (congrArg Prod.snd h0) |>.resolve_right
          (Real.rpow_pos_of_pos hlam _).ne')
    have hf_lim : Tendsto (fun lam : ℝ ↦ lam ^ (-(gamma * v₂)) *
        f (u.1 / lam ^ alpha, u.2 / lam ^ gamma)) atTop (𝓝 (L u / anisoRadial v₁ v₂ u)) := by
      have h1 := ((hF.asymp_f.comp hv_lim).mul_const (L u / anisoRadial v₁ v₂ u))
      rw [one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hlg : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam _
      have hla : 0 < lam ^ alpha := Real.rpow_pos_of_pos hlam _
      have hL_eq : L (u.1 / lam ^ alpha, u.2 / lam ^ gamma) = L u := by
        have hi := hF.inv_L (lam ^ (-(gamma * v₂))) (Real.rpow_pos_of_pos hlam _) u hu
        have h1' : (lam ^ (-(gamma * v₂))) ^ (1 / v₁) * u.1 = u.1 / lam ^ alpha := by
          rw [← Real.rpow_mul hlam.le, neg_mul, Real.rpow_neg hlam.le, inv_mul_eq_div]
          congr 2; dsimp only [alpha]; ring
        have h2' : (lam ^ (-(gamma * v₂))) ^ (1 / v₂) * u.2 = u.2 / lam ^ gamma := by
          rw [← Real.rpow_mul hlam.le, neg_mul, mul_assoc, mul_one_div_cancel hF.v₂_pos.ne',
            mul_one, Real.rpow_neg hlam.le, inv_mul_eq_div]
        rwa [h1', h2'] at hi
      have hrho : anisoRadial v₁ v₂ (u.1 / lam ^ alpha, u.2 / lam ^ gamma) =
          lam ^ (-(gamma * v₂)) * anisoRadial v₁ v₂ u := by
        rw [anisoRadial_apply, anisoRadial_def, abs_div, abs_div, abs_of_pos hla, abs_of_pos hlg,
          Real.div_rpow (abs_nonneg _) hla.le, Real.div_rpow (abs_nonneg _) hlg.le,
          ← Real.rpow_mul hlam.le, ← Real.rpow_mul hlam.le,
          show alpha * v₁ = gamma * v₂ by dsimp only [alpha]; field_simp [hF.v₁_pos.ne'],
          Real.rpow_neg hlam.le]
        ring
      have hL_ne : L u ≠ 0 := (hF.pos_L u hu).ne'
      have hrho_ne : anisoRadial v₁ v₂ u ≠ 0 :=
        (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu).ne'
      dsimp only [Function.comp_apply]
      rw [hL_eq, hrho]
      field_simp [hL_ne, hrho_ne]
    have hlim : Tendsto (fun lam ↦ G lam u) atTop
        (𝓝 (((x.1.1 * y.1.1) * (pairKernel1D x.1.2 y.1.2 u.2).re) *
          (L u / anisoRadial v₁ v₂ u))) := by
      refine (hker_lim.mul hf_lim).congr' ?_
      filter_upwards [eventually_mem_rescaled_box (tendsto_rpow_atTop (zero_lt_one.trans halpha))
        (tendsto_rpow_atTop hgp) u] with lam hmem
      simp only [G, rescaledCovIntegrand_def]
      rw [Set.indicator_of_mem hmem]
    simpa only [mul_assoc] using hlim
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hG_meas hG_bd hbound_int
    hG_lim
  have hlim_eq : (∫ u : ℝ × ℝ, (x.1.1 * y.1.1) * ((pairKernel1D x.1.2 y.1.2 u.2).re *
        (L u / anisoRadial v₁ v₂ u))) =
      lrdKappaPlusSq v₁ v₂ gamma L * fbsKernel2D 1 (lrdHp2 v₁ v₂) x y := by
    have hH0 : 0 < lrdHp2 v₁ v₂ := by linarith [lrdHp2_ge_half (v₁ := v₁) hF.v₂_pos]
    have hH1 : lrdHp2 v₁ v₂ < 1 := lrdHp2_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one
    obtain ⟨M_L, _, hM_L⟩ := IsGeneralizedInvariant.bdd_of_continuousOn hF.inv_L hF.cont_L
      hF.v₁_pos hF.v₂_pos
    obtain ⟨C2, _, hC2⟩ := norm_pairKernel1D_le x.1.2 y.1.2
    have hker_int : Integrable (fun u : ℝ × ℝ ↦
        (pairKernel1D x.1.2 y.1.2 u.2).re * (L u / anisoRadial v₁ v₂ u)) volume := by
      have hm_ker : AEStronglyMeasurable (fun u : ℝ × ℝ ↦
          (pairKernel1D x.1.2 y.1.2 u.2).re * (L u / anisoRadial v₁ v₂ u)) volume := by
        have hm1 : Measurable fun u : ℝ × ℝ ↦ (pairKernel1D x.1.2 y.1.2 u.2).re := by
          have : (fun u : ℝ × ℝ ↦ pairKernel1D x.1.2 y.1.2 u.2) = fun u : ℝ × ℝ ↦
              (1 - Complex.exp (Complex.I * (x.1.2 : ℂ) * (u.2 : ℂ))) *
                (1 - Complex.exp (-Complex.I * (y.1.2 : ℂ) * (u.2 : ℂ))) / ((u.2 : ℂ) ^ 2) := by
            ext u; exact pairKernel1D_def _ _ _
          exact Complex.continuous_re.measurable.comp (by rw [this]; fun_prop)
        have hm2 : Measurable fun u : ℝ × ℝ ↦ (anisoRadial v₁ v₂ u)⁻¹ :=
          ((((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hF.v₁_pos.le).add
            ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦
              Or.inr hF.v₂_pos.le)).measurable).inv
        exact (hm1.aestronglyMeasurable.mul
          ((aesm_of_continuousOn_compl_zero hF.cont_L).mul hm2.aestronglyMeasurable)).congr
          (.of_forall fun u ↦ by simp [div_eq_mul_inv])
      refine ((integrable_one_add_sq_inv_div_anisoRadial hv₁ hF.v₂_pos hF.upsilon_gt_one).const_mul
        (C2 * M_L)).mono' hm_ker ?_
      filter_upwards [compl_mem_ae_iff.mpr volume_singleton_zero_prod] with u hu
      have hre := (Complex.abs_re_le_norm (pairKernel1D x.1.2 y.1.2 u.2)).trans (hC2 u.2)
      have hden : 0 < anisoRadial v₁ v₂ u := anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hden]
      calc |(pairKernel1D x.1.2 y.1.2 u.2).re| * (|L u| / anisoRadial v₁ v₂ u)
          ≤ (C2 * (1 + u.2 ^ 2)⁻¹) * (M_L / anisoRadial v₁ v₂ u) :=
            mul_le_mul hre (div_le_div_of_nonneg_right (hM_L u hu) hden.le)
              (by positivity) (by positivity)
        _ = C2 * M_L * ((1 + u.2 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹) := by ring
    rw [integral_const_mul, Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod] at hker_int
    rw [integral_prod_symm _ hker_int]
    have hinner : ∀ u₂ : ℝ, u₂ ≠ 0 →
        (∫ u₁ : ℝ, (pairKernel1D x.1.2 y.1.2 u₂).re * (L (u₁, u₂) / anisoRadial v₁ v₂ (u₁, u₂))) =
        ((pairKernel1D x.1.2 y.1.2 u₂).re * |u₂| ^ (1 - 2 * lrdHp2 v₁ v₂)) *
          ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1) := fun u₂ hu₂ ↦ by
      rw [integral_const_mul, integral_slice_anisoRadial_gt_one hv₁ hF.v₂_pos hF.even_L
        hF.inv_L hu₂, mul_assoc]
    have hae : (fun u₂ : ℝ ↦ ∫ u₁ : ℝ,
        (pairKernel1D x.1.2 y.1.2 u₂).re * (L (u₁, u₂) / anisoRadial v₁ v₂ (u₁, u₂))) =ᵐ[volume]
        fun u₂ : ℝ ↦ ((pairKernel1D x.1.2 y.1.2 u₂).re * |u₂| ^ (1 - 2 * lrdHp2 v₁ v₂)) *
          ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1) := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu₂
      exact hinner u₂ hu₂
    rw [integral_congr_ae hae, integral_mul_const]
    have hp1 : ∫ u₂ : ℝ, (pairKernel1D x.1.2 y.1.2 u₂).re * |u₂| ^ (1 - 2 * lrdHp2 v₁ v₂) =
        fbmSpectralConst (lrdHp2 v₁ v₂) * fbsKernel1D (lrdHp2 v₁ v₂) x.1.2 y.1.2 := by
      simpa only [pairKernel1D_def] using
        integral_one_sub_exp_pair_rpow hH0 hH1 x.2.2 y.2.2
    have hfbs1 : fbsKernel1D 1 x.1.1 y.1.1 = x.1.1 * y.1.1 := by
      rw [fbsKernel1D_of_ne_zero one_ne_zero, mul_one, Real.rpow_two, Real.rpow_two,
        Real.rpow_two, sq_abs, sq_abs, sq_abs]
      ring
    rw [hp1, lrdKappaPlusSq_def, fbsKernel2D_def, hfbs1]
    simp only [not_lt.mpr hv₁.le, hv₁.ne', ↓reduceIte]
    ring
  rw [hlim_eq] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hsc := (scaledCov_eq_rescale hf_int (fun l _ ↦ lrdNorm v₁ v₂ gamma l) lam gamma
    (lam ^ alpha) (lam ^ gamma) 1 (lam ^ (-(gamma * v₂))) hlam (Real.rpow_pos_of_pos hlam _)
    (Real.rpow_pos_of_pos hlam _) (hw_eq hlam) x y).1
  simpa [G] using hsc.symm

end LRDCovariancePowerLimits

end Papers.arxiv_2301_02015
