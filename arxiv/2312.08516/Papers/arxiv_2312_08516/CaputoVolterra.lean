module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "A shooting-Newton procedure for solving fractional terminal value problems",
   arXiv:2312.08516v1, https://arxiv.org/abs/2312.08516, DOI:
   https://doi.org/10.1016/j.amc.2024.129164. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08516.Defs

/-!
# Weakly-Singular Caputo–Volterra Equivalence

Establishes bidirectional equivalence on `[0, T]` between Caputo fractional initial value problems
(and matrix variational equations) and second-kind Abel–Volterra Riemann–Liouville integral
equations for `arXiv:2312.08516v1` under standard Lean axioms, accommodating weakly singular
trajectories whose first derivatives are integrable on `(0, T)`.

## Main declarations

- `Papers.«arxiv-2312.08516».riemannLiouvilleIntegral_caputoDeriv_of_integrableOn_deriv`:
  right-inverse identity $(I_{0^+}^\alpha ({}^C D_{0^+}^\alpha y))(t) = y(t) - y(0)$ on `[0, T]`.
- `Papers.«arxiv-2312.08516».isNonautoVolterraIVPSolution_of_isNonautoCaputoIVPSolution`,
  `Papers.«arxiv-2312.08516».isVolterraIVPSolution_of_isCaputoIVPSolution`: Caputo-to-Volterra
  reduction for weakly singular solutions.
- `Papers.«arxiv-2312.08516».caputoDeriv_add_riemannLiouvilleIntegral`,
  `Papers.«arxiv-2312.08516».hasDerivAt_add_riemannLiouvilleIntegral`: derivative formula and
  Caputo left-inverse on `(0, T]`.
- `Papers.«arxiv-2312.08516».isNonautoCaputoIVPSolution_of_c1Alpha`,
  `Papers.«arxiv-2312.08516».isCaputoIVPSolution_of_c1Alpha`,
  `Papers.«arxiv-2312.08516».isLinearCaputoVariationalSolution_of_c1Alpha`: Volterra-to-Caputo
  lifting for trajectories and matrix variational solutions.

## Source correspondence

- `ShootingNewton5.tex` (`arXiv:2312.08516v1`):
  - `\label{Dalfa}`, `\label{Ialfa}`, `\label{ivp}`, `\label{sol0}` (Section 1, lines 211–227):
    `riemannLiouvilleIntegral_caputoDeriv_of_integrableOn_deriv`,
    `isNonautoVolterraIVPSolution_of_isNonautoCaputoIVPSolution`,
    `isVolterraIVPSolution_of_isCaputoIVPSolution`,
    `isNonautoCaputoIVPSolution_of_c1Alpha`, `isCaputoIVPSolution_of_c1Alpha`.
  - `\label{varpro}`, `\label{Phi}` (Section 2, Theorem 1, lines 248–264):
    `isLinearCaputoVariationalSolution_of_c1Alpha`.
-/

public section

namespace Papers.arxiv_2312_08516

open Filter MeasureTheory Set
open scoped Topology

private lemma riemannLiouvilleIntegral_comp_of_one_le_add {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {β γ t : ℝ} {g : ℝ → E} (hβ : 0 < β) (hγ : 0 < γ) (hβγ : 1 ≤ β + γ)
    (hg : IntegrableOn g (Ioo 0 t)) :
    RiemannLiouvilleIntegrable β 0 (riemannLiouvilleIntegral γ 0 g) t ∧
      riemannLiouvilleIntegral β 0 (riemannLiouvilleIntegral γ 0 g) t =
        riemannLiouvilleIntegral (β + γ) 0 g t := by
  rcases le_or_gt t 0 with ht | ht
  · exact ⟨riemannLiouvilleIntegrable_of_le ht _,
      by rw [riemannLiouvilleIntegral_of_le ht, riemannLiouvilleIntegral_of_le ht]⟩
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let k : ℝ × ℝ → ℝ := fun p ↦
    ((t - p.1) ^ (β - 1) / Real.Gamma β) * ((p.1 - p.2) ^ (γ - 1) / Real.Gamma γ)
  let K : ℝ × ℝ → E := S.indicator fun p ↦ k p • g p.2
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hGβγ : 0 < Real.Gamma (β + γ) := Real.Gamma_pos_of_pos (by linarith)
  have hk_eval : ∀ z ∈ Ioo (0 : ℝ) t,
      (∫ s in Ioo z t, k (s, z)) = (t - z) ^ (β + γ - 1) / Real.Gamma (β + γ) ∧
      IntegrableOn (fun s ↦ k (s, z)) (Ioo z t) := by
    intro z hz
    have hval : ∫ s in Ioo z t, k (s, z) = (t - z) ^ (β + γ - 1) / Real.Gamma (β + γ) := by
      have hpull : ∫ s in Ioo z t, k (s, z) =
          (Real.Gamma γ)⁻¹ * riemannLiouvilleIntegral β z (fun s ↦ (s - z) ^ (γ - 1)) t := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by dsimp [k]; ring
      rw [hpull, riemannLiouvilleIntegral_sub_rpow hβ (by linarith) hz.2,
        show γ - 1 + 1 = γ by ring, show β + (γ - 1) + 1 = β + γ by ring,
        show β + (γ - 1) = β + γ - 1 by ring]
      field_simp [hGγ.ne']
    have htz : 0 < t - z := sub_pos.mpr hz.2
    refine ⟨hval, (intervalIntegrable_iff_integrableOn_Ioo_of_le hz.2.le).mp
      (intervalIntegral.intervalIntegrable_of_integral_ne_zero ?_)⟩
    rw [intervalIntegral.integral_of_le hz.2.le, integral_Ioc_eq_integral_Ioo, hval]
    positivity
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
    AEStronglyMeasurable.indicator
      (((((measurable_const.sub measurable_fst).pow_const _).div_const _).mul
        (((measurable_fst.sub measurable_snd).pow_const _).div_const _)).aestronglyMeasurable.smul
        hg.aestronglyMeasurable.comp_snd) hS
  have hK_slice_s : ∀ s ∈ Ioo (0 : ℝ) t, ∫ z, K (s, z) ∂μ =
      ((t - s) ^ (β - 1) / Real.Gamma β) • riemannLiouvilleIntegral γ 0 g s := by
    intro s hs
    have hcongr : ∫ z, K (s, z) ∂μ = ∫ z, (Ioo 0 s).indicator (fun z ↦
        ((t - s) ^ (β - 1) / Real.Gamma β) • (((s - z) ^ (γ - 1) / Real.Gamma γ) • g z)) z ∂μ :=
      setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ by
        by_cases hzs : z < s
        · simp [K, S, k, hzs, indicator_of_mem (show z ∈ Ioo 0 s from ⟨hz.1, hzs⟩), smul_smul]
        · simp [K, S, hzs]
    rw [hcongr, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le),
      integral_smul, riemannLiouvilleIntegral_def]
  have hK_int : Integrable K (μ.prod μ) := by
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      have hint : Integrable ((Ioo z t).indicator fun s ↦ k (s, z) • g z) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hz.1.le)]
        exact (hk_eval z hz).2.smul_const (g z)
      refine hint.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hzs : z < s
      · simp [K, S, hzs, indicator_of_mem (show s ∈ Ioo z t from ⟨hzs, hs.2⟩)]
      · simp [K, S, hzs]
    · have hdom : Integrable (fun z ↦ (t ^ (β + γ - 1) / Real.Gamma (β + γ)) * ‖g z‖) μ :=
        hg.norm.const_mul _
      have hw_meas : AEStronglyMeasurable
          (fun z ↦ ((t - z) ^ (β + γ - 1) / Real.Gamma (β + γ)) * ‖g z‖) μ :=
        ((((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable).mul
          hg.norm.aestronglyMeasurable
      have hw_int : Integrable
          (fun z ↦ ((t - z) ^ (β + γ - 1) / Real.Gamma (β + γ)) * ‖g z‖) μ := by
        refine hdom.mono' hw_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        have htz : 0 < t - z := sub_pos.mpr hz.2
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow htz.le (by linarith [hz.1]) (by linarith)) hGβγ.le)
          (norm_nonneg _)
      refine hw_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      have hcongr : ∫ s, ‖K (s, z)‖ ∂μ =
          ∫ s, (Ioo z t).indicator (fun s ↦ k (s, z) * ‖g z‖) s ∂μ :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          by_cases hzs : z < s
          · have hts : 0 < t - s := sub_pos.mpr hs.2
            have hsz : 0 < s - z := sub_pos.mpr hzs
            have hkpos : 0 < k (s, z) := by dsimp [k]; positivity
            simp [K, S, hzs, indicator_of_mem (show s ∈ Ioo z t from ⟨hzs, hs.2⟩),
              norm_smul, abs_of_pos hkpos]
          · simp [K, S, hzs]
      rw [hcongr, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hz.1.le),
        integral_mul_const, (hk_eval z hz).1]
  refine ⟨?_, ?_⟩
  · rw [riemannLiouvilleIntegrable_iff]
    refine hK_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hK_slice_s s hs
  · have hswap : ∫ s, ∫ z, K (s, z) ∂μ ∂μ = ∫ z, ∫ s, K (s, z) ∂μ ∂μ :=
      integral_integral_swap hK_int
    have hlhs : ∫ s, ∫ z, K (s, z) ∂μ ∂μ =
        riemannLiouvilleIntegral β 0 (riemannLiouvilleIntegral γ 0 g) t := by
      rw [riemannLiouvilleIntegral_def]
      exact setIntegral_congr_fun measurableSet_Ioo hK_slice_s
    rw [← hlhs, hswap, riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    have hcongr : ∫ s, K (s, z) ∂μ = ∫ s, (Ioo z t).indicator (fun s ↦ k (s, z) • g z) s ∂μ :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        by_cases hzs : z < s
        · simp [K, S, hzs, indicator_of_mem (show s ∈ Ioo z t from ⟨hzs, hs.2⟩)]
        · simp [K, S, hzs]
    rw [hcongr, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hz.1.le),
      integral_smul_const, (hk_eval z hz).1]

private lemma continuousAt_riemannLiouvilleIntegral_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T x₀ : ℝ} {g : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1)
    (hg_cont : ContinuousOn g (Ioo 0 T)) (hg_int : IntegrableOn g (Ioo 0 T))
    (hx₀ : x₀ ∈ Ioo 0 T) :
    ContinuousAt (riemannLiouvilleIntegral α 0 g) x₀ := by
  let a : ℝ := x₀ / 2
  let b : ℝ := (x₀ + T) / 2
  let c : ℝ := (a + x₀) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [hx₀.1]
  have hac : a < c := by dsimp [a, c]; linarith [hx₀.1]
  have hcx : c < x₀ := by dsimp [a, c]; linarith [hx₀.1]
  have hxb : x₀ < b := by dsimp [b]; linarith [hx₀.2]
  have hbT : b < T := by dsimp [b]; linarith [hx₀.2]
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hhead : ContinuousAt
      (fun s ↦ ∫ z in Ioo 0 a, ((s - z) ^ (α - 1) / Real.Gamma α) • g z) x₀ := by
    have hga : IntegrableOn g (Ioo 0 a) :=
      hg_int.mono_set (Ioo_subset_Ioo_right ((hac.trans hcx).le.trans hx₀.2.le))
    refine continuousAt_of_dominated
      (Filter.Eventually.of_forall fun _ ↦
        ((((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable.smul
          hga.aestronglyMeasurable)) ?_
      (hga.norm.const_mul ((c - a) ^ (α - 1) / Real.Gamma α)) ?_
    · filter_upwards [Ioi_mem_nhds hcx] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      have hca : 0 < c - a := sub_pos.mpr hac
      have hsz : c - a ≤ s - z := by linarith [mem_Ioi.mp hs, hz.2]
      rw [norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (hca.trans_le hsz) _), abs_of_pos hGα]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hca hsz (by linarith)) hGα.le)
        (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact (((continuousAt_id.sub continuousAt_const).rpow_const
        (Or.inl (sub_ne_zero.mpr (hz.2.trans (hac.trans hcx)).ne'))).div_const _).smul
        continuousAt_const
  have htail : ContinuousAt (riemannLiouvilleIntegral α a g) x₀ :=
    (continuousOn_riemannLiouvilleIntegral hα0 (hac.trans (hcx.trans hxb)).le
      (hg_cont.mono (Icc_subset_Ioo ha0 hbT))).continuousAt (Icc_mem_nhds (hac.trans hcx) hxb)
  refine (hhead.add htail).congr ?_
  filter_upwards [Ioo_mem_nhds hcx hxb] with s hs
  have has : a < s := hac.trans hs.1
  have hsT : s < T := hs.2.trans hbT
  have h1 : IntervalIntegrable (fun z ↦ ((s - z) ^ (α - 1) / Real.Gamma α) • g z) volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha0.le]
    have hga : IntegrableOn g (Ioo 0 a) :=
      hg_int.mono_set (Ioo_subset_Ioo_right (has.trans hsT).le)
    refine (hga.norm.const_mul ((s - a) ^ (α - 1) / Real.Gamma α)).mono'
      ((((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable.smul
        hga.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hsa : 0 < s - a := sub_pos.mpr has
    have hsz : s - a ≤ s - z := by linarith [hz.2]
    rw [norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos (hsa.trans_le hsz) _), abs_of_pos hGα]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hsa hsz (by linarith)) hGα.le)
      (norm_nonneg _)
  have h2 : IntervalIntegrable (fun z ↦ ((s - z) ^ (α - 1) / Real.Gamma α) • g z) volume a s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le has.le).mpr
      (ContinuousOn.riemannLiouvilleIntegrable hα0 (hg_cont.mono (Icc_subset_Ioo ha0 hsT)))
  have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [intervalIntegral.integral_of_le ha0.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le has.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (ha0.trans has).le, integral_Ioc_eq_integral_Ioo] at hadj
  dsimp only [Pi.add_apply]
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, hadj]

/-- Weakly singular Caputo–Volterra right-inverse on a real Banach space: if $0 < \alpha < 1$ and
$y$ is continuous on $[0, T]$, differentiable on $(0, T)$, and has integrable derivative on
$(0, T)$, then $(I_{0^+}^\alpha ({}^C D_{0^+}^\alpha y))(t) = y(t) - y(0)$ for all
$t \in [0, T]$. -/
theorem riemannLiouvilleIntegral_caputoDeriv_of_integrableOn_deriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T t : ℝ} {y : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1)
    (hy_cont : ContinuousOn y (Icc 0 T)) (hy_diff : DifferentiableOn ℝ y (Ioo 0 T))
    (hy_int : IntegrableOn (deriv y) (Ioo 0 T)) (ht : t ∈ Icc 0 T) :
    riemannLiouvilleIntegral α 0 (caputoDeriv α 0 y) t = y t - y 0 := by
  have hy_int_t : IntegrableOn (deriv y) (Ioo 0 t) :=
    hy_int.mono_set (Ioo_subset_Ioo_right ht.2)
  have hcomp := (riemannLiouvilleIntegral_comp_of_one_le_add (β := α) (γ := 1 - α)
    hα0 (by linarith) (by linarith) hy_int_t).2
  have hcap : riemannLiouvilleIntegral α 0 (caputoDeriv α 0 y) t =
      riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral (1 - α) 0 (deriv y)) t :=
    riemannLiouvilleIntegral_congr fun s _ ↦ caputoDeriv_def α 0 y s
  rw [hcap, hcomp, show α + (1 - α) = 1 by ring, riemannLiouvilleIntegral_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hy_cont.mono (Icc_subset_Icc_right ht.2))
    (fun x hx ↦ (hy_diff.differentiableAt (Ioo_mem_nhds hx.1 (hx.2.trans_le ht.2))).hasDerivAt)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr hy_int_t)

/-- Any weakly singular solution of the non-autonomous Caputo fractional IVP with integrable
first derivative on $(0, T)$ solves the non-autonomous Abel–Volterra integral equation on
$[0, T]$. -/
theorem isNonautoVolterraIVPSolution_of_isNonautoCaputoIVPSolution {m : ℕ}
    {α T : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hα0 : 0 < α) (hα1 : α < 1) (hy : IsNonautoCaputoIVPSolution α T f ρ₀ y)
    (hy_diff : DifferentiableOn ℝ y (Ioo 0 T)) (hy_int : IntegrableOn (deriv y) (Ioo 0 T)) :
    IsNonautoVolterraIVPSolution α T f ρ₀ y := by
  rw [isNonautoCaputoIVPSolution_iff] at hy
  rcases hy with ⟨hy_cont, hy_eq, hy0⟩
  rw [isNonautoVolterraIVPSolution_iff]
  refine ⟨hy_cont, fun t ht ↦ ?_⟩
  have hcongr : riemannLiouvilleIntegral α 0 (fun x ↦ f x (y x)) t =
      riemannLiouvilleIntegral α 0 (caputoDeriv α 0 y) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦ (hy_eq s ⟨hs.1, (hs.2.trans_le ht.2).le⟩).symm
  rw [hcongr, riemannLiouvilleIntegral_caputoDeriv_of_integrableOn_deriv hα0 hα1
    hy_cont hy_diff hy_int ht, hy0, add_sub_cancel]

/-- Autonomous weakly singular Caputo-to-Volterra implication on $[0, T]$. -/
theorem isVolterraIVPSolution_of_isCaputoIVPSolution {m : ℕ}
    {α T : ℝ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hα0 : 0 < α) (hα1 : α < 1) (hy : IsCaputoIVPSolution α T f ρ₀ y)
    (hy_diff : DifferentiableOn ℝ y (Ioo 0 T)) (hy_int : IntegrableOn (deriv y) (Ioo 0 T)) :
    IsVolterraIVPSolution α T f ρ₀ y := by
  rw [isVolterraIVPSolution_iff]
  exact isNonautoVolterraIVPSolution_iff.mp
    (isNonautoVolterraIVPSolution_of_isNonautoCaputoIVPSolution (f := fun _ ↦ f) hα0 hα1
      (isNonautoCaputoIVPSolution_iff.mpr (isCaputoIVPSolution_iff.mp hy)) hy_diff hy_int)

/-- Derivative formula $\frac{\mathrm{d}}{\mathrm{d}x}(u_0 + I_{0^+}^\alpha G)(x) =
\frac{x^{\alpha - 1}}{\Gamma(\alpha)} G(0) + (I_{0^+}^\alpha G')(x)$ on $(0, T)$ when $G$ is
continuous on $[0, T]$ and continuously differentiable on $(0, T)$ with integrable derivative. -/
theorem hasDerivAt_add_riemannLiouvilleIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T x : ℝ} (u₀ : E) {G : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1)
    (hG_cont : ContinuousOn G (Icc 0 T)) (hG_diff : DifferentiableOn ℝ G (Ioo 0 T))
    (hG_deriv_cont : ContinuousOn (deriv G) (Ioo 0 T))
    (hG_int : IntegrableOn (deriv G) (Ioo 0 T)) (hx : x ∈ Ioo 0 T) :
    HasDerivAt (fun y ↦ u₀ + riemannLiouvilleIntegral α 0 G y)
      ((x ^ (α - 1) / Real.Gamma α) • G 0 + riemannLiouvilleIntegral α 0 (deriv G) x) x := by
  have hftc : ∀ s ∈ Icc 0 T, G s = G 0 + riemannLiouvilleIntegral 1 0 (deriv G) s := fun s hs ↦ by
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hG_cont.mono (Icc_subset_Icc_right hs.2))
        (fun z hz ↦ (hG_diff.differentiableAt (Ioo_mem_nhds hz.1 (hz.2.trans_le hs.2))).hasDerivAt)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
          (hG_int.mono_set (Ioo_subset_Ioo_right hs.2))),
      add_sub_cancel]
  let φ : ℝ → E := riemannLiouvilleIntegral α 0 (deriv G)
  have hdecomp : ∀ y ∈ Ioo 0 T, u₀ + riemannLiouvilleIntegral α 0 G y =
      (u₀ + (y ^ α / Real.Gamma (α + 1)) • G 0) + ∫ s in Ioo 0 y, φ s := by
    intro y hy
    have hcongr : riemannLiouvilleIntegral α 0 G y =
        riemannLiouvilleIntegral α 0 ((fun _ ↦ G 0) + riemannLiouvilleIntegral 1 0 (deriv G)) y :=
      riemannLiouvilleIntegral_congr fun s hs ↦ hftc s ⟨hs.1.le, (hs.2.trans hy.2).le⟩
    have hint1 : RiemannLiouvilleIntegrable α 0 (fun _ : ℝ ↦ G 0) y :=
      ContinuousOn.riemannLiouvilleIntegrable hα0 continuousOn_const
    have hy_int := hG_int.mono_set (Ioo_subset_Ioo_right hy.2.le)
    have hc1 := riemannLiouvilleIntegral_comp_of_one_le_add (β := α) (γ := 1)
      hα0 zero_lt_one (by linarith) hy_int
    have hc2 := riemannLiouvilleIntegral_comp_of_one_le_add (β := 1) (γ := α)
      zero_lt_one hα0 (by linarith) hy_int
    rw [hcongr, riemannLiouvilleIntegral_add hint1 hc1.1,
      riemannLiouvilleIntegral_const hα0 hy.1.le (G 0), sub_zero, hc1.2,
      add_comm α 1, ← hc2.2, riemannLiouvilleIntegral_one, add_assoc]
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hd1 : HasDerivAt (fun y ↦ u₀ + (y ^ α / Real.Gamma (α + 1)) • G 0)
      ((x ^ (α - 1) / Real.Gamma α) • G 0) x := by
    have hdiv : HasDerivAt (fun y : ℝ ↦ y ^ α / Real.Gamma (α + 1))
        (x ^ (α - 1) / Real.Gamma α) x :=
      ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).div_const _).congr_deriv
        (by rw [Real.Gamma_add_one hα0.ne']; field_simp [hα0.ne', hGα.ne'])
    simpa using (hdiv.smul_const (G 0)).const_add u₀
  let a : ℝ := x / 2
  let b : ℝ := (x + T) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [hx.1]
  have hax : a < x := by dsimp [a]; linarith [hx.1]
  have hxb : x < b := by dsimp [b]; linarith [hx.2]
  have hbT : b < T := by dsimp [b]; linarith [hx.2]
  have hab : a ≤ b := (hax.trans hxb).le
  have hφ_cont_ab : ContinuousOn φ (Icc a b) := fun z hz ↦
    (continuousAt_riemannLiouvilleIntegral_Ioo hα0 hα1 hG_deriv_cont hG_int
      ⟨ha0.trans_le hz.1, hz.2.trans_lt hbT⟩).continuousWithinAt
  let φext : ℝ → E := fun z ↦ φ (Set.projIcc a b hab z)
  have hφext_cont : Continuous φext :=
    hφ_cont_ab.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun z ↦ (Set.projIcc a b hab z).2
  have hd2_raw : HasDerivAt (fun y ↦ (∫ s in Ioo 0 a, φ s) + ∫ s in a..y, φext s) (φ x) x := by
    have h := (intervalIntegral.integral_hasDerivAt_right (hφext_cont.intervalIntegrable a x)
      hφext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hφext_cont.continuousAt).const_add (∫ s in Ioo 0 a, φ s)
    simpa [φext, Set.projIcc_of_mem hab ⟨hax.le, hxb.le⟩] using h
  have hd2 : HasDerivAt (fun y ↦ ∫ s in Ioo 0 y, φ s) (φ x) x := by
    refine hd2_raw.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hax hxb] with y hy
    have hφ_int_y : IntervalIntegrable φ volume 0 y := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (ha0.trans hy.1).le]
      simpa using riemannLiouvilleIntegrable_iff.mp
        (riemannLiouvilleIntegral_comp_of_one_le_add (β := 1) (γ := α) zero_lt_one hα0
          (by linarith) (hG_int.mono_set (Ioo_subset_Ioo_right (hy.2.trans hbT).le))).1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hφ_int_y.mono_set (uIcc_subset_uIcc_left (by
        rw [uIcc_of_le (ha0.trans hy.1).le]; exact ⟨ha0.le, hy.1.le⟩)))
      (hφ_int_y.mono_set (uIcc_subset_uIcc_right (by
        rw [uIcc_of_le (ha0.trans hy.1).le]; exact ⟨ha0.le, hy.1.le⟩)))
    rw [intervalIntegral.integral_of_le (ha0.trans hy.1).le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le ha0.le, integral_Ioc_eq_integral_Ioo] at hadj
    rw [← hadj]
    congr 1
    rw [intervalIntegral.integral_of_le hy.1.le, intervalIntegral.integral_of_le hy.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    simp [φext, Set.projIcc_of_mem hab ⟨hs.1.le, (hs.2.trans hy.2).le⟩]
  have hev : (fun y ↦ u₀ + riemannLiouvilleIntegral α 0 G y) =ᶠ[𝓝 x]
      fun y ↦ (u₀ + (y ^ α / Real.Gamma (α + 1)) • G 0) + ∫ s in Ioo 0 y, φ s := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hdecomp y hy
  exact (hd1.add hd2).congr_of_eventuallyEq hev

/-- Caputo left-inverse of the Riemann–Liouville fractional integral on $(0, T]$ for integrands
continuous on $[0, T]$ and continuously differentiable on $(0, T)$ with integrable derivative. -/
theorem caputoDeriv_add_riemannLiouvilleIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T t : ℝ} (u₀ : E) {G : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1)
    (hG_cont : ContinuousOn G (Icc 0 T)) (hG_diff : DifferentiableOn ℝ G (Ioo 0 T))
    (hG_deriv_cont : ContinuousOn (deriv G) (Ioo 0 T))
    (hG_int : IntegrableOn (deriv G) (Ioo 0 T)) (ht : t ∈ Ioc 0 T) :
    caputoDeriv α 0 (fun x ↦ u₀ + riemannLiouvilleIntegral α 0 G x) t = G t := by
  have hftc : ∀ s ∈ Icc 0 T, G s = G 0 + riemannLiouvilleIntegral 1 0 (deriv G) s := fun s hs ↦ by
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hG_cont.mono (Icc_subset_Icc_right hs.2))
        (fun z hz ↦ (hG_diff.differentiableAt (Ioo_mem_nhds hz.1 (hz.2.trans_le hs.2))).hasDerivAt)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
          (hG_int.mono_set (Ioo_subset_Ioo_right hs.2))),
      add_sub_cancel]
  let φ : ℝ → E := riemannLiouvilleIntegral α 0 (deriv G)
  rw [caputoDeriv_def]
  have hcongr_t : riemannLiouvilleIntegral (1 - α) 0
      (deriv fun y ↦ u₀ + riemannLiouvilleIntegral α 0 G y) t =
      riemannLiouvilleIntegral (1 - α) 0
        ((fun x ↦ (x ^ (α - 1) / Real.Gamma α) • G 0) + φ) t :=
    riemannLiouvilleIntegral_congr fun x hx ↦
      (hasDerivAt_add_riemannLiouvilleIntegral u₀ hα0 hα1 hG_cont hG_diff hG_deriv_cont hG_int
        ⟨hx.1, hx.2.trans_le ht.2⟩).deriv
  have hker_val : riemannLiouvilleIntegral (1 - α) 0 (fun x ↦ x ^ (α - 1)) t = Real.Gamma α := by
    simpa [sub_zero, show α - 1 + 1 = α by ring, show 1 - α + (α - 1) + 1 = 1 by ring,
      show 1 - α + (α - 1) = 0 by ring] using
      riemannLiouvilleIntegral_sub_rpow (α := 1 - α) (β := α - 1) (a := 0) (x := t)
        (by linarith) (by linarith) ht.1
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hint_first : RiemannLiouvilleIntegrable (1 - α) 0
      (fun x ↦ (x ^ (α - 1) / Real.Gamma α) • G 0) t := by
    have hscal : IntegrableOn
        (fun x : ℝ ↦ ((t - x) ^ (1 - α - 1) / Real.Gamma (1 - α)) • x ^ (α - 1)) (Ioo 0 t) := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp
        (intervalIntegral.intervalIntegrable_of_integral_ne_zero ?_)
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        ← riemannLiouvilleIntegral_def, hker_val]
      exact hGα.ne'
    rw [riemannLiouvilleIntegrable_iff]
    refine ((hscal.div_const (Real.Gamma α)).smul_const (G 0)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
    rw [smul_smul, smul_eq_mul, mul_div_assoc]
  have hcomp_second := riemannLiouvilleIntegral_comp_of_one_le_add (β := 1 - α) (γ := α)
    (by linarith) hα0 (by linarith) (hG_int.mono_set (Ioo_subset_Ioo_right ht.2))
  have hfirst_val : riemannLiouvilleIntegral (1 - α) 0
      (fun x ↦ (x ^ (α - 1) / Real.Gamma α) • G 0) t = G 0 := by
    rw [riemannLiouvilleIntegral_def]
    have hpull : (∫ x in Ioo 0 t, ((t - x) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
        ((x ^ (α - 1) / Real.Gamma α) • G 0)) =
        ((Real.Gamma α)⁻¹ * riemannLiouvilleIntegral (1 - α) 0 (fun x ↦ x ^ (α - 1)) t) • G 0 := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul, ← integral_smul_const]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
        rw [smul_smul, smul_eq_mul]; congr 1; ring
    rw [hpull, hker_val, inv_mul_cancel₀ hGα.ne', one_smul]
  rw [hcongr_t, riemannLiouvilleIntegral_add hint_first hcomp_second.1, hfirst_val,
    hcomp_second.2, show 1 - α + α = 1 by ring, ← hftc t ⟨ht.1.le, ht.2⟩]

/-- Any non-autonomous Abel–Volterra solution on $[0, T]$ whose composite right-hand side
$x \mapsto f(x, y(x))$ is continuous on $[0, T]$ and continuously differentiable on $(0, T)$ with
integrable derivative solves the non-autonomous Caputo fractional IVP on $[0, T]$. -/
theorem isNonautoCaputoIVPSolution_of_c1Alpha {m : ℕ}
    {α T : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (hy : IsNonautoVolterraIVPSolution α T f ρ₀ y)
    (hf_cont : ContinuousOn (fun x ↦ f x (y x)) (Icc 0 T))
    (hf_diff : DifferentiableOn ℝ (fun x ↦ f x (y x)) (Ioo 0 T))
    (hf_deriv_cont : ContinuousOn (deriv fun x ↦ f x (y x)) (Ioo 0 T))
    (hf_int : IntegrableOn (deriv fun x ↦ f x (y x)) (Ioo 0 T)) :
    IsNonautoCaputoIVPSolution α T f ρ₀ y := by
  rw [isNonautoVolterraIVPSolution_iff] at hy
  rcases hy with ⟨hy_cont, hy_eq⟩
  rw [isNonautoCaputoIVPSolution_iff]
  refine ⟨hy_cont, fun t ht ↦ ?_, by simpa using hy_eq 0 ⟨le_rfl, hT⟩⟩
  have hderiv_eq : EqOn (deriv y)
      (deriv fun x ↦ ρ₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (y s)) x) (Ioo 0 t) :=
    fun x hx ↦ Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [Icc_mem_nhds hx.1 (hx.2.trans_le ht.2)] with z hz using hy_eq z hz
  rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hderiv_eq, ← caputoDeriv_def]
  exact caputoDeriv_add_riemannLiouvilleIntegral ρ₀ hα0 hα1
    hf_cont hf_diff hf_deriv_cont hf_int ht

/-- Autonomous Volterra-to-Caputo implication on $[0, T]$ for trajectories whose vector-field
composition $f \circ y$ is continuously differentiable on $(0, T)$ with integrable derivative. -/
theorem isCaputoIVPSolution_of_c1Alpha {m : ℕ}
    {α T : ℝ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hy : IsVolterraIVPSolution α T f ρ₀ y)
    (hf_cont : ContinuousOn (fun x ↦ f (y x)) (Icc 0 T))
    (hf_diff : DifferentiableOn ℝ (fun x ↦ f (y x)) (Ioo 0 T))
    (hf_deriv_cont : ContinuousOn (deriv fun x ↦ f (y x)) (Ioo 0 T))
    (hf_int : IntegrableOn (deriv fun x ↦ f (y x)) (Ioo 0 T)) :
    IsCaputoIVPSolution α T f ρ₀ y := by
  rw [isCaputoIVPSolution_iff]
  exact isNonautoCaputoIVPSolution_iff.mp
    (isNonautoCaputoIVPSolution_of_c1Alpha (f := fun _ ↦ f) hα0 hα1 hT
      (isNonautoVolterraIVPSolution_iff.mpr (isVolterraIVPSolution_iff.mp hy))
      hf_cont hf_diff hf_deriv_cont hf_int)

/-- Matrix Volterra-to-Caputo implication on $[0, T]$ for linear variational solutions whose
product entries $(A \Phi)_{i j}$ are continuously differentiable on $(0, T)$ with integrable
derivatives. -/
theorem isLinearCaputoVariationalSolution_of_c1Alpha {m : ℕ}
    {α T : ℝ} {A Φ : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hA_cont : ContinuousOn A (Icc 0 T))
    (hΦ : IsLinearVolterraVariationalSolution α T A Φ)
    (hG_diff : ∀ i j : Fin m, DifferentiableOn ℝ (fun x ↦ (A x * Φ x) i j) (Ioo 0 T))
    (hG_deriv_cont : ∀ i j : Fin m, ContinuousOn (deriv fun x ↦ (A x * Φ x) i j) (Ioo 0 T))
    (hG_int : ∀ i j : Fin m, IntegrableOn (deriv fun x ↦ (A x * Φ x) i j) (Ioo 0 T)) :
    IsLinearCaputoVariationalSolution α T A Φ := by
  rw [isLinearVolterraVariationalSolution_iff] at hΦ
  rcases hΦ with ⟨hΦ_cont, hΦ_eq⟩
  rw [isLinearCaputoVariationalSolution_iff]
  refine ⟨hΦ_cont, fun t ht ↦ ?_, by simpa using hΦ_eq 0 ⟨le_rfl, hT⟩⟩
  ext i j
  rw [matrixCaputoDeriv_apply]
  have hGij_cont : ContinuousOn (fun x ↦ (A x * Φ x) i j) (Icc 0 T) := by
    have hp : Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact hp.continuousOn.comp (hA_cont.mul hΦ_cont) (mapsTo_image _ _)
  have hderiv_eq : EqOn (deriv fun x ↦ Φ x i j)
      (deriv fun x ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i j +
        riemannLiouvilleIntegral α 0 (fun s ↦ (A s * Φ s) i j) x) (Ioo 0 t) :=
    fun x hx ↦ Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [Icc_mem_nhds hx.1 (hx.2.trans_le ht.2)] with z hz
      simpa using congr_arg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j) (hΦ_eq z hz)
  rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hderiv_eq, ← caputoDeriv_def]
  exact caputoDeriv_add_riemannLiouvilleIntegral ((1 : Matrix (Fin m) (Fin m) ℝ) i j)
    hα0 hα1 hGij_cont (hG_diff i j) (hG_deriv_cont i j) (hG_int i j) ht

end Papers.arxiv_2312_08516
