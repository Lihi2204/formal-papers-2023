module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15746.MinimalEnergyInvariants

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Transit-Time Divergence and Global Minimal-Energy Heteroclinic Trajectories

Formalization of the transit-time divergence and explicit global realization of minimal-energy
($J = 0$) heteroclinic trajectories connecting the stationary poles $(0, 0, \pm z_0)$:
- `minEnergyTransitTime k z₀ z` diverges to $+\infty$ as $z \to z_0^-$ and to $-\infty$ as
  $z \to (-z_0)^+$, defining a global bijection `minEnergyZ k z₀ : ℝ → Ioo (-z₀) z₀`.
- `minEnergyHeteroclinic k z₀ θ_init` solves Eq. (3.1) globally on $\mathbb{R}$
  with $r(t) > 0$, $J = 0$, $H = -k / (4 z_0)$, and Cartesian limits $(0, 0, \pm z_0)$ as
  $t \to \pm\infty$.

## Main declarations

- `tendsto_minEnergyTransitTime_atTop`, `tendsto_minEnergyTransitTime_atBot`,
  `existsUnique_minEnergyTransitTime`, `minEnergyZ`, `minEnergyZ_spec`, `minEnergyZ_eq`,
  `minEnergyHeteroclinic`, `minEnergyHeteroclinic_def`, `minEnergyHeteroclinic_zero`,
  `minEnergyHeteroclinic_one`, `minEnergyHeteroclinic_two`, `minEnergyHeteroclinic_three`,
  `minEnergyHeteroclinic_four`, `minEnergyHeteroclinic_properties`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3):
- Unlabelled $J = 0$ heteroclinic theorem (lines 974–1041, transit-time divergence and global
  heteroclinic trajectory): `tendsto_minEnergyTransitTime_atTop`,
  `tendsto_minEnergyTransitTime_atBot`, `existsUnique_minEnergyTransitTime`, `minEnergyZ`,
  `minEnergyZ_spec`, `minEnergyZ_eq`, `minEnergyHeteroclinic`,
  `minEnergyHeteroclinic_properties`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_15746

open Set
open scoped Topology

namespace HeisenbergKepler

private lemma hasDerivAt_minEnergyLogAux {z₀ z : ℝ} (hz : z ∈ Ioo (-z₀) z₀) :
    HasDerivAt (fun x ↦ z₀ * Real.log ((z₀ + x) / (z₀ - x)) - x)
      ((z₀ ^ 2 + z ^ 2) / (z₀ ^ 2 - z ^ 2)) z := by
  have hplus : 0 < z₀ + z := by linarith [hz.1]
  have hminus : 0 < z₀ - z := by linarith [hz.2]
  have hdiff_ne : z₀ ^ 2 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
  have hquot : HasDerivAt (fun x ↦ (z₀ + x) / (z₀ - x))
      ((1 * (z₀ - z) - (z₀ + z) * (-1)) / (z₀ - z) ^ 2) z :=
    (((hasDerivAt_id' z).const_add z₀).fun_div ((hasDerivAt_id' z).fun_neg.const_add z₀)
      hminus.ne').congr_deriv (by ring)
  refine (((hquot.log (div_pos hplus hminus).ne').const_mul z₀).fun_sub
    (hasDerivAt_id' z)).congr_deriv ?_
  field_simp [hplus.ne', hminus.ne', hdiff_ne]; ring

/-! ### 1. Transit-Time Divergence and Global Heteroclinic Realization (`J = 0`) -/

section MinimalEnergyHeteroclinic

/-- Divergence of the transit time to $+\infty$ as $z \to z_0^-$. -/
theorem tendsto_minEnergyTransitTime_atTop {k z₀ : ℝ} (hk : 0 < k) (hz₀ : 0 < z₀) :
    Filter.Tendsto (minEnergyTransitTime k z₀) (𝓝[<] z₀) Filter.atTop := by
  have hev_mem : Ioo (-z₀) z₀ ∈ 𝓝[<] z₀ :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))) self_mem_nhdsWithin
  have hev_eq : minEnergyTransitTime k z₀ =ᶠ[𝓝[<] z₀]
      fun z ↦ (2 / √k) * (z₀ * Real.log ((z₀ + z) / (z₀ - z)) - z) :=
    Filter.mem_of_superset hev_mem fun z hz ↦ minEnergyTransitTime_eq k hz₀ hz
  rw [Filter.tendsto_congr' hev_eq]
  have hnum : Filter.Tendsto (fun z : ℝ ↦ z₀ + z) (𝓝[<] z₀) (𝓝 (2 * z₀)) := by
    have hc : Continuous (fun z : ℝ ↦ z₀ + z) := by fun_prop
    simpa only [two_mul] using (hc.continuousAt (x := z₀)).tendsto.mono_left nhdsWithin_le_nhds
  have hden : Filter.Tendsto (fun z : ℝ ↦ z₀ - z) (𝓝[<] z₀) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.mem_of_superset self_mem_nhdsWithin fun z hz ↦ sub_pos.mpr hz⟩
    have hc : Continuous (fun z : ℝ ↦ z₀ - z) := by fun_prop
    simpa only [sub_self] using (hc.continuousAt (x := z₀)).tendsto.mono_left nhdsWithin_le_nhds
  have hquot : Filter.Tendsto (fun z : ℝ ↦ (z₀ + z) / (z₀ - z)) (𝓝[<] z₀) Filter.atTop := by
    simpa only [div_eq_mul_inv, Function.comp_def] using
      hnum.pos_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp hden)
  have hlog : Filter.Tendsto (fun z ↦ z₀ * Real.log ((z₀ + z) / (z₀ - z)))
      (𝓝[<] z₀) Filter.atTop := (Real.tendsto_log_atTop.comp hquot).const_mul_atTop hz₀
  have hshift : Filter.Tendsto (fun z ↦ z₀ * Real.log ((z₀ + z) / (z₀ - z)) + (-z₀))
      (𝓝[<] z₀) Filter.atTop :=
    Filter.tendsto_atTop_add_const_right (𝓝[<] z₀) (-z₀) hlog
  have hsub : Filter.Tendsto (fun z ↦ z₀ * Real.log ((z₀ + z) / (z₀ - z)) - z)
      (𝓝[<] z₀) Filter.atTop :=
    Filter.tendsto_atTop_mono' (𝓝[<] z₀)
      (Filter.Eventually.mono hev_mem fun z hz ↦
        (sub_le_sub_left (le_of_lt hz.2) _).trans_eq' (by ring))
      hshift
  exact hsub.const_mul_atTop (div_pos two_pos (Real.sqrt_pos.mpr hk))

/-- Divergence of the transit time to $-\infty$ as $z \to (-z_0)^+$. -/
theorem tendsto_minEnergyTransitTime_atBot {k z₀ : ℝ} (hk : 0 < k) (hz₀ : 0 < z₀) :
    Filter.Tendsto (minEnergyTransitTime k z₀) (𝓝[>] (-z₀)) Filter.atBot := by
  have hev_mem : Ioo (-z₀) z₀ ∈ 𝓝[>] (-z₀) :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith)))
  have hev_eq : minEnergyTransitTime k z₀ =ᶠ[𝓝[>] (-z₀)]
      fun z ↦ (2 / √k) * (z₀ * Real.log ((z₀ + z) / (z₀ - z)) - z) :=
    Filter.mem_of_superset hev_mem fun z hz ↦ minEnergyTransitTime_eq k hz₀ hz
  rw [Filter.tendsto_congr' hev_eq]
  have hquot : Filter.Tendsto (fun z : ℝ ↦ (z₀ + z) / (z₀ - z)) (𝓝[>] (-z₀)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.mem_of_superset hev_mem fun z hz ↦
      div_pos (by linarith [hz.1]) (by linarith [hz.2])⟩
    have hc : ContinuousOn (fun z : ℝ ↦ (z₀ + z) / (z₀ - z)) (Iio z₀) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ (sub_pos.mpr hz).ne'
    simpa only [add_neg_cancel, zero_div] using
      (hc.continuousAt (Iio_mem_nhds (by linarith : -z₀ < z₀))).tendsto.mono_left
        nhdsWithin_le_nhds
  have hlog : Filter.Tendsto (fun z ↦ z₀ * Real.log ((z₀ + z) / (z₀ - z)))
      (𝓝[>] (-z₀)) Filter.atBot := (Real.tendsto_log_nhdsGT_zero.comp hquot).const_mul_atBot hz₀
  have hshift : Filter.Tendsto (fun z ↦ z₀ * Real.log ((z₀ + z) / (z₀ - z)) + z₀)
      (𝓝[>] (-z₀)) Filter.atBot :=
    Filter.tendsto_atBot_add_const_right (𝓝[>] (-z₀)) z₀ hlog
  have hsub : Filter.Tendsto (fun z ↦ z₀ * Real.log ((z₀ + z) / (z₀ - z)) - z)
      (𝓝[>] (-z₀)) Filter.atBot :=
    Filter.tendsto_atBot_mono' (𝓝[>] (-z₀))
      (Filter.Eventually.mono hev_mem fun z hz ↦
        (sub_le_sub_left (le_of_lt hz.1) _).trans_eq (by ring))
      hshift
  exact hsub.const_mul_atBot (div_pos two_pos (Real.sqrt_pos.mpr hk))

private lemma minEnergyTransitTime_hasDerivAt {k z₀ z : ℝ} (hz₀ : 0 < z₀)
    (hz : z ∈ Ioo (-z₀) z₀) :
    HasDerivAt (minEnergyTransitTime k z₀)
      ((2 / √k) * ((z₀ ^ 2 + z ^ 2) / (z₀ ^ 2 - z ^ 2))) z := by
  have hev : minEnergyTransitTime k z₀ =ᶠ[𝓝 z]
      fun x ↦ (2 / √k) * (z₀ * Real.log ((z₀ + x) / (z₀ - x)) - x) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz) fun x hx ↦ minEnergyTransitTime_eq k hz₀ hx
  exact ((hasDerivAt_minEnergyLogAux hz).const_mul (2 / √k)).congr_of_eventuallyEq hev

private lemma minEnergyTransitTime_strictMonoOn {k z₀ : ℝ} (hk : 0 < k) (hz₀ : 0 < z₀) :
    StrictMonoOn (minEnergyTransitTime k z₀) (Ioo (-z₀) z₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-z₀) z₀)
    (fun z hz ↦ (minEnergyTransitTime_hasDerivAt hz₀ hz).continuousAt.continuousWithinAt)
    fun z hz ↦ ?_
  rw [interior_Ioo] at hz; rw [(minEnergyTransitTime_hasDerivAt hz₀ hz).deriv]
  have hdiff_pos : 0 < z₀ ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
  positivity

/-- For `0 < k`, `0 < z₀`, and any `t : ℝ`, there exists a unique `z ∈ Ioo (-z₀) z₀` with
`minEnergyTransitTime k z₀ z = t`. -/
theorem existsUnique_minEnergyTransitTime {k z₀ : ℝ} (hk : 0 < k) (hz₀ : 0 < z₀) (t : ℝ) :
    ∃! z ∈ Ioo (-z₀) z₀, minEnergyTransitTime k z₀ z = t := by
  have hl1 : 𝓝[>] (-z₀) ≤ Filter.principal (Ioo (-z₀) z₀) := Filter.le_principal_iff.mpr
    (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))))
  have hl2 : 𝓝[<] z₀ ≤ Filter.principal (Ioo (-z₀) z₀) := Filter.le_principal_iff.mpr
    (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))) self_mem_nhdsWithin)
  have hcont : ContinuousOn (minEnergyTransitTime k z₀) (Ioo (-z₀) z₀) := fun z hz ↦
    (minEnergyTransitTime_hasDerivAt hz₀ hz).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hzt⟩ := (isPreconnected_Ioo.intermediate_value_Iii hl1 hl2 hcont
    (tendsto_minEnergyTransitTime_atBot hk hz₀)
    (tendsto_minEnergyTransitTime_atTop hk hz₀)) (mem_univ t)
  exact ⟨z, ⟨hz, hzt⟩, fun y ⟨hy, hyt⟩ ↦
    (minEnergyTransitTime_strictMonoOn hk hz₀).injOn hy hz (hyt.trans hzt.symm)⟩

/-- Inverse of `minEnergyTransitTime k z₀`, mapping `t ∈ ℝ` to the unique vertical coordinate
`z ∈ Ioo (-z₀) z₀` with `minEnergyTransitTime k z₀ z = t` when `0 < k` and `0 < z₀` (and `0`
otherwise). -/
noncomputable def minEnergyZ (k z₀ t : ℝ) : ℝ :=
  if h : 0 < k ∧ 0 < z₀ then
    Classical.choose (existsUnique_minEnergyTransitTime h.1 h.2 t).exists
  else 0

/-- Specification of `minEnergyZ`: for `0 < k` and `0 < z₀`, `minEnergyZ k z₀ t ∈ Ioo (-z₀) z₀`
and `minEnergyTransitTime k z₀ (minEnergyZ k z₀ t) = t`. -/
theorem minEnergyZ_spec {k z₀ : ℝ} (hk : 0 < k) (hz₀ : 0 < z₀) (t : ℝ) :
    minEnergyZ k z₀ t ∈ Ioo (-z₀) z₀ ∧ minEnergyTransitTime k z₀ (minEnergyZ k z₀ t) = t := by
  have heq : minEnergyZ k z₀ t =
      Classical.choose (existsUnique_minEnergyTransitTime hk hz₀ t).exists := by
    rw [minEnergyZ, dite_eq_left_of_eq_true (eq_true ⟨hk, hz₀⟩)]
  rw [heq]; exact Classical.choose_spec (existsUnique_minEnergyTransitTime hk hz₀ t).exists

/-- Uniqueness characterization of `minEnergyZ`. -/
theorem minEnergyZ_eq {k z₀ z t : ℝ} (hk : 0 < k) (hz₀ : 0 < z₀)
    (hz : z ∈ Ioo (-z₀) z₀) (ht : minEnergyTransitTime k z₀ z = t) : minEnergyZ k z₀ t = z :=
  (minEnergyTransitTime_strictMonoOn hk hz₀).injOn (minEnergyZ_spec hk hz₀ t).1 hz
    ((minEnergyZ_spec hk hz₀ t).2.trans ht.symm)

private lemma minEnergyZ_strictMono {k z₀ : ℝ} (hk : 0 < k) (hz₀ : 0 < z₀) :
    StrictMono (minEnergyZ k z₀) := by
  intro t₁ t₂ ht; by_contra hle; push Not at hle
  have h1 := minEnergyZ_spec hk hz₀ t₁; have h2 := minEnergyZ_spec hk hz₀ t₂
  linarith [(minEnergyTransitTime_strictMonoOn hk hz₀).monotoneOn h2.1 h1.1 hle, h1.2, h2.2]

private lemma minEnergyZ_continuousAt {k z₀ : ℝ} (hk : 0 < k) (hz₀ : 0 < z₀) (t : ℝ) :
    ContinuousAt (minEnergyZ k z₀) t := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨hz_mem, hzt⟩ := minEnergyZ_spec hk hz₀ t
  set z := minEnergyZ k z₀ t
  set ε' := min (ε / 2) (min (z₀ - z) (z + z₀) / 2)
  have hε'_pos : 0 < ε' :=
    lt_min (half_pos hε) (half_pos (lt_min (sub_pos.mpr hz_mem.2) (by linarith [hz_mem.1])))
  have hzm : z - ε' ∈ Ioo (-z₀) z₀ :=
    ⟨by linarith [min_le_right (ε / 2) (min (z₀ - z) (z + z₀) / 2), min_le_right (z₀ - z) (z + z₀)],
      by linarith [hz_mem.2]⟩
  have hzp : z + ε' ∈ Ioo (-z₀) z₀ :=
    ⟨by linarith [hz_mem.1],
      by linarith [min_le_right (ε / 2) (min (z₀ - z) (z + z₀) / 2), min_le_left (z₀ - z) (z + z₀)]⟩
  have hlt1 : minEnergyTransitTime k z₀ (z - ε') < t := by
    rw [← hzt]; exact minEnergyTransitTime_strictMonoOn hk hz₀ hzm hz_mem (by linarith)
  have hlt2 : t < minEnergyTransitTime k z₀ (z + ε') := by
    rw [← hzt]; exact minEnergyTransitTime_strictMonoOn hk hz₀ hz_mem hzp (by linarith)
  refine ⟨min (t - minEnergyTransitTime k z₀ (z - ε')) (minEnergyTransitTime k z₀ (z + ε') - t),
    lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2), fun {t'} ht' ↦ ?_⟩
  rw [Real.dist_eq] at ht' ⊢
  have hlt_l : minEnergyTransitTime k z₀ (z - ε') < t' := by
    linarith [(abs_lt.mp ht').1, min_le_left (t - minEnergyTransitTime k z₀ (z - ε'))
      (minEnergyTransitTime k z₀ (z + ε') - t)]
  have hlt_r : t' < minEnergyTransitTime k z₀ (z + ε') := by
    linarith [(abs_lt.mp ht').2, min_le_right (t - minEnergyTransitTime k z₀ (z - ε'))
      (minEnergyTransitTime k z₀ (z + ε') - t)]
  have hz_l : z - ε' < minEnergyZ k z₀ t' :=
    (minEnergyZ_eq hk hz₀ hzm rfl) ▸ minEnergyZ_strictMono hk hz₀ hlt_l
  have hz_r : minEnergyZ k z₀ t' < z + ε' :=
    (minEnergyZ_eq hk hz₀ hzp rfl) ▸ minEnergyZ_strictMono hk hz₀ hlt_r
  have hε'_lt : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma minEnergyZ_hasDerivAt {k z₀ : ℝ} (hk : 0 < k) (hz₀ : 0 < z₀) (t : ℝ) :
    HasDerivAt (minEnergyZ k z₀)
      (√k * (z₀ ^ 2 - (minEnergyZ k z₀ t) ^ 2) / (2 * ((minEnergyZ k z₀ t) ^ 2 + z₀ ^ 2))) t := by
  have hz := (minEnergyZ_spec hk hz₀ t).1
  have hdiff : 0 < z₀ ^ 2 - (minEnergyZ k z₀ t) ^ 2 := by nlinarith [hz.1, hz.2]
  have hk_sqrt : 0 < √k := Real.sqrt_pos.mpr hk
  have hτ_ne : (2 / √k) * ((z₀ ^ 2 + (minEnergyZ k z₀ t) ^ 2) /
      (z₀ ^ 2 - (minEnergyZ k z₀ t) ^ 2)) ≠ 0 := by positivity
  refine ((minEnergyTransitTime_hasDerivAt hz₀ hz).of_local_left_inverse
    (minEnergyZ_continuousAt hk hz₀ t) hτ_ne
    (Filter.Eventually.of_forall fun y ↦ (minEnergyZ_spec hk hz₀ y).2)).congr_deriv ?_
  field_simp [hk_sqrt.ne', hdiff.ne']; ring

/-- Explicit global minimal-energy ($J = 0$) heteroclinic trajectory on `ℝ`, connecting the
stationary points $(0, 0, -z_0)$ and $(0, 0, z_0)$ as $t \to \pm \infty$. -/
noncomputable def minEnergyHeteroclinic (k z₀ θ_init t : ℝ) : Fin 5 → ℝ :=
  let z := minEnergyZ k z₀ t
  let r := √(2 * (z₀ ^ 2 - z ^ 2) / z₀)
  ![r, (1 / 2) * Real.log ((z₀ + z) / (z₀ - z)) + θ_init, z,
    -√k * z * r / (2 * (z ^ 2 + z₀ ^ 2)), √k * (z₀ ^ 2 - z ^ 2) / (z ^ 2 + z₀ ^ 2)]

lemma minEnergyHeteroclinic_def (k z₀ θ_init t : ℝ) :
    minEnergyHeteroclinic k z₀ θ_init t =
      let z := minEnergyZ k z₀ t
      let r := √(2 * (z₀ ^ 2 - z ^ 2) / z₀)
      ![r, (1 / 2) * Real.log ((z₀ + z) / (z₀ - z)) + θ_init, z,
        -√k * z * r / (2 * (z ^ 2 + z₀ ^ 2)), √k * (z₀ ^ 2 - z ^ 2) / (z ^ 2 + z₀ ^ 2)] := by rfl

@[simp, grind =] lemma minEnergyHeteroclinic_zero (k z₀ θ_init t : ℝ) :
    minEnergyHeteroclinic k z₀ θ_init t 0 = √(2 * (z₀ ^ 2 - (minEnergyZ k z₀ t) ^ 2) / z₀) := by rfl
@[simp, grind =] lemma minEnergyHeteroclinic_one (k z₀ θ_init t : ℝ) :
    minEnergyHeteroclinic k z₀ θ_init t 1 =
      (1 / 2) * Real.log ((z₀ + minEnergyZ k z₀ t) / (z₀ - minEnergyZ k z₀ t)) + θ_init := by rfl
@[simp, grind =] lemma minEnergyHeteroclinic_two (k z₀ θ_init t : ℝ) :
    minEnergyHeteroclinic k z₀ θ_init t 2 = minEnergyZ k z₀ t := by rfl
@[simp, grind =] lemma minEnergyHeteroclinic_three (k z₀ θ_init t : ℝ) :
    minEnergyHeteroclinic k z₀ θ_init t 3 =
      -√k * minEnergyZ k z₀ t * √(2 * (z₀ ^ 2 - (minEnergyZ k z₀ t) ^ 2) / z₀) /
        (2 * ((minEnergyZ k z₀ t) ^ 2 + z₀ ^ 2)) := by rfl
@[simp, grind =] lemma minEnergyHeteroclinic_four (k z₀ θ_init t : ℝ) :
    minEnergyHeteroclinic k z₀ θ_init t 4 =
      √k * (z₀ ^ 2 - (minEnergyZ k z₀ t) ^ 2) / ((minEnergyZ k z₀ t) ^ 2 + z₀ ^ 2) := by rfl

/-- For `0 < k`, `0 < z₀`, and any initial azimuth `θ_init : ℝ`, `minEnergyHeteroclinic k z₀ θ_init`
is a global off-axis solution of Eq. (3.1) on `ℝ` with `J = 0`,
`H = -k / (4 * z₀)`, and Cartesian endpoints `(0, 0, z₀)` as `t → +∞` and `(0, 0, -z₀)` as
`t → -∞`. -/
theorem minEnergyHeteroclinic_properties {k z₀ : ℝ} (hk : 0 < k) (hz₀ : 0 < z₀) (θ_init : ℝ) :
    (∀ t : ℝ, HasDerivAt (minEnergyHeteroclinic k z₀ θ_init)
      (cylKeplerField k (minEnergyHeteroclinic k z₀ θ_init t)) t) ∧
      (∀ t : ℝ, 0 < minEnergyHeteroclinic k z₀ θ_init t 0) ∧
      (firstIntegralF1 k (minEnergyHeteroclinic k z₀ θ_init 0) = 0 ∧
        firstIntegralF2 k (minEnergyHeteroclinic k z₀ θ_init 0) = 0) ∧
      cylHamiltonian k (minEnergyHeteroclinic k z₀ θ_init 0) = -k / (4 * z₀) ∧
      Filter.Tendsto (fun t ↦ cartPos (cylToCart (minEnergyHeteroclinic k z₀ θ_init t)))
        Filter.atTop (𝓝 (0, 0, z₀)) ∧
      Filter.Tendsto (fun t ↦ cartPos (cylToCart (minEnergyHeteroclinic k z₀ θ_init t)))
        Filter.atBot (𝓝 (0, 0, -z₀)) := by
  have hk_sqrt : 0 < √k := Real.sqrt_pos.mpr hk
  have hk_sq : √k ^ 2 = k := Real.sq_sqrt hk.le
  have hr_pos : ∀ t : ℝ, 0 < minEnergyHeteroclinic k z₀ θ_init t 0 := fun t ↦ by
    have hz := (minEnergyZ_spec hk hz₀ t).1
    have hdiff : 0 < z₀ ^ 2 - (minEnergyZ k z₀ t) ^ 2 := by nlinarith [hz.1, hz.2]
    rw [minEnergyHeteroclinic_zero, Real.sqrt_pos]; positivity
  have hode : ∀ t : ℝ, HasDerivAt (minEnergyHeteroclinic k z₀ θ_init)
      (cylKeplerField k (minEnergyHeteroclinic k z₀ θ_init t)) t := by
    intro t
    set z := minEnergyZ k z₀ t
    set r := √(2 * (z₀ ^ 2 - z ^ 2) / z₀)
    have hz := (minEnergyZ_spec hk hz₀ t).1
    have hz' := minEnergyZ_hasDerivAt hk hz₀ t
    have hplus : 0 < z₀ + z := by linarith [hz.1]
    have hminus : 0 < z₀ - z := by linarith [hz.2]
    have hdiff : 0 < z₀ ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hsum : 0 < z ^ 2 + z₀ ^ 2 := by positivity
    have hr_p : 0 < r := hr_pos t
    have hr_sq : r ^ 2 = 2 * (z₀ ^ 2 - z ^ 2) / z₀ := Real.sq_sqrt (by positivity)
    have hr4 : r ^ 4 = 4 * (z₀ ^ 2 - z ^ 2) ^ 2 / z₀ ^ 2 := by
      have : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [this, hr_sq]; ring
    have hsqd : √(r ^ 4 + 16 * z ^ 2) = 2 * (z ^ 2 + z₀ ^ 2) / z₀ := by
      have h4 : r ^ 4 + 16 * z ^ 2 = (2 * (z ^ 2 + z₀ ^ 2) / z₀) ^ 2 := by
        rw [hr4]; field_simp [hz₀.ne']; ring
      rw [h4, Real.sqrt_sq (by positivity)]
    have hrad_pos : 0 < 2 * (z₀ ^ 2 - z ^ 2) / z₀ := by positivity
    have hc0 : HasDerivAt (fun τ ↦ minEnergyHeteroclinic k z₀ θ_init τ 0)
        (cylKeplerField k (minEnergyHeteroclinic k z₀ θ_init t) 0) t := by
      have hrad := ((((hz'.fun_pow 2).const_sub (z₀ ^ 2)).const_mul 2).div_const z₀).sqrt
        hrad_pos.ne'
      refine hrad.congr_deriv ?_
      rw [cylKeplerField_zero, minEnergyHeteroclinic_three]
      change 2 * -(2 * minEnergyZ k z₀ t ^ (2 - 1) *
          (√k * (z₀ ^ 2 - minEnergyZ k z₀ t ^ 2) / (2 * (minEnergyZ k z₀ t ^ 2 + z₀ ^ 2)))) /
          z₀ / (2 * r) = -√k * z * r / (2 * (z ^ 2 + z₀ ^ 2))
      simp only [Nat.reduceSub, pow_one]
      field_simp [hz₀.ne', hr_p.ne', hsum.ne']
      rw [hr_sq]; field_simp [hz₀.ne']; ring
    have hc1 : HasDerivAt (fun τ ↦ minEnergyHeteroclinic k z₀ θ_init τ 1)
        (cylKeplerField k (minEnergyHeteroclinic k z₀ θ_init t) 1) t := by
      have hq := (hz'.const_add z₀).fun_div ((hasDerivAt_const t z₀).fun_sub hz') hminus.ne'
      refine (((hq.log (div_pos hplus hminus).ne').const_mul (1 / 2 : ℝ)).add_const
        θ_init).congr_deriv ?_
      rw [cylKeplerField_one, minEnergyHeteroclinic_zero, minEnergyHeteroclinic_four]
      have hrr : √(2 * (z₀ ^ 2 - (minEnergyZ k z₀ t) ^ 2) / z₀) ^ 2 =
          2 * (z₀ ^ 2 - (minEnergyZ k z₀ t) ^ 2) / z₀ := hr_sq
      rw [hrr]
      field_simp [hz₀.ne', hplus.ne', hminus.ne', hsum.ne', hdiff.ne']; ring
    have hc2 : HasDerivAt (fun τ ↦ minEnergyHeteroclinic k z₀ θ_init τ 2)
        (cylKeplerField k (minEnergyHeteroclinic k z₀ θ_init t) 2) t := by
      rw [cylKeplerField_two, minEnergyHeteroclinic_four]
      refine hz'.congr_deriv ?_; field_simp [hsum.ne']
    have hden_eq : (r ^ 4 + 16 * z ^ 2) * √(r ^ 4 + 16 * z ^ 2) =
        8 * (z ^ 2 + z₀ ^ 2) ^ 3 / z₀ ^ 3 := by rw [hsqd, hr4]; field_simp [hz₀.ne']; ring
    have hc3 : HasDerivAt (fun τ ↦ minEnergyHeteroclinic k z₀ θ_init τ 3)
        (cylKeplerField k (minEnergyHeteroclinic k z₀ θ_init t) 3) t := by
      have h0' : HasDerivAt (fun τ ↦ minEnergyHeteroclinic k z₀ θ_init τ 0)
          (-√k * z * r / (2 * (z ^ 2 + z₀ ^ 2))) t := by
        simpa only [cylKeplerField_zero, minEnergyHeteroclinic_three] using hc0
      refine (((hz'.const_mul (-√k)).fun_mul h0').fun_div
        (((hz'.fun_pow 2).add_const (z₀ ^ 2)).const_mul 2) (by positivity)).congr_deriv ?_
      rw [cylKeplerField_three, minEnergyHeteroclinic_zero, minEnergyHeteroclinic_two,
        minEnergyHeteroclinic_four]
      change ((-√k * (√k * (z₀ ^ 2 - z ^ 2) / (2 * (z ^ 2 + z₀ ^ 2))) * r +
            (-√k * z) * (-√k * z * r / (2 * (z ^ 2 + z₀ ^ 2)))) * (2 * (z ^ 2 + z₀ ^ 2)) -
          (-√k * z * r) * (2 * (2 * z ^ (2 - 1) *
            (√k * (z₀ ^ 2 - z ^ 2) / (2 * (z ^ 2 + z₀ ^ 2)))))) /
          (2 * (z ^ 2 + z₀ ^ 2)) ^ 2 =
        (√k * (z₀ ^ 2 - z ^ 2) / (z ^ 2 + z₀ ^ 2)) ^ 2 / r ^ 3 -
          2 * k * r ^ 3 / ((r ^ 4 + 16 * z ^ 2) * √(r ^ 4 + 16 * z ^ 2))
      rw [hden_eq]; simp only [Nat.reduceSub, pow_one]
      field_simp [hz₀.ne', hr_p.ne', hsum.ne', hdiff.ne']
      have hr6 : r ^ 6 = (r ^ 2) ^ 3 := by ring
      rw [hr4, hr6, hr_sq, hk_sq]; field_simp [hz₀.ne']; ring
    have hc4 : HasDerivAt (fun τ ↦ minEnergyHeteroclinic k z₀ θ_init τ 4)
        (cylKeplerField k (minEnergyHeteroclinic k z₀ θ_init t) 4) t := by
      refine ((((hz'.fun_pow 2).const_sub (z₀ ^ 2)).const_mul (√k)).fun_div
        ((hz'.fun_pow 2).add_const (z₀ ^ 2)) hsum.ne').congr_deriv ?_
      rw [cylKeplerField_four, minEnergyHeteroclinic_zero, minEnergyHeteroclinic_two]
      change _ = -8 * k * r ^ 2 * z / ((r ^ 4 + 16 * z ^ 2) * √(r ^ 4 + 16 * z ^ 2))
      rw [hden_eq, hr_sq]; dsimp only [z]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hz₀.ne', hsum.ne']; rw [hk_sq]; ring
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  have hz0 : minEnergyZ k z₀ 0 = 0 := by
    refine minEnergyZ_eq hk hz₀ ⟨neg_lt_zero.mpr hz₀, hz₀⟩ ?_
    rw [minEnergyTransitTime_def, intervalIntegral.integral_same, mul_zero]
  have heq0 : 2 * (z₀ ^ 2 - (0 : ℝ) ^ 2) / z₀ = 2 * z₀ := by field_simp [hz₀.ne']; ring
  have hsq2 : √(2 * z₀) ^ 2 = 2 * z₀ := Real.sq_sqrt (by positivity)
  have hsqrt4 : √(√(2 * z₀) ^ 4 + 16 * 0 ^ 2) = 2 * z₀ := by
    have h4 : √(2 * z₀) ^ 4 + 16 * (0 : ℝ) ^ 2 = (2 * z₀) ^ 2 := by
      calc √(2 * z₀) ^ 4 + 16 * (0 : ℝ) ^ 2 = (√(2 * z₀) ^ 2) ^ 2 := by ring
        _ = (2 * z₀) ^ 2 := by rw [hsq2]
    rw [h4, Real.sqrt_sq (by positivity)]
  have hinit_J : firstIntegralF1 k (minEnergyHeteroclinic k z₀ θ_init 0) = 0 ∧
      firstIntegralF2 k (minEnergyHeteroclinic k z₀ θ_init 0) = 0 := by
    rw [firstIntegralF1_def, firstIntegralF2_def]
    simp only [minEnergyHeteroclinic_zero, minEnergyHeteroclinic_one, minEnergyHeteroclinic_two,
      minEnergyHeteroclinic_three, minEnergyHeteroclinic_four, hz0, heq0, hsqrt4]
    have hA : -√k * 0 * √(2 * z₀) / (2 * (0 ^ 2 + z₀ ^ 2)) *
          (√k * (z₀ ^ 2 - 0 ^ 2) / (0 ^ 2 + z₀ ^ 2)) * √(2 * z₀) -
        2 * (-√k * 0 * √(2 * z₀) / (2 * (0 ^ 2 + z₀ ^ 2))) ^ 2 * 0 +
        2 * (√k * (z₀ ^ 2 - 0 ^ 2) / (0 ^ 2 + z₀ ^ 2)) ^ 2 * 0 / √(2 * z₀) ^ 2 = 0 := by ring
    have hB : 4 * (-√k * 0 * √(2 * z₀) / (2 * (0 ^ 2 + z₀ ^ 2))) *
          (√k * (z₀ ^ 2 - 0 ^ 2) / (0 ^ 2 + z₀ ^ 2)) * 0 / √(2 * z₀) -
        (√k * (z₀ ^ 2 - 0 ^ 2) / (0 ^ 2 + z₀ ^ 2)) ^ 2 + k * √(2 * z₀) ^ 2 / (2 * z₀) = 0 := by
      rw [hsq2]; field_simp [hz₀.ne']; rw [hk_sq]; ring
    rw [hA, hB]; simp
  have hinit_H : cylHamiltonian k (minEnergyHeteroclinic k z₀ θ_init 0) = -k / (4 * z₀) := by
    rw [cylHamiltonian_def]
    simp only [minEnergyHeteroclinic_zero, minEnergyHeteroclinic_two,
      minEnergyHeteroclinic_three, minEnergyHeteroclinic_four, hz0, heq0, hsqrt4, hsq2]
    field_simp [hz₀.ne']; rw [hk_sq]; ring
  have hlim_z_top : Filter.Tendsto (minEnergyZ k z₀) Filter.atTop (𝓝 z₀) := by
    rw [Metric.nhds_basis_ball.tendsto_right_iff]; intro ε hε; rw [Filter.eventually_atTop]
    set z₁ := max 0 (z₀ - ε / 2)
    have hz₁ : z₁ ∈ Ioo (-z₀) z₀ :=
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr hz₀) (le_max_left _ _), max_lt hz₀ (by linarith)⟩
    refine ⟨minEnergyTransitTime k z₀ z₁, fun t ht ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : z₁ ≤ minEnergyZ k z₀ t :=
      (minEnergyZ_eq hk hz₀ hz₁ rfl) ▸ (minEnergyZ_strictMono hk hz₀).monotone ht
    exact ⟨by linarith [le_max_right 0 (z₀ - ε / 2)], by linarith [(minEnergyZ_spec hk hz₀ t).1.2]⟩
  have hlim_z_bot : Filter.Tendsto (minEnergyZ k z₀) Filter.atBot (𝓝 (-z₀)) := by
    rw [Metric.nhds_basis_ball.tendsto_right_iff]; intro ε hε; rw [Filter.eventually_atBot]
    set z₁ := min 0 (-z₀ + ε / 2)
    have hz₁ : z₁ ∈ Ioo (-z₀) z₀ :=
      ⟨lt_min (neg_lt_zero.mpr hz₀) (by linarith), lt_of_le_of_lt (min_le_left _ _) hz₀⟩
    refine ⟨minEnergyTransitTime k z₀ z₁, fun t ht ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : minEnergyZ k z₀ t ≤ z₁ :=
      (minEnergyZ_eq hk hz₀ hz₁ rfl) ▸ (minEnergyZ_strictMono hk hz₀).monotone ht
    exact ⟨by linarith [(minEnergyZ_spec hk hz₀ t).1.1], by linarith [min_le_right 0 (-z₀ + ε / 2)]⟩
  have hlim_cart : ∀ {L : Filter ℝ} {zL : ℝ}, zL = z₀ ∨ zL = -z₀ →
      Filter.Tendsto (minEnergyZ k z₀) L (𝓝 zL) →
      Filter.Tendsto (fun t ↦ cartPos (cylToCart (minEnergyHeteroclinic k z₀ θ_init t)))
        L (𝓝 (0, 0, zL)) := by
    intro L zL hzL hlimz
    have hcont_r : Continuous (fun z ↦ √(2 * (z₀ ^ 2 - z ^ 2) / z₀)) := by fun_prop
    have hr0 : √(2 * (z₀ ^ 2 - zL ^ 2) / z₀) = 0 := by rcases hzL with rfl | rfl <;> simp
    have hlim_r : Filter.Tendsto (fun t ↦ minEnergyHeteroclinic k z₀ θ_init t 0) L (𝓝 0) := by
      simpa only [minEnergyHeteroclinic_zero, Function.comp_def, hr0] using
        (hcont_r.continuousAt (x := zL)).tendsto.comp hlimz
    have hlim_abs : Filter.Tendsto (fun t ↦ |minEnergyHeteroclinic k z₀ θ_init t 0|) L (𝓝 0) := by
      simpa only [abs_zero] using hlim_r.abs
    have hx : Filter.Tendsto (fun t ↦ cylToCart (minEnergyHeteroclinic k z₀ θ_init t) 0) L (𝓝 0) :=
      squeeze_zero_norm (fun t ↦ by
        rw [cylToCart_zero, Real.norm_eq_abs, abs_mul]
        simpa only [mul_one] using mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        hlim_abs
    have hy : Filter.Tendsto (fun t ↦ cylToCart (minEnergyHeteroclinic k z₀ θ_init t) 1) L (𝓝 0) :=
      squeeze_zero_norm (fun t ↦ by
        rw [cylToCart_one, Real.norm_eq_abs, abs_mul]
        simpa only [mul_one] using mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
        hlim_abs
    have hz_c : Filter.Tendsto (fun t ↦ cylToCart (minEnergyHeteroclinic k z₀ θ_init t) 2)
        L (𝓝 zL) := by simpa only [cylToCart_two, minEnergyHeteroclinic_two] using hlimz
    have hpos_eq : (fun t ↦ cartPos (cylToCart (minEnergyHeteroclinic k z₀ θ_init t))) =
        fun t ↦ (cylToCart (minEnergyHeteroclinic k z₀ θ_init t) 0,
          cylToCart (minEnergyHeteroclinic k z₀ θ_init t) 1,
          cylToCart (minEnergyHeteroclinic k z₀ θ_init t) 2) := funext fun t ↦ cartPos_apply _
    rw [hpos_eq]; exact hx.prodMk_nhds (hy.prodMk_nhds hz_c)
  exact ⟨hode, hr_pos, hinit_J, hinit_H, hlim_cart (Or.inl rfl) hlim_z_top,
    hlim_cart (Or.inr rfl) hlim_z_bot⟩

end MinimalEnergyHeteroclinic

end HeisenbergKepler

end Papers.arxiv_2311_15746
