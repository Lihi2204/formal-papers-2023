module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Abkar, "Polyanalytic Besov spaces and
   approximation by dilatations", arXiv:2303.08688, https://arxiv.org/abs/2303.08688. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08688.Polyanalytic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Polyanalytic Dirichlet and Besov Spaces on the Unit Disk

This module proves Section 2 of Ali Abkar, *Polyanalytic Besov spaces and approximation by
dilatations* (`arXiv:2303.08688`), establishing dilatation convergence and density of $q$-analytic
polynomials in the weighted polyanalytic Dirichlet spaces $\mathcal{D}^p_{q,w}$ ($0 < p < \infty$)
and weighted polyanalytic Besov spaces $\mathcal{B}^p_{q,w}$ ($2 \le p < \infty$) on the unit
disk $\mathbb{D}$, under standard Lean axioms.

The core integral convergence theorem `tendsto_integral_dilatation_disk_general` is stated for the
punctured-disk weight condition `PuncturedDiskWeightCond` so that radial-angular weights with a
possible singularity at the origin can reuse it directly.
-/

public section

namespace Papers.arxiv_2303_08688

open MeasureTheory Complex Filter Topology Metric
open scoped Pointwise

/-! ### Punctured-disk weight condition and general dilatation convergence -/

/-- Punctured-disk version of Condition (2): there exist $C > 0$, $k \in \mathbb{N}$, and
$r_0 \in (0, 1)$ such that $r^k w(z / r) \le C w(z)$ for all $r_0 \le r < 1$ and
$0 < |z| < r$. -/
def PuncturedDiskWeightCond (w : ℂ → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ) (r₀ : ℝ), 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
    ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r → r ^ k * w (z / (r : ℂ)) ≤ C * w z

theorem puncturedDiskWeightCond_iff {w : ℂ → ℝ} :
    PuncturedDiskWeightCond w ↔
      ∃ (C : ℝ) (k : ℕ) (r₀ : ℝ), 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
        ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r →
          r ^ k * w (z / (r : ℂ)) ≤ C * w z :=
  Iff.rfl

/-- Condition (2) on the full disk implies the punctured-disk weight condition. -/
theorem SatisfiesDiskWeightCond.toPunctured {w : ℂ → ℝ} (hw : SatisfiesDiskWeightCond w) :
    PuncturedDiskWeightCond w := by
  obtain ⟨C, k, r₀, hC, hr₀_pos, hr₀_lt1, hcond⟩ := satisfiesDiskWeightCond_iff.mp hw
  exact puncturedDiskWeightCond_iff.mpr
    ⟨C, k, r₀, hC, hr₀_pos, hr₀_lt1, fun r hr0 hr1 z _ hzr => hcond r hr0 hr1 z hzr⟩

/-- Any nonnegative integrable function on $\mathbb{D}$ has arbitrarily small integral over
$\mathbb{D} \setminus \overline{B}(0, R_1)$ for $R_1 \in (0, 1)$ sufficiently close to $1$. -/
private theorem exists_tail_integral_lt {F : ℂ → ℝ}
    (hF_nonneg : ∀ z ∈ unitDisk, 0 ≤ F z) (hF_int : IntegrableOn F unitDisk volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ R₁ < 1 ∧ ∫ z in unitDisk \ closedBall (0 : ℂ) R₁, F z < δ := by
  set a : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n => by
    dsimp [a]
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have ha_lt1 : ∀ n : ℕ, a n < 1 := fun n => by
    dsimp [a]
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have ha_tendsto : Tendsto a atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [a] using tendsto_const_nhds.sub hinv
  set f : ℕ → ℂ → ℝ := fun n => (unitDisk \ closedBall (0 : ℂ) (a n)).indicator F
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict unitDisk) := fun n =>
    hF_int.aestronglyMeasurable.indicator (measurableSet_unitDisk.diff measurableSet_closedBall)
  have hf_bound : ∀ n : ℕ, ∀ᵐ z ∂(volume.restrict unitDisk), ‖f n z‖ ≤ F z := fun n => by
    filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz
    dsimp [f]
    by_cases hmem : z ∈ unitDisk \ closedBall (0 : ℂ) (a n)
    · simp [hmem, abs_of_nonneg (hF_nonneg z hz)]
    · simp [hmem, hF_nonneg z hz]
  have hf_lim : ∀ᵐ z ∂(volume.restrict unitDisk), Tendsto (fun n => f n z) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz
    have hz1 : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
    have hev : ∀ᶠ n in atTop, f n z = 0 := by
      filter_upwards [ha_tendsto.eventually (Ioi_mem_nhds hz1)] with n hn
      have hnot : z ∉ unitDisk \ closedBall (0 : ℂ) (a n) := by
        intro h
        exact h.2 (mem_closedBall_zero_iff.mpr hn.le)
      exact Set.indicator_of_notMem hnot F
    exact tendsto_const_nhds.congr' (hev.mono fun _ hn => hn.symm)
  have hlim : Tendsto (fun n => ∫ z in unitDisk, f n z) atTop (𝓝 (∫ _ in unitDisk, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence F hf_meas hF_int hf_bound hf_lim
  simp only [integral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  refine ⟨a n, ha_pos n, ha_lt1 n, ?_⟩
  have hsub : unitDisk \ closedBall (0 : ℂ) (a n) ⊆ unitDisk := Set.sdiff_subset
  have hmeas : MeasurableSet (unitDisk \ closedBall (0 : ℂ) (a n)) :=
    measurableSet_unitDisk.diff measurableSet_closedBall
  have heq : ∫ z in unitDisk, f n z = ∫ z in unitDisk \ closedBall (0 : ℂ) (a n), F z := by
    rw [setIntegral_indicator hmeas, Set.inter_eq_right.mpr hsub]
  rwa [heq] at hn

/-- If $g$ is continuous on $\mathbb{D}$, $0 < r < 1$, and $w \in L^1(\mathbb{D})$ is nonnegative,
then $\varphi(z) \|r g(r z)\|^p w(z)$ is integrable on $\mathbb{D}$. -/
private theorem integrableOn_dilated_mul {p : ℝ} (hp : 0 < p)
    {g : ℂ → ℂ} (hg : ContinuousOn g unitDisk)
    {φ : ℂ → ℝ} (hφ_cont : ContinuousOn φ unitDisk)
    (hφ_nonneg : ∀ z ∈ unitDisk, 0 ≤ φ z) (hφ_le : ∀ z ∈ unitDisk, φ z ≤ 1)
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun z => φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z) unitDisk volume := by
  have hcb_sub : closedBall (0 : ℂ) r ⊆ unitDisk := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    exact mem_unitDisk_iff.mpr (hz.trans_lt hr1)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn (hg.mono hcb_sub)
  set M : ℝ := max B 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hmaps : Set.MapsTo (fun z : ℂ => (r : ℂ) * z) unitDisk unitDisk := fun z hz => by
    rw [mem_unitDisk_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz.le hr0.le
      _ < 1 := by linarith
  have hg_comp : ContinuousOn (fun z => (r : ℂ) * g ((r : ℂ) * z)) unitDisk :=
    continuousOn_const.mul (hg.comp (continuousOn_const.mul continuousOn_id) hmaps)
  have hcont_fac : ContinuousOn (fun z => φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p) unitDisk :=
    hφ_cont.mul ((Real.continuous_rpow_const hp.le).comp_continuousOn hg_comp.norm)
  have hmeas : AEStronglyMeasurable (fun z => φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z)
      (volume.restrict unitDisk) :=
    (hcont_fac.aestronglyMeasurable measurableSet_unitDisk).mul hw_int.aestronglyMeasurable
  refine (hw_int.const_mul (M ^ p)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz
  have hz_mem : (r : ℂ) * z ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (mem_unitDisk_iff.mp hz).le hr0.le
      _ = r := mul_one r
  have hnorm_le : ‖(r : ℂ) * g ((r : ℂ) * z)‖ ≤ M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖g ((r : ℂ) * z)‖ ≤ 1 * M :=
          mul_le_mul hr1.le ((hB _ hz_mem).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hpow_le : ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p ≤ M ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp.le
  have hnn : 0 ≤ φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z :=
    mul_nonneg (mul_nonneg (hφ_nonneg z hz) (Real.rpow_nonneg (norm_nonneg _) p))
      (hw_nonneg z hz)
  rw [Real.norm_of_nonneg hnn]
  calc φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z
      ≤ 1 * M ^ p * w z := by
        gcongr
        · exact hw_nonneg z hz
        · exact hφ_le z hz
    _ = M ^ p * w z := by rw [one_mul]

/-- If $g$ is continuous on $\mathbb{D}$ and $\varphi(z) \|g(z)\|^p w(z) \in L^1(\mathbb{D})$,
then $\varphi(z) \|r g(r z) - g(z)\|^p w(z)$ is integrable on $\mathbb{D}$ for every
$r \in (0, 1)$. -/
private theorem integrableOn_dilated_sub {p : ℝ} (hp : 0 < p)
    {g : ℂ → ℂ} (hg : ContinuousOn g unitDisk)
    {φ : ℂ → ℝ} (hφ_cont : ContinuousOn φ unitDisk)
    (hφ_nonneg : ∀ z ∈ unitDisk, 0 ≤ φ z) (hφ_le : ∀ z ∈ unitDisk, φ z ≤ 1)
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume)
    (hg_int : IntegrableOn (fun z => φ z * ‖g z‖ ^ p * w z) unitDisk volume)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun z => φ z * ‖(r : ℂ) * g ((r : ℂ) * z) - g z‖ ^ p * w z) unitDisk volume := by
  have hdil := integrableOn_dilated_mul hp hg hφ_cont hφ_nonneg hφ_le hw_nonneg hw_int hr0 hr1
  have hmaps : Set.MapsTo (fun z : ℂ => (r : ℂ) * z) unitDisk unitDisk := fun z hz => by
    rw [mem_unitDisk_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz.le hr0.le
      _ < 1 := by linarith
  have hdiff_cont : ContinuousOn (fun z => (r : ℂ) * g ((r : ℂ) * z) - g z) unitDisk :=
    (continuousOn_const.mul (hg.comp (continuousOn_const.mul continuousOn_id) hmaps)).sub hg
  have hmeas : AEStronglyMeasurable
      (fun z => φ z * ‖(r : ℂ) * g ((r : ℂ) * z) - g z‖ ^ p * w z) (volume.restrict unitDisk) :=
    ((hφ_cont.mul ((Real.continuous_rpow_const hp.le).comp_continuousOn
      hdiff_cont.norm)).aestronglyMeasurable measurableSet_unitDisk).mul hw_int.aestronglyMeasurable
  refine ((hdil.add hg_int).const_mul (2 ^ p)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz
  have hnn : 0 ≤ φ z * ‖(r : ℂ) * g ((r : ℂ) * z) - g z‖ ^ p * w z :=
    mul_nonneg (mul_nonneg (hφ_nonneg z hz) (Real.rpow_nonneg (norm_nonneg _) p))
      (hw_nonneg z hz)
  rw [Real.norm_of_nonneg hnn]
  have hsub := norm_sub_rpow_le hp ((r : ℂ) * g ((r : ℂ) * z)) (g z)
  have hle : φ z * ‖(r : ℂ) * g ((r : ℂ) * z) - g z‖ ^ p * w z ≤
      φ z * (2 ^ p * (‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p + ‖g z‖ ^ p)) * w z := by
    gcongr
    · exact hw_nonneg z hz
    · exact hφ_nonneg z hz
  calc φ z * ‖(r : ℂ) * g ((r : ℂ) * z) - g z‖ ^ p * w z
      ≤ φ z * (2 ^ p * (‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p + ‖g z‖ ^ p)) * w z := hle
    _ = 2 ^ p * (φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z + φ z * ‖g z‖ ^ p * w z) := by
        ring

/-- Change-of-variables integrability transfer for positive real scaling on $\mathbb{C}$. -/
private theorem integrableOn_smul_of_comp {F : ℂ → ℝ} {s : Set ℂ} (hs : MeasurableSet s)
    {r : ℝ} (hr0 : 0 < r) (hcomp : IntegrableOn (fun z => F (r • z)) s volume) :
    IntegrableOn F (r • s) volume := by
  have hrs : MeasurableSet (r • s) := hs.const_smul_of_ne_zero hr0.ne'
  rw [← integrable_indicator_iff hrs]
  rw [← integrable_comp_smul_iff volume ((r • s).indicator F) hr0.ne']
  have hfun : (fun z => (r • s).indicator F (r • z)) = s.indicator (fun z => F (r • z)) := by
    ext z
    by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (Set.smul_mem_smul_set hz)]
    · have hnot : r • z ∉ r • s := by
        rintro ⟨w, hw, hEq⟩
        exact hz ((smul_right_injective ℂ hr0.ne' hEq) ▸ hw)
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hnot]
  rw [hfun]
  exact (integrable_indicator_iff hs).mpr hcomp

/-- Unified integral dilatation convergence on the unit disk $\mathbb{D}$ under the
punctured-disk weight condition `PuncturedDiskWeightCond` and any radial weight factor
$0 \le \varphi \le 1$ satisfying $\varphi(\zeta / r) \le \varphi(\zeta)$ for $|\zeta| < r$. -/
theorem tendsto_integral_dilatation_disk_general {p : ℝ} (hp : 0 < p)
    {g : ℂ → ℂ} (hg : ContinuousOn g unitDisk)
    {φ : ℂ → ℝ} (hφ_cont : ContinuousOn φ unitDisk)
    (hφ_nonneg : ∀ z ∈ unitDisk, 0 ≤ φ z) (hφ_le : ∀ z ∈ unitDisk, φ z ≤ 1)
    (hφ_mono : ∀ r : ℝ, 0 < r → r < 1 → ∀ ζ : ℂ, ‖ζ‖ < r → φ (ζ / (r : ℂ)) ≤ φ ζ)
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume)
    (hw_cond : PuncturedDiskWeightCond w)
    (hg_int : IntegrableOn (fun z => φ z * ‖g z‖ ^ p * w z) unitDisk volume) :
    Tendsto
      (fun r : ℝ => ∫ z in unitDisk, φ z * ‖(r : ℂ) * g ((r : ℂ) * z) - g z‖ ^ p * w z)
      (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, k, r₀, hC, hr₀_pos, hr₀_lt1, hwc⟩ := puncturedDiskWeightCond_iff.mp hw_cond
  rw [Metric.tendsto_nhds]
  intro ε hε
  set W : ℝ := ∫ z in unitDisk, w z
  have hW_nonneg : 0 ≤ W := setIntegral_nonneg measurableSet_unitDisk hw_nonneg
  set M_const : ℝ := 2 ^ p * (2 * C + 1)
  have hM_pos : 0 < M_const := by positivity
  set δ : ℝ := ε / (2 * M_const)
  have hδ_pos : 0 < δ := by positivity
  have hFg_nonneg : ∀ z ∈ unitDisk, 0 ≤ φ z * ‖g z‖ ^ p * w z := fun z hz =>
    mul_nonneg (mul_nonneg (hφ_nonneg z hz) (Real.rpow_nonneg (norm_nonneg _) p)) (hw_nonneg z hz)
  obtain ⟨R₁, hR₁_pos, hR₁_lt1, htail⟩ := exists_tail_integral_lt hFg_nonneg hg_int hδ_pos
  set ρ : ℝ := (R₁ + 1) / 2
  have hR₁_lt_ρ : R₁ < ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := hR₁_pos.trans hR₁_lt_ρ
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
  set K : Set ℂ := closedBall (0 : ℂ) ρ
  have hK_sub : K ⊆ unitDisk := fun z hz =>
    mem_unitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hρ_lt1)
  have hK_compact : IsCompact K := isCompact_closedBall 0 ρ
  have hK_meas : MeasurableSet K := measurableSet_closedBall
  -- Compact-core uniform approximation threshold
  set η : ℝ := (ε / (4 * (W + 1))) ^ (1 / p)
  have hη_pos : 0 < η := by positivity
  have hη_pow : η ^ p = ε / (4 * (W + 1)) := by
    dsimp [η]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  obtain ⟨B₀, hB₀⟩ := hK_compact.exists_bound_of_continuousOn (hg.mono hK_sub)
  set B : ℝ := max B₀ 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hB_bound : ∀ z ∈ K, ‖g z‖ ≤ B := fun z hz => (hB₀ z hz).trans (le_max_left _ _)
  have huc := Metric.uniformContinuousOn_iff.mp
    (hK_compact.uniformContinuousOn_of_continuous (hg.mono hK_sub))
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := huc (η / 2) (half_pos hη_pos)
  set step : ℝ := min (δ_u / 2) (η / (2 * (B + 1)))
  have hstep_pos : 0 < step := lt_min (half_pos hδ_u_pos) (by positivity)
  set r₁ : ℝ := max (1 / 2) (1 - step)
  have hr₁_lt1 : r₁ < 1 := max_lt (by norm_num) (by linarith)
  set r₂ : ℝ := max r₀ (R₁ / ρ)
  have hr₂_lt1 : r₂ < 1 := max_lt hr₀_lt1 ((div_lt_one hρ_pos).mpr hR₁_lt_ρ)
  have hpow_lim : Tendsto (fun r : ℝ => r ^ (p - (k : ℝ) - 2)) (𝓝[<] 1) (𝓝 1) := by
    have hcont : ContinuousAt (fun r : ℝ => r ^ (p - (k : ℝ) - 2)) 1 :=
      Real.continuousAt_rpow_const 1 (p - (k : ℝ) - 2) (Or.inl one_ne_zero)
    simpa [Real.one_rpow] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_pow : ∀ᶠ r : ℝ in 𝓝[<] 1, r ^ (p - (k : ℝ) - 2) < 2 :=
    hpow_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hev_r₁ : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo r₁ 1 := Ioo_mem_nhdsLT hr₁_lt1
  have hev_r₂ : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo r₂ 1 := Ioo_mem_nhdsLT hr₂_lt1
  filter_upwards [hev_r₁, hev_r₂, hev_pow] with r hr₁ hr₂ hr_pow
  have hr1 : r < 1 := hr₁.2
  have hr0 : 0 < r := by
    have : (1 / 2 : ℝ) ≤ r₁ := le_max_left _ _
    linarith [hr₁.1]
  have hr₀_le : r₀ ≤ r := (le_max_left _ _).trans hr₂.1.le
  have hR₁_le : R₁ ≤ r * ρ := by
    have hdiv : R₁ / ρ ≤ r := (le_max_right _ _).trans hr₂.1.le
    exact (div_le_iff₀ hρ_pos).mp hdiv
  set I_r : ℂ → ℝ := fun z => φ z * ‖(r : ℂ) * g ((r : ℂ) * z) - g z‖ ^ p * w z
  have hIr_nonneg : ∀ z ∈ unitDisk, 0 ≤ I_r z := fun z hz =>
    mul_nonneg (mul_nonneg (hφ_nonneg z hz) (Real.rpow_nonneg (norm_nonneg _) p)) (hw_nonneg z hz)
  have hIr_int : IntegrableOn I_r unitDisk volume :=
    integrableOn_dilated_sub hp hg hφ_cont hφ_nonneg hφ_le hw_nonneg hw_int hg_int hr0 hr1
  have hInt_nonneg : 0 ≤ ∫ z in unitDisk, I_r z :=
    setIntegral_nonneg measurableSet_unitDisk hIr_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hInt_nonneg]
  have hsplit : ∫ z in unitDisk, I_r z = (∫ z in K, I_r z) + ∫ z in unitDisk \ K, I_r z := by
    have hunion : K ∪ (unitDisk \ K) = unitDisk := Set.union_sdiff_cancel hK_sub
    have hdisj : Disjoint K (unitDisk \ K) := disjoint_sdiff_self_right
    rw [← setIntegral_union hdisj (measurableSet_unitDisk.diff hK_meas)
      (hIr_int.mono_set hK_sub) (hIr_int.mono_set Set.sdiff_subset), hunion]
  rw [hsplit]
  -- Bound 1: compact core K
  have hcore : ∫ z in K, I_r z < ε / 2 := by
    have hpt : ∀ z ∈ K, I_r z ≤ η ^ p * w z := fun z hz => by
      have hzD : z ∈ unitDisk := hK_sub hz
      have hrzK : (r : ℂ) * z ∈ K := by
        rw [mem_closedBall_zero_iff] at hz ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        calc r * ‖z‖ ≤ 1 * ρ := mul_le_mul hr1.le hz (norm_nonneg z) zero_le_one
          _ = ρ := one_mul ρ
      have h1mr : 1 - r < step := by
        have : 1 - step ≤ r₁ := le_max_right _ _
        linarith [hr₁.1]
      have hdist : dist ((r : ℂ) * z) z < δ_u := by
        rw [dist_eq_norm]
        have hrew : (r : ℂ) * z - z = (((r - 1 : ℝ) : ℂ)) * z := by push_cast; ring
        rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        have hz1 : ‖z‖ ≤ 1 := (mem_unitDisk_iff.mp hzD).le
        have hstep_le : step ≤ δ_u / 2 := min_le_left _ _
        calc -(r - 1) * ‖z‖ = (1 - r) * ‖z‖ := by ring
          _ ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left hz1 (by linarith)
          _ < δ_u / 2 := by linarith
          _ < δ_u := half_lt_self hδ_u_pos
      have hgd : ‖g ((r : ℂ) * z) - g z‖ < η / 2 := by
        simpa [dist_eq_norm] using hδ_u ((r : ℂ) * z) hrzK z hz hdist
      have hnorm_lt : ‖(r : ℂ) * g ((r : ℂ) * z) - g z‖ < η := by
        have hrew : (r : ℂ) * g ((r : ℂ) * z) - g z =
            (((r - 1 : ℝ) : ℂ)) * g ((r : ℂ) * z) + (g ((r : ℂ) * z) - g z) := by
          push_cast; ring
        rw [hrew]
        have hterm1 : ‖(((r - 1 : ℝ) : ℂ)) * g ((r : ℂ) * z)‖ < η / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
          have hstep_le : step ≤ η / (2 * (B + 1)) := min_le_right _ _
          have hB1 : 0 < B + 1 := by linarith
          calc -(r - 1) * ‖g ((r : ℂ) * z)‖ = (1 - r) * ‖g ((r : ℂ) * z)‖ := by ring
            _ ≤ (1 - r) * B := mul_le_mul_of_nonneg_left (hB_bound _ hrzK) (by linarith)
            _ ≤ (1 - r) * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            _ < (η / (2 * (B + 1))) * (B + 1) :=
                mul_lt_mul_of_pos_right (h1mr.trans_le hstep_le) hB1
            _ = η / 2 := by field_simp
        exact (norm_add_le _ _).trans_lt (by linarith)
      have hpow_le : ‖(r : ℂ) * g ((r : ℂ) * z) - g z‖ ^ p ≤ η ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm_lt.le hp.le
      calc I_r z = φ z * ‖(r : ℂ) * g ((r : ℂ) * z) - g z‖ ^ p * w z := rfl
        _ ≤ 1 * η ^ p * w z := by
            gcongr
            · exact hw_nonneg z hzD
            · exact hφ_le z hzD
        _ = η ^ p * w z := by rw [one_mul]
    have hmono := setIntegral_mono_on (hIr_int.mono_set hK_sub)
      ((hw_int.mono_set hK_sub).const_mul (η ^ p)) hK_meas hpt
    rw [integral_const_mul] at hmono
    have hK_le_W : ∫ z in K, w z ≤ W :=
      setIntegral_mono_set hw_int
        (ae_restrict_of_forall_mem measurableSet_unitDisk hw_nonneg) hK_sub.eventuallySubset
    calc ∫ z in K, I_r z ≤ η ^ p * ∫ z in K, w z := hmono
      _ ≤ η ^ p * W := mul_le_mul_of_nonneg_left hK_le_W (Real.rpow_nonneg hη_pos.le p)
      _ ≤ η ^ p * (W + 1) := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hη_pos.le p)
      _ = ε / 4 := by rw [hη_pow]; field_simp
      _ < ε / 2 := by linarith
  -- Bound 2: tail annulus unitDisk \ K
  have htail_bound : ∫ z in unitDisk \ K, I_r z < ε / 2 := by
    have hdil_int : IntegrableOn (fun z => φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z)
        (unitDisk \ K) volume :=
      (integrableOn_dilated_mul hp hg hφ_cont hφ_nonneg hφ_le hw_nonneg hw_int hr0 hr1).mono_set
        Set.sdiff_subset
    have hg_tail_int : IntegrableOn (fun z => φ z * ‖g z‖ ^ p * w z) (unitDisk \ K) volume :=
      hg_int.mono_set Set.sdiff_subset
    have hdom_pt : ∀ z ∈ unitDisk \ K,
        I_r z ≤ 2 ^ p * (φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z +
          φ z * ‖g z‖ ^ p * w z) := fun z hz => by
      have hzD : z ∈ unitDisk := hz.1
      have hsub := norm_sub_rpow_le hp ((r : ℂ) * g ((r : ℂ) * z)) (g z)
      have hle : φ z * ‖(r : ℂ) * g ((r : ℂ) * z) - g z‖ ^ p * w z ≤
          φ z * (2 ^ p * (‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p + ‖g z‖ ^ p)) * w z := by
        gcongr
        · exact hw_nonneg z hzD
        · exact hφ_nonneg z hzD
      linarith
    have hle_sum : ∫ z in unitDisk \ K, I_r z ≤
        2 ^ p * ((∫ z in unitDisk \ K, φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z) +
          ∫ z in unitDisk \ K, φ z * ‖g z‖ ^ p * w z) := by
      have h1 := setIntegral_mono_on (hIr_int.mono_set Set.sdiff_subset)
        ((hdil_int.add hg_tail_int).const_mul (2 ^ p))
        (measurableSet_unitDisk.diff hK_meas) hdom_pt
      simp only [Pi.add_apply] at h1
      rwa [integral_const_mul, integral_add hdil_int hg_tail_int] at h1
    have hsub_R₁ : unitDisk \ K ⊆ unitDisk \ closedBall (0 : ℂ) R₁ := fun z hz => by
      refine ⟨hz.1, fun hcb => hz.2 ?_⟩
      exact mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hcb).trans hR₁_lt_ρ.le)
    have hterm2 : ∫ z in unitDisk \ K, φ z * ‖g z‖ ^ p * w z < δ := by
      have hmono := setIntegral_mono_set (hg_int.mono_set Set.sdiff_subset)
        (ae_restrict_of_forall_mem (measurableSet_unitDisk.diff measurableSet_closedBall)
          fun z hz => hFg_nonneg z hz.1)
        hsub_R₁.eventuallySubset
      exact hmono.trans_lt htail
    set F_r : ℂ → ℝ := fun ζ => φ (ζ / (r : ℂ)) * ‖g ζ‖ ^ p * w (ζ / (r : ℂ))
    have hFr_comp : ∀ z : ℂ,
        φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z = r ^ p * F_r (r • z) := fun z => by
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      dsimp [F_r]
      rw [mul_div_cancel_left₀ z hrC, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Real.mul_rpow hr0.le (norm_nonneg _)]
      ring
    have hFr_int_comp : IntegrableOn (fun z => F_r (r • z)) (unitDisk \ K) volume := by
      have hrp_ne : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr0 p).ne'
      have hfun : (fun z => F_r (r • z)) =
          fun z => (r ^ p)⁻¹ * (φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z) := by
        ext z; rw [hFr_comp z, inv_mul_cancel_left₀ hrp_ne]
      rw [hfun]
      exact hdil_int.const_mul _
    have hFr_int : IntegrableOn F_r (r • (unitDisk \ K)) volume :=
      integrableOn_smul_of_comp (measurableSet_unitDisk.diff hK_meas) hr0 hFr_int_comp
    have hsmul_sub : r • (unitDisk \ K) ⊆ unitDisk \ closedBall (0 : ℂ) R₁ := by
      rintro ζ ⟨z, ⟨hzD, hzK⟩, rfl⟩
      have hρ_lt : ρ < ‖z‖ := by
        rw [mem_closedBall_zero_iff] at hzK
        linarith
      have hnorm : ‖r • z‖ = r * ‖z‖ := by
        rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      refine ⟨mem_unitDisk_iff.mpr ?_, fun hcb => ?_⟩
      · rw [hnorm]
        calc r * ‖z‖ < r * 1 := mul_lt_mul_of_pos_left (mem_unitDisk_iff.mp hzD) hr0
          _ < 1 := by linarith
      · rw [mem_closedBall_zero_iff, hnorm] at hcb
        have : r * ρ < r * ‖z‖ := mul_lt_mul_of_pos_left hρ_lt hr0
        linarith
    have hFr_pt : ∀ ζ ∈ r • (unitDisk \ K),
        F_r ζ ≤ (C / r ^ k) * (φ ζ * ‖g ζ‖ ^ p * w ζ) := by
      rintro ζ ⟨z, ⟨hzD, hzK⟩, rfl⟩
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      have hdiv : (r • z) / (r : ℂ) = z := by
        rw [Complex.real_smul, mul_div_cancel_left₀ z hrC]
      have hρ_lt : ρ < ‖z‖ := by
        rw [mem_closedBall_zero_iff] at hzK
        linarith
      have hnorm : ‖r • z‖ = r * ‖z‖ := by
        rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hζ_pos : 0 < ‖r • z‖ := by rw [hnorm]; exact mul_pos hr0 (hρ_pos.trans hρ_lt)
      have hζ_lt_r : ‖r • z‖ < r := by
        rw [hnorm]
        calc r * ‖z‖ < r * 1 := mul_lt_mul_of_pos_left (mem_unitDisk_iff.mp hzD) hr0
          _ = r := mul_one r
      have hφ_le' : φ ((r • z) / (r : ℂ)) ≤ φ (r • z) := hφ_mono r hr0 hr1 (r • z) hζ_lt_r
      have hw_le' : w ((r • z) / (r : ℂ)) ≤ (C / r ^ k) * w (r • z) := by
        have h1 := hwc r hr₀_le hr1 (r • z) hζ_pos hζ_lt_r
        have hrk : 0 < r ^ k := pow_pos hr0 k
        rw [div_mul_eq_mul_div, le_div_iff₀ hrk, mul_comm]
        exact h1
      have hwz_nn : 0 ≤ w ((r • z) / (r : ℂ)) := hdiv.symm ▸ hw_nonneg z hzD
      have hζD : r • z ∈ unitDisk := (hsmul_sub ⟨z, ⟨hzD, hzK⟩, rfl⟩).1
      dsimp [F_r]
      calc φ ((r • z) / (r : ℂ)) * ‖g (r • z)‖ ^ p * w ((r • z) / (r : ℂ))
          ≤ φ (r • z) * ‖g (r • z)‖ ^ p * ((C / r ^ k) * w (r • z)) := by
            have h1 : φ ((r • z) / (r : ℂ)) * ‖g (r • z)‖ ^ p ≤
                φ (r • z) * ‖g (r • z)‖ ^ p :=
              mul_le_mul_of_nonneg_right hφ_le' (Real.rpow_nonneg (norm_nonneg _) p)
            exact mul_le_mul h1 hw_le' hwz_nn
              (mul_nonneg (hφ_nonneg _ hζD) (Real.rpow_nonneg (norm_nonneg _) p))
        _ = (C / r ^ k) * (φ (r • z) * ‖g (r • z)‖ ^ p * w (r • z)) := by ring
    have hterm1 : ∫ z in unitDisk \ K, φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z ≤
        2 * C * δ := by
      have hcov : ∫ z in unitDisk \ K, φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z =
          r ^ p * ((r ^ 2)⁻¹ * ∫ ζ in r • (unitDisk \ K), F_r ζ) := by
        have h1 : ∫ z in unitDisk \ K, φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z =
            r ^ p * ∫ z in unitDisk \ K, F_r (r • z) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun (measurableSet_unitDisk.diff hK_meas) fun z _ => hFr_comp z
        rw [h1, (volume : Measure ℂ).setIntegral_comp_smul_of_pos F_r (unitDisk \ K) hr0,
          Complex.finrank_real_complex, smul_eq_mul]
      rw [hcov]
      have hmono_pt := setIntegral_mono_on hFr_int
        ((hg_int.mono_set (hsmul_sub.trans Set.sdiff_subset)).const_mul (C / r ^ k))
        ((measurableSet_unitDisk.diff hK_meas).const_smul_of_ne_zero hr0.ne') hFr_pt
      rw [integral_const_mul] at hmono_pt
      have hmono_set : ∫ ζ in r • (unitDisk \ K), φ ζ * ‖g ζ‖ ^ p * w ζ ≤
          ∫ ζ in unitDisk \ closedBall (0 : ℂ) R₁, φ ζ * ‖g ζ‖ ^ p * w ζ :=
        setIntegral_mono_set (hg_int.mono_set Set.sdiff_subset)
          (ae_restrict_of_forall_mem (measurableSet_unitDisk.diff measurableSet_closedBall)
            fun z hz => hFg_nonneg z hz.1)
          hsmul_sub.eventuallySubset
      have htail_nn : 0 ≤ ∫ ζ in unitDisk \ closedBall (0 : ℂ) R₁, φ ζ * ‖g ζ‖ ^ p * w ζ :=
        setIntegral_nonneg (measurableSet_unitDisk.diff measurableSet_closedBall)
          fun z hz => hFg_nonneg z hz.1
      have hcoeff : r ^ p * ((r ^ 2)⁻¹ * (C / r ^ k)) = C * r ^ (p - (k : ℝ) - 2) := by
        rw [Real.rpow_sub hr0, Real.rpow_sub hr0, Real.rpow_natCast,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hrk : r ^ k ≠ 0 := (pow_pos hr0 k).ne'
        have hr2 : r ^ 2 ≠ 0 := (pow_pos hr0 2).ne'
        field_simp
      calc r ^ p * ((r ^ 2)⁻¹ * ∫ ζ in r • (unitDisk \ K), F_r ζ)
          ≤ r ^ p * ((r ^ 2)⁻¹ * ((C / r ^ k) *
              ∫ ζ in r • (unitDisk \ K), φ ζ * ‖g ζ‖ ^ p * w ζ)) := by
            gcongr
        _ = (r ^ p * ((r ^ 2)⁻¹ * (C / r ^ k))) *
              ∫ ζ in r • (unitDisk \ K), φ ζ * ‖g ζ‖ ^ p * w ζ := by ring
        _ = C * r ^ (p - (k : ℝ) - 2) *
              ∫ ζ in r • (unitDisk \ K), φ ζ * ‖g ζ‖ ^ p * w ζ := by rw [hcoeff]
        _ ≤ C * r ^ (p - (k : ℝ) - 2) *
              ∫ ζ in unitDisk \ closedBall (0 : ℂ) R₁, φ ζ * ‖g ζ‖ ^ p * w ζ := by
            gcongr
        _ ≤ C * 2 * δ := by gcongr
        _ = 2 * C * δ := by ring
    calc ∫ z in unitDisk \ K, I_r z
        ≤ 2 ^ p * ((∫ z in unitDisk \ K, φ z * ‖(r : ℂ) * g ((r : ℂ) * z)‖ ^ p * w z) +
            ∫ z in unitDisk \ K, φ z * ‖g z‖ ^ p * w z) := hle_sum
      _ < 2 ^ p * (2 * C * δ + δ) :=
          mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt hterm1 hterm2)
            (Real.rpow_pos_of_pos zero_lt_two p)
      _ = M_const * δ := by dsimp [M_const]; ring
      _ = ε / 2 := by dsimp [δ]; field_simp
  linarith

/-! ### Membership of polynomials and dilatations in disk spaces -/

/-- Multiplying an integrable Dirichlet integrand by a continuous factor $0 \le \varphi \le 1$
preserves integrability on $\mathbb{D}$. -/
private theorem integrableOn_weighted_of_dirichlet {p : ℝ} {φ w : ℂ → ℝ} {f : ℂ → ℂ}
    (hφ_cont : ContinuousOn φ unitDisk) (hφ_nonneg : ∀ z ∈ unitDisk, 0 ≤ φ z)
    (hφ_le : ∀ z ∈ unitDisk, φ z ≤ 1) (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hf_int : IntegrableOn (fun z => (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z) unitDisk volume) :
    IntegrableOn (fun z => φ z * (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z) unitDisk volume := by
  have hmeas : AEStronglyMeasurable
      (fun z => φ z * (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z)
      (volume.restrict unitDisk) := by
    have h1 := (hφ_cont.aestronglyMeasurable measurableSet_unitDisk).mul
      hf_int.aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards with z
    simp only [Pi.mul_apply]
    ring
  refine hf_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz
  have hsum_nn : 0 ≤ (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z :=
    mul_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (norm_nonneg _) p)) (hw_nonneg z hz)
  have hnn : 0 ≤ φ z * (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z := by
    rw [mul_assoc]
    exact mul_nonneg (hφ_nonneg z hz) hsum_nn
  rw [Real.norm_of_nonneg hnn, mul_assoc]
  exact mul_le_of_le_one_left hsum_nn (hφ_le z hz)

/-- If $f$ is $q$-analytic on $\mathbb{D}$ and $w \in L^1(\mathbb{D})$ is nonnegative, then
every dilatation $f_r$ ($0 < r < 1$) belongs to $\mathcal{D}^p_{q,w}$ for $p > 0$. -/
private theorem memPolyDirichletDisk_dilatation_of_isPolyanalyticOn {p : ℝ} (hp : 0 < p)
    {q : ℕ} {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) {f : ℂ → ℂ} (hf : IsPolyanalyticOn q f unitDisk)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    MemPolyDirichletDisk p q w (dilatation r f) := by
  rw [memPolyDirichletDisk_iff]
  refine ⟨hf.dilatation_disk hr0.le hr1.le, ?_⟩
  have h1 := integrableOn_dilated_mul hp (hf.continuousOn_delZ isOpen_unitDisk)
    continuousOn_const (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hw_nonneg hw_int hr0 hr1
  have h2 := integrableOn_dilated_mul hp (hf.continuousOn_delBar isOpen_unitDisk)
    continuousOn_const (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hw_nonneg hw_int hr0 hr1
  refine (h1.add h2).congr_fun (fun z _ => ?_) measurableSet_unitDisk
  simp only [Pi.add_apply, one_mul, delZ_dilatation, delBar_dilatation]
  ring

/-- Every $q$-analytic polynomial belongs to the weighted polyanalytic Dirichlet space
$\mathcal{D}^p_{q,w}$ for $0 < p < \infty$ and nonnegative $w \in L^1(\mathbb{D})$. -/
theorem memPolyDirichletDisk_of_isPolyanalyticPoly {p : ℝ} (hp : 0 < p) {q : ℕ}
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) {P : ℂ → ℂ} (hP : IsPolyanalyticPoly q P) :
    MemPolyDirichletDisk p q w P := by
  have hP_univ : IsPolyanalyticOn q P Set.univ := hP.isPolyanalyticOn isOpen_univ
  have hP_disk : IsPolyanalyticOn q P unitDisk := hP.isPolyanalyticOn isOpen_unitDisk
  rw [memPolyDirichletDisk_iff]
  refine ⟨hP_disk, ?_⟩
  have hcontZ : ContinuousOn (delZ P) (closedBall (0 : ℂ) 1) :=
    (hP_univ.continuousOn_delZ isOpen_univ).mono (Set.subset_univ _)
  have hcontB : ContinuousOn (delBar P) (closedBall (0 : ℂ) 1) :=
    (hP_univ.continuousOn_delBar isOpen_univ).mono (Set.subset_univ _)
  obtain ⟨BZ, hBZ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcontZ
  obtain ⟨BB, hBB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcontB
  set MZ : ℝ := max BZ 0
  set MB : ℝ := max BB 0
  have hfac_cont : ContinuousOn (fun z => ‖delZ P z‖ ^ p + ‖delBar P z‖ ^ p) unitDisk :=
    ((Real.continuous_rpow_const hp.le).comp_continuousOn
      (hP_disk.continuousOn_delZ isOpen_unitDisk).norm).add
      ((Real.continuous_rpow_const hp.le).comp_continuousOn
        (hP_disk.continuousOn_delBar isOpen_unitDisk).norm)
  have hmeas : AEStronglyMeasurable (fun z => (‖delZ P z‖ ^ p + ‖delBar P z‖ ^ p) * w z)
      (volume.restrict unitDisk) :=
    (hfac_cont.aestronglyMeasurable measurableSet_unitDisk).mul hw_int.aestronglyMeasurable
  refine (hw_int.const_mul (MZ ^ p + MB ^ p)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz
  have hz_cb : z ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.mpr (mem_unitDisk_iff.mp hz).le
  have hnn : 0 ≤ (‖delZ P z‖ ^ p + ‖delBar P z‖ ^ p) * w z :=
    mul_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (norm_nonneg _) p)) (hw_nonneg z hz)
  rw [Real.norm_of_nonneg hnn]
  have hZ : ‖delZ P z‖ ^ p ≤ MZ ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) ((hBZ z hz_cb).trans (le_max_left _ _)) hp.le
  have hB : ‖delBar P z‖ ^ p ≤ MB ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) ((hBB z hz_cb).trans (le_max_left _ _)) hp.le
  exact mul_le_mul_of_nonneg_right (add_le_add hZ hB) (hw_nonneg z hz)

/-- The Besov radial factor $\varphi_p(z) = (1 - |z|^2)^{p-2}$ ($p \ge 2$) is continuous on
$\mathbb{D}$, takes values in $[0, 1]$, and satisfies $\varphi_p(\zeta / r) \le \varphi_p(\zeta)$
for $0 < r < 1$ and $|\zeta| < r$. -/
private theorem besovFactor_props {p : ℝ} (hp : 2 ≤ p) :
    ContinuousOn (fun z : ℂ => (1 - ‖z‖ ^ 2) ^ (p - 2)) unitDisk ∧
    (∀ z ∈ unitDisk, 0 ≤ (1 - ‖z‖ ^ 2) ^ (p - 2)) ∧
    (∀ z ∈ unitDisk, (1 - ‖z‖ ^ 2) ^ (p - 2) ≤ 1) ∧
    (∀ r : ℝ, 0 < r → r < 1 → ∀ ζ : ℂ, ‖ζ‖ < r →
      (1 - ‖ζ / (r : ℂ)‖ ^ 2) ^ (p - 2) ≤ (1 - ‖ζ‖ ^ 2) ^ (p - 2)) := by
  refine ⟨((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp
      (continuous_const.sub (continuous_norm.pow 2))).continuousOn,
    fun z hz => Real.rpow_nonneg (by nlinarith [mem_unitDisk_iff.mp hz, norm_nonneg z]) _,
    fun z hz => Real.rpow_le_one (by nlinarith [mem_unitDisk_iff.mp hz, norm_nonneg z])
      (by nlinarith [sq_nonneg ‖z‖]) (sub_nonneg.mpr hp),
    fun r hr0 hr1 ζ hζ => ?_⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hq_lt1 : ‖ζ‖ / r < 1 := (div_lt_one hr0).mpr hζ
  have hq_nn : 0 ≤ ‖ζ‖ / r := div_nonneg (norm_nonneg ζ) hr0.le
  have hle_q : ‖ζ‖ ≤ ‖ζ‖ / r := by
    rw [le_div_iff₀ hr0]
    exact mul_le_of_le_one_right (norm_nonneg ζ) hr1.le
  have hsq : ‖ζ‖ ^ 2 ≤ (‖ζ‖ / r) ^ 2 := by nlinarith [norm_nonneg ζ]
  exact Real.rpow_le_rpow (by nlinarith) (by linarith) (sub_nonneg.mpr hp)

/-- Every $q$-analytic polynomial belongs to the weighted polyanalytic Besov space
$\mathcal{B}^p_{q,w}$ for $2 \le p < \infty$ and nonnegative $w \in L^1(\mathbb{D})$. -/
theorem memPolyBesovDisk_of_isPolyanalyticPoly {p : ℝ} (hp : 2 ≤ p) {q : ℕ}
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) {P : ℂ → ℂ} (hP : IsPolyanalyticPoly q P) :
    MemPolyBesovDisk p q w P := by
  obtain ⟨hφ_c, hφ_nn, hφ_le, _⟩ := besovFactor_props hp
  obtain ⟨hP_an, hP_int⟩ := memPolyDirichletDisk_iff.mp
    (memPolyDirichletDisk_of_isPolyanalyticPoly (by linarith) hw_nonneg hw_int hP)
  exact memPolyBesovDisk_iff.mpr
    ⟨hP_an, integrableOn_weighted_of_dirichlet hφ_c hφ_nn hφ_le hw_nonneg hP_int⟩

/-- For $0 < r < 1$, the dilatation $f_r$ of $f \in \mathcal{D}^p_{q,w}$ belongs to
$\mathcal{D}^p_{q,w}$. -/
theorem MemPolyDirichletDisk.dilatation {p : ℝ} (hp : 0 < p) {q : ℕ}
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) {f : ℂ → ℂ}
    (hf : MemPolyDirichletDisk p q w f) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    MemPolyDirichletDisk p q w (dilatation r f) :=
  memPolyDirichletDisk_dilatation_of_isPolyanalyticOn hp hw_nonneg hw_int
    (memPolyDirichletDisk_iff.mp hf).1 hr0 hr1

/-- For $0 < r < 1$, the dilatation $f_r$ of $f \in \mathcal{B}^p_{q,w}$ belongs to
$\mathcal{B}^p_{q,w}$. -/
theorem MemPolyBesovDisk.dilatation {p : ℝ} (hp : 2 ≤ p) {q : ℕ}
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) {f : ℂ → ℂ}
    (hf : MemPolyBesovDisk p q w f) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    MemPolyBesovDisk p q w (dilatation r f) := by
  obtain ⟨hφ_c, hφ_nn, hφ_le, _⟩ := besovFactor_props hp
  obtain ⟨hfr_an, hfr_int⟩ := memPolyDirichletDisk_iff.mp
    (memPolyDirichletDisk_dilatation_of_isPolyanalyticOn (by linarith : 0 < p) hw_nonneg hw_int
      (memPolyBesovDisk_iff.mp hf).1 hr0 hr1)
  exact memPolyBesovDisk_iff.mpr
    ⟨hfr_an, integrableOn_weighted_of_dirichlet hφ_c hφ_nn hφ_le hw_nonneg hfr_int⟩

/-! ### Unified dilatation convergence and polynomial density on $\mathbb{D}$ -/

/-- Integrability of the weighted Wirtinger difference integrand for two $q$-analytic functions
on $\mathbb{D}$. -/
private theorem integrableOn_weighted_sub {p : ℝ} (hp : 0 < p) {q : ℕ}
    {φ w : ℂ → ℝ} (hφ_cont : ContinuousOn φ unitDisk)
    (hφ_nonneg : ∀ z ∈ unitDisk, 0 ≤ φ z) (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) {g f : ℂ → ℂ}
    (hg_an : IsPolyanalyticOn q g unitDisk) (hf_an : IsPolyanalyticOn q f unitDisk)
    (hg_int : IntegrableOn (fun z => φ z * (‖delZ g z‖ ^ p + ‖delBar g z‖ ^ p) * w z)
      unitDisk volume)
    (hf_int : IntegrableOn (fun z => φ z * (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z)
      unitDisk volume) :
    IntegrableOn (fun z => φ z * (‖delZ (g - f) z‖ ^ p + ‖delBar (g - f) z‖ ^ p) * w z)
      unitDisk volume := by
  have hmeas : AEStronglyMeasurable
      (fun z => φ z * (‖delZ (g - f) z‖ ^ p + ‖delBar (g - f) z‖ ^ p) * w z)
      (volume.restrict unitDisk) := by
    have hcont : ContinuousOn
        (fun z => φ z * (‖delZ g z - delZ f z‖ ^ p + ‖delBar g z - delBar f z‖ ^ p)) unitDisk :=
      hφ_cont.mul
        (((Real.continuous_rpow_const hp.le).comp_continuousOn
          ((hg_an.continuousOn_delZ isOpen_unitDisk).sub
            (hf_an.continuousOn_delZ isOpen_unitDisk)).norm).add
          ((Real.continuous_rpow_const hp.le).comp_continuousOn
            ((hg_an.continuousOn_delBar isOpen_unitDisk).sub
              (hf_an.continuousOn_delBar isOpen_unitDisk)).norm))
    refine ((hcont.aestronglyMeasurable measurableSet_unitDisk).mul
      hw_int.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz
    simp only [Pi.mul_apply,
      delZ_sub (hg_an.differentiableAt_real isOpen_unitDisk hz)
        (hf_an.differentiableAt_real isOpen_unitDisk hz),
      delBar_sub (hg_an.differentiableAt_real isOpen_unitDisk hz)
        (hf_an.differentiableAt_real isOpen_unitDisk hz)]
  refine ((hg_int.add hf_int).const_mul (2 ^ p)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz
  have hnn : 0 ≤ φ z * (‖delZ (g - f) z‖ ^ p + ‖delBar (g - f) z‖ ^ p) * w z :=
    mul_nonneg (mul_nonneg (hφ_nonneg z hz)
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p)))
      (hw_nonneg z hz)
  rw [Real.norm_of_nonneg hnn,
    delZ_sub (hg_an.differentiableAt_real isOpen_unitDisk hz)
      (hf_an.differentiableAt_real isOpen_unitDisk hz),
    delBar_sub (hg_an.differentiableAt_real isOpen_unitDisk hz)
      (hf_an.differentiableAt_real isOpen_unitDisk hz)]
  have h1 := norm_sub_rpow_le hp (delZ g z) (delZ f z)
  have h2 := norm_sub_rpow_le hp (delBar g z) (delBar f z)
  have h3 : φ z * (‖delZ g z - delZ f z‖ ^ p + ‖delBar g z - delBar f z‖ ^ p) * w z ≤
      φ z * (2 ^ p * (‖delZ g z‖ ^ p + ‖delZ f z‖ ^ p) +
        2 ^ p * (‖delBar g z‖ ^ p + ‖delBar f z‖ ^ p)) * w z :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (hφ_nonneg z hz)) (hw_nonneg z hz)
  simp only [Pi.add_apply]
  linarith

/-- Unified dilatation convergence for any weighted polyanalytic norm on $\mathbb{D}$ with
monotone radial factor $\varphi$. -/
private theorem tendsto_weighted_polyNorm_dilatation_general {p : ℝ} (hp : 0 < p) {q : ℕ}
    {φ : ℂ → ℝ} (hφ_cont : ContinuousOn φ unitDisk)
    (hφ_nonneg : ∀ z ∈ unitDisk, 0 ≤ φ z) (hφ_le : ∀ z ∈ unitDisk, φ z ≤ 1)
    (hφ_mono : ∀ r : ℝ, 0 < r → r < 1 → ∀ ζ : ℂ, ‖ζ‖ < r → φ (ζ / (r : ℂ)) ≤ φ ζ)
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) (hw_cond : PuncturedDiskWeightCond w)
    {f : ℂ → ℂ} (hf_poly : IsPolyanalyticOn q f unitDisk)
    (hf_int : IntegrableOn
      (fun z => φ z * (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z) unitDisk volume) :
    Tendsto
      (fun r : ℝ =>
        (‖(dilatation r f - f) 0‖ ^ p +
          ∫ z in unitDisk,
            φ z * (‖delZ (dilatation r f - f) z‖ ^ p +
              ‖delBar (dilatation r f - f) z‖ ^ p) * w z) ^ (1 / p))
      (𝓝[<] 1) (𝓝 0) := by
  have hZ_cont : ContinuousOn (delZ f) unitDisk := hf_poly.continuousOn_delZ isOpen_unitDisk
  have hB_cont : ContinuousOn (delBar f) unitDisk := hf_poly.continuousOn_delBar isOpen_unitDisk
  have hZ_int : IntegrableOn (fun z => φ z * ‖delZ f z‖ ^ p * w z) unitDisk volume := by
    have hmeas : AEStronglyMeasurable (fun z => φ z * ‖delZ f z‖ ^ p * w z)
        (volume.restrict unitDisk) :=
      ((hφ_cont.mul ((Real.continuous_rpow_const hp.le).comp_continuousOn
        hZ_cont.norm)).aestronglyMeasurable measurableSet_unitDisk).mul hw_int.aestronglyMeasurable
    refine hf_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz
    have hnn : 0 ≤ φ z * ‖delZ f z‖ ^ p * w z :=
      mul_nonneg (mul_nonneg (hφ_nonneg z hz) (Real.rpow_nonneg (norm_nonneg _) p))
        (hw_nonneg z hz)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) p))
        (hφ_nonneg z hz))
      (hw_nonneg z hz)
  have hB_int : IntegrableOn (fun z => φ z * ‖delBar f z‖ ^ p * w z) unitDisk volume := by
    have hmeas : AEStronglyMeasurable (fun z => φ z * ‖delBar f z‖ ^ p * w z)
        (volume.restrict unitDisk) :=
      ((hφ_cont.mul ((Real.continuous_rpow_const hp.le).comp_continuousOn
        hB_cont.norm)).aestronglyMeasurable measurableSet_unitDisk).mul hw_int.aestronglyMeasurable
    refine hf_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_unitDisk] with z hz
    have hnn : 0 ≤ φ z * ‖delBar f z‖ ^ p * w z :=
      mul_nonneg (mul_nonneg (hφ_nonneg z hz) (Real.rpow_nonneg (norm_nonneg _) p))
        (hw_nonneg z hz)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) p))
        (hφ_nonneg z hz))
      (hw_nonneg z hz)
  have hZ_lim := tendsto_integral_dilatation_disk_general hp hZ_cont hφ_cont
    hφ_nonneg hφ_le hφ_mono hw_nonneg hw_int hw_cond hZ_int
  have hB_lim := tendsto_integral_dilatation_disk_general hp hB_cont hφ_cont
    hφ_nonneg hφ_le hφ_mono hw_nonneg hw_int hw_cond hB_int
  have hsum_lim : Tendsto
      (fun r : ℝ =>
        (∫ z in unitDisk, φ z * ‖(r : ℂ) * delZ f ((r : ℂ) * z) - delZ f z‖ ^ p * w z) +
          ∫ z in unitDisk, φ z * ‖(r : ℂ) * delBar f ((r : ℂ) * z) - delBar f z‖ ^ p * w z)
      (𝓝[<] 1) (𝓝 0) := by
    simpa using hZ_lim.add hB_lim
  have hpow_lim : Tendsto
      (fun r : ℝ =>
        ((∫ z in unitDisk, φ z * ‖(r : ℂ) * delZ f ((r : ℂ) * z) - delZ f z‖ ^ p * w z) +
          ∫ z in unitDisk,
            φ z * ‖(r : ℂ) * delBar f ((r : ℂ) * z) - delBar f z‖ ^ p * w z) ^ (1 / p))
      (𝓝[<] 1) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ => x ^ (1 / p)) :=
      Real.continuous_rpow_const (by positivity)
    have h0 : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (one_div_ne_zero hp.ne')
    rw [← h0]
    exact (hcont.tendsto 0).comp hsum_lim
  refine hpow_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
  have hfr_poly : IsPolyanalyticOn q (dilatation r f) unitDisk :=
    hf_poly.dilatation_disk hr0.le hr1.le
  have hZ_sub_int := integrableOn_dilated_sub hp hZ_cont hφ_cont
    hφ_nonneg hφ_le hw_nonneg hw_int hZ_int hr0 hr1
  have hB_sub_int := integrableOn_dilated_sub hp hB_cont hφ_cont
    hφ_nonneg hφ_le hw_nonneg hw_int hB_int hr0 hr1
  have h0_val : ‖(dilatation r f - f) 0‖ ^ p = 0 := by
    simp [Pi.sub_apply, Real.zero_rpow hp.ne']
  rw [h0_val, zero_add, ← integral_add hZ_sub_int hB_sub_int]
  congr 1
  refine setIntegral_congr_fun measurableSet_unitDisk fun z hz => ?_
  have hdiff1 := hfr_poly.differentiableAt_real isOpen_unitDisk hz
  have hdiff2 := hf_poly.differentiableAt_real isOpen_unitDisk hz
  rw [delZ_sub hdiff1 hdiff2, delBar_sub hdiff1 hdiff2, delZ_dilatation, delBar_dilatation]
  ring

/-- Unified polynomial density for any weighted polyanalytic norm on $\mathbb{D}$ with
monotone radial factor $\varphi$. -/
private theorem exists_polyanalyticPoly_weighted_approx_general {p : ℝ} (hp : 0 < p) {q : ℕ}
    {φ : ℂ → ℝ} (hφ_cont : ContinuousOn φ unitDisk)
    (hφ_nonneg : ∀ z ∈ unitDisk, 0 ≤ φ z) (hφ_le : ∀ z ∈ unitDisk, φ z ≤ 1)
    (hφ_mono : ∀ r : ℝ, 0 < r → r < 1 → ∀ ζ : ℂ, ‖ζ‖ < r → φ (ζ / (r : ℂ)) ≤ φ ζ)
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) (hw_cond : PuncturedDiskWeightCond w)
    {f : ℂ → ℂ} (hf_poly : IsPolyanalyticOn q f unitDisk)
    (hf_int : IntegrableOn
      (fun z => φ z * (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z) unitDisk volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ → ℂ, IsPolyanalyticPoly q P ∧
      (‖(P - f) 0‖ ^ p +
        ∫ z in unitDisk,
          φ z * (‖delZ (P - f) z‖ ^ p + ‖delBar (P - f) z‖ ^ p) * w z) ^ (1 / p) < ε := by
  set W : ℝ := ∫ z in unitDisk, w z
  have hW_nonneg : 0 ≤ W := setIntegral_nonneg measurableSet_unitDisk hw_nonneg
  set η₁ : ℝ := (ε ^ p / (2 * 2 ^ p)) ^ (1 / p)
  have hη₁_pos : 0 < η₁ := by positivity
  have hlim := tendsto_weighted_polyNorm_dilatation_general hp hφ_cont hφ_nonneg hφ_le hφ_mono
    hw_nonneg hw_int hw_cond hf_poly hf_int
  have hev_norm : ∀ᶠ r : ℝ in 𝓝[<] 1,
      (‖(dilatation r f - f) 0‖ ^ p +
        ∫ z in unitDisk,
          φ z * (‖delZ (dilatation r f - f) z‖ ^ p +
            ‖delBar (dilatation r f - f) z‖ ^ p) * w z) ^ (1 / p) < η₁ :=
    hlim.eventually (gt_mem_nhds hη₁_pos)
  have hev_Ioo : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
  obtain ⟨r, ⟨hr0, hr1⟩, hr_norm⟩ := (hev_Ioo.and hev_norm).exists
  set δ : ℝ := (ε ^ p / (4 * 2 ^ p * (W + 1))) ^ (1 / p)
  have hδ_pos : 0 < δ := by positivity
  have hδ_pow : δ ^ p = ε ^ p / (4 * 2 ^ p * (W + 1)) := by
    dsimp [δ]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  obtain ⟨P, hP_poly, hP0, hPZ, hPB⟩ :=
    exists_polyanalyticPoly_uniform_approx_dilatation hf_poly hr0 hr1 hδ_pos
  refine ⟨P, hP_poly, ?_⟩
  have hP_an : IsPolyanalyticOn q P unitDisk := hP_poly.isPolyanalyticOn isOpen_unitDisk
  have hfr_an : IsPolyanalyticOn q (dilatation r f) unitDisk :=
    hf_poly.dilatation_disk hr0.le hr1.le
  have hP_int : IntegrableOn (fun z => φ z * (‖delZ P z‖ ^ p + ‖delBar P z‖ ^ p) * w z)
      unitDisk volume :=
    integrableOn_weighted_of_dirichlet hφ_cont hφ_nonneg hφ_le hw_nonneg
      (memPolyDirichletDisk_iff.mp
        (memPolyDirichletDisk_of_isPolyanalyticPoly hp hw_nonneg hw_int hP_poly)).2
  have hfr_int : IntegrableOn
      (fun z => φ z * (‖delZ (dilatation r f) z‖ ^ p + ‖delBar (dilatation r f) z‖ ^ p) * w z)
      unitDisk volume :=
    integrableOn_weighted_of_dirichlet hφ_cont hφ_nonneg hφ_le hw_nonneg
      (memPolyDirichletDisk_iff.mp
        (memPolyDirichletDisk_dilatation_of_isPolyanalyticOn hp hw_nonneg hw_int hf_poly hr0 hr1)).2
  have hPf_int := integrableOn_weighted_sub hp hφ_cont hφ_nonneg hw_nonneg hw_int
    hP_an hf_poly hP_int hf_int
  have hfrf_int := integrableOn_weighted_sub hp hφ_cont hφ_nonneg hw_nonneg hw_int
    hfr_an hf_poly hfr_int hf_int
  have hpt : ∀ z ∈ unitDisk,
      φ z * (‖delZ (P - f) z‖ ^ p + ‖delBar (P - f) z‖ ^ p) * w z ≤
        2 ^ p * ((2 * δ ^ p) * w z +
          φ z * (‖delZ (dilatation r f - f) z‖ ^ p +
            ‖delBar (dilatation r f - f) z‖ ^ p) * w z) := by
    intro z hz
    have hdP := hP_an.differentiableAt_real isOpen_unitDisk hz
    have hdfr := hfr_an.differentiableAt_real isOpen_unitDisk hz
    have hdf := hf_poly.differentiableAt_real isOpen_unitDisk hz
    have hZeq : delZ (P - f) z =
        (delZ P z - delZ (dilatation r f) z) + delZ (dilatation r f - f) z := by
      rw [delZ_sub hdP hdf, delZ_sub hdfr hdf]; ring
    have hBeq : delBar (P - f) z =
        (delBar P z - delBar (dilatation r f) z) + delBar (dilatation r f - f) z := by
      rw [delBar_sub hdP hdf, delBar_sub hdfr hdf]; ring
    have hZle : ‖delZ (P - f) z‖ ^ p ≤
        2 ^ p * (δ ^ p + ‖delZ (dilatation r f - f) z‖ ^ p) := by
      rw [hZeq]
      refine (norm_add_rpow_le hp _ _).trans ?_
      gcongr
      exact (hPZ z hz).le
    have hBle : ‖delBar (P - f) z‖ ^ p ≤
        2 ^ p * (δ ^ p + ‖delBar (dilatation r f - f) z‖ ^ p) := by
      rw [hBeq]
      refine (norm_add_rpow_le hp _ _).trans ?_
      gcongr
      exact (hPB z hz).le
    have hsum := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hZle hBle) (hφ_nonneg z hz)) (hw_nonneg z hz)
    have hφ_drop : φ z * (2 * δ ^ p) * w z ≤ (2 * δ ^ p) * w z := by
      have hnn : 0 ≤ (2 * δ ^ p) * w z :=
        mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hδ_pos.le p)) (hw_nonneg z hz)
      rw [mul_assoc]
      exact mul_le_of_le_one_left hnn (hφ_le z hz)
    have h2p_nn : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg zero_le_two p
    calc φ z * (‖delZ (P - f) z‖ ^ p + ‖delBar (P - f) z‖ ^ p) * w z
        ≤ φ z * (2 ^ p * (δ ^ p + ‖delZ (dilatation r f - f) z‖ ^ p) +
            2 ^ p * (δ ^ p + ‖delBar (dilatation r f - f) z‖ ^ p)) * w z := hsum
      _ = 2 ^ p * (φ z * (2 * δ ^ p) * w z +
            φ z * (‖delZ (dilatation r f - f) z‖ ^ p +
              ‖delBar (dilatation r f - f) z‖ ^ p) * w z) := by ring
      _ ≤ 2 ^ p * ((2 * δ ^ p) * w z +
            φ z * (‖delZ (dilatation r f - f) z‖ ^ p +
              ‖delBar (dilatation r f - f) z‖ ^ p) * w z) :=
          mul_le_mul_of_nonneg_left (add_le_add hφ_drop le_rfl) h2p_nn
  have hint_le : ∫ z in unitDisk,
        φ z * (‖delZ (P - f) z‖ ^ p + ‖delBar (P - f) z‖ ^ p) * w z ≤
      2 ^ p * ((2 * δ ^ p) * W +
        ∫ z in unitDisk,
          φ z * (‖delZ (dilatation r f - f) z‖ ^ p +
            ‖delBar (dilatation r f - f) z‖ ^ p) * w z) := by
    have h1 := setIntegral_mono_on hPf_int
      (((hw_int.const_mul (2 * δ ^ p)).add hfrf_int).const_mul (2 ^ p))
      measurableSet_unitDisk hpt
    simp only [Pi.add_apply] at h1
    rwa [integral_const_mul, integral_add (hw_int.const_mul (2 * δ ^ p)) hfrf_int,
      integral_const_mul] at h1
  have hfrf_lt : ∫ z in unitDisk,
      φ z * (‖delZ (dilatation r f - f) z‖ ^ p + ‖delBar (dilatation r f - f) z‖ ^ p) * w z <
      ε ^ p / (2 * 2 ^ p) := by
    have hnn : 0 ≤ ∫ z in unitDisk,
        φ z * (‖delZ (dilatation r f - f) z‖ ^ p + ‖delBar (dilatation r f - f) z‖ ^ p) * w z :=
      setIntegral_nonneg measurableSet_unitDisk fun z hz =>
        mul_nonneg (mul_nonneg (hφ_nonneg z hz)
          (add_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
            (Real.rpow_nonneg (norm_nonneg _) p))) (hw_nonneg z hz)
    have h0' : ‖(dilatation r f - f) 0‖ ^ p = 0 := by
      simp [Pi.sub_apply, Real.zero_rpow hp.ne']
    rw [h0', zero_add] at hr_norm
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hnn _) hr_norm hp
    rw [← Real.rpow_mul hnn, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
    have hη₁_pow : η₁ ^ p = ε ^ p / (2 * 2 ^ p) := by
      dsimp [η₁]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
    rwa [hη₁_pow] at hpow
  have hterm1_le : (2 * δ ^ p) * W ≤ ε ^ p / (2 * 2 ^ p) := by
    have hW1 : 0 < W + 1 := by linarith
    calc (2 * δ ^ p) * W ≤ (2 * δ ^ p) * (W + 1) := by gcongr; linarith
      _ = ε ^ p / (2 * 2 ^ p) := by rw [hδ_pow]; field_simp; ring
  have hint_lt : ∫ z in unitDisk,
      φ z * (‖delZ (P - f) z‖ ^ p + ‖delBar (P - f) z‖ ^ p) * w z < ε ^ p := by
    calc ∫ z in unitDisk, φ z * (‖delZ (P - f) z‖ ^ p + ‖delBar (P - f) z‖ ^ p) * w z
        ≤ 2 ^ p * ((2 * δ ^ p) * W +
            ∫ z in unitDisk,
              φ z * (‖delZ (dilatation r f - f) z‖ ^ p +
                ‖delBar (dilatation r f - f) z‖ ^ p) * w z) := hint_le
      _ < 2 ^ p * (ε ^ p / (2 * 2 ^ p) + ε ^ p / (2 * 2 ^ p)) :=
          mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt hterm1_le hfrf_lt)
            (Real.rpow_pos_of_pos zero_lt_two p)
      _ = ε ^ p := by
          have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
          field_simp
          ring
  have hP0' : ‖(P - f) 0‖ ^ p = 0 := by
    simp [Pi.sub_apply, hP0, Real.zero_rpow hp.ne']
  rw [hP0', zero_add]
  have hPf_nn : 0 ≤ ∫ z in unitDisk,
      φ z * (‖delZ (P - f) z‖ ^ p + ‖delBar (P - f) z‖ ^ p) * w z :=
    setIntegral_nonneg measurableSet_unitDisk fun z hz =>
      mul_nonneg (mul_nonneg (hφ_nonneg z hz)
        (add_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
          (Real.rpow_nonneg (norm_nonneg _) p))) (hw_nonneg z hz)
  have hfinal := Real.rpow_lt_rpow hPf_nn hint_lt (one_div_pos.mpr hp)
  rwa [← Real.rpow_mul hε.le, mul_one_div_cancel hp.ne', Real.rpow_one] at hfinal

/-! ### Theorem 2.1: Weighted polyanalytic Dirichlet space $\mathcal{D}^p_{q,w}$ -/

/-- Dilatation convergence $f_r \to f$ in $\mathcal{D}^p_{q,w}$ as $r \to 1^-$ under
Condition (2). -/
theorem tendsto_polyDirichletDiskNorm_dilatation {p : ℝ} (hp : 0 < p) {q : ℕ}
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) (hw_cond : SatisfiesDiskWeightCond w)
    {f : ℂ → ℂ} (hf : MemPolyDirichletDisk p q w f) :
    Tendsto (fun r => polyDirichletDiskNorm p w (dilatation r f - f)) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨hf_poly, hf_int⟩ := memPolyDirichletDisk_iff.mp hf
  have hlim := tendsto_weighted_polyNorm_dilatation_general hp (φ := fun _ => (1 : ℝ))
    continuousOn_const (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
    hw_nonneg hw_int hw_cond.toPunctured hf_poly (by simpa only [one_mul] using hf_int)
  refine hlim.congr fun r => ?_
  simp only [polyDirichletDiskNorm_def, one_mul]

/-- For $0 < p < \infty$ and any nonnegative weight $w \in L^1(\mathbb{D})$ satisfying
Condition (2), the $q$-analytic polynomials are dense in the weighted polyanalytic Dirichlet
space $\mathcal{D}^p_{q,w}$. -/
theorem theorem_2_1_polyanalytic_poly_dense_dirichletDisk {p : ℝ} (hp : 0 < p) {q : ℕ}
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) (hw_cond : SatisfiesDiskWeightCond w)
    {f : ℂ → ℂ} (hf : MemPolyDirichletDisk p q w f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ → ℂ, IsPolyanalyticPoly q P ∧ MemPolyDirichletDisk p q w P ∧
      polyDirichletDiskNorm p w (P - f) < ε := by
  obtain ⟨hf_poly, hf_int⟩ := memPolyDirichletDisk_iff.mp hf
  obtain ⟨P, hP_poly, hP_lt⟩ := exists_polyanalyticPoly_weighted_approx_general hp
    (φ := fun _ => (1 : ℝ)) continuousOn_const (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun _ _ _ _ _ => le_rfl) hw_nonneg hw_int hw_cond.toPunctured hf_poly
    (by simpa only [one_mul] using hf_int) hε
  refine ⟨P, hP_poly, memPolyDirichletDisk_of_isPolyanalyticPoly hp hw_nonneg hw_int hP_poly, ?_⟩
  simpa only [polyDirichletDiskNorm_def, one_mul] using hP_lt

/-! ### Theorem 2.2: Weighted polyanalytic Besov space $\mathcal{B}^p_{q,w}$ -/

/-- Dilatation convergence $f_r \to f$ in $\mathcal{B}^p_{q,w}$ ($p \ge 2$) as $r \to 1^-$
under the punctured-disk weight condition `PuncturedDiskWeightCond`. -/
theorem tendsto_polyBesovDiskNorm_dilatation_of_punctured {p : ℝ} (hp : 2 ≤ p) {q : ℕ}
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) (hw_cond : PuncturedDiskWeightCond w)
    {f : ℂ → ℂ} (hf : MemPolyBesovDisk p q w f) :
    Tendsto (fun r => polyBesovDiskNorm p w (dilatation r f - f)) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨hf_poly, hf_int⟩ := memPolyBesovDisk_iff.mp hf
  obtain ⟨hφ_c, hφ_nn, hφ_le, hφ_mono⟩ := besovFactor_props hp
  have hlim := tendsto_weighted_polyNorm_dilatation_general (by linarith : 0 < p)
    hφ_c hφ_nn hφ_le hφ_mono hw_nonneg hw_int hw_cond hf_poly hf_int
  refine hlim.congr fun r => ?_
  rw [polyBesovDiskNorm_def]

/-- Dilatation convergence $f_r \to f$ in $\mathcal{B}^p_{q,w}$ ($p \ge 2$) as $r \to 1^-$
under Condition (2). -/
theorem tendsto_polyBesovDiskNorm_dilatation {p : ℝ} (hp : 2 ≤ p) {q : ℕ}
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) (hw_cond : SatisfiesDiskWeightCond w)
    {f : ℂ → ℂ} (hf : MemPolyBesovDisk p q w f) :
    Tendsto (fun r => polyBesovDiskNorm p w (dilatation r f - f)) (𝓝[<] 1) (𝓝 0) :=
  tendsto_polyBesovDiskNorm_dilatation_of_punctured hp hw_nonneg hw_int hw_cond.toPunctured hf

/-- Density of $q$-analytic polynomials in $\mathcal{B}^p_{q,w}$ ($p \ge 2$) under the
punctured-disk weight condition `PuncturedDiskWeightCond` (reused for radial-angular weights). -/
theorem polyanalytic_poly_dense_besovDisk_of_punctured {p : ℝ} (hp : 2 ≤ p) {q : ℕ}
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) (hw_cond : PuncturedDiskWeightCond w)
    {f : ℂ → ℂ} (hf : MemPolyBesovDisk p q w f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ → ℂ, IsPolyanalyticPoly q P ∧ MemPolyBesovDisk p q w P ∧
      polyBesovDiskNorm p w (P - f) < ε := by
  obtain ⟨hf_poly, hf_int⟩ := memPolyBesovDisk_iff.mp hf
  obtain ⟨hφ_c, hφ_nn, hφ_le, hφ_mono⟩ := besovFactor_props hp
  obtain ⟨P, hP_poly, hP_lt⟩ := exists_polyanalyticPoly_weighted_approx_general
    (by linarith : 0 < p) hφ_c hφ_nn hφ_le hφ_mono hw_nonneg hw_int hw_cond hf_poly hf_int hε
  refine ⟨P, hP_poly, memPolyBesovDisk_of_isPolyanalyticPoly hp hw_nonneg hw_int hP_poly, ?_⟩
  rw [polyBesovDiskNorm_def]
  exact hP_lt

/-- For $2 \le p < \infty$ and any nonnegative weight $w \in L^1(\mathbb{D})$ satisfying
Condition (2), the $q$-analytic polynomials are dense in the weighted polyanalytic Besov
space $\mathcal{B}^p_{q,w}$. -/
theorem theorem_2_2_polyanalytic_poly_dense_besovDisk {p : ℝ} (hp : 2 ≤ p) {q : ℕ}
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw_int : IntegrableOn w unitDisk volume) (hw_cond : SatisfiesDiskWeightCond w)
    {f : ℂ → ℂ} (hf : MemPolyBesovDisk p q w f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ → ℂ, IsPolyanalyticPoly q P ∧ MemPolyBesovDisk p q w P ∧
      polyBesovDiskNorm p w (P - f) < ε :=
  polyanalytic_poly_dense_besovDisk_of_punctured hp hw_nonneg hw_int hw_cond.toPunctured hf hε

end Papers.arxiv_2303_08688
