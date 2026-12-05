module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Y. Mohamed, A. Ahmedou, M. S. B. Elemine Vall,
"Stability analysis of SIR and SIRS models with non monotone incidence function and various
mortality rates", arXiv:2304.12864 (v1), https://arxiv.org/abs/2304.12864v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2304_12864/README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2304_12864.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Smoothness, Biological Simplex, and Well-Posedness for the Planar SIR Model

Regularity of the normalized planar SIR vector field, topological and convexity properties of the
biological simplex $D$ and its infective subdomain $D_+$, forward positive invariance, global
well-posedness on $[0, \infty)$, axis invariance, and closed-form disease-free trajectories for
Y. Mohamed, A. Ahmedou, and M. S. B. Elemine Vall, *Stability analysis of SIR and SIRS models
with non monotone incidence function and various mortality rates*, `arXiv:2304.12864v1`
(`Stability_Analysis_2023.tex`).

## Main declarations

* **Regularity**: `contDiff_sirPlanarField`, `locallyLipschitzOn_sirPlanarField`.
* **Simplex topology and convexity**: `sirPositiveDomain_subset_sirBiologicalDomain`,
  `interior_sirBiologicalDomain`, `interior_sirBiologicalDomain_subset_sirPositiveDomain`,
  `isClosed_sirBiologicalDomain`, `isCompact_sirBiologicalDomain`, `convex_sirBiologicalDomain`,
  `nonempty_sirBiologicalDomain`.
* **Positive invariance and global well-posedness**:
  `mem_sirBiologicalDomain_of_isLocalForwardODESol`, `isPositivelyInvariant_sirBiologicalDomain`,
  `exists_globalForwardODESol_sirBiologicalDomain`,
  `eqOn_Ici_of_isGlobalForwardODESol_sirPlanarField`,
  `pos_snd_of_isGlobalForwardODESol_sirPlanarField`, `isPositivelyInvariant_sirPositiveDomain`,
  `neg_snd_of_isGlobalForwardODESol_sirPlanarField`,
  `eq_zero_snd_of_isGlobalForwardODESol_sirPlanarField`.
* **Disease-free boundary trajectories**: `isGlobalForwardODESol_sirDiseaseFreeTrajectory`,
  `sirDiseaseFreeTrajectory_mem_sirBiologicalDomain`, `tendsto_sirDiseaseFreeTrajectory`.

## Source correspondence

* Source file: `Stability_Analysis_2023.tex` (`arXiv:2304.12864v1`).
* Section 2: Compact biological simplex $D = \{(S, I) \mid S \ge 0, I \ge 0, S + I \le 1\}$,
  positive invariance of $D$ and $D_+$, and global existence/uniqueness of solutions.
* Section 3: Invariance of the disease-free axis $\{I = 0\}$ and explicit solution
  $S(t) = 1 + (S_0 - 1) e^{-\mu_3 t}$ converging to $x_{\mathrm{DFE}} = (1, 0)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_12864

open Filter Matrix Metric ODE Set Topology
open scoped NNReal

/-! ### Smoothness and Local Lipschitz Regularity -/

/-- For $\alpha > 0$, the planar SIR vector field `sirPlanarField` is $C^\infty$
(`ContDiff ℝ ⊤`) on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_sirPlanarField {μ₂ μ₃ γ β α : ℝ} (hα : 0 < α) :
    ContDiff ℝ ⊤ (sirPlanarField μ₂ μ₃ γ β α) := by
  have heq : sirPlanarField μ₂ μ₃ γ β α = fun p : ℝ × ℝ ↦
      (μ₃ + (μ₂ - μ₃) * p.2 - μ₃ * p.1 - β * p.1 * p.2 / (1 + α * p.2 ^ 2),
       β * p.1 * p.2 / (1 + α * p.2 ^ 2) - (μ₂ + γ) * p.2) :=
    funext (sirPlanarField_def μ₂ μ₃ γ β α)
  rw [heq]
  have hden : ∀ p : ℝ × ℝ, 1 + α * p.2 ^ 2 ≠ 0 := fun p ↦
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg p.2))).ne'
  have hfrac : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ β * p.1 * p.2 / (1 + α * p.2 ^ 2)) :=
    ((contDiff_const.mul contDiff_fst).mul contDiff_snd).div
      (contDiff_const.add (contDiff_const.mul (contDiff_snd.pow 2))) hden
  exact (((contDiff_const.add (contDiff_const.mul contDiff_snd)).sub
    (contDiff_const.mul contDiff_fst)).sub hfrac).prodMk
    (hfrac.sub (contDiff_const.mul contDiff_snd))

/-- For $\alpha > 0$, `sirPlanarField` is locally Lipschitz on all of
$\mathbb{R} \times \mathbb{R}$. -/
theorem locallyLipschitzOn_sirPlanarField {μ₂ μ₃ γ β α : ℝ} (hα : 0 < α) :
    LocallyLipschitzOn univ (sirPlanarField μ₂ μ₃ γ β α) := fun p _ ↦
  let ⟨K, U, hU, hK⟩ :=
    ((contDiff_sirPlanarField (μ₂ := μ₂) (μ₃ := μ₃) (γ := γ) (β := β) hα).of_le
      le_top : ContDiff ℝ 1 _).contDiffAt (x := p) |>.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-! ### Topological and Convexity Properties of the Biological Simplex -/

/-- Inclusion $D_+ \subseteq D$. -/
theorem sirPositiveDomain_subset_sirBiologicalDomain :
    sirPositiveDomain ⊆ sirBiologicalDomain := fun _ hp ↦ (mem_sirPositiveDomain_iff.mp hp).1

/-- Topological interior of the biological simplex:
$\mathrm{int}(D) = \{(S, I) \in \mathbb{R}^2 \mid S > 0,\; I > 0,\; S + I < 1\}$. -/
theorem interior_sirBiologicalDomain :
    interior sirBiologicalDomain = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    let δ : ℝ := r / 4
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδ_lt : δ < r := by dsimp [δ]; linarith
    have hp1 : (p.1 - δ, p.2) ∈ sirBiologicalDomain := hball <| by
      rw [Metric.mem_ball, dist_eq_norm]; change max |p.1 - δ - p.1| |p.2 - p.2| < r
      simp [abs_of_pos hδ, hδ.le, hδ_lt]
    have hp2 : (p.1, p.2 - δ) ∈ sirBiologicalDomain := hball <| by
      rw [Metric.mem_ball, dist_eq_norm]; change max |p.1 - p.1| |p.2 - δ - p.2| < r
      simp [abs_of_pos hδ, hδ.le, hδ_lt]
    have hp3 : (p.1 + δ, p.2 + δ) ∈ sirBiologicalDomain := hball <| by
      rw [Metric.mem_ball, dist_eq_norm]; change max |p.1 + δ - p.1| |p.2 + δ - p.2| < r
      simp [abs_of_pos hδ, hδ_lt]
    exact ⟨by linarith [(mem_sirBiologicalDomain_iff.mp hp1).1],
      by linarith [(mem_sirBiologicalDomain_iff.mp hp2).2.1],
      by linarith [(mem_sirBiologicalDomain_iff.mp hp3).2.2]⟩
  · exact interior_maximal (fun _ ⟨h1, h2, h3⟩ ↦ mem_sirBiologicalDomain_iff.mpr ⟨h1.le, h2.le,
    h3.le⟩)
      ((isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)))

/-- Inclusion $\mathrm{int}(D) \subseteq D_+$. -/
theorem interior_sirBiologicalDomain_subset_sirPositiveDomain :
    interior sirBiologicalDomain ⊆ sirPositiveDomain := fun _ hp ↦ by
  have hp' := hp; rw [interior_sirBiologicalDomain] at hp'
  exact mem_sirPositiveDomain_iff.mpr ⟨interior_subset hp, hp'.2.1⟩

/-- The biological simplex $D$ is closed in $\mathbb{R} \times \mathbb{R}$. -/
theorem isClosed_sirBiologicalDomain : IsClosed sirBiologicalDomain := by
  rw [sirBiologicalDomain_def]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

/-- The biological simplex $D$ is compact in $\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_sirBiologicalDomain : IsCompact sirBiologicalDomain :=
  ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset isClosed_sirBiologicalDomain
    fun _ hp ↦ by
      obtain ⟨h1, h2, h3⟩ := mem_sirBiologicalDomain_iff.mp hp
      exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

/-- The biological simplex $D$ is convex in $\mathbb{R} \times \mathbb{R}$. -/
theorem convex_sirBiologicalDomain : Convex ℝ sirBiologicalDomain := by
  rintro p hp q hq a b ha hb hab
  obtain ⟨hp1, hp2, hp3⟩ := mem_sirBiologicalDomain_iff.mp hp
  obtain ⟨hq1, hq2, hq3⟩ := mem_sirBiologicalDomain_iff.mp hq
  simp only [mem_sirBiologicalDomain_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  exact ⟨by positivity, by positivity, by nlinarith⟩

/-- The biological simplex $D$ is nonempty. -/
theorem nonempty_sirBiologicalDomain : sirBiologicalDomain.Nonempty := ⟨(0, 0), by simp⟩

/-! ### Barrier Estimates, Positive Invariance, and Global Well-Posedness -/

private lemma hasDerivAt_min_zero_sq (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ min w 0 ^ 2) (2 * min z 0) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * min z 0) z := by
      simpa only [min_eq_left hz.le] using (hasDerivAt_pow 2 z).congr_deriv (by ring)
    exact hsq.congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds hz] with w hw; simp [min_eq_left hw.le]
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) habs0
    simp only [zero_add, min_self, zero_pow two_ne_zero, sub_zero, smul_eq_mul, norm_mul,
      norm_inv, norm_pow, Real.norm_eq_abs]
    rcases le_or_gt t 0 with ht | ht
    · rw [min_eq_left ht]
      rcases eq_or_ne t 0 with rfl | h0
      · simp
      · rw [sq, inv_mul_cancel_left₀ (abs_ne_zero.mpr h0)]
    · rw [min_eq_right ht.le, abs_zero, zero_pow two_ne_zero, mul_zero]
      exact abs_nonneg t
  · have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * min z 0) z := by
      simpa [min_eq_right hz.le] using hasDerivAt_const z (0 : ℝ)
    exact hzero.congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hz] with w hw; simp [min_eq_right hw.le]

private lemma hasDerivAt_max_zero_sq (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ max w 0 ^ 2) (2 * max z 0) z := by
  have hm_eq : ∀ w : ℝ, max w 0 = -min (-w) 0 := fun w ↦ by
    rcases le_total w 0 with hw | hw
    · rw [max_eq_right hw, min_eq_right (neg_nonneg.mpr hw), neg_zero]
    · rw [max_eq_left hw, min_eq_left (neg_nonpos.mpr hw), neg_neg]
  have heq : (fun w : ℝ ↦ max w 0 ^ 2) = (fun w : ℝ ↦ min (-w) 0 ^ 2) := by
    ext w; rw [hm_eq w, neg_sq]
  rw [heq]
  exact ((hasDerivAt_min_zero_sq (-z)).comp z (hasDerivAt_id' z).neg).congr_deriv
    (by rw [hm_eq z]; ring)

private lemma sirBarrier_deriv_bound {μ₂ μ₃ γ β α B s i : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hα : 0 < α)
    (hsB : |s| ≤ B) (hiB : |i| ≤ B) :
    let f := sirPlanarField μ₂ μ₃ γ β α (s, i)
    2 * min s 0 * f.1 + 2 * min i 0 * f.2 + 2 * max (s + i - 1) 0 * (f.1 + f.2) ≤
      (2 * μ₂ + 2 * μ₃ + 2 * γ + 2 * β * B) *
        (min s 0 ^ 2 + min i 0 ^ 2 + max (s + i - 1) 0 ^ 2) := by
  intro f
  have hB : 0 ≤ B := (abs_nonneg s).trans hsB
  let sn := min s 0; let ineg := min i 0; let w := s + i - 1; let wp := max w 0
  have hsn_le : sn ≤ 0 := min_le_right s 0
  have hwp_ge : 0 ≤ wp := le_max_right w 0
  have hden1 : 1 ≤ 1 + α * i ^ 2 := le_add_of_nonneg_right (mul_nonneg hα.le (sq_nonneg i))
  have hden_pos : 0 < 1 + α * i ^ 2 := by positivity
  have hfr_i : |β * i / (1 + α * i ^ 2)| ≤ β * B := by
    rw [abs_div, abs_mul, abs_of_nonneg hβ, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    exact (mul_le_mul_of_nonneg_left hiB hβ).trans
      ((mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hden1 (mul_nonneg hβ hB)))
  have hfr_s : β * s / (1 + α * i ^ 2) ≤ β * B := by
    rw [div_le_iff₀ hden_pos]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self s).trans hsB) hβ).trans
      ((mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hden1 (mul_nonneg hβ hB)))
  have ht1 : 2 * sn * f.1 ≤
      μ₃ * (sn ^ 2 + wp ^ 2) + μ₂ * (sn ^ 2 + ineg ^ 2) + 2 * β * B * sn ^ 2 := by
    rcases le_or_gt 0 s with hs0 | hs0
    · have hsn : sn = 0 := min_eq_right hs0
      rw [hsn, mul_zero, zero_mul]; positivity
    · have hsn : sn = s := min_eq_left hs0.le
      have hf1 : f.1 = -μ₃ * w + μ₂ * i - (β * i / (1 + α * i ^ 2)) * sn := by
        simp only [f, w, sirPlanarField_fst, hsn]; ring
      rw [hf1]
      have hw_le : (-2 * μ₃ * sn) * w ≤ (-2 * μ₃ * sn) * wp :=
        mul_le_mul_of_nonneg_left (le_max_left w 0) (by nlinarith)
      have hi_le : (2 * μ₂ * sn) * i ≤ (2 * μ₂ * sn) * ineg :=
        mul_le_mul_of_nonpos_left (min_le_left i 0) (by nlinarith)
      have hfr_sn : -2 * (β * i / (1 + α * i ^ 2)) * sn ^ 2 ≤ 2 * β * B * sn ^ 2 := by
        nlinarith [(abs_le.mp hfr_i).1, sq_nonneg sn]
      nlinarith [sq_nonneg (sn + wp), sq_nonneg (sn - ineg)]
  have ht2 : 2 * ineg * f.2 ≤ 2 * β * B * ineg ^ 2 := by
    rcases le_or_gt 0 i with hi0 | hi0
    · have hin : ineg = 0 := min_eq_right hi0
      rw [hin, mul_zero, zero_mul]; positivity
    · have hin : ineg = i := min_eq_left hi0.le
      have hf2 : f.2 = (β * s / (1 + α * i ^ 2) - (μ₂ + γ)) * i := by
        simp only [f, sirPlanarField_snd]; ring
      rw [hin, hf2]
      nlinarith [sq_nonneg i, hfr_s]
  have ht3 : 2 * wp * (f.1 + f.2) ≤ γ * (wp ^ 2 + ineg ^ 2) := by
    rcases le_or_gt w 0 with hw0 | hw0
    · have hwp : wp = 0 := max_eq_right hw0
      rw [hwp, mul_zero, zero_mul]; positivity
    · have hwp : wp = w := max_eq_left hw0.le
      have hfsum : f.1 + f.2 = -μ₃ * wp - γ * i := by
        rw [sirPlanarField_add_eq, hwp]; dsimp [w]; ring
      rw [hfsum]
      have hi_le : (-2 * γ * wp) * i ≤ (-2 * γ * wp) * ineg :=
        mul_le_mul_of_nonpos_left (min_le_left i 0) (by nlinarith)
      nlinarith [sq_nonneg wp, sq_nonneg (wp + ineg)]
  have hwp_β : 0 ≤ 2 * β * B * wp ^ 2 := by positivity
  change 2 * sn * f.1 + 2 * ineg * f.2 + 2 * wp * (f.1 + f.2) ≤
    (2 * μ₂ + 2 * μ₃ + 2 * γ + 2 * β * B) * (sn ^ 2 + ineg ^ 2 + wp ^ 2)
  nlinarith [sq_nonneg sn, sq_nonneg ineg, sq_nonneg wp]

/-- Local forward invariance of `sirBiologicalDomain`: for $\mu_2, \mu_3, \gamma, \beta \ge 0$
and $\alpha > 0$, every local forward solution starting in $D$ stays in $D$ on $[0, T]$. -/
theorem mem_sirBiologicalDomain_of_isLocalForwardODESol {μ₂ μ₃ γ β α : ℝ}
    {x₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hα : 0 < α)
    (hx : IsLocalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ T x)
    (hx₀ : x₀ ∈ sirBiologicalDomain) :
    ∀ t ∈ Icc 0 T, x t ∈ sirBiologicalDomain := by
  obtain ⟨hx₀1, hx₀2, hx₀3⟩ := mem_sirBiologicalDomain_iff.mp hx₀
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.continuousOn
  let B : ℝ := max M 0
  let E : ℝ → ℝ := fun t ↦
    min (x t).1 0 ^ 2 + min (x t).2 0 ^ 2 + max ((x t).1 + (x t).2 - 1) 0 ^ 2
  let C : ℝ := 2 * μ₂ + 2 * μ₃ + 2 * γ + 2 * β * B
  have hE_cont : ContinuousOn E (Icc 0 T) :=
    (show Continuous fun p : ℝ × ℝ ↦
        min p.1 0 ^ 2 + min p.2 0 ^ 2 + max (p.1 + p.2 - 1) 0 ^ 2 by fun_prop).comp_continuousOn
      hx.continuousOn
  have hE_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt E
      (2 * min (x t).1 0 * (sirPlanarField μ₂ μ₃ γ β α (x t)).1 +
        2 * min (x t).2 0 * (sirPlanarField μ₂ μ₃ γ β α (x t)).2 +
        2 * max ((x t).1 + (x t).2 - 1) 0 *
          ((sirPlanarField μ₂ μ₃ γ β α (x t)).1 + (sirPlanarField μ₂ μ₃ γ β α (x t)).2)) t := by
    intro t ht
    have hd := hx.hasDerivAt ht
    have hdS := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have hdI := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    exact (((hasDerivAt_min_zero_sq (x t).1).comp t hdS).add
      ((hasDerivAt_min_zero_sq (x t).2).comp t hdI)).add
      ((hasDerivAt_max_zero_sq ((x t).1 + (x t).2 - 1)).comp t ((hdS.add hdI).sub_const 1))
  have hE0 : E 0 = 0 := by
    dsimp [E]
    rw [hx.apply_zero, min_eq_right hx₀1, min_eq_right hx₀2,
      max_eq_right (by linarith)]
    ring
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := C) hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE0
    (fun t _ ↦ by dsimp [E]; positivity)
    (fun t ht ↦ by
      rw [(hE_deriv t ht).deriv]
      have hxt : ‖x t‖ ≤ B := (hM t (Ioo_subset_Icc_self ht)).trans (le_max_left M 0)
      exact sirBarrier_deriv_bound hμ₂ hμ₃ hγ hβ hα
        ((le_max_left _ _).trans hxt) ((le_max_right _ _).trans hxt))
  intro t ht
  have ht0 : E t = 0 := hE_zero ht
  dsimp [E] at ht0
  have hsq1 := sq_nonneg (min (x t).1 0)
  have hsq2 := sq_nonneg (min (x t).2 0)
  have hsq3 := sq_nonneg (max ((x t).1 + (x t).2 - 1) 0)
  have h1 : min (x t).1 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hsq1)
  have h2 : min (x t).2 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hsq2)
  have h3 : max ((x t).1 + (x t).2 - 1) 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) hsq3)
  exact mem_sirBiologicalDomain_iff.mpr ⟨by linarith [h1, min_le_left (x t).1 0],
    by linarith [h2, min_le_left (x t).2 0],
    by linarith [h3, le_max_left ((x t).1 + (x t).2 - 1) 0]⟩

/-- Positive invariance of the biological simplex $D$ under `sirPlanarField` for
$\mu_2, \mu_3, \gamma, \beta \ge 0$ and $\alpha > 0$. -/
theorem isPositivelyInvariant_sirBiologicalDomain {μ₂ μ₃ γ β α : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hα : 0 < α) :
    IsPositivelyInvariant (sirPlanarField μ₂ μ₃ γ β α) sirBiologicalDomain :=
  fun x hx hx0 t ht ↦
    mem_sirBiologicalDomain_of_isLocalForwardODESol (x := x) hμ₂ hμ₃ hγ hβ hα
      (hx.restrict_Icc ht) hx0 t ⟨ht, le_rfl⟩

/-- Global forward existence inside the compact biological simplex $D$: for
$\mu_2, \mu_3, \gamma, \beta \ge 0$, $\alpha > 0$, and $x_0 \in D$, there exists a global forward
solution of `sirPlanarField` starting at $x_0$ and remaining in $D$ for all $t \ge 0$. -/
theorem exists_globalForwardODESol_sirBiologicalDomain {μ₂ μ₃ γ β α : ℝ} {x₀ : ℝ × ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hα : 0 < α)
    (hx₀ : x₀ ∈ sirBiologicalDomain) :
    ∃ x : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ x ∧
      ∀ t ≥ 0, x t ∈ sirBiologicalDomain :=
  exists_globalForwardODESol_of_compact_trap isOpen_univ (locallyLipschitzOn_sirPlanarField hα)
    isCompact_sirBiologicalDomain (subset_univ _) hx₀ fun _ _ _ hy ↦
      mem_sirBiologicalDomain_of_isLocalForwardODESol hμ₂ hμ₃ hγ hβ hα hy hx₀

/-- Global forward uniqueness for `sirPlanarField` on $[0, \infty)$ when $\alpha > 0$. -/
theorem eqOn_Ici_of_isGlobalForwardODESol_sirPlanarField {μ₂ μ₃ γ β α : ℝ} {x₀ : ℝ × ℝ}
    {x y : ℝ → ℝ × ℝ} (hα : 0 < α)
    (hx : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ x)
    (hy : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ y) :
    EqOn x y (Ici 0) :=
  eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_sirPlanarField hα) hx hy

private lemma snd_eq_exp_mul_of_isGlobalForwardODESol_sirPlanarField {μ₂ μ₃ γ β α : ℝ}
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ} (hα : 0 < α)
    (hx : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ x) :
    ∃ g : ℝ → ℝ, ∀ t ≥ 0, (x t).2 = Real.exp (∫ u in (0 : ℝ)..t, g u) * x₀.2 := by
  let g : ℝ → ℝ := fun u ↦ β * (x u).1 / (1 + α * (x u).2 ^ 2) - (μ₂ + γ)
  have hS : ContinuousOn (fun u ↦ (x u).1) (Ici 0) :=
    continuous_fst.comp_continuousOn hx.continuousOn
  have hI : ContinuousOn (fun u ↦ (x u).2) (Ici 0) :=
    continuous_snd.comp_continuousOn hx.continuousOn
  have hg : ContinuousOn g (Ici 0) :=
    ((continuousOn_const.mul hS).div
      (continuousOn_const.add (continuousOn_const.mul (hI.pow 2))) fun u _ ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg (x u).2))).ne').sub
      continuousOn_const
  have hP : ∀ u ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ (x r).2) (g u • (x u).2) (Ici 0) u := fun u hu ↦ by
    refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
      (hx.hasDerivWithinAt hu)).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_snd', sirPlanarField_snd, g, smul_eq_mul]; ring
  refine ⟨g, fun t ht ↦ ?_⟩
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg hP
    self_mem_Ici ht
  rwa [smul_eq_mul, hx.apply_zero] at hsol

/-- Strict positivity preservation for $I(t)$: if $\alpha > 0$ and $x_0.2 > 0$, then $(x(t)).2 > 0$
for all $t \ge 0$ along any global forward solution of `sirPlanarField`. -/
theorem pos_snd_of_isGlobalForwardODESol_sirPlanarField {μ₂ μ₃ γ β α : ℝ} {x₀ : ℝ × ℝ}
    {x : ℝ → ℝ × ℝ} (hα : 0 < α)
    (hx : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ x) (hx₀ : 0 < x₀.2) :
    ∀ t ≥ 0, 0 < (x t).2 := by
  obtain ⟨g, hg⟩ := snd_eq_exp_mul_of_isGlobalForwardODESol_sirPlanarField hα hx
  exact fun t ht ↦ hg t ht ▸ mul_pos (Real.exp_pos _) hx₀

/-- Positive invariance of the infective domain $D_+ = \{(S, I) \in D \mid I > 0\}$ under
`sirPlanarField` for $\mu_2, \mu_3, \gamma, \beta \ge 0$ and $\alpha > 0$. -/
theorem isPositivelyInvariant_sirPositiveDomain {μ₂ μ₃ γ β α : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hα : 0 < α) :
    IsPositivelyInvariant (sirPlanarField μ₂ μ₃ γ β α) sirPositiveDomain :=
  fun x hx hx0 t ht ↦
    let ⟨hx0_1, hx0_2⟩ := mem_sirPositiveDomain_iff.mp hx0
    mem_sirPositiveDomain_iff.mpr
      ⟨isPositivelyInvariant_sirBiologicalDomain hμ₂ hμ₃ hγ hβ hα x hx hx0_1 t ht,
       pos_snd_of_isGlobalForwardODESol_sirPlanarField hα hx hx0_2 t ht⟩

/-- Strict negativity preservation for $I(t)$: if $\alpha > 0$ and $x_0.2 < 0$, then $(x(t)).2 < 0$
for all $t \ge 0$ along any global forward solution of `sirPlanarField`. -/
theorem neg_snd_of_isGlobalForwardODESol_sirPlanarField {μ₂ μ₃ γ β α : ℝ} {x₀ : ℝ × ℝ}
    {x : ℝ → ℝ × ℝ} (hα : 0 < α)
    (hx : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ x) (hx₀ : x₀.2 < 0) :
    ∀ t ≥ 0, (x t).2 < 0 := by
  obtain ⟨g, hg⟩ := snd_eq_exp_mul_of_isGlobalForwardODESol_sirPlanarField hα hx
  exact fun t ht ↦ hg t ht ▸ mul_neg_of_pos_of_neg (Real.exp_pos _) hx₀

/-- Invariance of the disease-free axis $\{I = 0\}$: if $\alpha > 0$ and $x_0.2 = 0$, then
$(x(t)).2 = 0$ for all $t \ge 0$ along any global forward solution of `sirPlanarField`. -/
theorem eq_zero_snd_of_isGlobalForwardODESol_sirPlanarField {μ₂ μ₃ γ β α : ℝ} {x₀ : ℝ × ℝ}
    {x : ℝ → ℝ × ℝ} (hα : 0 < α)
    (hx : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ x) (hx₀ : x₀.2 = 0) :
    ∀ t ≥ 0, (x t).2 = 0 := by
  obtain ⟨g, hg⟩ := snd_eq_exp_mul_of_isGlobalForwardODESol_sirPlanarField hα hx
  intro t ht; rw [hg t ht, hx₀, mul_zero]

/-! ### Explicit Disease-Free Boundary Trajectories -/

/-- `sirDiseaseFreeTrajectory μ₃ S₀` is a global forward solution of `sirPlanarField`
starting at $(S_0, 0)$. -/
theorem isGlobalForwardODESol_sirDiseaseFreeTrajectory (μ₂ μ₃ γ β α S₀ : ℝ) :
    IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ (S₀, 0)
      (sirDiseaseFreeTrajectory μ₃ S₀) := by
  refine ⟨sirDiseaseFreeTrajectory_zero μ₃ S₀, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-μ₃ * s)) (-μ₃ * Real.exp (-μ₃ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-μ₃)).exp
  have h1 := (hexp.const_mul (S₀ - 1)).const_add 1
  rw [show sirDiseaseFreeTrajectory μ₃ S₀ =
    fun s ↦ (1 + (S₀ - 1) * Real.exp (-μ₃ * s), 0) from funext (sirDiseaseFreeTrajectory_def μ₃ S₀)]
  refine ((h1.prodMk (hasDerivAt_const t (0 : ℝ))).congr_deriv ?_).hasDerivWithinAt
  rw [sirPlanarField_def]
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

/-- For $S_0 \in [0, 1]$ and $\mu_3 \ge 0$, `sirDiseaseFreeTrajectory μ₃ S₀` remains in the
biological simplex $D$ for all $t \ge 0$. -/
theorem sirDiseaseFreeTrajectory_mem_sirBiologicalDomain {μ₃ S₀ t : ℝ}
    (hS₀ : S₀ ∈ Icc 0 1) (hμ₃ : 0 ≤ μ₃) (ht : 0 ≤ t) :
    sirDiseaseFreeTrajectory μ₃ S₀ t ∈ sirBiologicalDomain := by
  rw [sirDiseaseFreeTrajectory_def, mem_sirBiologicalDomain_iff]
  have hexp_pos : 0 < Real.exp (-μ₃ * t) := Real.exp_pos _
  have hexp_le : Real.exp (-μ₃ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hconv : 1 + (S₀ - 1) * Real.exp (-μ₃ * t) =
      (1 - Real.exp (-μ₃ * t)) + S₀ * Real.exp (-μ₃ * t) := by ring
  exact ⟨by rw [hconv]; nlinarith [hS₀.1], le_rfl, by rw [add_zero, hconv]; nlinarith [hS₀.2]⟩

/-- For $\mu_3 > 0$, every disease-free boundary trajectory converges to $(1, 0)$ as
$t \to +\infty$. -/
theorem tendsto_sirDiseaseFreeTrajectory {μ₃ S₀ : ℝ} (hμ₃ : 0 < μ₃) :
    Tendsto (sirDiseaseFreeTrajectory μ₃ S₀) atTop (𝓝 (1, 0)) := by
  rw [show sirDiseaseFreeTrajectory μ₃ S₀ =
    fun t ↦ (1 + (S₀ - 1) * Real.exp (-μ₃ * t), 0) from funext (sirDiseaseFreeTrajectory_def μ₃ S₀)]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-μ₃ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ₃)
  have h1 : Tendsto (fun t : ℝ ↦ 1 + (S₀ - 1) * Real.exp (-μ₃ * t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hexp.const_mul (S₀ - 1))
  exact h1.prodMk_nhds tendsto_const_nhds

end Papers.arxiv_2304_12864

end
