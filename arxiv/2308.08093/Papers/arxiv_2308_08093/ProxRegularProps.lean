module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Emilio Vilches,
   "Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes",
   arXiv:2308.08093, https://arxiv.org/abs/2308.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08093.Defs
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularSet.Projection
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularSet.Hypomonotone
import PaperLib.Analysis.Variational.WeakStarCompactness
import TauCeti.Topology.Algebra.Module.WeakSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Proximal Subdifferentials and Uniform Prox-Regularity Characterizations

This module proves the first half of the Hilbert-space variational-analysis foundations from
Section 2 of Juan Guillermo Garrido and Emilio Vilches,
*"Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes"*
(`arXiv:2308.08093`):

- Formula (1): `N^P(S; x) ∩ closedBall 0 1 = ∂_P d_S(x)` for `x ∈ S`, and `∂_P d_S(x) ⊆ ∂ d_S(x)`.
- Equality `N(S; x) = N^P(S; x)` of the Clarke and proximal normal cones on uniformly
  prox-regular sets.
- Proposition 1: four-way characterization of uniform `ρ`-prox-regularity via Lipschitz projection
  on `γρ`-enlargements, hypomonotonicity of the truncated proximal normal cone, and the
  proximal subgradient inequality for `d_S`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2308_08093

open scoped ENNReal InnerProductSpace Pointwise
open Filter Metric Set Topology PaperLib

public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Formula (1): Proximal normal cone and proximal subdifferential of the distance function -/

/-- Formula (1): for any `x ∈ S`, the truncated proximal normal cone
`N^P(S; x) ∩ closedBall 0 1` equals the proximal subdifferential `∂_P d_S(x)`. -/
theorem proximalNormalCone_inter_ball_eq_proximalSubdiff_infDist
    {S : Set H} {x : H} (hx : x ∈ S) :
    Optimization.proximalNormalCone S x ∩ Metric.closedBall 0 1 =
      proximalSubdiff (fun y ↦ Metric.infDist y S) x := by
  ext ζ
  constructor
  · rintro ⟨hζN, hζB⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hζB
    rw [Optimization.mem_proximalNormalCone_iff] at hζN
    obtain ⟨-, σ, hσ_nn, hσ⟩ := hζN
    rw [mem_proximalSubdiff_iff]
    refine ⟨4 * σ, by positivity, 1, zero_lt_one, fun y _ ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem hx, zero_add]
    suffices h : ⟪ζ, y - x⟫_ℝ - 4 * σ * ‖y - x‖ ^ 2 ≤ Metric.infDist y S from h
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hd_le : Metric.infDist y S ≤ ‖y - x‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hx
    have hε_aux : ∀ δ : ℝ, 0 < δ → ⟪ζ, y - x⟫_ℝ ≤ Metric.infDist y S +
        4 * σ * ‖y - x‖ ^ 2 + δ + 4 * σ * δ * ‖y - x‖ + σ * δ ^ 2 := by
      intro δ hδ
      obtain ⟨w, hwS, hyw⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).mp
        (show Metric.infDist y S < Metric.infDist y S + δ by linarith)
      rw [dist_eq_norm] at hyw
      have hw_split : ⟪ζ, y - x⟫_ℝ = ⟪ζ, y - w⟫_ℝ + ⟪ζ, w - x⟫_ℝ := by
        rw [← inner_add_right]; congr 1; abel
      have hw1 : ⟪ζ, y - w⟫_ℝ ≤ ‖y - w‖ := by
        calc ⟪ζ, y - w⟫_ℝ ≤ ‖ζ‖ * ‖y - w‖ := real_inner_le_norm ζ (y - w)
          _ ≤ 1 * ‖y - w‖ := by gcongr
          _ = ‖y - w‖ := one_mul _
      have hw2 : ⟪ζ, w - x⟫_ℝ ≤ σ * ‖w - x‖ ^ 2 := hσ w hwS
      have hwx : ‖w - x‖ ≤ 2 * ‖y - x‖ + δ := by
        calc ‖w - x‖ = ‖(y - x) - (y - w)‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖y - w‖ := norm_sub_le _ _
          _ ≤ ‖y - x‖ + (Metric.infDist y S + δ) := by linarith
          _ ≤ 2 * ‖y - x‖ + δ := by linarith
      have hwx_sq : ‖w - x‖ ^ 2 ≤ (2 * ‖y - x‖ + δ) ^ 2 := by
        nlinarith [norm_nonneg (w - x), norm_nonneg (y - x)]
      nlinarith
    let C : ℝ := 1 + 4 * σ * ‖y - x‖ + σ
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := min 1 (ε / C)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hC_pos)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_leC : δ ≤ ε / C := min_le_right _ _
    have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
    have hbound := hε_aux δ hδ_pos
    have hCδ : δ + 4 * σ * δ * ‖y - x‖ + σ * δ ^ 2 ≤ C * δ := by
      dsimp only [C]; nlinarith
    have hCδ_le : C * δ ≤ ε := by
      calc C * δ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hδ_leC hC_pos.le
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    linarith
  · intro hζ
    rw [mem_proximalSubdiff_iff] at hζ
    obtain ⟨σ, hσ_nn, η, hη_pos, hη⟩ := hζ
    refine ⟨?_, ?_⟩
    · rw [Optimization.mem_proximalNormalCone_iff]
      refine ⟨hx, max σ (‖ζ‖ / η), le_max_of_le_left hσ_nn, fun y hyS ↦ ?_⟩
      by_cases hy : ‖y - x‖ < η
      · have hball : y ∈ Metric.ball x η := by rwa [Metric.mem_ball, dist_eq_norm]
        have hstep := hη y hball
        rw [Metric.infDist_zero_of_mem hx, Metric.infDist_zero_of_mem hyS, zero_add] at hstep
        have hle : σ * ‖y - x‖ ^ 2 ≤ max σ (‖ζ‖ / η) * ‖y - x‖ ^ 2 := by
          gcongr; exact le_max_left _ _
        linarith
      · push Not at hy
        have h1 : ⟪ζ, y - x⟫_ℝ ≤ ‖ζ‖ * ‖y - x‖ := real_inner_le_norm ζ (y - x)
        have h2 : ‖ζ‖ * ‖y - x‖ ≤ (‖ζ‖ / η) * ‖y - x‖ ^ 2 := by
          have hmul : ‖ζ‖ * ‖y - x‖ * η ≤ ‖ζ‖ * ‖y - x‖ ^ 2 := by
            nlinarith [mul_nonneg (norm_nonneg ζ) (norm_nonneg (y - x))]
          have hdiv := (le_div_iff₀ hη_pos).mpr hmul
          simpa [div_mul_eq_mul_div, mul_assoc] using hdiv
        have h3 : (‖ζ‖ / η) * ‖y - x‖ ^ 2 ≤ max σ (‖ζ‖ / η) * ‖y - x‖ ^ 2 := by
          gcongr; exact le_max_right _ _
        linarith
    · rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hζ0 : ‖ζ‖ = 0
      · linarith
      · have hζ_pos : 0 < ‖ζ‖ := lt_of_le_of_ne (norm_nonneg ζ) (Ne.symm hζ0)
        suffices hsq : ‖ζ‖ ^ 2 ≤ ‖ζ‖ by nlinarith
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let t : ℝ := min (η / (2 * ‖ζ‖)) (ε / ((σ + 1) * ‖ζ‖ ^ 2))
        have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
        have hy_ball : x + t • ζ ∈ Metric.ball x η := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          have ht_le : t ≤ η / (2 * ‖ζ‖) := min_le_left _ _
          have hmul : t * ‖ζ‖ ≤ η / 2 := by
            calc t * ‖ζ‖ ≤ (η / (2 * ‖ζ‖)) * ‖ζ‖ :=
                  mul_le_mul_of_nonneg_right ht_le hζ_pos.le
              _ = η / 2 := by field_simp [hζ_pos.ne']
          linarith
        have hstep := hη (x + t • ζ) hy_ball
        rw [Metric.infDist_zero_of_mem hx, zero_add, add_sub_cancel_left] at hstep
        have hd_le : Metric.infDist (x + t • ζ) S ≤ t * ‖ζ‖ := by
          calc Metric.infDist (x + t • ζ) S ≤ dist (x + t • ζ) x :=
                Metric.infDist_le_dist_of_mem hx
            _ = ‖t • ζ‖ := by rw [dist_eq_norm, add_sub_cancel_left]
            _ = t * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hinner : ⟪ζ, t • ζ⟫_ℝ = t * ‖ζ‖ ^ 2 := by
          rw [inner_smul_right, real_inner_self_eq_norm_sq]
        have hnorm : ‖t • ζ‖ ^ 2 = t ^ 2 * ‖ζ‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
        have hineq : t * ‖ζ‖ ^ 2 - σ * (t ^ 2 * ‖ζ‖ ^ 2) ≤ t * ‖ζ‖ := by
          rw [hinner, hnorm] at hstep; linarith
        have hdiv : ‖ζ‖ ^ 2 - σ * t * ‖ζ‖ ^ 2 ≤ ‖ζ‖ := by
          have : t * (‖ζ‖ ^ 2 - σ * t * ‖ζ‖ ^ 2) ≤ t * ‖ζ‖ := by linarith
          exact le_of_mul_le_mul_left this ht_pos
        have ht_le2 : t ≤ ε / ((σ + 1) * ‖ζ‖ ^ 2) := min_le_right _ _
        have hσt : σ * t * ‖ζ‖ ^ 2 ≤ ε := by
          calc σ * t * ‖ζ‖ ^ 2 ≤ (σ + 1) * t * ‖ζ‖ ^ 2 := by nlinarith
            _ = t * ((σ + 1) * ‖ζ‖ ^ 2) := by ring
            _ ≤ (ε / ((σ + 1) * ‖ζ‖ ^ 2)) * ((σ + 1) * ‖ζ‖ ^ 2) := by gcongr
            _ = ε := div_mul_cancel₀ ε (by positivity)
        linarith

/-- For every `x ∈ S`, the proximal subdifferential `∂_P d_S(x)` is contained in the Clarke
subdifferential `∂ d_S(x)`. -/
theorem proximalSubdiff_infDist_subset_clarkeGradSubdiff {S : Set H} {x : H} (hx : x ∈ S) :
    proximalSubdiff (fun y ↦ Metric.infDist y S) x ⊆
      VariationalAnalysis.clarkeGradSubdiff (fun y ↦ Metric.infDist y S) x := by
  rw [← proximalNormalCone_inter_ball_eq_proximalSubdiff_infDist hx]
  intro v ⟨hvN, hvB⟩
  exact innerFrechetNormalCone_inter_ball_subset_clarkeGradSubdiff_infDist hx
    ⟨Optimization.proximalNormalCone_subset_innerFrechetNormalCone S x hvN, hvB⟩

/-! ### Equality of Clarke and proximal normal cones for uniformly prox-regular sets -/

private lemma isClosed_proximalNormalCone_of_isUniformlyProxRegular
    {S : Set H} {ρ : ℝ≥0∞} (hS : Optimization.IsUniformlyProxRegular S ρ) {x : H} (hx : x ∈ S) :
    IsClosed (Optimization.proximalNormalCone S x) := by
  have heq : Optimization.proximalNormalCone S x =
      ⋂ y ∈ S, {v : H | ⟪v, y - x⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖v‖ / 2) * ‖y - x‖ ^ 2} := by
    ext v
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hv y hy
      exact hS.inner_le hx hv hy
    · intro h
      rw [Optimization.mem_proximalNormalCone_iff]
      exact ⟨hx, (ρ⁻¹).toReal * ‖v‖ / 2, by positivity, h⟩
  rw [heq]
  refine isClosed_biInter fun y _ ↦ isClosed_le ?_ ?_
  · exact continuous_id.inner continuous_const
  · exact ((continuous_const.mul continuous_norm).div_const 2).mul continuous_const

private lemma polarCone_proximalNormalCone_subset_clarkeTangentCone
    [CompleteSpace H] {S : Set H} {ρ : ℝ≥0∞}
    (hS : Optimization.IsUniformlyProxRegular S ρ) (hρ : 0 < ρ) {x : H} (hx : x ∈ S) :
    Metric.polarCone (Optimization.proximalNormalCone S x) ⊆
      VariationalAnalysis.clarkeTangentCone S x := by
  intro h hh
  rw [Metric.mem_polarCone_iff] at hh
  rw [VariationalAnalysis.mem_clarkeTangentCone_iff]
  refine ⟨hx, fun ε hε ↦ ?_⟩
  by_contra hnot
  let rρ : ℝ := if ρ = ⊤ then 1 else ρ.toReal
  have hrρ_pos : 0 < rρ := by
    dsimp only [rρ]
    split_ifs with htop
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hρ.ne' htop
  have hofReal_lt : ∀ a : ℝ, a < rρ → ENNReal.ofReal a < ρ := by
    intro a ha
    by_cases ha0 : 0 ≤ a
    · dsimp only [rρ] at ha
      split_ifs at ha with htop
      · subst htop; exact ENNReal.ofReal_lt_top
      · exact (ENNReal.ofReal_lt_iff_lt_toReal ha0 htop).mpr ha
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge ha0)]; exact hρ
  have hex : ∀ n : ℕ, ∃ y ∈ S, dist y x < 1 / ((n : ℝ) + 1) ∧
      ∃ t : ℝ, 0 < t ∧ t < min (1 / ((n : ℝ) + 1)) (rρ / (2 * (‖h‖ + 1))) ∧
        ∀ w : H, y + t • w ∈ S → ε ≤ ‖w - h‖ := by
    intro n
    have hδ₁ : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hδ₂ : 0 < min (1 / ((n : ℝ) + 1)) (rρ / (2 * (‖h‖ + 1))) :=
      lt_min hδ₁ (by positivity)
    have hmem : (S ∩ Metric.ball x (1 / ((n : ℝ) + 1))) ×ˢ
        Set.Ioo (0 : ℝ) (min (1 / ((n : ℝ) + 1)) (rρ / (2 * (‖h‖ + 1)))) ∈
          𝓝[S] x ×ˢ 𝓝[>] (0 : ℝ) :=
      Filter.prod_mem_prod (inter_mem_nhdsWithin S (Metric.ball_mem_nhds x hδ₁))
        (Ioo_mem_nhdsGT hδ₂)
    by_contra hall
    push Not at hall
    refine hnot (Filter.mem_of_superset hmem ?_)
    rintro ⟨y, t⟩ ⟨⟨hyS, hyb⟩, ht0, ht1⟩
    obtain ⟨w, hwS, hwh⟩ := hall y hyS hyb t ht0 ht1
    exact ⟨w, hwh, hwS⟩
  choose y hyS hyx t ht_pos ht_lt hno using hex
  have hy_lim : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [(Metric.tendsto_atTop.mp h1) δ hδ |> fun ⟨N, hN⟩ ↦
      eventually_atTop.mpr ⟨N, fun n hn ↦ hN n hn⟩] with n hn
    have hpos : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at hn
    exact (hyx n).trans hn
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (ht_pos n).le)
      (fun n ↦ (ht_lt n).le.trans (min_le_left _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hinf_le : ∀ n, Metric.infDist (y n + t n • h) S ≤ t n * ‖h‖ := fun n ↦ by
    calc Metric.infDist (y n + t n • h) S ≤ dist (y n + t n • h) (y n) :=
          Metric.infDist_le_dist_of_mem (hyS n)
      _ = ‖t n • h‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ = t n * ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg (ht_pos n).le]
  have hinf_lt_ρ : ∀ n, ENNReal.ofReal (Metric.infDist (y n + t n • h) S) < ρ := fun n ↦ by
    have hlt_r : t n * ‖h‖ < rρ := by
      have ht2 : t n < rρ / (2 * (‖h‖ + 1)) := lt_of_lt_of_le (ht_lt n) (min_le_right _ _)
      have h1 : t n * (‖h‖ + 1) < rρ / 2 := by
        calc t n * (‖h‖ + 1) < (rρ / (2 * (‖h‖ + 1))) * (‖h‖ + 1) :=
              mul_lt_mul_of_pos_right ht2 (by positivity)
          _ = rρ / 2 := by field_simp [show (‖h‖ + 1) ≠ 0 by positivity]
      nlinarith [ht_pos n]
    exact hofReal_lt _ (lt_of_le_of_lt (hinf_le n) hlt_r)
  have hunp : ∀ n, y n + t n • h ∈ Metric.unpSet S := fun n ↦
    hS.mem_unpSet_of_infDist_lt ⟨x, hx⟩ (hinf_lt_ρ n)
  let p : ℕ → H := fun n ↦ Metric.nearestPointProj S (y n + t n • h)
  let w : ℕ → H := fun n ↦ (t n)⁻¹ • (p n - y n)
  let v : ℕ → H := fun n ↦ h - w n
  have hpS : ∀ n, p n ∈ S := fun n ↦ Metric.nearestPointProj_mem_of_mem_unpSet (hunp n)
  have hyw : ∀ n, y n + t n • w n = p n := by
    intro n
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ (ht_pos n).ne', one_smul, add_sub_cancel]
  have hv_ge : ∀ n, ε ≤ ‖v n‖ := by
    intro n
    have hle := hno n (w n) (by rw [hyw n]; exact hpS n)
    rwa [norm_sub_rev] at hle
  have hv_eq : ∀ n, v n = (t n)⁻¹ • (y n + t n • h - p n) := by
    intro n
    dsimp only [v, w]
    have htn : (t n)⁻¹ * t n = 1 := inv_mul_cancel₀ (ht_pos n).ne'
    calc h - (t n)⁻¹ • (p n - y n)
        = ((t n)⁻¹ * t n) • h - (t n)⁻¹ • (p n - y n) := by rw [htn, one_smul]
      _ = (t n)⁻¹ • (t n • h) - (t n)⁻¹ • (p n - y n) := by rw [mul_smul]
      _ = (t n)⁻¹ • (t n • h - (p n - y n)) := by rw [← smul_sub]
      _ = (t n)⁻¹ • (y n + t n • h - p n) := by congr 1; abel
  have hv_le : ∀ n, ‖v n‖ ≤ ‖h‖ := by
    intro n
    rw [hv_eq n, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
    have hdist : ‖y n + t n • h - p n‖ = Metric.infDist (y n + t n • h) S := by
      rw [← dist_eq_norm]
      have hu := Metric.mem_unpSet_iff.mp (hunp n)
      rw [Metric.hasUniqueNearestPoint_iff] at hu
      exact Metric.dist_nearestPointProj hu.exists
    rw [hdist]
    calc (t n)⁻¹ * Metric.infDist (y n + t n • h) S
        ≤ (t n)⁻¹ * (t n * ‖h‖) :=
          mul_le_mul_of_nonneg_left (hinf_le n) (inv_nonneg.mpr (ht_pos n).le)
      _ = ‖h‖ := by field_simp [(ht_pos n).ne']
  have hw_le : ∀ n, ‖w n‖ ≤ 2 * ‖h‖ := by
    intro n
    have h1 : w n = h - v n := by dsimp only [v]; abel
    rw [h1]
    calc ‖h - v n‖ ≤ ‖h‖ + ‖v n‖ := norm_sub_le h (v n)
      _ ≤ 2 * ‖h‖ := by linarith [hv_le n]
  have hp_lim : Tendsto p atTop (𝓝 x) := by
    have hpy : Tendsto (fun n ↦ p n - y n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using ht_lim.mul_const (2 * ‖h‖))
      have hpeq : p n - y n = t n • w n := by
        rw [← hyw n, add_sub_cancel_left]
      rw [hpeq, norm_smul, Real.norm_of_nonneg (ht_pos n).le]
      exact mul_le_mul_of_nonneg_left (hw_le n) (ht_pos n).le
    simpa [sub_add_cancel] using hpy.add hy_lim
  have hv_mem : ∀ n, v n ∈ Optimization.proximalNormalCone S (p n) := fun n ↦ by
    rw [hv_eq n]
    exact Optimization.smul_mem_proximalNormalCone (inv_nonneg.mpr (ht_pos n).le)
      (hS.sub_nearestPointProj_mem_proximalNormalCone ⟨x, hx⟩ (hinf_lt_ρ n))
  have hv_inner : ∀ n, ∀ z ∈ S,
      ⟪v n, z - p n⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖h‖ / 2) * ‖z - p n‖ ^ 2 := by
    intro n z hzS
    have h1 := hS.inner_le (hpS n) (hv_mem n) hzS
    have h2 : (ρ⁻¹).toReal * ‖v n‖ / 2 ≤ (ρ⁻¹).toReal * ‖h‖ / 2 := by
      gcongr; exact hv_le n
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  have hv_sq : ∀ n, ε ^ 2 ≤
      ⟪v n, h⟫_ℝ + ((ρ⁻¹).toReal * ‖h‖ / 2) * (4 * ‖h‖ ^ 2) * t n := by
    intro n
    have hy_step := hv_inner n (y n) (hyS n)
    have hyp : y n - p n = -(t n • w n) := by
      rw [← hyw n]; abel
    rw [hyp, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (ht_pos n).le, mul_pow] at hy_step
    have hneg_w : -⟪v n, w n⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖h‖ / 2) * (4 * ‖h‖ ^ 2) * t n := by
      have hdiv : -⟪v n, w n⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖h‖ / 2) * t n * ‖w n‖ ^ 2 := by
        have hmul : t n * (-⟪v n, w n⟫_ℝ) ≤
            t n * (((ρ⁻¹).toReal * ‖h‖ / 2) * t n * ‖w n‖ ^ 2) := by
          linarith
        exact le_of_mul_le_mul_left hmul (ht_pos n)
      have hw_sq : ‖w n‖ ^ 2 ≤ 4 * ‖h‖ ^ 2 := by
        nlinarith [hw_le n, norm_nonneg (w n), norm_nonneg h]
      have hcoeff : 0 ≤ ((ρ⁻¹).toReal * ‖h‖ / 2) * t n :=
        mul_nonneg (by positivity) (ht_pos n).le
      calc -⟪v n, w n⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖h‖ / 2) * t n * ‖w n‖ ^ 2 := hdiv
        _ ≤ ((ρ⁻¹).toReal * ‖h‖ / 2) * t n * (4 * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hw_sq hcoeff
        _ = ((ρ⁻¹).toReal * ‖h‖ / 2) * (4 * ‖h‖ ^ 2) * t n := by ring
    have hv_norm_sq : ‖v n‖ ^ 2 = ⟪v n, h⟫_ℝ - ⟪v n, w n⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rhs; dsimp only [v]
      rw [inner_sub_right]
    have hε_sq : ε ^ 2 ≤ ‖v n‖ ^ 2 := by nlinarith [hv_ge n]
    linarith
  obtain ⟨v₀, -, φ, hφ_mono, hφ_lim⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hv_le
  have hweak_inner : ∀ u : H,
      Tendsto (fun k ↦ ⟪v (φ k), u⟫_ℝ) atTop (𝓝 ⟪v₀, u⟫_ℝ) := by
    intro u
    have hev := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ_lim (innerSL ℝ u)
    simpa [innerSL_apply_apply, real_inner_comm] using hev
  have hv₀_mem : v₀ ∈ Optimization.proximalNormalCone S x := by
    rw [Optimization.mem_proximalNormalCone_iff]
    refine ⟨hx, (ρ⁻¹).toReal * ‖h‖ / 2, by positivity, fun z hzS ↦ ?_⟩
    have hp_sub : Tendsto (fun k ↦ p (φ k)) atTop (𝓝 x) := hp_lim.comp hφ_mono.tendsto_atTop
    have herr : Tendsto (fun k ↦ ⟪v (φ k), x - p (φ k)⟫_ℝ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by
          have hsub : Tendsto (fun k ↦ ‖x - p (φ k)‖) atTop (𝓝 0) := by
            have := ((tendsto_const_nhds (x := x)).sub hp_sub).norm
            simpa using this
          simpa using hsub.const_mul ‖h‖)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hv_le (φ k)) (norm_nonneg _))
    have hlhs : Tendsto (fun k ↦ ⟪v (φ k), z - p (φ k)⟫_ℝ) atTop (𝓝 ⟪v₀, z - x⟫_ℝ) := by
      have hsum := (hweak_inner (z - x)).add herr
      rw [add_zero] at hsum
      refine hsum.congr fun k ↦ ?_
      rw [← inner_add_right]
      congr 1; abel
    have hrhs : Tendsto (fun k ↦ ((ρ⁻¹).toReal * ‖h‖ / 2) * ‖z - p (φ k)‖ ^ 2) atTop
        (𝓝 (((ρ⁻¹).toReal * ‖h‖ / 2) * ‖z - x‖ ^ 2)) :=
      (((tendsto_const_nhds.sub hp_sub).norm).pow 2).const_mul _
    exact le_of_tendsto_of_tendsto' hlhs hrhs fun k ↦ hv_inner (φ k) z hzS
  have hvh_le : ⟪v₀, h⟫_ℝ ≤ 0 := by
    rw [real_inner_comm]; exact hh v₀ hv₀_mem
  have hrhs_lim : Tendsto (fun k ↦
      ⟪v (φ k), h⟫_ℝ + ((ρ⁻¹).toReal * ‖h‖ / 2) * (4 * ‖h‖ ^ 2) * t (φ k)) atTop
      (𝓝 ⟪v₀, h⟫_ℝ) := by
    have ht_sub : Tendsto (fun k ↦ t (φ k)) atTop (𝓝 0) := ht_lim.comp hφ_mono.tendsto_atTop
    have hmul : Tendsto (fun k ↦ ((ρ⁻¹).toReal * ‖h‖ / 2) * (4 * ‖h‖ ^ 2) * t (φ k)) atTop
        (𝓝 0) := by simpa using ht_sub.const_mul (((ρ⁻¹).toReal * ‖h‖ / 2) * (4 * ‖h‖ ^ 2))
    simpa using (hweak_inner h).add hmul
  have hcontra : ε ^ 2 ≤ ⟪v₀, h⟫_ℝ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs_lim fun k ↦ hv_sq (φ k)
  nlinarith

/-- For a uniformly `ρ`-prox-regular set `S` (`ρ > 0`) in a Hilbert space `H` and any `x ∈ S`,
the Clarke normal cone `N(S; x)` coincides with the proximal normal cone `N^P(S; x)`. -/
theorem clarkeNormalCone_eq_proximalNormalCone_of_isUniformlyProxRegular
    [CompleteSpace H] {S : Set H} {ρ : ℝ≥0∞}
    (hS : Optimization.IsUniformlyProxRegular S ρ) (hρ : 0 < ρ) {x : H} (hx : x ∈ S) :
    VariationalAnalysis.clarkeNormalCone S x = Optimization.proximalNormalCone S x := by
  apply Set.Subset.antisymm
  · rw [VariationalAnalysis.clarkeNormalCone_of_mem hx]
    have hsub : Metric.polarCone (VariationalAnalysis.clarkeTangentCone S x) ⊆
        Metric.polarCone (Metric.polarCone (Optimization.proximalNormalCone S x)) :=
      Metric.polarCone_antitone
        (polarCone_proximalNormalCone_subset_clarkeTangentCone hS hρ hx)
    have hpolar_eq : ∀ K : Set H, Metric.polarCone K = Optimization.polarCone K := by
      intro K; ext v
      rw [Metric.mem_polarCone_iff, Optimization.polarCone_def, Set.mem_ofPred_eq]
    simp only [hpolar_eq] at hsub ⊢
    have hbipolar : Optimization.polarCone (Optimization.polarCone
        (Optimization.proximalNormalCone S x)) = Optimization.proximalNormalCone S x :=
      Optimization.polarCone_polarCone ⟨0, Optimization.zero_mem_proximalNormalCone hx⟩
        (isClosed_proximalNormalCone_of_isUniformlyProxRegular hS hx)
        (Optimization.convex_proximalNormalCone S x)
        (fun c hc _ hv ↦ Optimization.smul_mem_proximalNormalCone hc hv)
    rwa [hbipolar] at hsub
  · intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      rw [VariationalAnalysis.mem_clarkeNormalCone_iff]
      exact ⟨hx, Metric.zero_mem_polarCone _⟩
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : H := ‖v‖⁻¹ • v
      have huN : u ∈ Optimization.proximalNormalCone S x :=
        Optimization.smul_mem_proximalNormalCone (inv_nonneg.mpr hnorm_pos.le) hv
      have huB : u ∈ Metric.closedBall (0 : H) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
      have huC : u ∈ VariationalAnalysis.clarkeNormalCone S x :=
        (clarkeGradSubdiff_infDist_subset_clarkeNormalCone_inter_ball hx
          (innerFrechetNormalCone_inter_ball_subset_clarkeGradSubdiff_infDist hx
            ⟨Optimization.proximalNormalCone_subset_innerFrechetNormalCone S x huN, huB⟩)).1
      rw [VariationalAnalysis.clarkeNormalCone_of_mem hx] at huC ⊢
      have hv_eq : v = ‖v‖ • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      rw [hv_eq]
      exact Metric.smul_mem_polarCone hnorm_pos.le huC

/-! ### Proposition 1: Four-way characterization of uniform prox-regularity -/

omit [InnerProductSpace ℝ H] in
private lemma infDist_lt_of_mem_enlargementScale {S : Set H} {ρ : ℝ≥0∞} {γ : ℝ}
    {u : H} (hu : u ∈ enlargementScale S ρ γ) :
    S.Nonempty ∧ ENNReal.ofReal (Metric.infDist u S) < ENNReal.ofReal γ * ρ := by
  rw [mem_enlargementScale_iff] at hu
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Metric.infEDist_empty] at hu
    exact not_top_lt hu
  have hne_top : Metric.infEDist u S ≠ ⊤ :=
    Metric.infEDist_ne_top hne
  refine ⟨hne, ?_⟩
  rw [Metric.infDist, ENNReal.ofReal_toReal hne_top]
  exact hu

private lemma norm_nearestPointProj_sub_le_enlargementScale
    [CompleteSpace H] {S : Set H} {ρ : ℝ≥0∞}
    (hS : Optimization.IsUniformlyProxRegular S ρ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {u₁ u₂ : H} (hu₁ : u₁ ∈ enlargementScale S ρ γ) (hu₂ : u₂ ∈ enlargementScale S ρ γ) :
    ‖Metric.nearestPointProj S u₁ - Metric.nearestPointProj S u₂‖ ≤
      (1 - γ)⁻¹ * ‖u₁ - u₂‖ := by
  obtain ⟨hne, hu₁_lt⟩ := infDist_lt_of_mem_enlargementScale hu₁
  obtain ⟨-, hu₂_lt⟩ := infDist_lt_of_mem_enlargementScale hu₂
  let θ := max (Metric.infDist u₁ S) (Metric.infDist u₂ S)
  have hle_ρ : ENNReal.ofReal γ * ρ ≤ ρ := by
    calc ENNReal.ofReal γ * ρ ≤ 1 * ρ := by gcongr; exact ENNReal.ofReal_le_one.mpr hγ1.le
      _ = ρ := one_mul ρ
  have hθ_lt_γρ : ENNReal.ofReal θ < ENNReal.ofReal γ * ρ := by
    dsimp only [θ]
    rcases le_total (Metric.infDist u₁ S) (Metric.infDist u₂ S) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hθ_lt : ENNReal.ofReal θ < ρ := lt_of_lt_of_le hθ_lt_γρ hle_ρ
  have hlip := hS.norm_nearestPointProj_sub_le hne hθ_lt
    (le_max_left (Metric.infDist u₁ S) (Metric.infDist u₂ S))
    (le_max_right (Metric.infDist u₁ S) (Metric.infDist u₂ S))
  have hθ_le : (ρ⁻¹).toReal * θ ≤ γ := by
    by_cases htop : ρ = ⊤
    · subst htop; simp [hγ0.le]
    · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hS.pos.ne' htop
      have hθ_lt_real : θ < γ * ρ.toReal := by
        rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hγ0.le] at hθ_lt_γρ
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hγ0 hρ_pos)).mp hθ_lt_γρ
      rw [ENNReal.toReal_inv]
      have : ρ.toReal⁻¹ * θ < ρ.toReal⁻¹ * (γ * ρ.toReal) :=
        mul_lt_mul_of_pos_left hθ_lt_real (inv_pos.mpr hρ_pos)
      have hcancel : ρ.toReal⁻¹ * (γ * ρ.toReal) = γ := by field_simp [hρ_pos.ne']
      linarith
  have hinv : (1 - (ρ⁻¹).toReal * θ)⁻¹ ≤ (1 - γ)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  exact hlip.trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))

private lemma hasFDerivAt_infDist_of_isUniformlyProxRegular
    [CompleteSpace H] {S : Set H} {ρ : ℝ≥0∞}
    (hS : Optimization.IsUniformlyProxRegular S ρ) (hne : S.Nonempty)
    {w : H} (hw_lt : ENNReal.ofReal (Metric.infDist w S) < ρ) (hw_notMem : w ∉ S) :
    HasFDerivAt (fun y ↦ Metric.infDist y S)
      (innerSL ℝ ((Metric.infDist w S)⁻¹ • (w - Metric.nearestPointProj S w))) w := by
  have hd_pos : 0 < Metric.infDist w S := by
    have h0 : Metric.infDist w S ≠ 0 := fun heq ↦
      hw_notMem ((hS.isClosed.mem_iff_infDist_zero hne).mpr heq)
    exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm h0)
  have hsq : HasFDerivAt (fun y ↦ Metric.infDist y S ^ 2)
      ((2 : ℝ) • innerSL ℝ (w - Metric.nearestPointProj S w)) w :=
    hS.hasFDerivAt_infDist_sq hne hw_lt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (Metric.infDist w S ^ 2)))
      (Metric.infDist w S ^ 2) :=
    Real.hasDerivAt_sqrt (sq_pos_of_pos hd_pos).ne'
  have hcomp := hsqrt.comp_hasFDerivAt w hsq
  have hfun : (Real.sqrt ∘ fun y ↦ Metric.infDist y S ^ 2) = fun y ↦ Metric.infDist y S := by
    ext y; simp [Real.sqrt_sq Metric.infDist_nonneg]
  rw [hfun, Real.sqrt_sq hd_pos.le] at hcomp
  convert hcomp using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    inner_smul_left, RCLike.conj_to_real]
  field_simp [hd_pos.ne']

private lemma eq_of_mem_proximalSubdiff_of_hasFDerivAt
    {f : H → ℝ} {x g ξ : H}
    (hf : HasFDerivAt f (innerSL ℝ g) x) (hξ : ξ ∈ proximalSubdiff f x) :
    ξ = g := by
  rw [mem_proximalSubdiff_iff] at hξ
  obtain ⟨σ, hσ_nn, η, hη_pos, hη⟩ := hξ
  have hle : ∀ u : H, ⟪ξ - g, u⟫_ℝ ≤ 0 := by
    intro u
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hsmall := hf.isLittleO.bound (show 0 < ε / (2 * ‖u‖) by positivity)
      rw [Metric.eventually_nhds_iff] at hsmall
      obtain ⟨δ, hδ_pos, hδ⟩ := hsmall
      let t : ℝ := min (min (η / (2 * ‖u‖)) (δ / (2 * ‖u‖)))
        (ε / (2 * (σ + 1) * ‖u‖ ^ 2))
      have ht_pos : 0 < t :=
        lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have htu_η : t * ‖u‖ < η := by
        have ht1 : t ≤ η / (2 * ‖u‖) := (min_le_left _ _).trans (min_le_left _ _)
        calc t * ‖u‖ ≤ (η / (2 * ‖u‖)) * ‖u‖ := mul_le_mul_of_nonneg_right ht1 hu_pos.le
          _ = η / 2 := by field_simp [hu_pos.ne']
          _ < η := by linarith
      have htu_δ : t * ‖u‖ < δ := by
        have ht2 : t ≤ δ / (2 * ‖u‖) := (min_le_left _ _).trans (min_le_right _ _)
        calc t * ‖u‖ ≤ (δ / (2 * ‖u‖)) * ‖u‖ := mul_le_mul_of_nonneg_right ht2 hu_pos.le
          _ = δ / 2 := by field_simp [hu_pos.ne']
          _ < δ := by linarith
      have hy_ball : x + t • u ∈ Metric.ball x η := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        exact htu_η
      have hprox := hη (x + t • u) hy_ball
      rw [add_sub_cancel_left, inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow] at hprox
      have hdist : dist (x + t • u) x < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact htu_δ
      have hdiff := hδ hdist
      simp only [add_sub_cancel_left, innerSL_apply_apply, inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le, Real.norm_eq_abs] at hdiff
      have hupper : f (x + t • u) - f x - t * ⟪g, u⟫_ℝ ≤ (ε / (2 * ‖u‖)) * (t * ‖u‖) :=
        (le_abs_self _).trans hdiff
      have hsimp : (ε / (2 * ‖u‖)) * (t * ‖u‖) = t * (ε / 2) := by
        field_simp [hu_pos.ne']
      rw [hsimp] at hupper
      have hmul : t * ⟪ξ - g, u⟫_ℝ ≤ t * (σ * t * ‖u‖ ^ 2 + ε / 2) := by
        rw [inner_sub_left]; linarith
      have hdiv := le_of_mul_le_mul_left hmul ht_pos
      have ht3 : t ≤ ε / (2 * (σ + 1) * ‖u‖ ^ 2) := min_le_right _ _
      have hσt : σ * t * ‖u‖ ^ 2 ≤ ε / 2 := by
        calc σ * t * ‖u‖ ^ 2 ≤ (σ + 1) * t * ‖u‖ ^ 2 := by nlinarith
          _ = t * ((σ + 1) * ‖u‖ ^ 2) := by ring
          _ ≤ (ε / (2 * (σ + 1) * ‖u‖ ^ 2)) * ((σ + 1) * ‖u‖ ^ 2) := by gcongr
          _ = ε / 2 := by field_simp [show (σ + 1) * ‖u‖ ^ 2 ≠ 0 by positivity]
      linarith
  have h0 : ‖ξ - g‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]; exact hle (ξ - g)
  have hnorm0 : ‖ξ - g‖ = 0 := by nlinarith [norm_nonneg (ξ - g)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Direction `(a) → (d)` of Proposition 1: for a uniformly `ρ`-prox-regular set `S` and
`γ ∈ (0, 1)`, every proximal subgradient `ξ ∈ ∂_P d_S(x₁)` on `U_ρ^γ(S)` satisfies the
quadratic distance-subgradient inequality. -/
theorem IsUniformlyProxRegular.proximalSubdiff_infDist_ineq
    [CompleteSpace H] {S : Set H} {ρ : ℝ≥0∞}
    (hS : Optimization.IsUniformlyProxRegular S ρ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x₁ x₂ : H} (hx₁ : x₁ ∈ enlargementScale S ρ γ) (hx₂ : x₂ ∈ enlargementScale S ρ γ)
    {ξ : H} (hξ : ξ ∈ proximalSubdiff (fun y ↦ Metric.infDist y S) x₁) :
    ⟪ξ, x₂ - x₁⟫_ℝ ≤
      ((ρ⁻¹).toReal / (2 * (1 - γ) ^ 2)) * ‖x₁ - x₂‖ ^ 2 +
        Metric.infDist x₂ S - Metric.infDist x₁ S := by
  obtain ⟨hne, hx₁_lt⟩ := infDist_lt_of_mem_enlargementScale hx₁
  obtain ⟨-, hx₂_lt⟩ := infDist_lt_of_mem_enlargementScale hx₂
  have hle_ρ : ENNReal.ofReal γ * ρ ≤ ρ := by
    calc ENNReal.ofReal γ * ρ ≤ 1 * ρ := by gcongr; exact ENNReal.ofReal_le_one.mpr hγ1.le
      _ = ρ := one_mul ρ
  have hx₁_ρ : ENNReal.ofReal (Metric.infDist x₁ S) < ρ := lt_of_lt_of_le hx₁_lt hle_ρ
  have hx₂_ρ : ENNReal.ofReal (Metric.infDist x₂ S) < ρ := lt_of_lt_of_le hx₂_lt hle_ρ
  have hx₁_unp : x₁ ∈ Metric.unpSet S := hS.mem_unpSet_of_infDist_lt hne hx₁_ρ
  have hx₂_unp : x₂ ∈ Metric.unpSet S := hS.mem_unpSet_of_infDist_lt hne hx₂_ρ
  let p₁ := Metric.nearestPointProj S x₁
  let p₂ := Metric.nearestPointProj S x₂
  have hp₁S : p₁ ∈ S := Metric.nearestPointProj_mem_of_mem_unpSet hx₁_unp
  have hp₂S : p₂ ∈ S := Metric.nearestPointProj_mem_of_mem_unpSet hx₂_unp
  have hproj_lip : ‖p₂ - p₁‖ ≤ (1 - γ)⁻¹ * ‖x₂ - x₁‖ :=
    norm_nearestPointProj_sub_le_enlargementScale hS hγ0 hγ1 hx₂ hx₁
  have hp₂_dist : ‖x₂ - p₂‖ = Metric.infDist x₂ S := by
    rw [← dist_eq_norm]
    have hu := Metric.mem_unpSet_iff.mp hx₂_unp
    rw [Metric.hasUniqueNearestPoint_iff] at hu
    exact Metric.dist_nearestPointProj hu.exists
  have hsub_sq : ‖p₂ - p₁‖ ^ 2 ≤ (1 - γ)⁻¹ ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
    rw [norm_sub_rev x₁ x₂]
    have h1 : ‖p₂ - p₁‖ ^ 2 ≤ ((1 - γ)⁻¹ * ‖x₂ - x₁‖) ^ 2 := by
      nlinarith [hproj_lip, norm_nonneg (p₂ - p₁), norm_nonneg (x₂ - x₁),
        inv_nonneg.mpr (show 0 ≤ 1 - γ by linarith)]
    simpa [mul_pow] using h1
  by_cases hx₁S : x₁ ∈ S
  · have hp₁_eq : p₁ = x₁ := Metric.nearestPointProj_of_mem hx₁S
    rw [hp₁_eq] at hsub_sq
    rw [← proximalNormalCone_inter_ball_eq_proximalSubdiff_infDist hx₁S] at hξ
    obtain ⟨hξN, hξB⟩ := hξ
    rw [Metric.mem_closedBall, dist_zero_right] at hξB
    have hsplit : ⟪ξ, x₂ - x₁⟫_ℝ = ⟪ξ, x₂ - p₂⟫_ℝ + ⟪ξ, p₂ - x₁⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have h1 : ⟪ξ, x₂ - p₂⟫_ℝ ≤ Metric.infDist x₂ S := by
      calc ⟪ξ, x₂ - p₂⟫_ℝ ≤ ‖ξ‖ * ‖x₂ - p₂‖ := real_inner_le_norm _ _
        _ ≤ 1 * Metric.infDist x₂ S := by
            rw [hp₂_dist]
            exact mul_le_mul_of_nonneg_right hξB Metric.infDist_nonneg
        _ = Metric.infDist x₂ S := one_mul _
    have h2 : ⟪ξ, p₂ - x₁⟫_ℝ ≤ ((ρ⁻¹).toReal / (2 * (1 - γ) ^ 2)) * ‖x₁ - x₂‖ ^ 2 := by
      have ha := hS.inner_le hx₁S hξN hp₂S
      have hb : (ρ⁻¹).toReal * ‖ξ‖ / 2 ≤ (ρ⁻¹).toReal / 2 := by
        have hnn : 0 ≤ (ρ⁻¹).toReal := ENNReal.toReal_nonneg
        nlinarith
      calc ⟪ξ, p₂ - x₁⟫_ℝ ≤ ((ρ⁻¹).toReal * ‖ξ‖ / 2) * ‖p₂ - x₁‖ ^ 2 := ha
        _ ≤ ((ρ⁻¹).toReal / 2) * ((1 - γ)⁻¹ ^ 2 * ‖x₁ - x₂‖ ^ 2) :=
            mul_le_mul hb hsub_sq (sq_nonneg _) (by positivity)
        _ = ((ρ⁻¹).toReal / (2 * (1 - γ) ^ 2)) * ‖x₁ - x₂‖ ^ 2 := by
            simp only [div_eq_mul_inv, mul_inv, inv_pow]; ring
    rw [Metric.infDist_zero_of_mem hx₁S, sub_zero]
    linarith
  · have hd₁_pos : 0 < Metric.infDist x₁ S := by
      have h0 : Metric.infDist x₁ S ≠ 0 := fun h ↦
        hx₁S ((hS.isClosed.mem_iff_infDist_zero hne).mpr h)
      exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm h0)
    have hfderiv := hasFDerivAt_infDist_of_isUniformlyProxRegular hS hne hx₁_ρ hx₁S
    have hξ_eq : ξ = (Metric.infDist x₁ S)⁻¹ • (x₁ - p₁) :=
      eq_of_mem_proximalSubdiff_of_hasFDerivAt hfderiv hξ
    have hp₁_dist : ‖x₁ - p₁‖ = Metric.infDist x₁ S := by
      rw [← dist_eq_norm]
      have hu := Metric.mem_unpSet_iff.mp hx₁_unp
      rw [Metric.hasUniqueNearestPoint_iff] at hu
      exact Metric.dist_nearestPointProj hu.exists
    have hξ_norm : ‖ξ‖ = 1 := by
      rw [hξ_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₁_pos.le), hp₁_dist,
        inv_mul_cancel₀ hd₁_pos.ne']
    have hξN : ξ ∈ Optimization.proximalNormalCone S p₁ := by
      rw [hξ_eq]
      exact Optimization.smul_mem_proximalNormalCone (inv_nonneg.mpr hd₁_pos.le)
        (hS.sub_nearestPointProj_mem_proximalNormalCone hne hx₁_ρ)
    have hsplit : ⟪ξ, x₂ - x₁⟫_ℝ = ⟪ξ, x₂ - p₂⟫_ℝ + ⟪ξ, p₂ - p₁⟫_ℝ + ⟪ξ, p₁ - x₁⟫_ℝ := by
      rw [← inner_add_right, ← inner_add_right]; congr 1; abel
    have h1 : ⟪ξ, x₂ - p₂⟫_ℝ ≤ Metric.infDist x₂ S := by
      calc ⟪ξ, x₂ - p₂⟫_ℝ ≤ ‖ξ‖ * ‖x₂ - p₂‖ := real_inner_le_norm _ _
        _ = Metric.infDist x₂ S := by rw [hξ_norm, hp₂_dist, one_mul]
    have h2 : ⟪ξ, p₂ - p₁⟫_ℝ ≤ ((ρ⁻¹).toReal / (2 * (1 - γ) ^ 2)) * ‖x₁ - x₂‖ ^ 2 := by
      have ha := hS.inner_le hp₁S hξN hp₂S
      rw [hξ_norm, mul_one] at ha
      calc ⟪ξ, p₂ - p₁⟫_ℝ ≤ ((ρ⁻¹).toReal / 2) * ‖p₂ - p₁‖ ^ 2 := ha
        _ ≤ ((ρ⁻¹).toReal / 2) * ((1 - γ)⁻¹ ^ 2 * ‖x₁ - x₂‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsub_sq (by positivity)
        _ = ((ρ⁻¹).toReal / (2 * (1 - γ) ^ 2)) * ‖x₁ - x₂‖ ^ 2 := by
            simp only [div_eq_mul_inv, mul_inv, inv_pow]; ring
    have h3 : ⟪ξ, p₁ - x₁⟫_ℝ = -Metric.infDist x₁ S := by
      rw [hξ_eq, inner_smul_left, RCLike.conj_to_real]
      have : ⟪x₁ - p₁, p₁ - x₁⟫_ℝ = -(‖x₁ - p₁‖ ^ 2) := by
        rw [show p₁ - x₁ = -(x₁ - p₁) by abel, inner_neg_right, real_inner_self_eq_norm_sq]
      rw [this, hp₁_dist]
      field_simp [hd₁_pos.ne']
    linarith

/-- Proposition 1: four-way equivalence characterizing uniform
`ρ`-prox-regularity of a closed subset `S ⊆ H` (`ρ ∈ (0, +∞]`). -/
theorem prop1_prox_reg_equiv [CompleteSpace H] {S : Set H} (hS_cl : IsClosed S)
    {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    List.TFAE
      [Optimization.IsUniformlyProxRegular S ρ,
       ∀ γ : ℝ, 0 < γ → γ < 1 →
         (∀ u ∈ enlargementScale S ρ γ, u ∈ Metric.unpSet S) ∧
         ∀ u₁ ∈ enlargementScale S ρ γ, ∀ u₂ ∈ enlargementScale S ρ γ,
           ‖Metric.nearestPointProj S u₁ - Metric.nearestPointProj S u₂‖ ≤
             (1 - γ)⁻¹ * ‖u₁ - u₂‖,
       ∀ x₁ ∈ S, ∀ v₁ ∈ Optimization.proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
       ∀ x₂ ∈ S, ∀ v₂ ∈ Optimization.proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
         -((ρ⁻¹).toReal) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ,
       ∀ γ : ℝ, 0 < γ → γ < 1 →
       ∀ x₁ ∈ enlargementScale S ρ γ, ∀ x₂ ∈ enlargementScale S ρ γ,
       ∀ ξ ∈ proximalSubdiff (fun y ↦ Metric.infDist y S) x₁,
         ⟪ξ, x₂ - x₁⟫_ℝ ≤
           ((ρ⁻¹).toReal / (2 * (1 - γ) ^ 2)) * ‖x₁ - x₂‖ ^ 2 +
             Metric.infDist x₂ S - Metric.infDist x₁ S] := by
  tfae_have 1 ↔ 3 := by
    simpa [neg_mul] using Optimization.isUniformlyProxRegular_iff_hypomonotone hS_cl hρ
  tfae_have 1 → 2 := by
    intro hS γ hγ0 hγ1
    refine ⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦
      norm_nearestPointProj_sub_le_enlargementScale hS hγ0 hγ1 hu₁ hu₂⟩
    obtain ⟨hne, hu_lt⟩ := infDist_lt_of_mem_enlargementScale hu
    have hle_ρ : ENNReal.ofReal γ * ρ ≤ ρ := by
      calc ENNReal.ofReal γ * ρ ≤ 1 * ρ := by gcongr; exact ENNReal.ofReal_le_one.mpr hγ1.le
        _ = ρ := one_mul ρ
    exact hS.mem_unpSet_of_infDist_lt hne (lt_of_lt_of_le hu_lt hle_ρ)
  tfae_have 2 → 3 := by
    intro hB x₁ hx₁ v₁ ⟨hv₁N, hv₁B⟩ x₂ hx₂ v₂ ⟨hv₂N, hv₂B⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv₁B hv₂B
    rw [Optimization.mem_proximalNormalCone_iff] at hv₁N hv₂N
    obtain ⟨-, σ₁, hσ₁_nn, hσ₁⟩ := hv₁N
    obtain ⟨-, σ₂, hσ₂_nn, hσ₂⟩ := hv₂N
    let σ := max σ₁ σ₂
    have hσ_nn : 0 ≤ σ := le_max_of_le_left hσ₁_nn
    have hproj_t : ∀ t : ℝ, 0 < t → 2 * t * σ < 1 → ENNReal.ofReal t < ρ →
        (1 - (ρ⁻¹).toReal * t) * ‖x₁ - x₂‖ ≤ ‖(x₁ - x₂) + t • (v₁ - v₂)‖ := by
      intro t ht_pos htσ htρ
      have hx₁_mproj : x₁ ∈ Metric.metricProjSet S (x₁ + t • v₁) := by
        rw [Metric.mem_metricProjSet_iff]
        refine ⟨hx₁, fun y hyS ↦ ?_⟩
        rw [dist_eq_norm, dist_eq_norm]
        have hsq : ‖x₁ + t • v₁ - x₁‖ ^ 2 ≤ ‖x₁ + t • v₁ - y‖ ^ 2 := by
          have heq : x₁ + t • v₁ - y = t • v₁ - (y - x₁) := by abel
          rw [add_sub_cancel_left, heq, norm_sub_sq_real, inner_smul_left, RCLike.conj_to_real]
          have h1 := hσ₁ y hyS
          have h2 : σ₁ ≤ σ := le_max_left _ _
          have h12 : ⟪v₁, y - x₁⟫_ℝ ≤ σ * ‖y - x₁‖ ^ 2 :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
          have h13 : 2 * (t * ⟪v₁, y - x₁⟫_ℝ) ≤ (2 * t * σ) * ‖y - x₁‖ ^ 2 := by
            nlinarith [ht_pos]
          nlinarith [sq_nonneg ‖y - x₁‖]
        nlinarith [norm_nonneg (x₁ + t • v₁ - x₁), norm_nonneg (x₁ + t • v₁ - y)]
      have hx₂_mproj : x₂ ∈ Metric.metricProjSet S (x₂ + t • v₂) := by
        rw [Metric.mem_metricProjSet_iff]
        refine ⟨hx₂, fun y hyS ↦ ?_⟩
        rw [dist_eq_norm, dist_eq_norm]
        have hsq : ‖x₂ + t • v₂ - x₂‖ ^ 2 ≤ ‖x₂ + t • v₂ - y‖ ^ 2 := by
          have heq : x₂ + t • v₂ - y = t • v₂ - (y - x₂) := by abel
          rw [add_sub_cancel_left, heq, norm_sub_sq_real, inner_smul_left, RCLike.conj_to_real]
          have h1 := hσ₂ y hyS
          have h2 : σ₂ ≤ σ := le_max_right _ _
          have h12 : ⟪v₂, y - x₂⟫_ℝ ≤ σ * ‖y - x₂‖ ^ 2 :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
          have h13 : 2 * (t * ⟪v₂, y - x₂⟫_ℝ) ≤ (2 * t * σ) * ‖y - x₂‖ ^ 2 := by
            nlinarith [ht_pos]
          nlinarith [sq_nonneg ‖y - x₂‖]
        nlinarith [norm_nonneg (x₂ + t • v₂ - x₂), norm_nonneg (x₂ + t • v₂ - y)]
      have hγ_step : ∀ γ : ℝ, 0 < γ → γ < 1 → (ρ⁻¹).toReal * t < γ →
          (1 - γ) * ‖x₁ - x₂‖ ≤ ‖(x₁ - x₂) + t • (v₁ - v₂)‖ := by
        intro γ hγ0 hγ1 hγt
        have ht_lt_γρ : ENNReal.ofReal t < ENNReal.ofReal γ * ρ := by
          by_cases htop : ρ = ⊤
          · subst htop
            rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hγ0).ne']
            exact ENNReal.ofReal_lt_top
          · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
            rw [ENNReal.toReal_inv] at hγt
            have ht_lt_real : t < γ * ρ.toReal := by
              have := mul_lt_mul_of_pos_left hγt hρ_pos
              field_simp [hρ_pos.ne'] at this
              linarith
            rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hγ0.le]
            exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hγ0 hρ_pos)).mpr ht_lt_real
        have hu₁ : x₁ + t • v₁ ∈ enlargementScale S ρ γ := by
          rw [mem_enlargementScale_iff]
          have hle : Metric.infEDist (x₁ + t • v₁) S ≤ ENNReal.ofReal t := by
            calc Metric.infEDist (x₁ + t • v₁) S ≤ edist (x₁ + t • v₁) x₁ :=
                  Metric.infEDist_le_edist_of_mem hx₁
              _ = ENNReal.ofReal ‖t • v₁‖ := by
                  rw [edist_dist, dist_eq_norm, add_sub_cancel_left]
              _ ≤ ENNReal.ofReal t := by
                  apply ENNReal.ofReal_le_ofReal
                  rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
                  nlinarith
          exact lt_of_le_of_lt hle ht_lt_γρ
        have hu₂ : x₂ + t • v₂ ∈ enlargementScale S ρ γ := by
          rw [mem_enlargementScale_iff]
          have hle : Metric.infEDist (x₂ + t • v₂) S ≤ ENNReal.ofReal t := by
            calc Metric.infEDist (x₂ + t • v₂) S ≤ edist (x₂ + t • v₂) x₂ :=
                  Metric.infEDist_le_edist_of_mem hx₂
              _ = ENNReal.ofReal ‖t • v₂‖ := by
                  rw [edist_dist, dist_eq_norm, add_sub_cancel_left]
              _ ≤ ENNReal.ofReal t := by
                  apply ENNReal.ofReal_le_ofReal
                  rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
                  nlinarith
          exact lt_of_le_of_lt hle ht_lt_γρ
        obtain ⟨hunp, hlip⟩ := hB γ hγ0 hγ1
        have hp₁ : Metric.nearestPointProj S (x₁ + t • v₁) = x₁ :=
          (Metric.eq_nearestPointProj_of_mem_unpSet (hunp _ hu₁) hx₁_mproj).symm
        have hp₂ : Metric.nearestPointProj S (x₂ + t • v₂) = x₂ :=
          (Metric.eq_nearestPointProj_of_mem_unpSet (hunp _ hu₂) hx₂_mproj).symm
        have hstep := hlip _ hu₁ _ hu₂
        rw [hp₁, hp₂] at hstep
        have hdiff : (x₁ + t • v₁) - (x₂ + t • v₂) = (x₁ - x₂) + t • (v₁ - v₂) := by module
        rw [hdiff] at hstep
        have h1γ : 0 < 1 - γ := by linarith
        calc (1 - γ) * ‖x₁ - x₂‖
            ≤ (1 - γ) * ((1 - γ)⁻¹ * ‖(x₁ - x₂) + t • (v₁ - v₂)‖) :=
              mul_le_mul_of_nonneg_left hstep h1γ.le
          _ = ‖(x₁ - x₂) + t • (v₁ - v₂)‖ := by field_simp [h1γ.ne']
      have hrt_lt1 : (ρ⁻¹).toReal * t < 1 := by
        by_cases htop : ρ = ⊤
        · subst htop; simp
        · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
          have ht_real : t < ρ.toReal := by
            rw [← ENNReal.ofReal_toReal htop] at htρ
            exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mp htρ
          rw [ENNReal.toReal_inv]
          have := mul_lt_mul_of_pos_left ht_real (inv_pos.mpr hρ_pos)
          rwa [inv_mul_cancel₀ hρ_pos.ne'] at this
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let γ : ℝ := min ((1 + (ρ⁻¹).toReal * t) / 2) ((ρ⁻¹).toReal * t + δ / (‖x₁ - x₂‖ + 1))
      have hγ_gt : (ρ⁻¹).toReal * t < γ :=
        lt_min (by linarith) (by linarith [show 0 < δ / (‖x₁ - x₂‖ + 1) by positivity])
      have hγ0 : 0 < γ := lt_of_le_of_lt (by positivity) hγ_gt
      have hγ1 : γ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hγ_le : γ - (ρ⁻¹).toReal * t ≤ δ / (‖x₁ - x₂‖ + 1) := by
        linarith [min_le_right ((1 + (ρ⁻¹).toReal * t) / 2)
          ((ρ⁻¹).toReal * t + δ / (‖x₁ - x₂‖ + 1))]
      have hstep := hγ_step γ hγ0 hγ1 hγ_gt
      have herr : (γ - (ρ⁻¹).toReal * t) * ‖x₁ - x₂‖ ≤ δ := by
        calc (γ - (ρ⁻¹).toReal * t) * ‖x₁ - x₂‖
            ≤ (δ / (‖x₁ - x₂‖ + 1)) * ‖x₁ - x₂‖ :=
              mul_le_mul_of_nonneg_right hγ_le (norm_nonneg _)
          _ ≤ (δ / (‖x₁ - x₂‖ + 1)) * (‖x₁ - x₂‖ + 1) := by gcongr; linarith
          _ = δ := div_mul_cancel₀ δ (by positivity)
      linarith
    have hlim_t : ∀ δ : ℝ, 0 < δ → -((ρ⁻¹).toReal) * ‖x₁ - x₂‖ ^ 2 ≤
        ⟪v₁ - v₂, x₁ - x₂⟫_ℝ + δ := by
      intro δ hδ
      let rρ : ℝ := if ρ = ⊤ then 1 else ρ.toReal
      have hrρ_pos : 0 < rρ := by
        dsimp only [rρ]
        split_ifs with htop
        · exact zero_lt_one
        · exact ENNReal.toReal_pos hρ.ne' htop
      let t : ℝ := min (min (rρ / 2) (1 / (4 * (σ + 1))))
        (δ / (‖v₁ - v₂‖ ^ 2 + 1))
      have ht_pos : 0 < t :=
        lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have htσ : 2 * t * σ < 1 := by
        have ht2 : t ≤ 1 / (4 * (σ + 1)) := (min_le_left _ _).trans (min_le_right _ _)
        have : 2 * t * (σ + 1) ≤ 1 / 2 := by
          calc 2 * t * (σ + 1) ≤ 2 * (1 / (4 * (σ + 1))) * (σ + 1) := by gcongr
            _ = 1 / 2 := by field_simp [show (σ + 1) ≠ 0 by positivity]; norm_num
        nlinarith
      have htρ : ENNReal.ofReal t < ρ := by
        have ht1 : t < rρ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
          (by linarith)
        dsimp only [rρ] at ht1
        split_ifs at ht1 with htop
        · subst htop; exact ENNReal.ofReal_lt_top
        · exact (ENNReal.ofReal_lt_iff_lt_toReal ht_pos.le htop).mpr ht1
      have hmain := hproj_t t ht_pos htσ htρ
      have h1rt_nn : 0 ≤ 1 - (ρ⁻¹).toReal * t := by
        by_cases htop : ρ = ⊤
        · subst htop; simp
        · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
          have ht_real : t < ρ.toReal := by
            rw [← ENNReal.ofReal_toReal htop] at htρ
            exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mp htρ
          rw [ENNReal.toReal_inv]
          have := mul_lt_mul_of_pos_left ht_real (inv_pos.mpr hρ_pos)
          rw [inv_mul_cancel₀ hρ_pos.ne'] at this
          linarith
      have hsq : ((1 - (ρ⁻¹).toReal * t) * ‖x₁ - x₂‖) ^ 2 ≤
          ‖(x₁ - x₂) + t • (v₁ - v₂)‖ ^ 2 := by
        have hnn_lhs : 0 ≤ (1 - (ρ⁻¹).toReal * t) * ‖x₁ - x₂‖ :=
          mul_nonneg h1rt_nn (norm_nonneg (x₁ - x₂))
        nlinarith [hmain, hnn_lhs, norm_nonneg ((x₁ - x₂) + t • (v₁ - v₂))]
      rw [norm_add_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow, real_inner_comm (v₁ - v₂) (x₁ - x₂)] at hsq
      have hcancel : (2 * t) * (-((ρ⁻¹).toReal) * ‖x₁ - x₂‖ ^ 2) ≤
          (2 * t) * (⟪v₁ - v₂, x₁ - x₂⟫_ℝ + (t / 2) * ‖v₁ - v₂‖ ^ 2) := by
        have hnn : 0 ≤ ((ρ⁻¹).toReal * t) ^ 2 * ‖x₁ - x₂‖ ^ 2 := by positivity
        nlinarith
      have hdiv := le_of_mul_le_mul_left hcancel (by positivity : 0 < 2 * t)
      have ht3 : t ≤ δ / (‖v₁ - v₂‖ ^ 2 + 1) := min_le_right _ _
      have herr : (t / 2) * ‖v₁ - v₂‖ ^ 2 ≤ δ := by
        calc (t / 2) * ‖v₁ - v₂‖ ^ 2 ≤ t * (‖v₁ - v₂‖ ^ 2 + 1) := by
              nlinarith [sq_nonneg ‖v₁ - v₂‖]
          _ ≤ (δ / (‖v₁ - v₂‖ ^ 2 + 1)) * (‖v₁ - v₂‖ ^ 2 + 1) := by gcongr
          _ = δ := div_mul_cancel₀ δ (by positivity)
      linarith
    exact le_of_forall_pos_le_add hlim_t
  tfae_have 1 → 4 := fun hS _ hγ0 hγ1 _ hx₁ _ hx₂ _ hξ ↦
    IsUniformlyProxRegular.proximalSubdiff_infDist_ineq hS hγ0 hγ1 hx₁ hx₂ hξ
  tfae_have 4 → 1 := by
    intro hD
    rw [Optimization.isUniformlyProxRegular_iff]
    refine ⟨hS_cl, hρ, fun x hx ζ hζ x' hx' ↦ ?_⟩
    by_cases hζ0 : ζ = 0
    · subst hζ0; simp
    · have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
      let u : H := ‖ζ‖⁻¹ • ζ
      have huN : u ∈ Optimization.proximalNormalCone S x :=
        Optimization.smul_mem_proximalNormalCone (inv_nonneg.mpr hnorm_pos.le) hζ
      have huB : u ∈ Metric.closedBall (0 : H) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
      have huP : u ∈ proximalSubdiff (fun y ↦ Metric.infDist y S) x := by
        rw [← proximalNormalCone_inter_ball_eq_proximalSubdiff_infDist hx]
        exact ⟨huN, huB⟩
      have hu_ineq : ∀ γ : ℝ, 0 < γ → γ < 1 →
          ⟪u, x' - x⟫_ℝ ≤ ((ρ⁻¹).toReal / (2 * (1 - γ) ^ 2)) * ‖x' - x‖ ^ 2 := by
        intro γ hγ0 hγ1
        have hx_mem : x ∈ enlargementScale S ρ γ := by
          rw [mem_enlargementScale_iff, Metric.infEDist_zero_of_mem hx]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hγ0).ne' hρ.ne'
        have hx'_mem : x' ∈ enlargementScale S ρ γ := by
          rw [mem_enlargementScale_iff, Metric.infEDist_zero_of_mem hx']
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hγ0).ne' hρ.ne'
        have hstep := hD γ hγ0 hγ1 x hx_mem x' hx'_mem u huP
        rw [Metric.infDist_zero_of_mem hx, Metric.infDist_zero_of_mem hx',
          add_zero, sub_zero, norm_sub_rev] at hstep
        exact hstep
      have hlim : Tendsto (fun n : ℕ ↦
          ((ρ⁻¹).toReal / (2 * (1 - (1 / ((n : ℝ) + 2))) ^ 2)) * ‖x' - x‖ ^ 2)
          atTop (𝓝 (((ρ⁻¹).toReal / 2) * ‖x' - x‖ ^ 2)) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine this.congr fun n ↦ ?_
          dsimp only [Function.comp_def]
          push_cast; ring
        have h1 : Tendsto (fun n : ℕ ↦ 2 * (1 - (1 : ℝ) / ((n : ℝ) + 2)) ^ 2) atTop (𝓝 2) := by
          have := ((tendsto_const_nhds (x := (1 : ℝ)).sub h0).pow 2).const_mul (2 : ℝ)
          simpa using this
        exact (tendsto_const_nhds.div h1 (by norm_num)).mul_const _
      have hu_lim : ⟪u, x' - x⟫_ℝ ≤ ((ρ⁻¹).toReal / 2) * ‖x' - x‖ ^ 2 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦
          hu_ineq (1 / ((n : ℝ) + 2)) (by positivity)
            (by rw [div_lt_one (by positivity)]; linarith)
      have hζ_eq : ζ = ‖ζ‖ • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      calc ⟪ζ, x' - x⟫_ℝ = ‖ζ‖ * ⟪u, x' - x⟫_ℝ := by
            conv_lhs => rw [hζ_eq]
            rw [inner_smul_left, RCLike.conj_to_real]
        _ ≤ ‖ζ‖ * (((ρ⁻¹).toReal / 2) * ‖x' - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hu_lim hnorm_pos.le
        _ = (ρ⁻¹).toReal * ‖ζ‖ / 2 * ‖x' - x‖ ^ 2 := by ring
  tfae_finish

end

end Papers.arxiv_2308_08093
