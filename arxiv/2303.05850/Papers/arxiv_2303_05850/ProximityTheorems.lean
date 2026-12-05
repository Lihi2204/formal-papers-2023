module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, Boyan Zlatanov, "On the UC
   and UC* properties and the existence of best proximity points in metric spaces",
   arXiv:2303.05850 (v2), https://arxiv.org/abs/2303.05850. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Papers.arxiv_2303_05850.Defs

import PaperLib.Analysis.FixedPoint.UniformConvex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue

/-!
# Properties $UC$, $UC^*$, $BUC$, and Existence of Best Proximity Points

This module establishes the structural implications among uniform convexity, uniform convexity in
every direction ($UCED$), strict convexity, $UC$, $BUC$, $RUC^*$, and $UC^*$, and proves existence
and uniqueness of best proximity points and coupled best proximity points for cyclic and Suzuki-type
contractions in complete metric spaces under standard Lean axioms.

## Main declarations

- `hasUC_of_uniformConvexSpace`, `eldredVeeramani_lemma6`,
  `hasUC_of_isUCED_of_isCompact_closure`, `eq_of_dist_eq_setDist_of_strictConvexSpace`:
  geometric sufficient conditions for $UC$ and uniqueness of closest points.
- `isBounded_of_tendsto_dist_of_eventually_le`, `HasBUC.hasUCStarCond`, `HasBUC.hasRUCStar`,
  `HasUC.hasUCStar`, `hasUCStar_of_setDist_eq_zero`, `hasUCStar_of_uniformConvexSpace`,
  `eldredVeeramani_lemma7`: implication from $BUC$ to $RUC^*$ (and from $UC$ to $UC^*$) and the
  Eldred–Veeramani triangular approximation lemma.
- `cauchySeq_of_hasBUC_of_eventually_le`, `cauchySeq_of_hasUC_of_eventually_le`,
  `isBounded_iterate_of_isSuzukiCyclicContraction`,
  `existsUnique_bestProximityPt_of_hasBUC_suzuki`, `existsUnique_bestProximityPt_of_hasUC_suzuki`,
  `existsUnique_bestProximityPt_of_hasBUC_contraction`,
  `existsUnique_bestProximityPt_of_uniformConvexSpace`: Cauchy criterion and best proximity point
  theorems under $BUC$ and $UC$.
- `coupledIterate`, `isBounded_coupled_iterate_of_contraction`,
  `exists_coupledBestProximityPt_of_hasBUC`, `exists_coupledBestProximityPt_of_hasUCStar`:
  coupled best proximity point theorems via a tagged $\ell_1$-product metric reduction.

## Source correspondence

- `Annual_FMI_Zhelinski-Zlatanov-revised.tex` (`arXiv:2303.05850v2`):
  - `\label{Proposition:11}` (L162–165): `hasUC_of_uniformConvexSpace`
  - `\label{Lemma:6}` (L121–123): `eldredVeeramani_lemma6`
  - `\label{Proposition:18}` (L251–253): `hasUC_of_isUCED_of_isCompact_closure`
  - `\label{Lemma:9}` (L142–145): `eq_of_dist_eq_setDist_of_strictConvexSpace`
  - `\label{Lemma:29}` (L419–432): `isBounded_of_tendsto_dist_of_eventually_le`
  - `\label{Theorem:30}` (L442–444): `HasBUC.hasRUCStar` (and `HasBUC.hasUCStarCond`,
    `HasUC.hasUCStar`)
  - `\label{Proposition:20}` (L288–291): `hasUCStar_of_setDist_eq_zero`
  - `\label{Proposition:21}` (L293–296): `hasUCStar_of_uniformConvexSpace`
  - `\label{Lemma:7}` (L125–134): `eldredVeeramani_lemma7`
  - `\label{Lemma:26}` (L362–369): `cauchySeq_of_hasUC_of_eventually_le`
  - `\label{Lemma:32}` (L494–501): `isBounded_iterate_of_isSuzukiCyclicContraction`
  - `\label{Theorem:33}` (L586–594): `existsUnique_bestProximityPt_of_hasBUC_suzuki`
  - `\label{Theorem:14}` (L179–187): `existsUnique_bestProximityPt_of_hasUC_suzuki`
  - `\label{Theorem:31}` (L482–490): `existsUnique_bestProximityPt_of_hasBUC_contraction`
  - `\label{Theorem:5}` (L110–114): `existsUnique_bestProximityPt_of_uniformConvexSpace`
  - `\label{Lemma:34}` (L611–620): `isBounded_coupled_iterate_of_contraction`
  - `\label{Theorem:35}` (L657–663): `exists_coupledBestProximityPt_of_hasBUC`
  - `\label{Theorem:25}` (L319–326): `exists_coupledBestProximityPt_of_hasUCStar`

## Formalization Notes

None in this module under `arXiv:2303.05850v2`.
-/

@[expose] public section

namespace Papers.arxiv_2303_05850

open Filter Metric Set
open scoped Topology

section GeometricUC

/-- In a uniformly convex real normed space, every ordered pair `(A, B)` of nonempty subsets
with `A` convex satisfies property `UC`. -/
theorem hasUC_of_uniformConvexSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty)
    (hconv : Convex ℝ A) : HasUC A B := by
  rcases (setDist_nonneg A B).eq_or_lt with hd0 | hd_pos
  · exact hasUC_of_setDist_eq_zero hA hB hd0.symm
  · refine ⟨hA, hB, fun x z y hx hz hy hxy hzy ↦ ?_⟩
    set d : ℝ := setDist A B
    let s : ℕ → E := fun n ↦ x n - y n
    let t : ℕ → E := fun n ↦ z n - y n
    have hs_lim : Tendsto (fun n ↦ ‖s n‖) atTop (𝓝 d) := by
      simpa only [s, ← dist_eq_norm] using hxy
    have ht_lim : Tendsto (fun n ↦ ‖t n‖) atTop (𝓝 d) := by
      simpa only [t, ← dist_eq_norm] using hzy
    have hcombo_lim :
        Tendsto (fun n ↦ ‖(1 / 2 : ℝ) • s n + (1 - 1 / 2 : ℝ) • t n‖) atTop (𝓝 d) := by
      have hupper : Tendsto (fun n ↦ 1 / 2 * ‖s n‖ + 1 / 2 * ‖t n‖) atTop (𝓝 d) := by
        have hsum := (hs_lim.const_mul (1 / 2)).add (ht_lim.const_mul (1 / 2))
        rwa [show (1 / 2 : ℝ) * d + 1 / 2 * d = d by ring] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun n ↦ ?_) (fun n ↦ ?_)
      · have hmid : (2 : ℝ)⁻¹ • (x n + z n) ∈ A := by
          have h := hconv (hx n) (hz n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          rwa [show (1 / 2 : ℝ) • x n + (1 / 2 : ℝ) • z n = (2 : ℝ)⁻¹ • (x n + z n) by module] at h
        rw [show (1 / 2 : ℝ) • s n + (1 - 1 / 2 : ℝ) • t n = (2 : ℝ)⁻¹ • (x n + z n) - y n by
          dsimp [s, t]; module, ← dist_eq_norm]
        exact setDist_le_dist hmid (hy n)
      · calc ‖(1 / 2 : ℝ) • s n + (1 - 1 / 2 : ℝ) • t n‖
            ≤ ‖(1 / 2 : ℝ) • s n‖ + ‖(1 - 1 / 2 : ℝ) • t n‖ := norm_add_le _ _
          _ = 1 / 2 * ‖s n‖ + 1 / 2 * ‖t n‖ := by
              rw [norm_smul_of_nonneg (by positivity), norm_smul_of_nonneg (by norm_num)]; norm_num
    have hdiff := tendsto_norm_sub_zero_of_uniformConvexSpace (p := 1 / 2) (r := 1 / 2)
      (by norm_num) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      hs_lim.isBoundedUnder_le ht_lim.isBoundedUnder_le hd_pos.le
      hs_lim.limsup_eq.le ht_lim.limsup_eq.le hcombo_lim
    simpa only [s, t, sub_sub_sub_cancel_right, ← dist_eq_norm] using hdiff

/-- Eldred–Veeramani proximity convergence lemma in uniformly convex real normed spaces. -/
theorem eldredVeeramani_lemma6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty)
    (hconv : Convex ℝ A) {x z y : ℕ → E} (hx : ∀ n, x n ∈ A) (hz : ∀ n, z n ∈ A)
    (hy : ∀ n, y n ∈ B)
    (hxy : Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 (setDist A B)))
    (hzy : Tendsto (fun n ↦ ‖z n - y n‖) atTop (𝓝 (setDist A B))) :
    Tendsto (fun n ↦ ‖x n - z n‖) atTop (𝓝 0) := by
  simp_rw [← dist_eq_norm] at hxy hzy ⊢
  exact (hasUC_of_uniformConvexSpace hA hB hconv).2.2 x z y hx hz hy hxy hzy

/-- In a strictly convex real normed space, if `A` is convex and `0 < setDist A B`, then any two
points `x, z ∈ A` achieving `dist x y = dist z y = setDist A B` for the same `y ∈ B` coincide. -/
theorem eq_of_dist_eq_setDist_of_strictConvexSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] {A B : Set E} (hd : 0 < setDist A B)
    (hconv : Convex ℝ A) {x z y : E} (hx : x ∈ A) (hz : z ∈ A) (hy : y ∈ B)
    (hxy : dist x y = setDist A B) (hzy : dist z y = setDist A B) : x = z := by
  by_contra hxz
  have hseg := (strictConvex_closedBall ℝ y (setDist A B)).openSegment_subset
    (by simp [hxy]) (by simp [hzy]) hxz
  have hmid_int := hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  rw [interior_closedBall y hd.ne'] at hmid_int
  have hmid_A : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z ∈ A :=
    hconv hx hz (by norm_num) (by norm_num) (by norm_num)
  exact not_lt_of_ge (setDist_le_dist hmid_A hy) (mem_ball.mp hmid_int)

private lemma exists_nonneg_norm_add_smul_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u w : E} (hu : ‖u‖ ≤ 1) (hw : w ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ‖u + t • w‖ = 1 := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set T : ℝ := (1 + ‖u‖) / ‖w‖
  have hT_nonneg : 0 ≤ T := by positivity
  have hT_ge : 1 ≤ ‖u + T • w‖ := by
    have h1 : ‖T • w‖ ≤ ‖u + T • w‖ + ‖u‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (u + T • w) u
    rw [norm_smul_of_nonneg hT_nonneg,
      show T * ‖w‖ = 1 + ‖u‖ by dsimp [T]; exact div_mul_cancel₀ _ hw_pos.ne'] at h1
    linarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hT_nonneg
    (by fun_prop : ContinuousOn (fun s : ℝ ↦ ‖u + s • w‖) (Icc 0 T)) ⟨by simpa using hu, hT_ge⟩
  exact ⟨t, ht.1, hft⟩

private lemma uced_midpoint_deficit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c c' z w : E} {a b r d ε : ℝ} (hz : ‖z‖ = 1)
    (hc' : c' = c + ((a - b) / 2) • w) (hz_line : z = c - b • w)
    (hba : b ≤ a) (hr : 0 < r) (hdr : d ≤ r) (hc : d / r ≤ ‖c‖)
    (hε : 0 < ε) (hab : a + b ≤ 4 / ε) (hb_lo : r⁻¹ ≤ 2 * b) :
    1 - ‖c'‖ ≤ (4 * r / ε) * (1 - d / r) := by
  set θ : ℝ := 2 * b / (a + b)
  have hb_pos : 0 < b := by linarith [inv_pos.mpr hr]
  have hab_pos : 0 < a + b := by linarith
  have hθ_pos : 0 < θ := div_pos (mul_pos two_pos hb_pos) hab_pos
  have hθ_le : θ ≤ 1 := by dsimp [θ]; rw [div_le_one hab_pos]; linarith
  have hcomb : c = θ • c' + (1 - θ) • z := by
    rw [hc', hz_line]
    have hcoef : θ * ((a - b) / 2) - (1 - θ) * b = 0 := by
      dsimp [θ]; field_simp [hab_pos.ne']; ring
    calc c = c + (θ * ((a - b) / 2) - (1 - θ) * b) • w := by rw [hcoef, zero_smul, add_zero]
      _ = θ • (c + ((a - b) / 2) • w) + (1 - θ) • (c - b • w) := by module
  have hnorm : ‖c‖ ≤ θ * ‖c'‖ + (1 - θ) := by
    calc ‖c‖ = ‖θ • c' + (1 - θ) • z‖ := congrArg norm hcomb
      _ ≤ ‖θ • c'‖ + ‖(1 - θ) • z‖ := norm_add_le _ _
      _ = θ * ‖c'‖ + (1 - θ) := by
          rw [norm_smul_of_nonneg hθ_pos.le,
            norm_smul_of_nonneg (sub_nonneg.mpr hθ_le), hz, mul_one]
  have hθ_lower : ε / (4 * r) ≤ θ := by
    calc ε / (4 * r) = r⁻¹ / (4 / ε) := by field_simp [hr.ne', hε.ne']
      _ ≤ (2 * b) / (a + b) :=
          div_le_div₀ (mul_nonneg two_pos.le hb_pos.le) hb_lo hab_pos hab
  have h1 : θ * (1 - ‖c'‖) ≤ 1 - d / r := by linarith
  have h1dr : 0 ≤ 1 - d / r := sub_nonneg.mpr ((div_le_one hr).mpr hdr)
  calc 1 - ‖c'‖ ≤ (1 - d / r) / θ := (le_div_iff₀' hθ_pos).mpr h1
    _ ≤ (1 - d / r) / (ε / (4 * r)) := div_le_div_of_nonneg_left h1dr (by positivity) hθ_lower
    _ = (4 * r / ε) * (1 - d / r) := by field_simp [hr.ne', hε.ne']

/-- In a real normed space that is uniformly convex in every direction (`UCED`), every ordered
pair `(A, B)` of nonempty subsets with `A` convex and relatively compact satisfies `UC`. -/
theorem hasUC_of_isUCED_of_isCompact_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hUCED : IsUCED E) {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty)
    (hconv : Convex ℝ A) (hcomp : IsCompact (closure A)) : HasUC A B := by
  rcases (setDist_nonneg A B).eq_or_lt with hd0 | hd_pos
  · exact hasUC_of_setDist_eq_zero hA hB hd0.symm
  · refine ⟨hA, hB, fun x z y hx hz hy hxy hzy ↦ ?_⟩
    set d : ℝ := setDist A B
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨φ, hφ_mono, hφ_sep⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr hfreq)
    obtain ⟨x₀, hx₀_cl, ψ₁, hψ₁_mono, hxψ₁⟩ :=
      hcomp.tendsto_subseq (fun k ↦ subset_closure (hx (φ k)))
    obtain ⟨z₀, hz₀_cl, ψ₂, hψ₂_mono, hzψ₂⟩ :=
      hcomp.tendsto_subseq (fun k ↦ subset_closure (hz (φ (ψ₁ k))))
    let σ : ℕ → ℕ := fun k ↦ φ (ψ₁ (ψ₂ k))
    have hσ_mono : StrictMono σ := hφ_mono.comp (hψ₁_mono.comp hψ₂_mono)
    have hxσ : Tendsto (fun k ↦ x (σ k)) atTop (𝓝 x₀) := hxψ₁.comp hψ₂_mono.tendsto_atTop
    have hzσ : Tendsto (fun k ↦ z (σ k)) atTop (𝓝 z₀) := hzψ₂
    set w : E := x₀ - z₀
    have hw_ge : ε ≤ ‖w‖ := ge_of_tendsto' (hxσ.sub hzσ).norm fun k ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hφ_sep (ψ₁ (ψ₂ k))
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (hε.trans_le hw_ge)
    have hdist_lim : ∀ {p : ℕ → E} {p₀ : E}, Tendsto p atTop (𝓝 p₀) →
        Tendsto (fun k ↦ ‖p k - y (σ k)‖) atTop (𝓝 d) →
        Tendsto (fun k ↦ ‖p₀ - y (σ k)‖) atTop (𝓝 d) := by
      intro p p₀ hp hpy
      have hdiff0 : Tendsto (fun k ↦ ‖p₀ - y (σ k)‖ - ‖p k - y (σ k)‖) atTop (𝓝 0) :=
        squeeze_zero_norm (fun k ↦ (abs_norm_sub_norm_le _ _).trans_eq
          (by rw [sub_sub_sub_cancel_right]))
          (by simpa using ((tendsto_const_nhds (x := p₀)).sub hp).norm)
      simpa using hdiff0.add hpy
    have ha_lim : Tendsto (fun k ↦ ‖x₀ - y (σ k)‖) atTop (𝓝 d) :=
      hdist_lim hxσ (by simp_rw [← dist_eq_norm]; exact hxy.comp hσ_mono.tendsto_atTop)
    have hb_lim : Tendsto (fun k ↦ ‖z₀ - y (σ k)‖) atTop (𝓝 d) :=
      hdist_lim hzσ (by simp_rw [← dist_eq_norm]; exact hzy.comp hσ_mono.tendsto_atTop)
    have hm_cl : (2 : ℝ)⁻¹ • (x₀ + z₀) ∈ closure A := by
      have h := hconv.closure hx₀_cl hz₀_cl (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rwa [show (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • z₀ = (2 : ℝ)⁻¹ • (x₀ + z₀) by module] at h
    have hm_ge : ∀ k, d ≤ ‖(2 : ℝ)⁻¹ • (x₀ + z₀) - y (σ k)‖ := fun k ↦ by
      dsimp [d]; rw [← dist_eq_norm, ← setDist_closure_left A B]
      exact setDist_le_dist hm_cl (hy (σ k))
    let R : ℕ → ℝ := fun k ↦ max (max ‖x₀ - y (σ k)‖ ‖z₀ - y (σ k)‖) d
    have hR_ge_d : ∀ k, d ≤ R k := fun k ↦ le_max_right _ _
    have hR_lim : Tendsto R atTop (𝓝 d) := by
      have h1 := (ha_lim.max hb_lim).max (tendsto_const_nhds (x := d))
      rwa [max_self, max_self] at h1
    set ε₀ : ℝ := min 2 (ε / (2 * d))
    set δ : ℝ := directionalModulusOfConvexity E w ε₀
    have hδ_pos : 0 < δ := hUCED w hw_ne ε₀ ⟨lt_min two_pos (by positivity), min_le_left _ _⟩
    have hδ_bound := (le_directionalModulusOfConvexity_iff.mp (le_rfl : δ ≤ _)).2
    have hR_le : ∀ᶠ k in atTop, R k ≤ 2 * d :=
      hR_lim.eventually (eventually_le_nhds (by linarith))
    have hR_close : ∀ᶠ k in atTop, 1 - d / R k < δ * ε / (4 * (2 * d)) := by
      have hlim1 : Tendsto (fun k ↦ 1 - d / R k) atTop (𝓝 0) := by
        have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := d)).div hR_lim hd_pos.ne')
        rwa [div_self hd_pos.ne', sub_self] at hsub
      exact hlim1.eventually (eventually_lt_nhds (by positivity))
    obtain ⟨k, hk_le, hk_close⟩ := (hR_le.and hR_close).exists
    set r : ℝ := R k
    have hr_pos : 0 < r := hd_pos.trans_le (hR_ge_d k)
    set u : E := r⁻¹ • (x₀ - y (σ k))
    set v : E := r⁻¹ • (z₀ - y (σ k))
    have hu_le : ‖u‖ ≤ 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]
      exact (le_max_left _ _).trans (le_max_left _ _)
    have hv_le : ‖v‖ ≤ 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]
      exact (le_max_right _ _).trans (le_max_left _ _)
    obtain ⟨t₁, ht₁, hu_hat⟩ := exists_nonneg_norm_add_smul_eq_one hu_le hw_ne
    obtain ⟨t₂, ht₂, hv_hat⟩ := exists_nonneg_norm_add_smul_eq_one hv_le (neg_ne_zero.mpr hw_ne)
    set u' : E := u + t₁ • w
    set v' : E := v + t₂ • (-w)
    have huv_diff : u' - v' = (r⁻¹ + t₁ + t₂) • w := by dsimp [u', v', u, v, w]; module
    have huv_sep : ε₀ ≤ ‖u' - v'‖ := by
      rw [huv_diff, norm_smul_of_nonneg (by positivity)]
      calc ε₀ ≤ ε / (2 * d) := min_le_right _ _
        _ ≤ r⁻¹ * ε := by rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_left hε.le hr_pos hk_le
        _ ≤ (r⁻¹ + t₁ + t₂) * ‖w‖ := mul_le_mul (by linarith) hw_ge hε.le (by positivity)
    set c : E := (2 : ℝ)⁻¹ • (u + v)
    set c' : E := (2 : ℝ)⁻¹ • (u' + v')
    have hc_ge : d / r ≤ ‖c‖ := by
      have hc_eq : c = r⁻¹ • ((2 : ℝ)⁻¹ • (x₀ + z₀) - y (σ k)) := by dsimp [c, u, v]; module
      rw [hc_eq, norm_smul_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hm_ge k) hr_pos.le
    have hc_le : ‖c‖ ≤ 1 := by
      dsimp [c]; rw [norm_smul_of_nonneg (by positivity)]; linarith [norm_add_le u v]
    set s₁ : ℝ := r⁻¹ / 2 + t₁
    set s₂ : ℝ := r⁻¹ / 2 + t₂
    have hs₁_pos : 0 < s₁ := by positivity
    have hs₂_pos : 0 < s₂ := by positivity
    have hu'_line : u' = c + s₁ • w := by dsimp [u', c, u, v, s₁, w]; module
    have hv'_line : v' = c - s₂ • w := by dsimp [v', c, u, v, s₂, w]; module
    have hc'_line : c' = c + ((s₁ - s₂) / 2) • w := by
      dsimp [c', u', v', c, u, v, s₁, s₂, w]; module
    have hs_bound : ∀ {s : ℝ} {dvec : E}, 0 < s → dvec = s • w → ‖dvec‖ ≤ 2 → s ≤ 2 / ε := by
      intro s dvec hs_p heq hle2
      rw [le_div_iff₀ hε]
      calc s * ε ≤ s * ‖w‖ := mul_le_mul_of_nonneg_left hw_ge hs_p.le
        _ = ‖s • w‖ := (norm_smul_of_nonneg hs_p.le w).symm
        _ = ‖dvec‖ := congrArg norm heq.symm
        _ ≤ 2 := hle2
    have hs₁_le : s₁ ≤ 2 / ε :=
      hs_bound (dvec := u' - c) hs₁_pos (by rw [hu'_line]; module) (by linarith [norm_sub_le u' c])
    have hs₂_le : s₂ ≤ 2 / ε :=
      hs_bound (dvec := c - v') hs₂_pos (by rw [hv'_line]; module) (by linarith [norm_sub_le c v'])
    have h4eps : s₁ + s₂ ≤ 4 / ε := by linarith [show 2 / ε + 2 / ε = 4 / ε by ring]
    have hmid_deficit : 1 - ‖c'‖ ≤ (4 * r / ε) * (1 - d / r) := by
      rcases le_total s₂ s₁ with hs_ord | hs_ord
      · exact uced_midpoint_deficit hv_hat hc'_line hv'_line hs_ord
          hr_pos (hR_ge_d k) hc_ge hε h4eps (by dsimp [s₂]; linarith)
      · have hc'_neg : c' = c + ((s₂ - s₁) / 2) • (-w) := by
          rw [hc'_line, smul_neg, ← neg_smul]; congr 2; ring
        have hu'_neg : u' = c - s₁ • (-w) := by rw [hu'_line, smul_neg, sub_neg_eq_add]
        exact uced_midpoint_deficit hu_hat hc'_neg hu'_neg
          hs_ord hr_pos (hR_ge_d k) hc_ge hε (by linarith) (by dsimp [s₁]; linarith)
    have hδ_le := hδ_bound u' v' hu_hat hv_hat huv_sep ⟨r⁻¹ + t₁ + t₂, huv_diff⟩
    have hlt_δ : 1 - ‖c'‖ < δ := by
      calc 1 - ‖c'‖ ≤ (4 * r / ε) * (1 - d / r) := hmid_deficit
        _ ≤ (4 * (2 * d) / ε) * (1 - d / r) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hε.le)
              (sub_nonneg.mpr ((div_le_one hr_pos).mpr (hR_ge_d k)))
        _ < (4 * (2 * d) / ε) * (δ * ε / (4 * (2 * d))) :=
            mul_lt_mul_of_pos_left hk_close (by positivity)
        _ = δ := by field_simp [hε.ne', hd_pos.ne']
    exact not_lt_of_ge hδ_le hlt_δ

end GeometricUC

section UCStarAndCauchy

private lemma isBounded_of_dist_eventually_le {X : Type*} [PseudoMetricSpace X] (f : ℕ → X)
    (c : X) (N : ℕ) (M : ℝ) (hM : ∀ n, N ≤ n → dist (f n) c ≤ M) :
    Bornology.IsBounded (range f) := by
  let S : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun n ↦ dist (f n) c)
  refine (isBounded_closedBall (x := c) (r := max M S)).subset ?_
  rintro _ ⟨n, rfl⟩
  rw [mem_closedBall]
  by_cases hn : N ≤ n
  · exact (hM n hn).trans (le_max_left M S)
  · exact (Finset.le_sup' (fun k ↦ dist (f k) c)
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt (lt_of_not_ge hn)))).trans (le_max_right M S)

/-- If `dist (x n) (y n) → a` and `dist (z m) (y n) ≤ B` for all `m > n ≥ N`, then the ranges
of `x`, `z`, and `y` are all bounded sets. -/
theorem isBounded_of_tendsto_dist_of_eventually_le {X : Type*} [PseudoMetricSpace X]
    {x z y : ℕ → X} {a B : ℝ}
    (hlim : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 a))
    (hbound : ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n < m → dist (z m) (y n) ≤ B) :
    Bornology.IsBounded (range x) ∧ Bornology.IsBounded (range z) ∧
      Bornology.IsBounded (range y) := by
  obtain ⟨N, hN⟩ := hbound
  have hy_N : ∀ n, N ≤ n → dist (y n) (y N) ≤ B + B := fun n hn ↦
    (dist_triangle_left (y n) (y N) (z (n + 1))).trans
      (add_le_add (hN (n + 1) n hn (Nat.lt_succ_self n))
        (hN (n + 1) N le_rfl (Nat.lt_succ_of_le hn)))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  refine ⟨isBounded_of_dist_eventually_le x (y N) (max N N₁) ((a + 1) + (B + B)) fun n hn ↦ ?_,
    isBounded_of_dist_eventually_le z (y N) (N + 1) B fun m hm ↦
      hN m N le_rfl (Nat.lt_of_succ_le hm),
    isBounded_of_dist_eventually_le y (y N) N (B + B) hy_N⟩
  have hxy_n : dist (x n) (y n) ≤ a + 1 := by
    have hlt := hN₁ n ((le_max_right N N₁).trans hn)
    rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).2]
  exact (dist_triangle (x n) (y n) (y N)).trans
    (add_le_add hxy_n (hy_N n ((le_max_left N N₁).trans hn)))

private noncomputable def extractPairSeq {P : ℕ → ℕ × ℕ → Prop} (hstep : ∀ N, ∃ p, P N p)
    (next : ℕ × ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => Classical.choose (hstep 0)
  | i + 1 => Classical.choose (hstep (next (extractPairSeq hstep next i)))

private lemma extractPairSeq_zero {P : ℕ → ℕ × ℕ → Prop} (hstep : ∀ N, ∃ p, P N p)
    (next : ℕ × ℕ → ℕ) : P 0 (extractPairSeq hstep next 0) :=
  Classical.choose_spec (hstep 0)

private lemma extractPairSeq_succ {P : ℕ → ℕ × ℕ → Prop} (hstep : ∀ N, ∃ p, P N p)
    (next : ℕ × ℕ → ℕ) (i : ℕ) :
    P (next (extractPairSeq hstep next i)) (extractPairSeq hstep next (i + 1)) :=
  Classical.choose_spec (hstep (next (extractPairSeq hstep next i)))

/-- Every ordered pair satisfying the bounded property `UC` (`BUC`) satisfies the sequential
`HasUCStarCond` condition. -/
theorem HasBUC.hasUCStarCond {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hBUC : HasBUC A B) : HasUCStarCond A B := by
  intro x z y hx hz hy hzy hxy
  by_contra hnot; push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  have hstep : ∀ N₁ : ℕ, ∃ p : ℕ × ℕ, N₁ ≤ p.2 ∧ p.2 < p.1 ∧ ε₀ < dist (x p.1) (z p.2) := by
    intro N₁; obtain ⟨m, n, hn, hnm, hdist⟩ := hfreq N₁; exact ⟨(m, n), hn, hnm, hdist⟩
  let next : ℕ × ℕ → ℕ := fun p ↦ max p.1 p.2 + 1
  let pair := extractPairSeq hstep next
  let m : ℕ → ℕ := fun i ↦ (pair i).1
  let k : ℕ → ℕ := fun i ↦ (pair i).2
  have hkm : ∀ i, k i < m i := fun i ↦ by
    cases i with
    | zero => exact (extractPairSeq_zero hstep next).2.1
    | succ j => exact (extractPairSeq_succ hstep next j).2.1
  have hsep : ∀ i, ε₀ < dist (x (m i)) (z (k i)) := fun i ↦ by
    cases i with
    | zero => exact (extractPairSeq_zero hstep next).2.2
    | succ j => exact (extractPairSeq_succ hstep next j).2.2
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun i ↦ by
    have h := (extractPairSeq_succ hstep next i).1; dsimp only [next, pair, k] at h ⊢; omega
  obtain ⟨hz_bdd, hx_bdd, _⟩ := isBounded_of_tendsto_dist_of_eventually_le hzy (hxy 1 zero_lt_one)
  have hxy' : Tendsto (fun i ↦ dist (x (m i)) (y (k i))) atTop (𝓝 (setDist A B)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := hxy (ε / 2) (half_pos hε)
    refine ⟨N, fun i hi ↦ ?_⟩
    have hup := hN (m i) (k i) (hi.trans (hk_mono.id_le i)) (hkm i)
    have hlo := setDist_le_dist (hx (m i)) (hy (k i))
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hlim0 := hBUC.2.2 (fun i ↦ x (m i)) (fun i ↦ z (k i)) (fun i ↦ y (k i))
    (fun i ↦ hx (m i)) (fun i ↦ hz (k i)) (fun i ↦ hy (k i))
    (hx_bdd.subset (by rintro _ ⟨i, rfl⟩; exact ⟨m i, rfl⟩))
    (hz_bdd.subset (by rintro _ ⟨i, rfl⟩; exact ⟨k i, rfl⟩))
    hxy' (hzy.comp hk_mono.tendsto_atTop)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 ε₀ hε₀
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
  linarith [hsep N]

/-- **Theorem 30** (`arXiv:2303.05850v2`, `Annual_FMI_Zhelinski-Zlatanov-revised.tex:442-444`):
if $(A, B)$ satisfies property $BUC$, then $(A, B)$ satisfies restricted property $UC^*$
($RUC^*$, Definition 19a). -/
theorem HasBUC.hasRUCStar {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hBUC : HasBUC A B) : HasRUCStar A B :=
  ⟨hBUC.1, hBUC.2.1, hBUC.hasUCStarCond⟩

/-- Property `UC` implies property `UC*`. -/
theorem HasUC.hasUCStar {X : Type*} [PseudoMetricSpace X] {A B : Set X} (h : HasUC A B) :
    HasUCStar A B :=
  ⟨h, h.hasBUC.hasUCStarCond⟩

/-- Every ordered pair `(A, B)` of nonempty subsets with `setDist A B = 0` satisfies `UC*`. -/
theorem hasUCStar_of_setDist_eq_zero {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : setDist A B = 0) : HasUCStar A B :=
  (hasUC_of_setDist_eq_zero hA hB hd).hasUCStar

/-- In a uniformly convex real normed space, every ordered pair `(A, B)` of nonempty subsets
with `A` convex satisfies property `UC*`. -/
theorem hasUCStar_of_uniformConvexSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty)
    (hconv : Convex ℝ A) : HasUCStar A B :=
  (hasUC_of_uniformConvexSpace hA hB hconv).hasUCStar

/-- Eldred–Veeramani triangular approximation lemma in uniformly convex spaces (`\label{Lemma:7}`,
`Annual_FMI_Zhelinski-Zlatanov-revised.tex:125-134`, `arXiv:2303.05850v2`). -/
theorem eldredVeeramani_lemma7 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty)
    (hconv : Convex ℝ A) {x z y : ℕ → E} (hx : ∀ n, x n ∈ A) (hz : ∀ n, z n ∈ A)
    (hy : ∀ n, y n ∈ B)
    (hzy : Tendsto (fun n ↦ dist (z n) (y n)) atTop (𝓝 (setDist A B)))
    (hxy : ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n < m →
      dist (x m) (y n) ≤ setDist A B + ε) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ m n : ℕ, N₀ ≤ n → n < m → dist (x m) (z n) ≤ ε :=
  (hasUCStar_of_uniformConvexSpace hA hB hconv).hasUCStarCond x z y hx hz hy hzy hxy

/-- Cauchy criterion for sequences in `A` when `(A, B)` has property `BUC`. -/
theorem cauchySeq_of_hasBUC_of_eventually_le {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hBUC : HasBUC A B) {x y : ℕ → X} (hx : ∀ n, x n ∈ A) (hy : ∀ n, y n ∈ B)
    (h : (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → dist (x m) (y n) ≤ setDist A B + ε) ∨
      (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n ≤ m → dist (x m) (y n) ≤ setDist A B + ε)) :
    CauchySeq x := by
  rcases h with h1 | h2
  · have hdiag : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 (setDist A B)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := h1 (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hup := hN n n hn le_rfl; have hlo := setDist_le_dist (hx n) (hy n)
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    obtain ⟨N₀, hN₀⟩ := h1 1 zero_lt_one
    have hx_bdd : Bornology.IsBounded (range x) :=
      isBounded_of_dist_eventually_le x (x N₀) N₀ (2 * (setDist A B + 1)) fun n hn ↦ by
        calc dist (x n) (x N₀) ≤ dist (x n) (y n) + dist (x N₀) (y n) := dist_triangle_right _ _ _
          _ ≤ (setDist A B + 1) + (setDist A B + 1) :=
              add_le_add (hN₀ n n hn le_rfl) (hN₀ N₀ n le_rfl hn)
          _ = 2 * (setDist A B + 1) := by ring
    by_contra hnot; rw [Metric.cauchySeq_iff] at hnot; push Not at hnot
    obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
    have hstep : ∀ N : ℕ, ∃ p : ℕ × ℕ, N ≤ p.1 ∧ p.1 < p.2 ∧ ε₀ ≤ dist (x p.1) (x p.2) := by
      intro N; obtain ⟨m, hm, n, hn, hdist⟩ := hfreq N
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact ⟨(m, n), hm, hlt, hdist⟩
      · simp at hdist; linarith
      · exact ⟨(n, m), hn, hgt, by rwa [dist_comm]⟩
    let next : ℕ × ℕ → ℕ := fun p ↦ p.2 + 1
    let pair := extractPairSeq hstep next
    let m : ℕ → ℕ := fun i ↦ (pair i).1
    let n : ℕ → ℕ := fun i ↦ (pair i).2
    have hmn : ∀ i, m i < n i := fun i ↦ by
      cases i with
      | zero => exact (extractPairSeq_zero hstep next).2.1
      | succ j => exact (extractPairSeq_succ hstep next j).2.1
    have hsep : ∀ i, ε₀ ≤ dist (x (m i)) (x (n i)) := fun i ↦ by
      cases i with
      | zero => exact (extractPairSeq_zero hstep next).2.2
      | succ j => exact (extractPairSeq_succ hstep next j).2.2
    have hm_mono : StrictMono m := strictMono_nat_of_lt_succ fun i ↦ by
      have h1 := hmn i; have h2 := (extractPairSeq_succ hstep next i).1
      dsimp only [next, pair, m, n] at h1 h2 ⊢; omega
    have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun i ↦ by
      have h1 := (extractPairSeq_succ hstep next i).1; have h2 := hmn (i + 1)
      dsimp only [next, pair, m, n] at h1 h2 ⊢; omega
    have hxy_m : Tendsto (fun i ↦ dist (x (m i)) (y (n i))) atTop (𝓝 (setDist A B)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := h1 (ε / 2) (half_pos hε)
      refine ⟨N, fun i hi ↦ ?_⟩
      have hup := hN (m i) (n i) (hi.trans (hm_mono.id_le i)) (hmn i).le
      have hlo := setDist_le_dist (hx (m i)) (hy (n i))
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hlim0 := hBUC.2.2 (fun i ↦ x (m i)) (fun i ↦ x (n i)) (fun i ↦ y (n i))
      (fun i ↦ hx (m i)) (fun i ↦ hx (n i)) (fun i ↦ hy (n i))
      (hx_bdd.subset (by rintro _ ⟨i, rfl⟩; exact ⟨m i, rfl⟩))
      (hx_bdd.subset (by rintro _ ⟨i, rfl⟩; exact ⟨n i, rfl⟩))
      hxy_m (hdiag.comp hn_mono.tendsto_atTop)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 ε₀ hε₀
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
    linarith [hsep N]
  · have hdiag : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 (setDist A B)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := h2 (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hup := hN n n hn le_rfl; have hlo := setDist_le_dist (hx n) (hy n)
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hstar := hBUC.hasUCStarCond x x y hx hx hy hdiag
      (fun ε hε ↦ let ⟨N, hN⟩ := h2 ε hε; ⟨N, fun m n hn hnm ↦ hN m n hn hnm.le⟩)
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hstar (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [dist_comm]; exact (hN n m hm hlt).trans_lt (half_lt_self hε)
    · simp [hε]
    · exact (hN m n hn hgt).trans_lt (half_lt_self hε)

/-- Cauchy criterion for sequences in `A` when `(A, B)` has property `UC`. -/
theorem cauchySeq_of_hasUC_of_eventually_le {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hUC : HasUC A B) {x y : ℕ → X} (hx : ∀ n, x n ∈ A) (hy : ∀ n, y n ∈ B)
    (h : (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n → dist (x m) (y n) ≤ setDist A B + ε) ∨
      (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → n ≤ m → dist (x m) (y n) ≤ setDist A B + ε)) :
    CauchySeq x :=
  cauchySeq_of_hasBUC_of_eventually_le hUC.hasBUC hx hy h

end UCStarAndCauchy

section BestProximityPoints

private lemma isSuzukiCyclicContraction_symm {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    {k : ℝ} {T : X → X} (hT : IsSuzukiCyclicContraction A B k T) :
    IsSuzukiCyclicContraction B A k T := by
  refine ⟨hT.1.symm, hT.2.1, hT.2.2.1, fun y hy x hx ↦ ?_⟩
  have h := hT.2.2.2 x hx y hy
  rwa [dist_comm (T x) (T y), dist_comm x y, max_comm (dist x (T x)) (dist y (T y)),
    setDist_comm A B] at h

private lemma suzuki_adj_contr {X : Type*} [PseudoMetricSpace X] {A B : Set X} {k : ℝ} {T : X → X}
    (hT : IsSuzukiCyclicContraction A B k T) {x₀ : X} (hx₀ : x₀ ∈ A) (n : ℕ) :
    dist (T^[n + 2] x₀) (T^[n + 1] x₀) ≤
      k * max (dist (T^[n + 1] x₀) (T^[n] x₀)) (dist (T^[n + 2] x₀) (T^[n + 1] x₀)) +
        (1 - k) * setDist A B := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h := hT.2.2.2 (T^[m + m] x₀) (by simpa [two_mul] using hT.1.iterate_even_mem hx₀ m)
      (T^[m + m + 1] x₀) (by simpa [two_mul] using hT.1.iterate_odd_mem hx₀ m)
    rw [← Function.iterate_succ_apply' T (m + m) x₀,
      ← Function.iterate_succ_apply' T (m + m + 1) x₀,
      dist_comm (T^[m + m + 1] x₀) (T^[m + m + 2] x₀),
      dist_comm (T^[m + m] x₀) (T^[m + m + 1] x₀)] at h
    simpa using h
  · have h := hT.2.2.2 (T^[2 * m + 2] x₀)
      (by simpa [Nat.mul_add] using hT.1.iterate_even_mem hx₀ (m + 1))
      (T^[2 * m + 1] x₀) (hT.1.iterate_odd_mem hx₀ m)
    have ht1 : T (T^[2 * m + 2] x₀) = T^[2 * m + 1 + 2] x₀ := by
      rw [← Function.iterate_succ_apply' T (2 * m + 2) x₀,
        show 2 * m + 2 + 1 = 2 * m + 1 + 2 by omega]
    have ht2 : T (T^[2 * m + 1] x₀) = T^[2 * m + 1 + 1] x₀ :=
      (Function.iterate_succ_apply' T (2 * m + 1) x₀).symm
    have hidx : 2 * m + 2 = 2 * m + 1 + 1 := by omega
    rw [ht1, ht2, hidx, dist_comm (T^[2 * m + 1 + 1] x₀) (T^[2 * m + 1 + 2] x₀)] at h
    rwa [max_comm (dist (T^[2 * m + 1 + 2] x₀) (T^[2 * m + 1 + 1] x₀)), ← max_assoc,
      dist_comm (T^[2 * m + 1] x₀) (T^[2 * m + 1 + 1] x₀), max_self] at h

private lemma suzuki_setDist_le_adj {X : Type*} [PseudoMetricSpace X] {A B : Set X} {T : X → X}
    (hMap : IsCyclicPairMap A B T) {x₀ : X} (hx₀ : x₀ ∈ A) (n : ℕ) :
    setDist A B ≤ dist (T^[n + 1] x₀) (T^[n] x₀) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have ha : T^[m + m] x₀ ∈ A := by simpa [two_mul] using hMap.iterate_even_mem hx₀ m
    have hb : T^[m + m + 1] x₀ ∈ B := by simpa [two_mul] using hMap.iterate_odd_mem hx₀ m
    rw [dist_comm]; exact setDist_le_dist ha hb
  · have hidx : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    have ha : T^[2 * m + 1 + 1] x₀ ∈ A := by
      simpa [hidx] using hMap.iterate_even_mem hx₀ (m + 1)
    exact setDist_le_dist ha (hMap.iterate_odd_mem hx₀ m)

private lemma suzuki_adj_antitone {X : Type*} [PseudoMetricSpace X] {A B : Set X} {k : ℝ}
    {T : X → X} (hT : IsSuzukiCyclicContraction A B k T) {x₀ : X} (hx₀ : x₀ ∈ A) (n : ℕ) :
    dist (T^[n + 2] x₀) (T^[n + 1] x₀) ≤ dist (T^[n + 1] x₀) (T^[n] x₀) := by
  rcases le_total (dist (T^[n + 2] x₀) (T^[n + 1] x₀))
      (dist (T^[n + 1] x₀) (T^[n] x₀)) with hle | hge
  · exact hle
  · have hc := suzuki_adj_contr hT hx₀ n
    rw [max_eq_right hge] at hc
    exact (le_of_mul_le_mul_left (by linarith) (sub_pos.mpr hT.2.2.1)).trans
      (suzuki_setDist_le_adj hT.1 hx₀ n)

private lemma suzuki_adj_le_init {X : Type*} [PseudoMetricSpace X] {A B : Set X} {k : ℝ}
    {T : X → X} (hT : IsSuzukiCyclicContraction A B k T) {x₀ : X} (hx₀ : x₀ ∈ A) (n : ℕ) :
    dist (T^[n + 1] x₀) (T^[n] x₀) ≤ dist (T x₀) x₀ := by
  induction n with
  | zero => simp
  | succ m ih => exact (suzuki_adj_antitone hT hx₀ m).trans ih

private lemma suzuki_adj_tendsto {X : Type*} [PseudoMetricSpace X] {A B : Set X} {k : ℝ}
    {T : X → X} (hT : IsSuzukiCyclicContraction A B k T) {x₀ : X} (hx₀ : x₀ ∈ A) :
    Tendsto (fun n ↦ dist (T^[n + 1] x₀) (T^[n] x₀)) atTop (𝓝 (setDist A B)) := by
  set d : ℝ := setDist A B
  have hgeom : ∀ n : ℕ, dist (T^[n + 1] x₀) (T^[n] x₀) - d ≤ k ^ n * (dist (T x₀) x₀ - d) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      have hc := suzuki_adj_contr hT hx₀ m
      rw [max_eq_left (suzuki_adj_antitone hT hx₀ m)] at hc
      calc dist (T^[m + 2] x₀) (T^[m + 1] x₀) - d
          ≤ k * (dist (T^[m + 1] x₀) (T^[m] x₀) - d) := by dsimp [d] at hc ⊢; linarith
        _ ≤ k * (k ^ m * (dist (T x₀) x₀ - d)) := mul_le_mul_of_nonneg_left ih hT.2.1
        _ = k ^ (m + 1) * (dist (T x₀) x₀ - d) := by rw [pow_succ']; ring
  have hlim0 : Tendsto (fun n ↦ dist (T^[n + 1] x₀) (T^[n] x₀) - d) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ sub_nonneg.mpr (suzuki_setDist_le_adj hT.1 hx₀ n)) hgeom ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hT.2.1 hT.2.2.1).mul_const
      (dist (T x₀) x₀ - d)
  simpa using hlim0.add_const d

private lemma isBounded_iterate_of_mem_left {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    {k : ℝ} {T : X → X} (hT : IsSuzukiCyclicContraction A B k T) {x₀ : X} (hx₀ : x₀ ∈ A) :
    Bornology.IsBounded (range fun n ↦ T^[n] x₀) := by
  let u : ℕ → X := fun n ↦ T^[n] x₀
  set d₀ : ℝ := dist (u 1) (u 0)
  have hd₀_nn : 0 ≤ d₀ := dist_nonneg
  have hadj : ∀ n : ℕ, dist (u (n + 1)) (u n) ≤ d₀ := suzuki_adj_le_init hT hx₀
  have hk1 : 0 < 1 - k := sub_pos.mpr hT.2.2.1
  set M : ℝ := ((2 * k + 1) / (1 - k)) * d₀ + setDist A B + d₀
  have heven : ∀ m : ℕ, dist (u (2 * m)) (u 1) ≤ M := by
    intro m; cases m with
    | zero =>
      have hk0 : 0 ≤ k := hT.2.1; have hd : 0 ≤ setDist A B := setDist_nonneg A B
      have hfrac : 0 ≤ ((2 * k + 1) / (1 - k)) * d₀ := by positivity
      rw [mul_zero, dist_comm (u 0) (u 1)]; change d₀ ≤ M; dsimp [M]; linarith
    | succ r =>
      have hcontr := hT.2.2.2 (u 0) hx₀ (u (2 * r + 1)) (hT.1.iterate_odd_mem hx₀ r)
      have htur : T (u (2 * r + 1)) = u (2 * r + 2) :=
        (Function.iterate_succ_apply' T (2 * r + 1) x₀).symm
      rw [show T (u 0) = u 1 from rfl, htur, dist_comm (u 1) (u (2 * r + 2))] at hcontr
      have hadj_r : dist (u (2 * r + 2)) (u (2 * r + 1)) ≤ d₀ := hadj (2 * r + 1)
      have htri : dist (u 0) (u (2 * r + 1)) ≤ 2 * d₀ + dist (u (2 * r + 2)) (u 1) := by
        have h1 := dist_triangle (u 0) (u 1) (u (2 * r + 1))
        have h2 := dist_triangle (u 1) (u (2 * r + 2)) (u (2 * r + 1))
        rw [dist_comm (u 0) (u 1)] at h1; rw [dist_comm (u 1) (u (2 * r + 2))] at h2
        change dist (u 0) (u (2 * r + 1)) ≤ d₀ + dist (u 1) (u (2 * r + 1)) at h1; linarith
      have hmax_le : max (dist (u 0) (u (2 * r + 1)))
          (max (dist (u 0) (u 1)) (dist (u (2 * r + 1)) (u (2 * r + 2)))) ≤
          2 * d₀ + dist (u (2 * r + 2)) (u 1) := by
        have hnn : 0 ≤ dist (u (2 * r + 2)) (u 1) := dist_nonneg
        refine max_le htri (max_le ?_ ?_)
        · rw [dist_comm (u 0) (u 1)]; change d₀ ≤ _; linarith
        · rw [dist_comm (u (2 * r + 1)) (u (2 * r + 2))]; linarith
      have h1 : dist (u (2 * r + 2)) (u 1) ≤
          k * (2 * d₀ + dist (u (2 * r + 2)) (u 1)) + (1 - k) * setDist A B := by
        have hmul := mul_le_mul_of_nonneg_left hmax_le hT.2.1; linarith
      have h3 : (1 - k) * dist (u (2 * r + 2)) (u 1) ≤
          (2 * k + 1) * d₀ + (1 - k) * setDist A B := by linarith
      have h2 : dist (u (2 * r + 2)) (u 1) ≤ ((2 * k + 1) / (1 - k)) * d₀ + setDist A B := by
        calc dist (u (2 * r + 2)) (u 1)
            = ((1 - k) * dist (u (2 * r + 2)) (u 1)) / (1 - k) :=
              (mul_div_cancel_left₀ _ hk1.ne').symm
          _ ≤ ((2 * k + 1) * d₀ + (1 - k) * setDist A B) / (1 - k) :=
              div_le_div_of_nonneg_right h3 hk1.le
          _ = ((2 * k + 1) / (1 - k)) * d₀ + setDist A B := by field_simp [hk1.ne']
      rw [show 2 * (r + 1) = 2 * r + 2 by omega]; dsimp [M]; linarith
  refine isBounded_of_dist_eventually_le u (u 1) 0 (M + d₀) fun n _ ↦ ?_
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]; exact (heven m).trans (le_add_of_nonneg_right hd₀_nn)
  · linarith [dist_triangle (u (2 * m + 1)) (u (2 * m)) (u 1), hadj (2 * m), heven m]

/-- For any Suzuki-type cyclic contraction `T` on `(A, B)`, the orbit `{T^[n] x₀}` is bounded
for every starting point `x₀ ∈ A ∪ B`. -/
theorem isBounded_iterate_of_isSuzukiCyclicContraction {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} {k : ℝ} {T : X → X} (hT : IsSuzukiCyclicContraction A B k T)
    {x₀ : X} (hx₀ : x₀ ∈ A ∪ B) :
    Bornology.IsBounded (range fun n ↦ T^[n] x₀) := by
  rcases hx₀ with hxA | hxB
  · exact isBounded_iterate_of_mem_left hT hxA
  · have heq : (range fun n ↦ T^[n] x₀) = insert x₀ (range fun n ↦ T^[n] (T x₀)) := by
      ext y; simp only [mem_range, mem_insert_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨_ | n, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨n, Function.iterate_succ_apply T n x₀⟩
      · rintro (rfl | ⟨n, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨n + 1, (Function.iterate_succ_apply T n x₀).symm⟩
    rw [heq]; exact (isBounded_iterate_of_mem_left hT (hT.1.2 hxB)).insert x₀

private lemma suzuki_bestProximityPt_involution {X : Type*} [MetricSpace X] {A B : Set X}
    (hBUC : HasBUC A B) {k : ℝ} {T : X → X} (hT : IsSuzukiCyclicContraction A B k T)
    {x : X} (hx : IsBestProximityPt A B T x) : T (T x) = x := by
  set d : ℝ := setDist A B
  have hTxB : T x ∈ B := hT.1.1 hx.1
  have hTTxA : T (T x) ∈ A := hT.1.2 hTxB
  have hcontr := hT.2.2.2 x hx.1 (T x) hTxB
  have hd_le : d ≤ dist (T (T x)) (T x) := setDist_le_dist hTTxA hTxB
  have hd_eq : dist (T (T x)) (T x) = d := by
    rw [hx.2, dist_comm (T x) (T (T x)), max_eq_right hd_le, max_eq_right hd_le] at hcontr
    exact le_antisymm (le_of_mul_le_mul_left (by dsimp [d] at hcontr ⊢; linarith)
      (sub_pos.mpr hT.2.2.1)) hd_le
  have hbdd : ∀ z : X, Bornology.IsBounded (range fun _ : ℕ ↦ z) := fun z ↦
    isBounded_of_dist_eventually_le _ z 0 0 (by simp)
  have hlim0 := hBUC.2.2 (fun _ ↦ T (T x)) (fun _ ↦ x) (fun _ ↦ T x)
    (fun _ ↦ hTTxA) (fun _ ↦ hx.1) (fun _ ↦ hTxB) (hbdd _) (hbdd _)
    (by rw [hd_eq]; exact tendsto_const_nhds) (by rw [hx.2]; exact tendsto_const_nhds)
  exact eq_of_dist_eq_zero (tendsto_nhds_unique (tendsto_const_nhds (x := dist (T (T x)) x)) hlim0)

private lemma suzuki_iterate_tendsto_bestProximityPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    {A B : Set X} (hA_closed : IsClosed A) (hBUC : HasBUC A B) {k : ℝ} {T : X → X}
    (hT : IsSuzukiCyclicContraction A B k T) {x₀ : X} (hx₀ : x₀ ∈ A) :
    ∃ x, IsBestProximityPt A B T x ∧ Tendsto (fun n ↦ T^[2 * n] x₀) atTop (𝓝 x) := by
  set d : ℝ := setDist A B
  let xSeq : ℕ → X := fun n ↦ T^[2 * n] x₀
  let ySeq : ℕ → X := fun n ↦ T^[2 * n + 1] x₀
  have hxSeq : ∀ n, xSeq n ∈ A := hT.1.iterate_even_mem hx₀
  have hySeq : ∀ n, ySeq n ∈ B := hT.1.iterate_odd_mem hx₀
  have hadj_lim := suzuki_adj_tendsto hT hx₀
  have hxy_diag : Tendsto (fun n ↦ dist (xSeq n) (ySeq n)) atTop (𝓝 d) := by
    have hcomp : (fun n ↦ dist (T^[n + 1] x₀) (T^[n] x₀)) ∘ (fun n : ℕ ↦ 2 * n) =
        fun n ↦ dist (xSeq n) (ySeq n) := by ext n; exact dist_comm _ _
    rw [← hcomp]; exact hadj_lim.comp (strictMono_nat_of_lt_succ fun n ↦ by omega).tendsto_atTop
  have hyx_diag : Tendsto (fun n ↦ dist (ySeq n) (xSeq (n + 1))) atTop (𝓝 d) := by
    have hcomp : (fun n ↦ dist (T^[n + 1] x₀) (T^[n] x₀)) ∘ (fun n : ℕ ↦ 2 * n + 1) =
        fun n ↦ dist (ySeq n) (xSeq (n + 1)) := by
      ext n; dsimp only [Function.comp_def]
      rw [show (2 * n + 1) + 1 = 2 * (n + 1) by omega, dist_comm]
    rw [← hcomp]; exact hadj_lim.comp (strictMono_nat_of_lt_succ fun n ↦ by omega).tendsto_atTop
  let η : ℕ → ℝ := fun r ↦ max (dist (xSeq r) (ySeq r) - d) (dist (ySeq r) (xSeq (r + 1)) - d)
  have hη_nn : ∀ r, 0 ≤ η r := fun r ↦
    le_max_of_le_left (sub_nonneg.mpr (setDist_le_dist (hxSeq r) (hySeq r)))
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun r ↦ dist (xSeq r) (ySeq r) - d) atTop (𝓝 0) := by
      simpa using hxy_diag.sub_const d
    have h2 : Tendsto (fun r ↦ dist (ySeq r) (xSeq (r + 1)) - d) atTop (𝓝 0) := by
      simpa using hyx_diag.sub_const d
    have hmax := h1.max h2; rwa [max_self] at hmax
  have hTy_eq : ∀ r : ℕ, T (ySeq r) = xSeq (r + 1) := fun r ↦ by
    dsimp [xSeq, ySeq]; have hidx : (2 * r + 1).succ = 2 * (r + 1) := by omega
    rw [← Function.iterate_succ_apply' T (2 * r) (T x₀),
      ← Function.iterate_succ_apply T (2 * r + 1) x₀, hidx]
  have hdiag_step : ∀ m' j : ℕ,
      dist (xSeq (m' + 1)) (ySeq (m' + 1 + j)) - d ≤
        k * (dist (xSeq m') (ySeq (m' + j)) - d) +
          k * max (max (η m') (η (m' + j))) (η (m' + 1 + j)) := by
    intro m' j
    set D : ℝ := dist (xSeq m') (ySeq (m' + j)) - d
    set E : ℝ := max (max (η m') (η (m' + j))) (η (m' + 1 + j))
    have hD_nn : 0 ≤ D := sub_nonneg.mpr (setDist_le_dist (hxSeq m') (hySeq (m' + j)))
    have hE_nn : 0 ≤ E := (hη_nn m').trans ((le_max_left _ _).trans (le_max_left _ _))
    have hcontr1 := hT.2.2.2 (xSeq m') (hxSeq m') (ySeq (m' + j)) (hySeq (m' + j))
    have hidx1 : m' + j + 1 = m' + 1 + j := by omega
    rw [show T (xSeq m') = ySeq m' from (Function.iterate_succ_apply' T (2 * m') x₀).symm,
      hTy_eq (m' + j), hidx1, dist_comm (ySeq m') (xSeq (m' + 1 + j))] at hcontr1
    have hmax1 : max (dist (xSeq m') (ySeq (m' + j)))
        (max (dist (xSeq m') (ySeq m')) (dist (ySeq (m' + j)) (xSeq (m' + 1 + j)))) ≤
        d + D + E := by
      have h1 : dist (xSeq m') (ySeq m') - d ≤ E :=
        (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      have h2 : dist (ySeq (m' + j)) (xSeq (m' + 1 + j)) - d ≤ E := by
        rw [show m' + 1 + j = m' + j + 1 by omega]
        exact (le_max_right (dist (xSeq (m' + j)) (ySeq (m' + j)) - d) _).trans
          ((le_max_right (η m') (η (m' + j))).trans
            (le_max_left (max (η m') (η (m' + j))) (η (m' + 1 + j))))
      refine max_le (by dsimp [D]; linarith) (max_le (by linarith) (by linarith))
    have hmid_le : dist (xSeq (m' + 1 + j)) (ySeq m') ≤ d + D + E := by
      have hmul := mul_le_mul_of_nonneg_left hmax1 hT.2.1
      have hkd := mul_le_of_le_one_left (add_nonneg hD_nn hE_nn) hT.2.2.1.le
      linarith
    have hcontr2 := hT.2.2.2 (xSeq (m' + 1 + j)) (hxSeq _) (ySeq m') (hySeq _)
    rw [show T (xSeq (m' + 1 + j)) = ySeq (m' + 1 + j) from
        (Function.iterate_succ_apply' T (2 * (m' + 1 + j)) x₀).symm,
      hTy_eq m', dist_comm (ySeq (m' + 1 + j)) (xSeq (m' + 1))] at hcontr2
    have hmax2 : max (dist (xSeq (m' + 1 + j)) (ySeq m'))
        (max (dist (xSeq (m' + 1 + j)) (ySeq (m' + 1 + j)))
          (dist (ySeq m') (xSeq (m' + 1)))) ≤ d + D + E := by
      have h1 : dist (xSeq (m' + 1 + j)) (ySeq (m' + 1 + j)) - d ≤ E :=
        (le_max_left _ (dist (ySeq (m' + 1 + j)) (xSeq (m' + 1 + j + 1)) - d)).trans
          (le_max_right (max (η m') (η (m' + j))) (η (m' + 1 + j)))
      have h2 : dist (ySeq m') (xSeq (m' + 1)) - d ≤ E :=
        (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      refine max_le hmid_le (max_le (by linarith) (by linarith))
    have hmul2 := mul_le_mul_of_nonneg_left hmax2 hT.2.1
    linarith
  obtain ⟨R, hR⟩ := (isBounded_iterate_of_mem_left hT hx₀).subset_closedBall x₀
  set M₀ : ℝ := max 0 (R + R)
  have hM₀_nn : 0 ≤ M₀ := le_max_left _ _
  have hM₀ : ∀ a b : ℕ, dist (xSeq a) (ySeq b) - d ≤ M₀ := fun a b ↦ by
    have ha : dist (xSeq a) x₀ ≤ R := mem_closedBall.mp (hR ⟨2 * a, rfl⟩)
    have hb : dist x₀ (ySeq b) ≤ R := by
      rw [dist_comm]; exact mem_closedBall.mp (hR ⟨2 * b + 1, rfl⟩)
    have hd_nn : 0 ≤ d := setDist_nonneg A B
    linarith [dist_triangle (xSeq a) x₀ (ySeq b), le_max_right (0 : ℝ) (R + R)]
  have h_ev : ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → m ≤ n →
      dist (xSeq m) (ySeq n) ≤ setDist A B + ε := by
    intro ε hε
    have hk1 : 0 < 1 - k := sub_pos.mpr hT.2.2.1
    obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hT.2.1 hT.2.2.1).mul_const M₀)
      (ε / 2) (half_pos hε)
    have hL_bound : k ^ L * M₀ ≤ ε / 2 := by
      have hlt := hL L le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hT.2.1 L) hM₀_nn)] at hlt
      exact hlt.le
    obtain ⟨N₀, hN₀⟩ :=
      Metric.tendsto_atTop.mp hη_lim ((1 - k) * (ε / 2)) (mul_pos hk1 (half_pos hε))
    have hη_bound : ∀ r ≥ N₀, η r ≤ (1 - k) * (ε / 2) := fun r hr ↦ by
      have hlt := hN₀ r hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη_nn r)] at hlt; exact hlt.le
    refine ⟨N₀ + L, fun m n hm hmn ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hiter : ∀ s : ℕ, s ≤ L →
        dist (xSeq (m - L + s)) (ySeq (m - L + s + j)) - d ≤
          k ^ s * (dist (xSeq (m - L)) (ySeq (m - L + j)) - d) +
            (1 - k ^ s) * (ε / 2) := by
      intro s hs; induction s with
      | zero => simp
      | succ s' ih =>
        rw [show m - L + (s' + 1) = (m - L + s') + 1 by omega]
        have hE_le : max (max (η (m - L + s')) (η (m - L + s' + j)))
            (η (m - L + s' + 1 + j)) ≤ (1 - k) * (ε / 2) :=
          max_le (max_le (hη_bound _ (by omega)) (hη_bound _ (by omega))) (hη_bound _ (by omega))
        have h1 := hdiag_step (m - L + s') j
        have h2 := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hs)) hT.2.1
        have h3 := mul_le_mul_of_nonneg_left hE_le hT.2.1
        have hsq : 0 ≤ (1 - k) ^ 2 * (ε / 2) := mul_nonneg (sq_nonneg _) (half_pos hε).le
        rw [pow_succ']; linarith
    have hfinal := hiter L le_rfl
    rw [Nat.sub_add_cancel (by omega)] at hfinal
    have hmul_m := mul_le_mul_of_nonneg_left (hM₀ (m - L) (m - L + j)) (pow_nonneg hT.2.1 L)
    have hkl_nn : 0 ≤ k ^ L * (ε / 2) := mul_nonneg (pow_nonneg hT.2.1 L) (half_pos hε).le
    dsimp [d] at hfinal hmul_m; linarith
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_hasBUC_of_eventually_le hBUC hxSeq hySeq (Or.inl h_ev))
  have hxA : x ∈ A := hA_closed.mem_of_tendsto hx_lim (Eventually.of_forall hxSeq)
  have hd_le : d ≤ dist x (T x) := setDist_le_dist hxA (hT.1.1 hxA)
  have hxy_lim : Tendsto (fun n ↦ dist x (ySeq n)) atTop (𝓝 d) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ((tendsto_const_nhds (x := x)).dist hx_lim).add hxy_diag)
      (fun n ↦ setDist_le_dist hxA (hySeq n)) (fun n ↦ dist_triangle x (xSeq n) (ySeq n))
  have hmax_lim : Tendsto (fun n ↦
      max (dist x (ySeq n)) (max (dist x (T x)) (dist (ySeq n) (xSeq (n + 1)))))
      atTop (𝓝 (dist x (T x))) := by
    have h1 := hxy_lim.max ((tendsto_const_nhds (x := dist x (T x))).max hyx_diag)
    rwa [max_eq_left hd_le, max_eq_right hd_le] at h1
  have hTx_ineq : dist x (T x) ≤ k * dist x (T x) + (1 - k) * d :=
    le_of_tendsto_of_tendsto'
      (by rw [dist_comm x (T x)]
          exact tendsto_const_nhds.dist (hx_lim.comp (tendsto_add_atTop_nat 1)))
      ((hmax_lim.const_mul k).add_const _)
      fun n ↦ by simpa [hTy_eq n] using hT.2.2.2 x hxA (ySeq n) (hySeq n)
  exact ⟨x, ⟨hxA, le_antisymm (le_of_mul_le_mul_left (by dsimp [d] at hTx_ineq ⊢; linarith)
    (sub_pos.mpr hT.2.2.1)) hd_le⟩, hx_lim⟩

/-- Existence, uniqueness, and iterate convergence of best proximity points for Suzuki-type
cyclic contractions under property `BUC`. -/
theorem existsUnique_bestProximityPt_of_hasBUC_suzuki {X : Type*} [MetricSpace X]
    [CompleteSpace X] {A B : Set X} (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    (hBUC : HasBUC A B) {k : ℝ} {T : X → X} (hT : IsSuzukiCyclicContraction A B k T) :
    (∃! x, IsBestProximityPt A B T x) ∧
    (∀ x₀ ∈ A, ∀ x, IsBestProximityPt A B T x →
      Tendsto (fun n ↦ T^[2 * n] x₀) atTop (𝓝 x)) ∧
    (∃ y, IsBestProximityPt B A T y) ∧
    (HasBUC B A → ∃! y, IsBestProximityPt B A T y) := by
  obtain ⟨x₀, hx₀⟩ := hBUC.1
  obtain ⟨x', hx'_best, _⟩ := suzuki_iterate_tendsto_bestProximityPt hA_closed hBUC hT hx₀
  have huniq : ∀ x, IsBestProximityPt A B T x → x = x' := by
    intro x hx_best
    set d : ℝ := setDist A B
    have hinv_x := suzuki_bestProximityPt_involution hBUC hT hx_best
    have hinv_x' := suzuki_bestProximityPt_involution hBUC hT hx'_best
    have hcross : ∀ a b, IsBestProximityPt A B T a → IsBestProximityPt A B T b → T (T b) = b →
        dist b (T a) - d ≤ k * (dist a (T b) - d) := by
      intro a b ha hb hinv_b
      have h1 := hT.2.2.2 a ha.1 (T b) (hT.1.1 hb.1)
      have hle : d ≤ dist a (T b) := setDist_le_dist ha.1 (hT.1.1 hb.1)
      rw [hinv_b, ha.2, dist_comm (T b) b, hb.2, dist_comm (T a) b,
        max_eq_right le_rfl, max_eq_left hle] at h1
      dsimp [d] at h1 ⊢; linarith
    have h1 := hcross x x' hx_best hx'_best hinv_x'
    have h2 := hcross x' x hx'_best hx_best hinv_x
    have hmul := mul_le_mul_of_nonneg_left h1 hT.2.1
    rw [show k * (k * (dist x (T x') - d)) = k ^ 2 * (dist x (T x') - d) by ring] at hmul
    have hdist_eq : dist x (T x') = d := by
      have hprod : (dist x (T x') - d) * (1 - k ^ 2) ≤ 0 * (1 - k ^ 2) := by linarith
      have hle := le_of_mul_le_mul_right hprod
        (sub_pos.mpr (pow_lt_one₀ hT.2.1 hT.2.2.1 two_ne_zero))
      linarith [setDist_le_dist hx_best.1 (hT.1.1 hx'_best.1)]
    have hbdd : ∀ z : X, Bornology.IsBounded (range fun _ : ℕ ↦ z) := fun z ↦
      isBounded_of_dist_eventually_le _ z 0 0 (by simp)
    have hlim0 := hBUC.2.2 (fun _ ↦ x) (fun _ ↦ x') (fun _ ↦ T x')
      (fun _ ↦ hx_best.1) (fun _ ↦ hx'_best.1) (fun _ ↦ hT.1.1 hx'_best.1)
      (hbdd x) (hbdd x') (by rw [hdist_eq]; exact tendsto_const_nhds)
      (by rw [hx'_best.2]; exact tendsto_const_nhds)
    exact eq_of_dist_eq_zero (tendsto_nhds_unique (tendsto_const_nhds (x := dist x x')) hlim0)
  refine ⟨⟨x', hx'_best, huniq⟩, fun x₀ hx₀ x hx_best ↦ ?_,
    ⟨T x', hT.1.1 hx'_best.1, by
      rw [suzuki_bestProximityPt_involution hBUC hT hx'_best, dist_comm, setDist_comm]
      exact hx'_best.2⟩, fun hBUC_BA ↦ ?_⟩
  · obtain ⟨x'', hx''_best, hlim''⟩ := suzuki_iterate_tendsto_bestProximityPt hA_closed hBUC hT hx₀
    exact hlim''.trans_eq (by rw [huniq x'' hx''_best, huniq x hx_best])
  · obtain ⟨y₀, hy₀⟩ := hBUC_BA.1
    obtain ⟨y', hy'_best, _⟩ := suzuki_iterate_tendsto_bestProximityPt hB_closed hBUC_BA
      (isSuzukiCyclicContraction_symm hT) hy₀
    refine ⟨y', hy'_best, fun y hy_b ↦ ?_⟩
    have hy_inv :=
      suzuki_bestProximityPt_involution hBUC_BA (isSuzukiCyclicContraction_symm hT) hy_b
    have hy'_inv :=
      suzuki_bestProximityPt_involution hBUC_BA (isSuzukiCyclicContraction_symm hT) hy'_best
    have hTy_best : IsBestProximityPt A B T (T y) :=
      ⟨hT.1.2 hy_b.1, by rw [hy_inv, dist_comm, setDist_comm]; exact hy_b.2⟩
    have hTy'_best : IsBestProximityPt A B T (T y') :=
      ⟨hT.1.2 hy'_best.1, by rw [hy'_inv, dist_comm, setDist_comm]; exact hy'_best.2⟩
    calc y = T (T y) := hy_inv.symm
      _ = T (T y') := congrArg T ((huniq (T y) hTy_best).trans (huniq (T y') hTy'_best).symm)
      _ = y' := hy'_inv

/-- Existence, uniqueness, and iterate convergence of best proximity points for Suzuki-type
cyclic contractions under property `UC`. -/
theorem existsUnique_bestProximityPt_of_hasUC_suzuki {X : Type*} [MetricSpace X]
    [CompleteSpace X] {A B : Set X} (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    (hUC : HasUC A B) {k : ℝ} {T : X → X} (hT : IsSuzukiCyclicContraction A B k T) :
    (∃! x, IsBestProximityPt A B T x) ∧
    (∀ x₀ ∈ A, ∀ x, IsBestProximityPt A B T x →
      Tendsto (fun n ↦ T^[2 * n] x₀) atTop (𝓝 x)) ∧
    (∃ y, IsBestProximityPt B A T y) ∧
    (HasUC B A → ∃! y, IsBestProximityPt B A T y) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    existsUnique_bestProximityPt_of_hasBUC_suzuki hA_closed hB_closed hUC.hasBUC hT
  exact ⟨h1, h2, h3, fun hUC_BA ↦ h4 hUC_BA.hasBUC⟩

/-- Existence, uniqueness, and iterate convergence of best proximity points for Eldred–Veeramani
cyclic contractions under property `BUC`. -/
theorem existsUnique_bestProximityPt_of_hasBUC_contraction {X : Type*} [MetricSpace X]
    [CompleteSpace X] {A B : Set X} (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    (hBUC : HasBUC A B) {α : ℝ} {T : X → X} (hT : IsCyclicContraction A B α T) :
    (∃! x, IsBestProximityPt A B T x) ∧
    (∀ x₀ ∈ A, ∀ x, IsBestProximityPt A B T x →
      Tendsto (fun n ↦ T^[2 * n] x₀) atTop (𝓝 x)) ∧
    (∃ y, IsBestProximityPt B A T y) ∧
    (HasBUC B A → ∃! y, IsBestProximityPt B A T y) :=
  existsUnique_bestProximityPt_of_hasBUC_suzuki hA_closed hB_closed hBUC
    hT.isSuzukiCyclicContraction

/-- Existence and uniqueness of best proximity points for cyclic contractions on nonempty closed
convex subsets of a uniformly convex Banach space. -/
theorem existsUnique_bestProximityPt_of_uniformConvexSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] [CompleteSpace E] {A B : Set E}
    (hA : A.Nonempty) (hB : B.Nonempty) (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    (hconvA : Convex ℝ A) (hconvB : Convex ℝ B) {α : ℝ} {T : E → E}
    (hT : IsCyclicContraction A B α T) :
    (∃! x, IsBestProximityPt A B T x) ∧
    (∀ x₀ ∈ A, ∀ x, IsBestProximityPt A B T x →
      Tendsto (fun n ↦ T^[2 * n] x₀) atTop (𝓝 x)) ∧
    (∃! y, IsBestProximityPt B A T y) := by
  obtain ⟨h1, h2, _, h4⟩ := existsUnique_bestProximityPt_of_hasBUC_contraction hA_closed hB_closed
    (hasUC_of_uniformConvexSpace hA hB hconvA).hasBUC hT
  exact ⟨h1, h2, h4 (hasUC_of_uniformConvexSpace hB hA hconvB).hasBUC⟩

end BestProximityPoints

section CoupledProximity

/-- Alternating coupled Picard sequence `(xₙ, yₙ)` for a coupled cyclic pair `(F, G)` starting
from `p₀ = (x₀, y₀)`: even steps apply `(x, y) ↦ (F (x, y), F (y, x))` and odd steps apply
`(u, v) ↦ (G (u, v), G (v, u))`. -/
def coupledIterate {X : Type*} (F G : X × X → X) (p₀ : X × X) : ℕ → X × X
  | 0 => p₀
  | n + 1 =>
    let p := coupledIterate F G p₀ n
    if Even n then (F (p.1, p.2), F (p.2, p.1)) else (G (p.1, p.2), G (p.2, p.1))

private structure CoupledTag (X : Type*) where
  fst : X
  snd : X
  side : Bool

private noncomputable instance instPseudoMetricSpaceCoupledTag {X : Type*} [PseudoMetricSpace X] :
    PseudoMetricSpace (CoupledTag X) where
  dist u v := dist u.fst v.fst + dist u.snd v.snd + if u.side = v.side then 0 else 1
  dist_self u := by simp
  dist_comm u v := by simp only [dist_comm, eq_comm]
  dist_triangle u v w := by
    have hside : (if u.side = w.side then (0 : ℝ) else 1) ≤
        (if u.side = v.side then 0 else 1) + (if v.side = w.side then 0 else 1) := by
      cases u.side <;> cases v.side <;> cases w.side <;> norm_num
    linarith [dist_triangle u.fst v.fst w.fst, dist_triangle u.snd v.snd w.snd]

private noncomputable instance instMetricSpaceCoupledTag {X : Type*} [MetricSpace X] :
    MetricSpace (CoupledTag X) :=
  { instPseudoMetricSpaceCoupledTag with
    eq_of_dist_eq_zero := by
      rintro ⟨u1, u2, us⟩ ⟨v1, v2, vs⟩ h
      change dist u1 v1 + dist u2 v2 + (if us = vs then 0 else 1) = 0 at h
      have hite : (0 : ℝ) ≤ if us = vs then 0 else 1 := by split_ifs <;> norm_num
      have h1 : dist u1 v1 = 0 := by
        linarith [show (0 : ℝ) ≤ dist u1 v1 from dist_nonneg,
          show (0 : ℝ) ≤ dist u2 v2 from dist_nonneg]
      have h2 : dist u2 v2 = 0 := by
        linarith [show (0 : ℝ) ≤ dist u1 v1 from dist_nonneg,
          show (0 : ℝ) ≤ dist u2 v2 from dist_nonneg]
      have hs : us = vs := by
        by_contra hne; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hne] at h
        linarith [show (0 : ℝ) ≤ dist u1 v1 from dist_nonneg,
          show (0 : ℝ) ≤ dist u2 v2 from dist_nonneg]
      rw [eq_of_dist_eq_zero h1, eq_of_dist_eq_zero h2, hs] }

private lemma tagDist_coord_le {X : Type*} [PseudoMetricSpace X] (u v : CoupledTag X) :
    dist u.fst v.fst ≤ dist u v ∧ dist u.snd v.snd ≤ dist u v := by
  change dist u.fst v.fst ≤ dist u.fst v.fst + dist u.snd v.snd +
      (if u.side = v.side then 0 else 1) ∧
    dist u.snd v.snd ≤ dist u.fst v.fst + dist u.snd v.snd +
      (if u.side = v.side then 0 else 1)
  have hite : (0 : ℝ) ≤ if u.side = v.side then 0 else 1 := by split_ifs <;> norm_num
  exact ⟨by linarith [show (0 : ℝ) ≤ dist u.snd v.snd from dist_nonneg],
    by linarith [show (0 : ℝ) ≤ dist u.fst v.fst from dist_nonneg]⟩

private def tagSet {X : Type*} (S : Set X) (b : Bool) : Set (CoupledTag X) :=
  {u | u.fst ∈ S ∧ u.snd ∈ S ∧ u.side = b}

private def tagMap {X : Type*} (F G : X × X → X) (u : CoupledTag X) : CoupledTag X :=
  if u.side then ⟨G (u.fst, u.snd), G (u.snd, u.fst), false⟩
  else ⟨F (u.fst, u.snd), F (u.snd, u.fst), true⟩

private lemma setDist_tagSet {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    setDist (tagSet A b₁) (tagSet B b₂) = 2 * setDist A B + 1 := by
  rcases hA with ⟨a₀, ha₀⟩; rcases hB with ⟨b₀, hb₀⟩
  have hA' : (tagSet A b₁).Nonempty := ⟨⟨a₀, a₀, b₁⟩, ha₀, ha₀, rfl⟩
  have hB' : (tagSet B b₂).Nonempty := ⟨⟨b₀, b₀, b₂⟩, hb₀, hb₀, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨a, ha, y, hy, hay⟩ :=
      (setDist_lt_iff ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩).mp (by linarith : setDist A B < setDist A B + ε / 2)
    set u₀ : CoupledTag X := ⟨a, a, b₁⟩; set v₀ : CoupledTag X := ⟨y, y, b₂⟩
    have hu₀ : u₀ ∈ tagSet A b₁ := ⟨ha, ha, rfl⟩
    have hv₀ : v₀ ∈ tagSet B b₂ := ⟨hy, hy, rfl⟩
    have hle := setDist_le_dist hu₀ hv₀
    change setDist _ _ ≤ dist a y + dist a y + (if b₁ = b₂ then 0 else 1) at hle
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hb] at hle; linarith
  · rw [le_setDist_iff hA' hB']
    rintro ⟨u1, u2, us⟩ ⟨hu1, hu2, hus⟩ ⟨v1, v2, vs⟩ ⟨hv1, hv2, hvs⟩
    dsimp only at hus hvs; subst hus hvs
    change 2 * setDist A B + 1 ≤ dist u1 v1 + dist u2 v2 + if us = vs then 0 else 1
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hb]
    linarith [setDist_le_dist hu1 hv1, setDist_le_dist hu2 hv2]

private lemma isClosed_tagSet {X : Type*} [MetricSpace X] {S : Set X} (hS : IsClosed S)
    (b : Bool) : IsClosed (tagSet S b) := by
  have hcont : ∀ {f : CoupledTag X → X}, (∀ u v, dist (f u) (f v) ≤ dist u v) → Continuous f :=
    fun hf ↦ continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {v} hv ↦ (hf v u).trans_lt hv⟩
  have h3 : IsClosed {u : CoupledTag X | u.side = b} := by
    rw [isClosed_iff_nhds]; intro u hu; by_contra hub
    obtain ⟨v, hv_ball, hvb⟩ := hu (Metric.ball u (1 / 2)) (Metric.ball_mem_nhds u (by norm_num))
    rw [Metric.mem_ball] at hv_ball
    have hne : v.side ≠ u.side := fun hside ↦ hub (hside.symm.trans hvb)
    have hge : 1 ≤ dist v u := by
      change 1 ≤ dist v.fst u.fst + dist v.snd u.snd + if v.side = u.side then 0 else 1
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hne]
      linarith [show (0 : ℝ) ≤ dist v.fst u.fst from dist_nonneg,
        show (0 : ℝ) ≤ dist v.snd u.snd from dist_nonneg]
    linarith
  have heq : tagSet S b = (fun u : CoupledTag X ↦ u.fst) ⁻¹' S ∩
      ((fun u : CoupledTag X ↦ u.snd) ⁻¹' S ∩ {u : CoupledTag X | u.side = b}) := by ext u; rfl
  rw [heq]
  exact (hS.preimage (hcont fun u v ↦ (tagDist_coord_le u v).1)).inter
    ((hS.preimage (hcont fun u v ↦ (tagDist_coord_le u v).2)).inter h3)

private lemma completeSpace_coupledTag {X : Type*} [MetricSpace X] [CompleteSpace X] :
    CompleteSpace (CoupledTag X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦
    let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    ⟨N, fun m hm n hn ↦ (tagDist_coord_le (u m) (u n)).1.trans_lt (hN m hm n hn)⟩)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦
    let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    ⟨N, fun m hm n hn ↦ (tagDist_coord_le (u m) (u n)).2.trans_lt (hN m hm n hn)⟩)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num)
  refine ⟨⟨x, y, (u N).side⟩, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hev : ∀ᶠ n in atTop, dist (u n) ⟨x, y, (u N).side⟩ =
      dist (u n).fst x + dist (u n).snd y := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hside : (u n).side = (u N).side := by
      by_contra hne
      have hge : 1 ≤ dist (u n) (u N) := by
        change 1 ≤ dist (u n).fst (u N).fst + dist (u n).snd (u N).snd +
          if (u n).side = (u N).side then 0 else 1
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hne]
        linarith [show (0 : ℝ) ≤ dist (u n).fst (u N).fst from dist_nonneg,
          show (0 : ℝ) ≤ dist (u n).snd (u N).snd from dist_nonneg]
      linarith [hN n hn N le_rfl]
    change dist (u n).fst x + dist (u n).snd y +
      (if (u n).side = (u N).side then (0 : ℝ) else 1) = dist (u n).fst x + dist (u n).snd y
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd hside h', add_zero]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  simpa using (tendsto_iff_dist_tendsto_zero.mp hx).add (tendsto_iff_dist_tendsto_zero.mp hy)

private lemma hasBUC_tagSet {X : Type*} [PseudoMetricSpace X] {A B : Set X} (hBUC : HasBUC A B)
    {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    HasBUC (tagSet A b₁) (tagSet B b₂) := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hprop⟩ := hBUC
  refine ⟨⟨⟨a₀, a₀, b₁⟩, ha₀, ha₀, rfl⟩, ⟨⟨b₀, b₀, b₂⟩, hb₀, hb₀, rfl⟩, ?_⟩
  intro x z w hx hz hw hbx hbz hxw hzw
  rw [setDist_tagSet ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ hb] at hxw hzw
  have hsplit : ∀ {u : ℕ → CoupledTag X}, (∀ n, u n ∈ tagSet A b₁) →
      Tendsto (fun n ↦ dist (u n) (w n)) atTop (𝓝 (2 * setDist A B + 1)) →
      Tendsto (fun n ↦ dist (u n).fst (w n).fst) atTop (𝓝 (setDist A B)) ∧
      Tendsto (fun n ↦ dist (u n).snd (w n).snd) atTop (𝓝 (setDist A B)) := by
    intro u hu huw
    have heq : ∀ n, dist (u n) (w n) = dist (u n).fst (w n).fst + dist (u n).snd (w n).snd + 1 :=
      fun n ↦ by
        change dist (u n).fst (w n).fst + dist (u n).snd (w n).snd +
          (if (u n).side = (w n).side then 0 else 1) = _
        rw [(hu n).2.2, (hw n).2.2, ite_eq_right_iff.mpr fun h' ↦ absurd h' hb]
    have h1 : Tendsto (fun n ↦ dist (u n) (w n) - (2 * setDist A B + 1)) atTop (𝓝 0) := by
      simpa using huw.sub_const (2 * setDist A B + 1)
    have hsum : Tendsto (fun n ↦ (dist (u n).fst (w n).fst - setDist A B) +
        (dist (u n).snd (w n).snd - setDist A B)) atTop (𝓝 0) :=
      h1.congr fun n ↦ by rw [heq n]; ring
    exact ⟨by simpa using (squeeze_zero
        (fun n ↦ sub_nonneg.mpr (setDist_le_dist (hu n).1 (hw n).1))
        (fun n ↦ le_add_of_nonneg_right (sub_nonneg.mpr (setDist_le_dist (hu n).2.1 (hw n).2.1)))
        hsum).add_const (setDist A B),
      by simpa using (squeeze_zero
        (fun n ↦ sub_nonneg.mpr (setDist_le_dist (hu n).2.1 (hw n).2.1))
        (fun n ↦ le_add_of_nonneg_left (sub_nonneg.mpr (setDist_le_dist (hu n).1 (hw n).1)))
        hsum).add_const (setDist A B)⟩
  have hbdd_f : ∀ {u : ℕ → CoupledTag X}, Bornology.IsBounded (range u) →
      Bornology.IsBounded (range fun n ↦ (u n).fst) := fun {u} hbu ↦ by
    obtain ⟨R, hR⟩ := hbu.subset_closedBall (u 0)
    exact isBounded_of_dist_eventually_le _ (u 0).fst 0 R fun n _ ↦
      (tagDist_coord_le (u n) (u 0)).1.trans (mem_closedBall.mp (hR ⟨n, rfl⟩))
  have hbdd_s : ∀ {u : ℕ → CoupledTag X}, Bornology.IsBounded (range u) →
      Bornology.IsBounded (range fun n ↦ (u n).snd) := fun {u} hbu ↦ by
    obtain ⟨R, hR⟩ := hbu.subset_closedBall (u 0)
    exact isBounded_of_dist_eventually_le _ (u 0).snd 0 R fun n _ ↦
      (tagDist_coord_le (u n) (u 0)).2.trans (mem_closedBall.mp (hR ⟨n, rfl⟩))
  have hlim1 := hprop (fun n ↦ (x n).fst) (fun n ↦ (z n).fst) (fun n ↦ (w n).fst)
    (fun n ↦ (hx n).1) (fun n ↦ (hz n).1) (fun n ↦ (hw n).1)
    (hbdd_f hbx) (hbdd_f hbz) (hsplit hx hxw).1 (hsplit hz hzw).1
  have hlim2 := hprop (fun n ↦ (x n).snd) (fun n ↦ (z n).snd) (fun n ↦ (w n).snd)
    (fun n ↦ (hx n).2.1) (fun n ↦ (hz n).2.1) (fun n ↦ (hw n).2.1)
    (hbdd_s hbx) (hbdd_s hbz) (hsplit hx hxw).2 (hsplit hz hzw).2
  have hlim_sum : Tendsto (fun n ↦ dist (x n).fst (z n).fst + dist (x n).snd (z n).snd)
      atTop (𝓝 0) := by simpa using hlim1.add hlim2
  refine hlim_sum.congr fun n ↦ ?_
  change _ = dist (x n).fst (z n).fst + dist (x n).snd (z n).snd +
    (if (x n).side = (z n).side then (0 : ℝ) else 1)
  have hside_eq : (x n).side = (z n).side := (hx n).2.2.trans (hz n).2.2.symm
  rw [ite_eq_left_iff.mpr fun h' ↦ absurd hside_eq h', add_zero]

private lemma isCyclicContraction_tagMap {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    {α β : ℝ} {F G : X × X → X} (hFG : IsCoupledCyclicContraction A B α β F G) :
    IsCyclicContraction (tagSet A false) (tagSet B true) (α + β) (tagMap F G) := by
  refine ⟨⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩, add_nonneg hFG.2.1 hFG.2.2.1, hFG.2.2.2.1, ?_⟩
  · refine ⟨?_, ?_, by simp [tagMap, hu.2.2]⟩
    · simp only [tagMap, hu.2.2, Bool.false_eq_true, ↓reduceIte]
      exact hFG.1.1 (mk_mem_prod hu.1 hu.2.1)
    · simp only [tagMap, hu.2.2, Bool.false_eq_true, ↓reduceIte]
      exact hFG.1.1 (mk_mem_prod hu.2.1 hu.1)
  · refine ⟨?_, ?_, by simp [tagMap, hv.2.2]⟩
    · simp only [tagMap, hv.2.2, ↓reduceIte]; exact hFG.1.2 (mk_mem_prod hv.1 hv.2.1)
    · simp only [tagMap, hv.2.2, ↓reduceIte]; exact hFG.1.2 (mk_mem_prod hv.2.1 hv.1)
  · intro u hu v hv
    rw [setDist_tagSet ⟨u.fst, hu.1⟩ ⟨v.fst, hv.1⟩ Bool.false_ne_true]
    have h1 := hFG.2.2.2.2 u.fst hu.1 u.snd hu.2.1 v.fst hv.1 v.snd hv.2.1
    have h2 := hFG.2.2.2.2 u.snd hu.2.1 u.fst hu.1 v.snd hv.2.1 v.fst hv.1
    change dist (tagMap F G u).fst (tagMap F G v).fst +
        dist (tagMap F G u).snd (tagMap F G v).snd +
        (if (tagMap F G u).side = (tagMap F G v).side then 0 else 1) ≤
      (α + β) * (dist u.fst v.fst + dist u.snd v.snd + if u.side = v.side then 0 else 1) +
        (1 - (α + β)) * (2 * setDist A B + 1)
    simp only [tagMap, hu.2.2, hv.2.2, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    linarith [show (α + β) * (dist u.fst v.fst + dist u.snd v.snd + 1) +
        (1 - (α + β)) * (2 * setDist A B + 1) =
      (α * dist u.fst v.fst + β * dist u.snd v.snd + (1 - (α + β)) * setDist A B) +
        (α * dist u.snd v.snd + β * dist u.fst v.fst + (1 - (α + β)) * setDist A B) + 1 by ring]

private lemma iterate_tagMap_eq {X : Type*} (F G : X × X → X) (p₀ : X × X) (n : ℕ) :
    (tagMap F G)^[n] ⟨p₀.1, p₀.2, false⟩ =
      ⟨(coupledIterate F G p₀ n).1, (coupledIterate F G p₀ n).2, decide (Odd n)⟩ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, coupledIterate, tagMap]
    rcases Nat.even_or_odd m with hev | hodd
    · have hnot : ¬ Odd m := Nat.not_odd_iff_even.mpr hev
      simp [hev, hnot, hev.add_one]
    · have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
      have hnot' : ¬ Odd (m + 1) := Nat.not_odd_iff_even.mpr hodd.add_one
      simp [hodd, hnot, hnot']

/-- Boundedness of the coupled Picard sequence `(xₙ, yₙ)` generated by a coupled cyclic
contraction starting from `p₀ ∈ A ×ˢ A`. -/
theorem isBounded_coupled_iterate_of_contraction {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} {α β : ℝ} {F G : X × X → X} (hFG : IsCoupledCyclicContraction A B α β F G)
    {p₀ : X × X} (hp₀ : p₀ ∈ A ×ˢ A) :
    Bornology.IsBounded (range fun n ↦ (coupledIterate F G p₀ n).1) ∧
    Bornology.IsBounded (range fun n ↦ (coupledIterate F G p₀ n).2) := by
  have hu₀ : (⟨p₀.1, p₀.2, false⟩ : CoupledTag X) ∈ tagSet A false := ⟨hp₀.1, hp₀.2, rfl⟩
  have horb := isBounded_iterate_of_isSuzukiCyclicContraction
    (isCyclicContraction_tagMap hFG).isSuzukiCyclicContraction (Or.inl hu₀)
  obtain ⟨R, hR⟩ := horb.subset_closedBall ⟨p₀.1, p₀.2, false⟩
  refine ⟨isBounded_of_dist_eventually_le _ p₀.1 0 R fun n _ ↦ ?_,
    isBounded_of_dist_eventually_le _ p₀.2 0 R fun n _ ↦ ?_⟩
  · have hmem := mem_closedBall.mp (hR ⟨n, rfl⟩)
    dsimp only at hmem; rw [iterate_tagMap_eq] at hmem; exact (tagDist_coord_le _ _).1.trans hmem
  · have hmem := mem_closedBall.mp (hR ⟨n, rfl⟩)
    dsimp only at hmem; rw [iterate_tagMap_eq] at hmem; exact (tagDist_coord_le _ _).2.trans hmem

/-- Existence of coupled best proximity points `(x, y) ∈ A × A` and `(u, v) ∈ B × B` with
`dist x u + dist y v = 2 * setDist A B` for coupled cyclic contractions under property `BUC`. -/
theorem exists_coupledBestProximityPt_of_hasBUC {X : Type*} [MetricSpace X] [CompleteSpace X]
    {A B : Set X} (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    (hBUC_AB : HasBUC A B) (hBUC_BA : HasBUC B A) {α β : ℝ} {F G : X × X → X}
    (hFG : IsCoupledCyclicContraction A B α β F G) :
    ∃ p q : X × X, IsCoupledBestProximityPt A B F p ∧ IsCoupledBestProximityPt B A G q ∧
      dist p.1 q.1 + dist p.2 q.2 = 2 * setDist A B := by
  have : CompleteSpace (CoupledTag X) := completeSpace_coupledTag
  have hT := isCyclicContraction_tagMap hFG
  have hBUC1 := hasBUC_tagSet hBUC_AB Bool.false_ne_true
  have hBUC2 := hasBUC_tagSet hBUC_BA Bool.false_ne_true.symm
  obtain ⟨⟨u, hu_best, _⟩, _, _, huniqB⟩ := existsUnique_bestProximityPt_of_hasBUC_contraction
    (isClosed_tagSet hA_closed false) (isClosed_tagSet hB_closed true) hBUC1 hT
  obtain ⟨v, hv_best, hv_uniq⟩ := huniqB hBUC2
  have hu_inv := suzuki_bestProximityPt_involution hBUC1 hT.isSuzukiCyclicContraction hu_best
  have hv_eq : tagMap F G u = v := hv_uniq (tagMap F G u)
    ⟨hT.1.1 hu_best.1, by rw [hu_inv, dist_comm, setDist_comm]; exact hu_best.2⟩
  have hd_tag : setDist (tagSet A false) (tagSet B true) = 2 * setDist A B + 1 :=
    setDist_tagSet hBUC_AB.1 hBUC_AB.2.1 Bool.false_ne_true
  have hu_dist : dist u.fst (F (u.fst, u.snd)) + dist u.snd (F (u.snd, u.fst)) =
      2 * setDist A B := by
    have h := hu_best.2; rw [hd_tag] at h
    change dist u.fst (tagMap F G u).fst + dist u.snd (tagMap F G u).snd +
      (if u.side = (tagMap F G u).side then 0 else 1) = 2 * setDist A B + 1 at h
    simp only [tagMap, hu_best.1.2.2, Bool.false_eq_true, ↓reduceIte] at h; linarith
  have hv_dist : dist v.fst (G (v.fst, v.snd)) + dist v.snd (G (v.snd, v.fst)) =
      2 * setDist B A := by
    have h := hv_best.2; rw [setDist_comm, hd_tag, setDist_comm A B] at h
    change dist v.fst (tagMap F G v).fst + dist v.snd (tagMap F G v).snd +
      (if v.side = (tagMap F G v).side then 0 else 1) = 2 * setDist B A + 1 at h
    simp only [tagMap, hv_best.1.2.2, Bool.true_eq_false, ↓reduceIte] at h; linarith
  have hp1 : dist u.fst (F (u.fst, u.snd)) = setDist A B := by
    linarith [setDist_le_dist hu_best.1.1 (hFG.1.1 (mk_mem_prod hu_best.1.1 hu_best.1.2.1)),
      setDist_le_dist hu_best.1.2.1 (hFG.1.1 (mk_mem_prod hu_best.1.2.1 hu_best.1.1))]
  have hq1 : dist v.fst (G (v.fst, v.snd)) = setDist B A := by
    linarith [setDist_le_dist hv_best.1.1 (hFG.1.2 (mk_mem_prod hv_best.1.1 hv_best.1.2.1)),
      setDist_le_dist hv_best.1.2.1 (hFG.1.2 (mk_mem_prod hv_best.1.2.1 hv_best.1.1))]
  refine ⟨(u.fst, u.snd), (v.fst, v.snd),
    ⟨hu_best.1.1, hu_best.1.2.1, hp1, by linarith⟩,
    ⟨hv_best.1.1, hv_best.1.2.1, hq1, by linarith⟩, ?_⟩
  have hvf : v.fst = F (u.fst, u.snd) := by
    have := congrArg CoupledTag.fst hv_eq; simpa [tagMap, hu_best.1.2.2] using this.symm
  have hvs : v.snd = F (u.snd, u.fst) := by
    have := congrArg CoupledTag.snd hv_eq; simpa [tagMap, hu_best.1.2.2] using this.symm
  rw [hvf, hvs]; linarith

/-- Existence of coupled best proximity points for coupled cyclic contractions under property `UC*`
(and hence also under property `UC`). -/
theorem exists_coupledBestProximityPt_of_hasUCStar {X : Type*} [MetricSpace X] [CompleteSpace X]
    {A B : Set X} (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    (hUCStar_AB : HasUCStar A B) (hUCStar_BA : HasUCStar B A) {α β : ℝ} {F G : X × X → X}
    (hFG : IsCoupledCyclicContraction A B α β F G) :
    ∃ p q : X × X, IsCoupledBestProximityPt A B F p ∧ IsCoupledBestProximityPt B A G q ∧
      dist p.1 q.1 + dist p.2 q.2 = 2 * setDist A B :=
  exists_coupledBestProximityPt_of_hasBUC hA_closed hB_closed
    hUCStar_AB.hasUC.hasBUC hUCStar_BA.hasUC.hasBUC hFG

end CoupledProximity

end Papers.arxiv_2303_05850
