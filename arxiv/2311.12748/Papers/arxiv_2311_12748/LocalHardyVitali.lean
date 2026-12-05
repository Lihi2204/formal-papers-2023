module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Kline, Antti V. Vähäkangas,
   "Characterization of the upper Assouad codimension", arXiv:2311.12748v1,
   https://arxiv.org/abs/2311.12748v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12748.MazyaTruncation
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Bounded-Overlap Vitali Covering for Truncation Complements

Whitney-type bounded-overlap $5r$-covering of $B(z, 2r) \setminus F$ by balls
$B(x_i, \mathrm{dist}(x_i, F) / 2)$, used in the proof of Theorem 4.2 of
*Characterization of the upper Assouad codimension*.

## Main declarations

- `Papers.arxiv_2311_12748.vitali_5r_cover_diff`: Countable Vitali $5r$-covering of
  $B(z, 2r) \setminus F$ with uniform multiplicity bound $c_\mu^6$.

## Source correspondence

- Theorem 4.2 (`\label{p.maz'ya_local}`, Vitali $5r$-covering step): `vitali_5r_cover_diff`.
-/

public section

namespace Papers.arxiv_2311_12748

open MeasureTheory Metric Set
open scoped ENNReal NNReal

section VitaliCover

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [OpensMeasurableSpace X] in
private lemma vitali_5r_ball_comp {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hdoub : ∀ (x : X) {ρ : ℝ}, 0 < ρ →
      μ (Metric.ball x (2 * ρ)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ρ))
    {F : Set X} (hF : IsClosed F) {z : X} (hzF : z ∈ F) {x y : X}
    (hxF : x ∉ F) (hxy : y ∈ Metric.ball x (Metric.infDist x F / 2)) :
    Metric.ball x (Metric.infDist x F / 10) ⊆ Metric.ball y (2 * Metric.infDist y F) ∧
      μ (Metric.ball y (2 * Metric.infDist y F)) ≤
        ENNReal.ofReal (c_μ ^ 6) * μ (Metric.ball x (Metric.infDist x F / 10)) := by
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  have hinf_x_pos : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos ⟨z, hzF⟩).mp hxF
  have hdist_xy : dist y x < Metric.infDist x F / 2 := Metric.mem_ball.mp hxy
  have hinf_le : Metric.infDist y F ≤ (3 / 2) * Metric.infDist x F := by
    have htri : Metric.infDist y F ≤ Metric.infDist x F + dist y x :=
      Metric.infDist_le_infDist_add_dist
    linarith
  have hinf_ge : Metric.infDist x F / 2 ≤ Metric.infDist y F := by
    have htri : Metric.infDist x F ≤ Metric.infDist y F + dist x y :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_comm] at htri; linarith
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [Metric.mem_ball] at hw ⊢
    calc dist w y ≤ dist w x + dist x y := dist_triangle w x y
      _ < Metric.infDist x F / 10 + Metric.infDist x F / 2 := by
        rw [dist_comm x y]; exact add_lt_add hw hdist_xy
      _ = (3 / 5) * Metric.infDist x F := by ring
      _ ≤ (6 / 5) * Metric.infDist y F := by linarith
      _ < 2 * Metric.infDist y F := by linarith
  · have hsub_big :
        Metric.ball y (2 * Metric.infDist y F) ⊆
          Metric.ball x ((2 : ℝ) ^ (6 : ℕ) * (Metric.infDist x F / 10)) := by
      intro w hw
      rw [Metric.mem_ball] at hw ⊢
      calc dist w x ≤ dist w y + dist y x := dist_triangle w y x
        _ < 2 * Metric.infDist y F + Metric.infDist x F / 2 := add_lt_add hw hdist_xy
        _ ≤ 2 * ((3 / 2) * Metric.infDist x F) + Metric.infDist x F / 2 := by linarith
        _ = (7 / 2) * Metric.infDist x F := by ring
        _ < (2 : ℝ) ^ (6 : ℕ) * (Metric.infDist x F / 10) := by norm_num; linarith
    calc μ (Metric.ball y (2 * Metric.infDist y F))
      _ ≤ μ (Metric.ball x ((2 : ℝ) ^ (6 : ℕ) * (Metric.infDist x F / 10))) :=
        measure_mono hsub_big
      _ ≤ ENNReal.ofReal (c_μ ^ 6) * μ (Metric.ball x (Metric.infDist x F / 10)) :=
        measure_ball_two_pow_mul_le hc0.le hdoub 6 x (by positivity)

/-- Bounded-overlap Vitali $5r$-covering of `ball z (2 * r) \ F` by `ball x (infDist x F / 2)`. -/
theorem vitali_5r_cover_diff {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (Metric.ball x ρ))
    (hball_fin : ∀ (x : X) {ρ : ℝ}, 0 < ρ → μ (Metric.ball x ρ) < ⊤)
    (hdoub : ∀ (x : X) {ρ : ℝ}, 0 < ρ →
      μ (Metric.ball x (2 * ρ)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ρ))
    {F : Set X} (hF : IsClosed F) {z : X} (hzF : z ∈ F) {r : ℝ} :
    ∃ u : Set X, u.Countable ∧ u ⊆ Metric.ball z (2 * r) \ F ∧
      (Metric.ball z (2 * r) \ F ⊆ ⋃ x ∈ u, Metric.ball x (Metric.infDist x F / 2)) ∧
      ∀ y : X,
        (∑' x : u,
          (Metric.ball (x : X) (Metric.infDist (x : X) F / 2)).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) y) ≤ ENNReal.ofReal (c_μ ^ 6) := by
  have hSecondCount : SecondCountableTopology X :=
    secondCountableTopology_of_openBall_doubling hcμ hball_pos hball_fin hdoub z
  let S : Set X := Metric.ball z (2 * r) \ F
  let ρ : X → ℝ := fun x ↦ Metric.infDist x F / 10
  have hρ_pos : ∀ x ∈ S, 0 < ρ x := by
    intro x hx
    have hpos : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos ⟨z, hzF⟩).mp hx.2
    dsimp [ρ]; positivity
  have hρ_le : ∀ x ∈ S, ρ x ≤ r / 5 := by
    intro x hx
    have hle : Metric.infDist x F ≤ dist x z := Metric.infDist_le_dist_of_mem hzF
    have hlt : dist x z < 2 * r := Metric.mem_ball.mp hx.1
    dsimp [ρ]; linarith
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball S (fun x ↦ x) ρ (r / 5)
      hρ_le 5 (by norm_num : (3 : ℝ) < 5)
  have hu_count : u.Countable := by
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
    have hex : ∀ x : u, ∃ d : X, d ∈ D ∧ d ∈ Metric.ball (x : X) (ρ (x : X)) := by
      intro x
      obtain ⟨d, hd_ball, hdD⟩ := hD_dense.inter_open_nonempty (Metric.ball (x : X) (ρ (x : X)))
        Metric.isOpen_ball ⟨(x : X), Metric.mem_ball_self (hρ_pos x (hu_sub x.2))⟩
      exact ⟨d, hdD, hd_ball⟩
    choose d hdD hd_ball using hex
    have hinj : Function.Injective fun x : u ↦ (⟨d x, hdD x⟩ : D) := by
      intro x₁ x₂ h_eq
      by_contra hne
      have hne' : (x₁ : X) ≠ (x₂ : X) := fun h ↦ hne (Subtype.ext h)
      have hdisj := hu_disj x₁.2 x₂.2 hne'
      have hd_eq : d x₁ = d x₂ := congrArg Subtype.val h_eq
      exact Set.disjoint_left.mp hdisj (hd_ball x₁) (hd_eq ▸ hd_ball x₂)
    have hD_cnt : Countable D := Set.countable_coe_iff.mpr hD_count
    exact Set.countable_coe_iff.mp (hinj.countable)
  have hS_cov : S ⊆ ⋃ x ∈ u, Metric.ball x (Metric.infDist x F / 2) := by
    intro a ha
    obtain ⟨b, hbu, hsub⟩ := hu_cov a ha
    refine mem_iUnion₂.mpr ⟨b, hbu, ?_⟩
    have h5 : 5 * ρ b = Metric.infDist b F / 2 := by dsimp [ρ]; ring
    rw [← h5]
    exact hsub (Metric.mem_ball_self (hρ_pos a ha))
  refine ⟨u, hu_count, hu_sub, hS_cov, fun y ↦ ?_⟩
  let f : u → ℝ≥0∞ := fun x ↦
    (Metric.ball (x : X) (Metric.infDist (x : X) F / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y
  by_cases hy_any : ∃ x : u, y ∈ Metric.ball (x : X) (Metric.infDist (x : X) F / 2)
  · obtain ⟨x₀, hx₀y⟩ := hy_any
    have hx₀_inf_pos : 0 < Metric.infDist (x₀ : X) F :=
      (hF.notMem_iff_infDist_pos ⟨z, hzF⟩).mp (hu_sub x₀.2).2
    have hyF_pos : 0 < Metric.infDist y F := by
      have htri : Metric.infDist (x₀ : X) F ≤ Metric.infDist y F + dist (x₀ : X) y :=
        Metric.infDist_le_infDist_add_dist
      have hdist : dist (x₀ : X) y < Metric.infDist (x₀ : X) F / 2 := by
        rw [dist_comm]; exact Metric.mem_ball.mp hx₀y
      linarith
    let R_y : ℝ := 2 * Metric.infDist y F
    have hRy_pos : 0 < R_y := by dsimp [R_y]; positivity
    have hμy_pos : 0 < μ (Metric.ball y R_y) := hball_pos y hRy_pos
    have hμy_top : μ (Metric.ball y R_y) < ⊤ := hball_fin y hRy_pos
    have h_ball_comp : ∀ x : u, y ∈ Metric.ball (x : X) (Metric.infDist (x : X) F / 2) →
        Metric.ball (x : X) (ρ (x : X)) ⊆ Metric.ball y R_y ∧
          μ (Metric.ball y R_y) ≤
            ENNReal.ofReal (c_μ ^ 6) * μ (Metric.ball (x : X) (ρ (x : X))) :=
      fun x hxy ↦ vitali_5r_ball_comp hcμ hdoub hF hzF (hu_sub x.2).2 hxy
    classical
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let s_hit : Finset u := s.filter fun x ↦ y ∈ Metric.ball (x : X) (Metric.infDist (x : X) F / 2)
    have hsum_eq : ∑ x ∈ s, f x = (s_hit.card : ℝ≥0∞) := by
      have h1 : ∑ x ∈ s, f x = ∑ x ∈ s_hit, (1 : ℝ≥0∞) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : y ∈ Metric.ball (x : X) (Metric.infDist (x : X) F / 2)
        · simp [f, hx]
        · simp [f, hx]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    have h_card_mul : (s_hit.card : ℝ≥0∞) * μ (Metric.ball y R_y) ≤
        ENNReal.ofReal (c_μ ^ 6) * μ (Metric.ball y R_y) := by
      have h_each : ∀ x ∈ s_hit,
          μ (Metric.ball y R_y) ≤ ENNReal.ofReal (c_μ ^ 6) * μ (Metric.ball (x : X) (ρ (x : X))) :=
        fun x hx ↦ (h_ball_comp x (Finset.mem_filter.mp hx).2).2
      have h_disj_s : (s_hit : Set u).PairwiseDisjoint
          fun x : u ↦ Metric.ball (x : X) (ρ (x : X)) := by
        intro x₁ _ x₂ _ hne
        exact hu_disj x₁.2 x₂.2 (fun h ↦ hne (Subtype.ext h))
      have h_union_sub : (⋃ x ∈ s_hit, Metric.ball (x : X) (ρ (x : X))) ⊆ Metric.ball y R_y := by
        rw [iUnion₂_subset_iff]
        intro x hx
        exact (h_ball_comp x (Finset.mem_filter.mp hx).2).1
      calc (s_hit.card : ℝ≥0∞) * μ (Metric.ball y R_y)
        _ = ∑ _ ∈ s_hit, μ (Metric.ball y R_y) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ s_hit, ENNReal.ofReal (c_μ ^ 6) * μ (Metric.ball (x : X) (ρ (x : X))) :=
          Finset.sum_le_sum h_each
        _ = ENNReal.ofReal (c_μ ^ 6) * ∑ x ∈ s_hit, μ (Metric.ball (x : X) (ρ (x : X))) :=
          (Finset.mul_sum _ _ _).symm
        _ = ENNReal.ofReal (c_μ ^ 6) * μ (⋃ x ∈ s_hit, Metric.ball (x : X) (ρ (x : X))) := by
          rw [measure_biUnion_finset h_disj_s fun _ _ ↦ Metric.isOpen_ball.measurableSet]
        _ ≤ ENNReal.ofReal (c_μ ^ 6) * μ (Metric.ball y R_y) :=
          mul_le_mul_right (measure_mono h_union_sub) _
    exact (ENNReal.mul_le_mul_iff_left hμy_pos.ne' hμy_top.ne).mp h_card_mul
  · push Not at hy_any
    simp [hy_any]

end VitaliCover

end Papers.arxiv_2311_12748
