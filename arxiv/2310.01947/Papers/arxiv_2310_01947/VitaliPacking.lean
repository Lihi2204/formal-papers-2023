module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henna Koivusalo, Jason Levesley, Benjamin Ward, Xintian Zhang, "The dimension of the set of
psi-badly approximable points in all ambient dimensions; on a question of Beresnevich and Velani",
arXiv:2310.01947 (v1), https://arxiv.org/abs/2310.01947. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Lebesgue Box Volumes, Vitali Ball Packing, and Disjoint Ball Counting

This module develops the metric-measure packing primitives on `Fin d → ℝ` (equipped with the
supremum norm) needed for constructing Cantor subsets of $\psi$-badly approximable points in all
ambient dimensions:

- Exact Lebesgue volume formulas for closed and open sup-norm balls on `Fin d → ℝ`, together with
  radial scaling.
- Center separation for disjoint open balls in real seminormed vector spaces.
- The finite disjoint Vitali ball-packing lemma inside a closed sup-norm ball from a positive
  `limsup` density lower bound.
- The disjoint-ball counting bound (comparing a pairwise disjoint family of enlarged balls
  intersecting a test ball against the `5`-times dilation of the test ball).
- A concrete planar non-vacuity witness on `Fin 2 → ℝ`.

## Main declarations

- `Papers.«arxiv-2310.01947».volume_closedBall_pi`: Lebesgue measure of a closed sup-norm ball on
  `Fin d → ℝ`.
- `Papers.«arxiv-2310.01947».volume_ball_pi`: Lebesgue measure of an open sup-norm ball on
  `Fin d → ℝ`.
- `Papers.«arxiv-2310.01947».volume_ball_mul`: scaling of Lebesgue measure of an open sup-norm ball
  under positive radius dilation.
- `Papers.«arxiv-2310.01947».add_le_dist_of_disjoint_ball`: disjoint open balls in a real
  seminormed vector space satisfy `r₁ + r₂ ≤ dist c₁ c₂`.
- `Papers.«arxiv-2310.01947».vitali_ball_packing`: extraction of a finite pairwise disjoint
  subfamily of balls with indices `≥ G`, contained in `Metric.ball z R`, and capturing at least a
  `C * 5⁻¹ ^ d * 4⁻¹` proportion of the volume of `Metric.closedBall z R`.
- `Papers.«arxiv-2310.01947».sum_volume_ball_le_five_mul_of_pairwiseDisjoint`: pairwise disjoint
  balls whose quarter-sized shrunken sub-balls hit a fixed test ball `Metric.ball y rF` (at least
  twice) fit inside `Metric.ball y (5 * rF)` and have total volume at most `5 ^ d` times that of
  `Metric.ball y rF`.
- `Papers.«arxiv-2310.01947».planarGridCoord`, `Papers.«arxiv-2310.01947».planarGridCenter`,
  `Papers.«arxiv-2310.01947».planarGridRadius`,
  `Papers.«arxiv-2310.01947».vitali_ball_packing_fin_two_witness`: concrete non-vacuity witness
  instantiating `Papers.«arxiv-2310.01947».vitali_ball_packing` on a dyadic grid sequence covering
  `Metric.closedBall (0 : Fin 2 → ℝ) 1`.

## Source correspondence

`compiler.tex` (`arXiv:2310.01947v1`):
- `\label{TGI}` (Lemma 7, lines 860–934): `Papers.«arxiv-2310.01947».vitali_ball_packing`.
- Line 1122 (`\eqref{F count}`, citing Beresnevich–Velani 2006 Lemma 7):
  `Papers.«arxiv-2310.01947».sum_volume_ball_le_five_mul_of_pairwiseDisjoint`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_01947

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-! ### 1. Volume Formulas and Ball Separation -/

section BallVolumeAndSeparation

/-- The Lebesgue volume of a closed sup-norm ball `Metric.closedBall z r` in `Fin d → ℝ`
equals `ENNReal.ofReal ((2 * r) ^ d)` whenever `0 ≤ r`. -/
theorem volume_closedBall_pi {d : ℕ} (z : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall z r) = ENNReal.ofReal ((2 * r) ^ d) := by
  rw [Real.volume_pi_closedBall z hr, Fintype.card_fin]

/-- The Lebesgue volume of an open sup-norm ball `Metric.ball z r` in `Fin d → ℝ` equals
`ENNReal.ofReal ((2 * r) ^ d)` whenever `0 < r`. -/
theorem volume_ball_pi {d : ℕ} (z : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball z r) = ENNReal.ofReal ((2 * r) ^ d) := by
  rw [Real.volume_pi_ball z hr, Fintype.card_fin]

/-- Scaling a positive-radius open sup-norm ball in `Fin d → ℝ` by `k > 0` multiplies its
Lebesgue volume by `ENNReal.ofReal (k ^ d)`. -/
theorem volume_ball_mul {d : ℕ} (z : Fin d → ℝ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    volume (Metric.ball z (k * r)) = ENNReal.ofReal (k ^ d) * volume (Metric.ball z r) := by
  rw [volume_ball_pi z (mul_pos hk hr), volume_ball_pi z hr,
    ← ENNReal.ofReal_mul (pow_nonneg hk.le d)]
  congr 1
  ring

/-- In any real seminormed vector space, two disjoint open balls of positive radii have center
distance at least the sum of their radii. -/
theorem add_le_dist_of_disjoint_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c₁ c₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂)) :
    r₁ + r₂ ≤ dist c₁ c₂ :=
  (disjoint_ball_ball_iff hr₁ hr₂).1 hdisj

end BallVolumeAndSeparation

/-! ### 2. Vitali Ball-Packing Lemma -/

section VitaliBallPacking

/-- Given a sequence of open sup-norm balls `Metric.ball (c i) (r i)` in `Fin d → ℝ` with radii
tending to `0` whose `limsup` captures at least a `C > 0` proportion of the volume of
`Metric.closedBall z R` (`R > 0`), and any index threshold `G : ℕ`, there exists a finite set
`T : Finset ℕ` of indices `i ≥ G` with positive radii `0 < r i` whose balls are pairwise disjoint,
contained in `Metric.ball z R`, and satisfy
`ENNReal.ofReal (C * (5 : ℝ)⁻¹ ^ d * (4 : ℝ)⁻¹) * volume (Metric.closedBall z R) ≤
volume (⋃ i ∈ T, Metric.ball (c i) (r i))`. -/
theorem vitali_ball_packing {d : ℕ} (z : Fin d → ℝ) {R : ℝ} (hR : 0 < R)
    (c : ℕ → (Fin d → ℝ)) (r : ℕ → ℝ) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {C : ℝ} (hC : 0 < C)
    (hmeas : ENNReal.ofReal C * volume (Metric.closedBall z R) ≤
      volume (Metric.closedBall z R ∩
        Filter.limsup (fun i ↦ Metric.ball (c i) (r i)) Filter.atTop))
    (G : ℕ) :
    ∃ T : Finset ℕ, (∀ i ∈ T, G ≤ i ∧ 0 < r i) ∧
      (T : Set ℕ).PairwiseDisjoint (fun i ↦ Metric.ball (c i) (r i)) ∧
      (∀ i ∈ T, Metric.ball (c i) (r i) ⊆ Metric.ball z R) ∧
      ENNReal.ofReal (C * (5 : ℝ)⁻¹ ^ d * (4 : ℝ)⁻¹) * volume (Metric.closedBall z R) ≤
        volume (⋃ i ∈ T, Metric.ball (c i) (r i)) := by
  classical
  set V : ℝ≥0∞ := volume (Metric.closedBall z R)
  have hV_eq : V = ENNReal.ofReal ((2 * R) ^ d) := volume_closedBall_pi z hR.le
  have hV_pos : 0 < V := by
    rw [hV_eq, ENNReal.ofReal_pos]
    positivity
  have hV_ne_zero : V ≠ 0 := hV_pos.ne'
  have hV_ne_top : V ≠ ⊤ := by
    rw [hV_eq]
    exact ENNReal.ofReal_ne_top
  -- Choose `0 < δ < R` so the outer shell `closedBall z R \ closedBall z (R - δ)` has volume
  -- at most `(C / 2) * V`.
  let f : ℝ → ℝ := fun t ↦ 1 - ((R - t) / R) ^ d
  have hf_cont : Continuous f := by fun_prop
  have hf0 : f 0 = 0 := by simp [f, hR.ne']
  have hf_tend : Tendsto f (𝓝 0) (𝓝 0) := by
    simpa only [hf0] using (hf_cont.continuousAt (x := 0)).tendsto
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t < R ∧ f t < C / 2 :=
    Filter.Eventually.and (Iio_mem_nhds hR)
      (hf_tend.eventually (gt_mem_nhds (half_pos hC)))
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.1 hev
  let δ : ℝ := min (ε / 2) (R / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos hR)
  have hδ_lt : δ < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hδ_lt_ε : dist δ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  have hfδ : 1 - ((R - δ) / R) ^ d < C / 2 := (hε hδ_lt_ε).2
  let I_in : Set (Fin d → ℝ) := Metric.closedBall z (R - δ)
  have hRδ_pos : 0 < R - δ := sub_pos.2 hδ_lt
  have hI_sub : I_in ⊆ Metric.closedBall z R :=
    Metric.closedBall_subset_closedBall (sub_le_self R hδ_pos.le)
  have hI_ne_top : volume I_in ≠ ⊤ := by
    rw [volume_closedBall_pi z hRδ_pos.le]
    exact ENNReal.ofReal_ne_top
  have hdiff_le : volume (Metric.closedBall z R \ I_in) ≤ ENNReal.ofReal (C / 2) * V := by
    rw [measure_sdiff hI_sub measurableSet_closedBall.nullMeasurableSet hI_ne_top]
    rw [volume_closedBall_pi z hR.le, volume_closedBall_pi z hRδ_pos.le,
      ← ENNReal.ofReal_sub _ (pow_nonneg (mul_nonneg zero_le_two hRδ_pos.le) d)]
    have hmul : (R - δ) / R * (2 * R) = 2 * (R - δ) := by
      field_simp [hR.ne']
    have hdiff_real : (2 * R) ^ d - (2 * (R - δ)) ^ d =
        (1 - ((R - δ) / R) ^ d) * (2 * R) ^ d := by
      rw [sub_mul, one_mul, ← mul_pow, hmul]
    rw [hdiff_real, hV_eq, ← ENNReal.ofReal_mul (half_pos hC).le]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hfδ.le (pow_nonneg (by positivity) d))
  let L : Set (Fin d → ℝ) := Filter.limsup (fun i ↦ Metric.ball (c i) (r i)) Filter.atTop
  have hcover_split :
      Metric.closedBall z R ∩ L ⊆ (I_in ∩ L) ∪ (Metric.closedBall z R \ I_in) := by
    intro x hx
    by_cases hx_in : x ∈ I_in
    · exact Or.inl ⟨hx_in, hx.2⟩
    · exact Or.inr ⟨hx.1, hx_in⟩
  have hhalf_ne_top : ENNReal.ofReal (C / 2) * V ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_ne_top
  have hI_meas : ENNReal.ofReal (C / 2) * V ≤ volume (I_in ∩ L) := by
    have hsum_le : ENNReal.ofReal (C / 2) * V + ENNReal.ofReal (C / 2) * V ≤
        volume (I_in ∩ L) + ENNReal.ofReal (C / 2) * V := by
      calc
        ENNReal.ofReal (C / 2) * V + ENNReal.ofReal (C / 2) * V
            = ENNReal.ofReal C * V := by
                rw [← add_mul, ← ENNReal.ofReal_add (half_pos hC).le (half_pos hC).le, add_halves]
        _ ≤ volume (Metric.closedBall z R ∩ L) := hmeas
        _ ≤ volume ((I_in ∩ L) ∪ (Metric.closedBall z R \ I_in)) := measure_mono hcover_split
        _ ≤ volume (I_in ∩ L) + volume (Metric.closedBall z R \ I_in) := measure_union_le _ _
        _ ≤ volume (I_in ∩ L) + ENNReal.ofReal (C / 2) * V := by gcongr
    exact (ENNReal.add_le_add_iff_right hhalf_ne_top).1 hsum_le
  -- Restrict to large indices `i ≥ G'` so every ball hitting `I_in` has `r i < δ / 2`
  -- and therefore lies inside `Metric.ball z R`.
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hr_tend.eventually (gt_mem_nhds (half_pos hδ_pos)))
  let G' : ℕ := max G i₀
  let 𝒯 : Set ℕ := {i : ℕ | G' ≤ i ∧ 0 < r i ∧ (Metric.ball (c i) (r i) ∩ I_in).Nonempty}
  have h𝒯_prop : ∀ i ∈ 𝒯, G ≤ i ∧ 0 < r i ∧ r i ≤ δ / 2 ∧
      Metric.ball (c i) (r i) ⊆ Metric.ball z R := by
    intro i hi
    have hGi : G ≤ i := (le_max_left G i₀).trans hi.1
    have hri_pos : 0 < r i := hi.2.1
    have hri_lt : r i < δ / 2 := hi₀ i ((le_max_right G i₀).trans hi.1)
    refine ⟨hGi, hri_pos, hri_lt.le, fun x hx ↦ ?_⟩
    obtain ⟨w, hw_ball, hw_in⟩ := hi.2.2
    have hxw : dist x w < 2 * r i := by
      calc
        dist x w ≤ dist x (c i) + dist (c i) w := dist_triangle _ _ _
        _ < r i + r i := add_lt_add (mem_ball.1 hx) (mem_ball'.1 hw_ball)
        _ = 2 * r i := (two_mul (r i)).symm
    have hwz : dist w z ≤ R - δ := mem_closedBall.1 hw_in
    rw [mem_ball]
    calc
      dist x z ≤ dist x w + dist w z := dist_triangle _ _ _
      _ < 2 * r i + (R - δ) := add_lt_add_of_lt_of_le hxw hwz
      _ ≤ 2 * (δ / 2) + (R - δ) := by gcongr
      _ = R := by ring
  have hI_cov : I_in ∩ L ⊆ ⋃ i ∈ 𝒯, Metric.ball (c i) (r i) := by
    intro x ⟨hx_in, hx_L⟩
    have hfreq : ∃ᶠ i in Filter.atTop, x ∈ Metric.ball (c i) (r i) :=
      Filter.mem_limsup_iff_frequently_mem.1 hx_L
    obtain ⟨i, hi_ge, hx_ball⟩ := (Filter.frequently_atTop.1 hfreq) G'
    have hri_pos : 0 < r i := dist_nonneg.trans_lt (mem_ball.1 hx_ball)
    exact mem_biUnion ⟨hi_ge, hri_pos, ⟨x, hx_ball, hx_in⟩⟩ hx_ball
  obtain ⟨𝒰, h𝒰_sub, h𝒰_disj, h𝒰_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball 𝒯 c r (δ / 2)
      (fun i hi ↦ (h𝒯_prop i hi).2.2.1) 5 (by norm_num)
  have hI_cov_enl : I_in ∩ L ⊆ ⋃ j ∈ 𝒰, Metric.ball (c j) (5 * r j) := by
    refine hI_cov.trans (iUnion₂_subset fun i hi ↦ ?_)
    obtain ⟨j, hj, hij⟩ := h𝒰_cov i hi
    exact hij.trans (subset_biUnion_of_mem (u := fun j ↦ Metric.ball (c j) (5 * r j)) hj)
  have htsum_bound : ENNReal.ofReal (C / 2) * V ≤
      ENNReal.ofReal ((5 : ℝ) ^ d) * ∑' j : 𝒰, volume (Metric.ball (c j.1) (r j.1)) := by
    calc
      ENNReal.ofReal (C / 2) * V ≤ volume (I_in ∩ L) := hI_meas
      _ ≤ volume (⋃ j ∈ 𝒰, Metric.ball (c j) (5 * r j)) := measure_mono hI_cov_enl
      _ ≤ ∑' j : 𝒰, volume (Metric.ball (c j.1) (5 * r j.1)) :=
          measure_biUnion_le volume (Set.to_countable 𝒰) _
      _ = ∑' j : 𝒰, ENNReal.ofReal ((5 : ℝ) ^ d) * volume (Metric.ball (c j.1) (r j.1)) := by
          refine tsum_congr fun j ↦ ?_
          exact volume_ball_mul (c j.1) (by norm_num) (h𝒯_prop j.1 (h𝒰_sub j.2)).2.1
      _ = ENNReal.ofReal ((5 : ℝ) ^ d) * ∑' j : 𝒰, volume (Metric.ball (c j.1) (r j.1)) :=
          ENNReal.tsum_mul_left
  have hmul_inv : ENNReal.ofReal ((5 : ℝ)⁻¹ ^ d) * ENNReal.ofReal ((5 : ℝ) ^ d) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow,
      ENNReal.ofReal_one]
  have htsum_div : ENNReal.ofReal (C * (5 : ℝ)⁻¹ ^ d * (2 : ℝ)⁻¹) * V ≤
      ∑' j : 𝒰, volume (Metric.ball (c j.1) (r j.1)) := by
    have hstep : ENNReal.ofReal ((5 : ℝ)⁻¹ ^ d) * (ENNReal.ofReal (C / 2) * V) ≤
        ENNReal.ofReal ((5 : ℝ)⁻¹ ^ d) *
          (ENNReal.ofReal ((5 : ℝ) ^ d) * ∑' j : 𝒰, volume (Metric.ball (c j.1) (r j.1))) := by
      gcongr
    have hLHS : ENNReal.ofReal ((5 : ℝ)⁻¹ ^ d) * (ENNReal.ofReal (C / 2) * V) =
        ENNReal.ofReal (C * (5 : ℝ)⁻¹ ^ d * (2 : ℝ)⁻¹) * V := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
    have hRHS : ENNReal.ofReal ((5 : ℝ)⁻¹ ^ d) *
        (ENNReal.ofReal ((5 : ℝ) ^ d) * ∑' j : 𝒰, volume (Metric.ball (c j.1) (r j.1))) =
        ∑' j : 𝒰, volume (Metric.ball (c j.1) (r j.1)) := by
      rw [← mul_assoc, hmul_inv, one_mul]
    rwa [hLHS, hRHS] at hstep
  have hlt_tsum : ENNReal.ofReal (C * (5 : ℝ)⁻¹ ^ d * (4 : ℝ)⁻¹) * V <
      ∑' j : 𝒰, volume (Metric.ball (c j.1) (r j.1)) := by
    have hreal_lt : C * (5 : ℝ)⁻¹ ^ d * (4 : ℝ)⁻¹ < C * (5 : ℝ)⁻¹ ^ d * (2 : ℝ)⁻¹ := by
      have hpos : 0 < C * (5 : ℝ)⁻¹ ^ d := by positivity
      linarith
    have hENN_lt : ENNReal.ofReal (C * (5 : ℝ)⁻¹ ^ d * (4 : ℝ)⁻¹) <
        ENNReal.ofReal (C * (5 : ℝ)⁻¹ ^ d * (2 : ℝ)⁻¹) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hreal_lt
    exact (ENNReal.mul_lt_mul_left hV_ne_zero hV_ne_top hENN_lt).trans_le htsum_div
  rw [tsum_eq_iSup_sum] at hlt_tsum
  obtain ⟨S, hS⟩ := lt_iSup_iff.1 hlt_tsum
  let T : Finset ℕ := S.map ⟨Subtype.val, Subtype.coe_injective⟩
  have hT_sub_𝒰 : (T : Set ℕ) ⊆ 𝒰 := by
    intro i hi
    rcases Finset.mem_map.1 (Finset.mem_coe.1 hi) with ⟨j, _, rfl⟩
    exact j.2
  have hT_disj : (T : Set ℕ).PairwiseDisjoint (fun i ↦ Metric.ball (c i) (r i)) :=
    h𝒰_disj.subset hT_sub_𝒰
  refine ⟨T, fun i hi ↦ ?_, hT_disj, fun i hi ↦ ?_, ?_⟩
  · have hi𝒯 := h𝒰_sub (hT_sub_𝒰 hi)
    exact ⟨(h𝒯_prop i hi𝒯).1, (h𝒯_prop i hi𝒯).2.1⟩
  · exact (h𝒯_prop i (h𝒰_sub (hT_sub_𝒰 hi))).2.2.2
  · rw [measure_biUnion_finset hT_disj (fun _ _ ↦ measurableSet_ball), Finset.sum_map]
    exact hS.le

end VitaliBallPacking

/-! ### 3. Disjoint Ball Counting Helper -/

section DisjointBallCounting

/-- Given a finite family of pairwise disjoint open sup-norm balls `Metric.ball (c i) (r i)`
(`i ∈ T`) in `Fin d → ℝ`, smaller concentric balls `Metric.ball (c i) (rτ i)` satisfying
`0 < rτ i` and `4 * rτ i ≤ r i`, and a test ball `Metric.ball y rF` (`0 < rF`) intersecting
at least two of the shrunken balls `Metric.ball (c i) (rτ i)`, every `i ∈ T` whose shrunken ball
hits `Metric.ball y rF` satisfies `Metric.ball (c i) (r i) ⊆ Metric.ball y (5 * rF)`, and the
total volume of these full balls is at most
`ENNReal.ofReal ((5 : ℝ) ^ d) * volume (Metric.ball y rF)`. -/
theorem sum_volume_ball_le_five_mul_of_pairwiseDisjoint {ι : Type*} {d : ℕ}
    (y : Fin d → ℝ) {rF : ℝ} (hrF : 0 < rF) (T : Finset ι)
    (c : ι → (Fin d → ℝ)) (r rτ : ι → ℝ)
    (hdisj : (T : Set ι).PairwiseDisjoint (fun i ↦ Metric.ball (c i) (r i)))
    (hr : ∀ i ∈ T, 0 < rτ i ∧ 4 * rτ i ≤ r i)
    (htwo : ∃ i₁ ∈ T, ∃ i₂ ∈ T, i₁ ≠ i₂ ∧
      (Metric.ball (c i₁) (rτ i₁) ∩ Metric.ball y rF).Nonempty ∧
      (Metric.ball (c i₂) (rτ i₂) ∩ Metric.ball y rF).Nonempty) :
    let F := by
      classical
      exact T.filter fun i ↦ (Metric.ball (c i) (rτ i) ∩ Metric.ball y rF).Nonempty
    (∀ i ∈ F, Metric.ball (c i) (r i) ⊆ Metric.ball y (5 * rF)) ∧
      ∑ i ∈ F, volume (Metric.ball (c i) (r i)) ≤
        ENNReal.ofReal ((5 : ℝ) ^ d) * volume (Metric.ball y rF) := by
  classical
  intro F
  obtain ⟨i₁, hi₁T, i₂, hi₂T, hi₁₂, hi₁_hit, hi₂_hit⟩ := htwo
  have hsub : ∀ i ∈ F, Metric.ball (c i) (r i) ⊆ Metric.ball y (5 * rF) := by
    intro i hiF x hx
    have hiT : i ∈ T := (Finset.mem_filter.1 hiF).1
    have hi_hit : (Metric.ball (c i) (rτ i) ∩ Metric.ball y rF).Nonempty :=
      (Finset.mem_filter.1 hiF).2
    have ⟨hriτ_pos, hri_bound⟩ := hr i hiT
    have hri_pos : 0 < r i := by linarith
    obtain ⟨j, hjT, hij, hj_hit⟩ : ∃ j ∈ T, i ≠ j ∧
        (Metric.ball (c j) (rτ j) ∩ Metric.ball y rF).Nonempty := by
      by_cases h_eq : i = i₁
      · exact ⟨i₂, hi₂T, h_eq ▸ hi₁₂, hi₂_hit⟩
      · exact ⟨i₁, hi₁T, h_eq, hi₁_hit⟩
    have ⟨hrjτ_pos, hrj_bound⟩ := hr j hjT
    have hrj_pos : 0 < r j := by linarith
    have hdisj_ij : Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j)) :=
      hdisj (Finset.mem_coe.2 hiT) (Finset.mem_coe.2 hjT) hij
    have hcenter_sep : r i + r j ≤ dist (c i) (c j) :=
      add_le_dist_of_disjoint_ball hri_pos hrj_pos hdisj_ij
    obtain ⟨wi, hwi_ball, hwi_y⟩ := hi_hit
    obtain ⟨wj, hwj_ball, hwj_y⟩ := hj_hit
    have hci_y : dist (c i) y < rτ i + rF :=
      (dist_triangle _ wi _).trans_lt (add_lt_add (mem_ball'.1 hwi_ball) (mem_ball.1 hwi_y))
    have hy_cj : dist y (c j) < rF + rτ j :=
      (dist_triangle _ wj _).trans_lt (add_lt_add (mem_ball'.1 hwj_y) (mem_ball.1 hwj_ball))
    have hdist_ij : dist (c i) (c j) < rτ i + rτ j + 2 * rF := by
      calc
        dist (c i) (c j) ≤ dist (c i) y + dist y (c j) := dist_triangle _ _ _
        _ < (rτ i + rF) + (rF + rτ j) := add_lt_add hci_y hy_cj
        _ = rτ i + rτ j + 2 * rF := by ring
    have hri_lt : r i < 8 / 3 * rF := by linarith
    have hx_ci : dist x (c i) < r i := mem_ball.1 hx
    rw [mem_ball]
    calc
      dist x y ≤ dist x (c i) + dist (c i) y := dist_triangle _ _ _
      _ < r i + (rτ i + rF) := add_lt_add hx_ci hci_y
      _ < 5 * rF := by linarith
  refine ⟨hsub, ?_⟩
  have hF_disj : (F : Set ι).PairwiseDisjoint (fun i ↦ Metric.ball (c i) (r i)) :=
    hdisj.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))
  calc
    ∑ i ∈ F, volume (Metric.ball (c i) (r i))
        = volume (⋃ i ∈ F, Metric.ball (c i) (r i)) :=
          (measure_biUnion_finset hF_disj (fun _ _ ↦ measurableSet_ball)).symm
    _ ≤ volume (Metric.ball y (5 * rF)) := measure_mono (iUnion₂_subset hsub)
    _ = ENNReal.ofReal ((5 : ℝ) ^ d) * volume (Metric.ball y rF) :=
        volume_ball_mul y (by norm_num) hrF

end DisjointBallCounting

/-! ### 4. Concrete Non-Vacuity Witness on $\mathrm{Fin}\,2 \to \mathbb{R}$ -/

section PlanarWitness

/-- One-dimensional dyadic grid center `-1 + (2 * t + 1) / 2 ^ k` at level `k` and index `t`. -/
noncomputable def planarGridCoord (k t : ℕ) : ℝ :=
  -1 + (2 * (t : ℝ) + 1) / (2 : ℝ) ^ k

/-- Explicit unfolding formula for `planarGridCoord`. -/
theorem planarGridCoord_def (k t : ℕ) :
    planarGridCoord k t = -1 + (2 * (t : ℝ) + 1) / (2 : ℝ) ^ k :=
  rfl

/-- Center of the `n`-th ball in the concrete dyadic covering sequence on `Fin 2 → ℝ`. -/
noncomputable def planarGridCenter (n : ℕ) : Fin 2 → ℝ :=
  let k := Nat.log 4 (n + 1)
  let j := (n + 1) - 4 ^ k
  ![planarGridCoord k (j / 2 ^ k), planarGridCoord k (j % 2 ^ k)]

/-- Explicit unfolding formula for `planarGridCenter`. -/
theorem planarGridCenter_def (n : ℕ) :
    planarGridCenter n =
      ![planarGridCoord (Nat.log 4 (n + 1))
          (((n + 1) - 4 ^ Nat.log 4 (n + 1)) / 2 ^ Nat.log 4 (n + 1)),
        planarGridCoord (Nat.log 4 (n + 1))
          (((n + 1) - 4 ^ Nat.log 4 (n + 1)) % 2 ^ Nat.log 4 (n + 1))] :=
  rfl

/-- Radius `2 / 2 ^ (Nat.log 4 (n + 1))` of the `n`-th ball in the concrete planar dyadic
covering sequence. -/
noncomputable def planarGridRadius (n : ℕ) : ℝ :=
  2 / (2 : ℝ) ^ Nat.log 4 (n + 1)

/-- Explicit unfolding formula for `planarGridRadius`. -/
theorem planarGridRadius_def (n : ℕ) :
    planarGridRadius n = 2 / (2 : ℝ) ^ Nat.log 4 (n + 1) :=
  rfl

private lemma tendsto_planarGridRadius :
    Filter.Tendsto planarGridRadius Filter.atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  have hlog : Tendsto (fun n : ℕ ↦ Nat.log 4 (n + 1)) atTop atTop :=
    tendsto_atTop_atTop.2 fun K ↦ ⟨4 ^ K, fun n hn ↦
      Nat.le_log_of_pow_le (by norm_num) (by omega)⟩
  have heq : planarGridRadius = fun n ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ Nat.log 4 (n + 1) := by
    ext n
    dsimp only [planarGridRadius]
    rw [div_eq_mul_inv, one_div, inv_pow]
  rw [heq]
  exact hpow.comp hlog

private lemma abs_sub_planarGridCoord_le {k : ℕ} {x : ℝ} (hx : |x| ≤ 1) :
    ∃ t < 2 ^ k, |x - planarGridCoord k t| ≤ 1 / (2 : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
  have hx_bounds : -1 ≤ x ∧ x ≤ 1 := abs_le.1 hx
  let u : ℝ := (x + 1) / 2 * (2 : ℝ) ^ k
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    positivity [show 0 ≤ x + 1 by linarith]
  have hu_le : u ≤ (2 : ℝ) ^ k := by
    dsimp [u]
    have hle1 : (x + 1) / 2 ≤ 1 := by linarith
    simpa using mul_le_mul_of_nonneg_right hle1 hk_pos.le
  let t : ℕ := min ⌊u⌋₊ (2 ^ k - 1)
  have ht_lt : t < 2 ^ k := (min_le_right _ _).trans_lt (Nat.sub_lt hpow_pos Nat.zero_lt_one)
  refine ⟨t, ht_lt, ?_⟩
  have hdiff_half : |u - ((t : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    by_cases hlt : ⌊u⌋₊ < 2 ^ k
    · have ht_eq : t = ⌊u⌋₊ := min_eq_left (Nat.le_sub_one_of_lt hlt)
      rw [ht_eq]
      have hlo : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nonneg
      have hhi : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have hge_nat : 2 ^ k ≤ ⌊u⌋₊ := not_lt.1 hlt
      have hge : (2 : ℝ) ^ k ≤ ⌊u⌋₊ := by exact_mod_cast hge_nat
      have hu_ge : (2 : ℝ) ^ k ≤ u := hge.trans (Nat.floor_le hu_nonneg)
      have hu_eq : u = (2 : ℝ) ^ k := le_antisymm hu_le hu_ge
      have ht_eq : t = 2 ^ k - 1 := min_eq_right ((Nat.sub_le _ 1).trans hge_nat)
      have htR : (t : ℝ) = (2 : ℝ) ^ k - 1 := by
        rw [ht_eq, Nat.cast_sub hpow_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [hu_eq, htR]
      ring_nf
      norm_num
  have hx_eq : x - planarGridCoord k t = 2 / (2 : ℝ) ^ k * (u - ((t : ℝ) + 1 / 2)) := by
    dsimp [u, planarGridCoord]
    field_simp [hk_pos.ne']
    ring
  rw [hx_eq, abs_mul, abs_of_pos (div_pos zero_lt_two hk_pos)]
  calc
    2 / (2 : ℝ) ^ k * |u - ((t : ℝ) + 1 / 2)| ≤ 2 / (2 : ℝ) ^ k * (1 / 2) :=
        mul_le_mul_of_nonneg_left hdiff_half (by positivity)
    _ = 1 / (2 : ℝ) ^ k := by ring

private lemma closedBall_zero_one_subset_limsup_planarGrid :
    Metric.closedBall (0 : Fin 2 → ℝ) 1 ⊆
      Filter.limsup (fun n ↦ Metric.ball (planarGridCenter n) (planarGridRadius n))
        Filter.atTop := by
  intro x hx
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  intro N
  let k : ℕ := max (Nat.log 4 (N + 1) + 1) 1
  have hk_log : Nat.log 4 (N + 1) + 1 ≤ k := le_max_left _ _
  have hN_lt_pow : N + 1 < 4 ^ k :=
    (Nat.lt_pow_succ_log_self (by norm_num) (N + 1)).trans_le
      (Nat.pow_le_pow_right (by norm_num) hk_log)
  have hx0 : |x 0| ≤ 1 := by
    simpa [Real.dist_eq] using (dist_pi_le_iff zero_le_one).1 (mem_closedBall.1 hx) 0
  have hx1 : |x 1| ≤ 1 := by
    simpa [Real.dist_eq] using (dist_pi_le_iff zero_le_one).1 (mem_closedBall.1 hx) 1
  obtain ⟨t₀, ht₀_lt, hdist₀⟩ := abs_sub_planarGridCoord_le (k := k) hx0
  obtain ⟨t₁, ht₁_lt, hdist₁⟩ := abs_sub_planarGridCoord_le (k := k) hx1
  let j : ℕ := t₀ * 2 ^ k + t₁
  have hj_lt : j < 4 ^ k := by
    have ht₀_le : t₀ ≤ 2 ^ k - 1 := Nat.le_sub_one_of_lt ht₀_lt
    have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
    calc
      t₀ * 2 ^ k + t₁ < t₀ * 2 ^ k + 2 ^ k := by gcongr
      _ = (t₀ + 1) * 2 ^ k := by ring
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = 4 ^ k := by rw [← mul_pow]; norm_num
  have h4k_pos : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  let n : ℕ := 4 ^ k + j - 1
  have hn_ge : N ≤ n := by omega
  have hn_succ : n + 1 = 4 ^ k + j := by omega
  have hlog_eq : Nat.log 4 (n + 1) = k := by
    rw [hn_succ]
    apply le_antisymm
    · exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (by omega))
    · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hsub_eq : (n + 1) - 4 ^ k = j := by
    rw [hn_succ, Nat.add_sub_cancel_left]
  have hj_div : j / 2 ^ k = t₀ := by
    rw [show j = t₁ + 2 ^ k * t₀ from by ring, Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num)),
      Nat.div_eq_of_lt ht₁_lt, zero_add]
  have hj_mod : j % 2 ^ k = t₁ := by
    rw [show j = t₁ + 2 ^ k * t₀ from by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht₁_lt]
  refine ⟨n, hn_ge, ?_⟩
  have hrad_pos : 0 < planarGridRadius n := by
    dsimp [planarGridRadius]
    positivity
  rw [mem_ball, dist_pi_lt_iff hrad_pos, Fin.forall_fin_two]
  have hrad_eq : planarGridRadius n = 2 / (2 : ℝ) ^ k := by
    simp only [planarGridRadius, hlog_eq]
  have hhalf_lt : 1 / (2 : ℝ) ^ k < 2 / (2 : ℝ) ^ k :=
    div_lt_div_of_pos_right one_lt_two (by positivity)
  have hc0 : planarGridCenter n 0 = planarGridCoord k t₀ := by
    simp only [planarGridCenter, hlog_eq, hsub_eq, hj_div, Matrix.cons_val_zero]
  have hc1 : planarGridCenter n 1 = planarGridCoord k t₁ := by
    simp only [planarGridCenter, hlog_eq, hsub_eq, hj_mod, Matrix.cons_val_one,
      Matrix.cons_val_zero]
  refine ⟨?_, ?_⟩
  · rw [hc0, hrad_eq, Real.dist_eq]
    exact hdist₀.trans_lt hhalf_lt
  · rw [hc1, hrad_eq, Real.dist_eq]
    exact hdist₁.trans_lt hhalf_lt

/-- Non-vacuity witness on `Fin 2 → ℝ`: applying `vitali_ball_packing` to the planar
dyadic grid ball sequence covering `Metric.closedBall (0 : Fin 2 → ℝ) 1` produces, for every
index threshold `G : ℕ`, a nonempty finite pairwise disjoint subcollection of open balls with
indices `≥ G`, positive radii, containment inside `Metric.ball 0 1`, and union volume at least
`ENNReal.ofReal (1 / 25)`. -/
theorem vitali_ball_packing_fin_two_witness (G : ℕ) :
    ∃ T : Finset ℕ, T.Nonempty ∧
      (∀ i ∈ T, G ≤ i ∧ 0 < planarGridRadius i) ∧
      (T : Set ℕ).PairwiseDisjoint (fun i ↦ Metric.ball (planarGridCenter i) (planarGridRadius i)) ∧
      (∀ i ∈ T, Metric.ball (planarGridCenter i) (planarGridRadius i) ⊆ Metric.ball 0 1) ∧
      ENNReal.ofReal (1 / 25 : ℝ) ≤
        volume (⋃ i ∈ T, Metric.ball (planarGridCenter i) (planarGridRadius i)) := by
  have hmeas : ENNReal.ofReal 1 * volume (Metric.closedBall (0 : Fin 2 → ℝ) 1) ≤
      volume (Metric.closedBall (0 : Fin 2 → ℝ) 1 ∩
        Filter.limsup (fun i ↦ Metric.ball (planarGridCenter i) (planarGridRadius i))
          Filter.atTop) := by
    rw [ENNReal.ofReal_one, one_mul,
      inter_eq_left.2 closedBall_zero_one_subset_limsup_planarGrid]
  obtain ⟨T, hT_idx, hT_disj, hT_sub, hT_vol⟩ :=
    vitali_ball_packing (0 : Fin 2 → ℝ) one_pos planarGridCenter planarGridRadius
      tendsto_planarGridRadius one_pos hmeas G
  have hvol_eq : ENNReal.ofReal ((1 : ℝ) * (5 : ℝ)⁻¹ ^ 2 * (4 : ℝ)⁻¹) *
      volume (Metric.closedBall (0 : Fin 2 → ℝ) 1) = ENNReal.ofReal (1 / 25 : ℝ) := by
    rw [volume_closedBall_pi (0 : Fin 2 → ℝ) zero_le_one, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    norm_num
  have hvol_pos : (0 : ℝ≥0∞) < volume (⋃ i ∈ T,
      Metric.ball (planarGridCenter i) (planarGridRadius i)) :=
    (ENNReal.ofReal_pos.2 (by norm_num)).trans_le (hvol_eq ▸ hT_vol)
  have hT_ne : T.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    subst h_empty
    simp at hvol_pos
  exact ⟨T, hT_ne, hT_idx, hT_disj, hT_sub, hvol_eq ▸ hT_vol⟩

end PlanarWitness

end Papers.arxiv_2310_01947
