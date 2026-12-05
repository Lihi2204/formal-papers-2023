module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adri Bhattacharya, Barun Gorain, Partha
   Sarathi Mandal, "Pebble guided Treasure Hunt in Plane", arXiv:2305.06067,
   https://arxiv.org/abs/2305.06067. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06067.MultiPebble.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pebble Sector Geometry, Lemma `noconflict`, Pebble Separation, and Counterexamples

Formalizes the Euclidean geometry of the `2^(k-8)`-sector partition, Lemma 1 (`noconflict`,
`main.tex:647-660`), full `ValidOracle k (multiPebbleOracle k)` verification (`card ≤ k` and
pairwise separation `≥ 1`), and two formalization-note counterexamples:

1. `paper_case1_separation_counterexample`: under the paper's unpatched Case-1 rule
   (`paperUseUpperRay`), for every `k ≥ 9` there exists `T ∉ unitBox P` with `x_T > 1` whose
   sector pebble `p_T` lies at distance `< 1` from `p_0 = P` (and coincides with `P` at `k = 9`).
2. `sector_cost_k9_counterexample`: at `k = 9` (`θ' = π / 2`), `sin θ' + cos θ' = 1`, whereas
   `T = P + (r, r)` (`r > 1`) incurs orthogonal sector path cost `√2 * dist P T > dist P T`.

## Main results

- `lemma_noconflict`: Lemma 1 (`main.tex:647-660`).
- `targetFoot_geometry`: under the repaired `useUpperRay` rule, `1 < inner (T - P) (unitDir θ)`
  and `|polarAngle (T - P) - θ| ≤ sectorAngle (k - 8)` for all `k ≥ 9` and all `T ∉ unitBox P`.
- `multiPebbleOracle_valid`: `ValidOracle k (multiPebbleOracle k)` for every `k ≥ 9`.
- `sin_add_cos_le_of_le_pi_div_four`: monotonicity of `sin γ + cos γ` on `[0, π / 4]` (`k ≥ 10`).
- `paper_case1_separation_counterexample`, `sector_cost_k9_counterexample`: formalization-note
  counterexamples under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_06067

/-! ### Polar Angle Representation via `Real.arcsin` -/

/-- Polar angle of a vector `v ∈ Plane`, lying in `[-π / 2, π / 2]` when `pointX v ≥ 0` and in
`(π / 2, 3π / 2)` when `pointX v < 0`. -/
noncomputable def polarAngle (v : Plane) : ℝ :=
  if 0 ≤ pointX v then
    Real.arcsin (pointY v / ‖v‖)
  else
    Real.pi - Real.arcsin (pointY v / ‖v‖)

theorem polarAngle_of_nonneg {v : Plane} (hx : 0 ≤ pointX v) :
    polarAngle v = Real.arcsin (pointY v / ‖v‖) := by
  unfold polarAngle; simp [hx]

theorem polarAngle_of_neg {v : Plane} (hx : pointX v < 0) :
    polarAngle v = Real.pi - Real.arcsin (pointY v / ‖v‖) := by
  unfold polarAngle; simp [not_le.mpr hx]

private theorem div_norm_mem_Icc (v : Plane) :
    -1 ≤ pointY v / ‖v‖ ∧ pointY v / ‖v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have habs : |pointY v| ≤ ‖v‖ := abs_pointY_le_norm v
    rw [abs_le] at habs
    constructor
    · rw [le_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; linarith

theorem eq_norm_smul_unitDir_polarAngle {v : Plane} (hv : v ≠ 0) :
    v = ‖v‖ • unitDir (polarAngle v) := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hne : ‖v‖ ≠ 0 := ne_of_gt hpos
  obtain ⟨hlo, hhi⟩ := div_norm_mem_Icc v
  have hsq : pointX v ^ 2 + pointY v ^ 2 = ‖v‖ ^ 2 := (norm_sq_eq v).symm
  have h1sub : 1 - (pointY v / ‖v‖) ^ 2 = (pointX v / ‖v‖) ^ 2 := by
    field_simp
    linarith
  by_cases hx : 0 ≤ pointX v
  · rw [polarAngle_of_nonneg hx]
    ext
    · simp only [pointX_smul, pointX_unitDir, Real.cos_arcsin, h1sub,
        Real.sqrt_sq (div_nonneg hx (le_of_lt hpos))]
      field_simp
    · simp only [pointY_smul, pointY_unitDir, Real.sin_arcsin hlo hhi]
      field_simp
  · push Not at hx
    rw [polarAngle_of_neg hx]
    ext
    · simp only [pointX_smul, pointX_unitDir, Real.cos_pi_sub, Real.cos_arcsin, h1sub]
      have hneg : 0 ≤ -pointX v / ‖v‖ := div_nonneg (by linarith) (le_of_lt hpos)
      have hsq' : (pointX v / ‖v‖) ^ 2 = (-pointX v / ‖v‖) ^ 2 := by ring
      rw [hsq', Real.sqrt_sq hneg]
      field_simp
    · simp only [pointY_smul, pointY_unitDir, Real.sin_pi_sub, Real.sin_arcsin hlo hhi]
      field_simp

theorem polarAngle_mem_right {v : Plane} (hx : 0 ≤ pointX v) :
    -(Real.pi / 2) ≤ polarAngle v ∧ polarAngle v ≤ Real.pi / 2 := by
  rw [polarAngle_of_nonneg hx]
  exact ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩

theorem polarAngle_mem_left {v : Plane} (hx : pointX v < 0) :
    Real.pi / 2 < polarAngle v ∧ polarAngle v < 3 * Real.pi / 2 := by
  have hv : v ≠ 0 := by intro h; rw [h, pointX_zero] at hx; linarith
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsq : pointY v ^ 2 < ‖v‖ ^ 2 := by
    have hxpos : 0 < pointX v ^ 2 := sq_pos_of_neg hx
    linarith [norm_sq_eq v]
  have habs : |pointY v| < ‖v‖ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hpos)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rw [abs_lt] at habs
  have hlo : -1 < pointY v / ‖v‖ := by rw [lt_div_iff₀ hpos]; linarith
  have hhi : pointY v / ‖v‖ < 1 := by rw [div_lt_iff₀ hpos]; linarith
  have ha1 : -(Real.pi / 2) < Real.arcsin (pointY v / ‖v‖) := by
    rw [← Real.arcsin_neg_one]
    exact Real.arcsin_lt_arcsin le_rfl hlo (le_of_lt hhi)
  have ha2 : Real.arcsin (pointY v / ‖v‖) < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (le_of_lt hlo) hhi le_rfl
  rw [polarAngle_of_neg hx]
  constructor <;> linarith

/-! ### Orthogonal Projection Identities -/

theorem inner_unitDir_unitDir (α θ : ℝ) :
    inner ℝ (unitDir α) (unitDir θ) = Real.cos (α - θ) := by
  rw [inner_eq]
  simp [Real.cos_sub]

theorem inner_sub_unitDir_eq {P T : Plane} (hPT : T ≠ P) (θ : ℝ) :
    inner ℝ (T - P) (unitDir θ) = ‖T - P‖ * Real.cos (polarAngle (T - P) - θ) := by
  have hv : T - P ≠ 0 := sub_ne_zero.mpr hPT
  conv_lhs => rw [eq_norm_smul_unitDir_polarAngle hv]
  rw [inner_smul_left, conj_trivial, inner_unitDir_unitDir]

theorem sub_perpFoot_eq_sin_smul {P T : Plane} (hPT : T ≠ P) (θ : ℝ) :
    T - perpFoot P T θ =
      (‖T - P‖ * Real.sin (polarAngle (T - P) - θ)) • unitDir (θ + Real.pi / 2) := by
  set v := T - P
  have hv : v ≠ 0 := sub_ne_zero.mpr hPT
  set α := polarAngle v
  have hv_eq : v = ‖v‖ • unitDir α := eq_norm_smul_unitDir_polarAngle hv
  have hinner : inner ℝ v (unitDir θ) = ‖v‖ * Real.cos (α - θ) := inner_sub_unitDir_eq hPT θ
  rw [sub_perpFoot, hinner]
  have hx_v : pointX T - pointX P = ‖v‖ * Real.cos α := by
    have := congrArg pointX hv_eq
    simpa [v] using this
  have hy_v : pointY T - pointY P = ‖v‖ * Real.sin α := by
    have := congrArg pointY hv_eq
    simpa [v] using this
  ext
  · simp only [pointX_sub, pointX_smul, pointX_unitDir, Real.cos_add_pi_div_two]
    rw [hx_v]
    have hcos : Real.cos α = Real.cos (α - θ) * Real.cos θ - Real.sin (α - θ) * Real.sin θ := by
      have := Real.cos_add (α - θ) θ
      simpa [sub_add_cancel] using this
    rw [hcos]
    ring
  · simp only [pointY_sub, pointY_smul, pointY_unitDir, Real.sin_add_pi_div_two]
    rw [hy_v]
    have hsin : Real.sin α = Real.sin (α - θ) * Real.cos θ + Real.cos (α - θ) * Real.sin θ := by
      have := Real.sin_add (α - θ) θ
      simpa [sub_add_cancel] using this
    rw [hsin]
    ring

theorem dist_perpFoot_eq {P T : Plane} (hPT : T ≠ P) (θ : ℝ) :
    dist P (perpFoot P T θ) = ‖T - P‖ * |Real.cos (polarAngle (T - P) - θ)| := by
  rw [dist_comm, dist_eq_norm, perpFoot_sub, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
    inner_sub_unitDir_eq hPT θ, abs_mul, abs_of_nonneg (norm_nonneg _)]

theorem dist_perpFoot_treasure_eq {P T : Plane} (hPT : T ≠ P) (θ : ℝ) :
    dist (perpFoot P T θ) T = ‖T - P‖ * |Real.sin (polarAngle (T - P) - θ)| := by
  rw [dist_comm, dist_eq_norm, sub_perpFoot_eq_sin_smul hPT θ, norm_smul, norm_unitDir, mul_one,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]

/-! ### Sector Enclosure Inequalities -/

theorem two_pow_pred_mul_sectorAngle {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (n - 1) * sectorAngle n = Real.pi / 2 := by
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ, mul_comm]
  have hfull := two_pow_mul_sectorAngle n
  rw [hpow] at hfull
  linarith

theorem rightRayAngle_mid {n : ℕ} (hn : 1 ≤ n) :
    rightRayAngle n (2 ^ (n - 1)) = 0 := by
  rw [rightRayAngle_eq]
  push_cast
  rw [two_pow_pred_mul_sectorAngle hn]
  ring

theorem leftRayAngle_mid {n : ℕ} (hn : 1 ≤ n) :
    leftRayAngle n (2 ^ (n - 1)) = Real.pi := by
  rw [leftRayAngle_eq]
  push_cast
  rw [two_pow_pred_mul_sectorAngle hn]
  ring

theorem rightRayAngle_top (n : ℕ) : rightRayAngle n (2 ^ n) = -(Real.pi / 2) := by
  rw [rightRayAngle_eq]
  push_cast
  rw [two_pow_mul_sectorAngle n]
  ring

theorem leftRayAngle_top (n : ℕ) : leftRayAngle n (2 ^ n) = 3 * Real.pi / 2 := by
  rw [leftRayAngle_eq]
  push_cast
  rw [two_pow_mul_sectorAngle n]
  ring

private theorem floor_u_bounds (n : ℕ) (P T : Plane) :
    let v := T - P
    let u := (Real.pi / 2 - Real.arcsin (pointY v / ‖v‖)) / sectorAngle n
    0 ≤ u ∧ u ≤ (2 : ℝ) ^ n ∧
    ((sectorIndex n P T : ℝ) ≤ u ∧ u ≤ (sectorIndex n P T : ℝ) + 1) := by
  dsimp only
  set v := T - P
  set θ' := sectorAngle n
  set u := (Real.pi / 2 - Real.arcsin (pointY v / ‖v‖)) / θ'
  have hθpos : 0 < θ' := sectorAngle_pos n
  have hlo : -(Real.pi / 2) ≤ Real.arcsin (pointY v / ‖v‖) := Real.neg_pi_div_two_le_arcsin _
  have hhi : Real.arcsin (pointY v / ‖v‖) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hθpos)
  have huTop : u ≤ (2 : ℝ) ^ n := by
    rw [div_le_iff₀ hθpos]
    linarith [two_pow_mul_sectorAngle n]
  refine ⟨hu0, huTop, ?_, ?_⟩
  · rw [sectorIndex_eq]
    exact (Nat.cast_le.mpr (Nat.min_le_right (2 ^ n - 1) ⌊u⌋₊)).trans (Nat.floor_le hu0)
  · rw [sectorIndex_eq]
    by_cases hfl : ⌊u⌋₊ ≤ 2 ^ n - 1
    · rw [Nat.min_eq_right hfl]
      exact le_of_lt (Nat.lt_floor_add_one u)
    · push Not at hfl
      rw [Nat.min_eq_left (le_of_lt hfl)]
      have h2pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hcast : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ n := by
        rw [Nat.cast_sub h2pos]
        push_cast
        ring
      linarith

theorem sectorIndex_right_bounds (n : ℕ) {P T : Plane} (hx : 0 ≤ pointX (T - P)) :
    rightRayAngle n (sectorIndex n P T + 1) ≤ polarAngle (T - P) ∧
      polarAngle (T - P) ≤ rightRayAngle n (sectorIndex n P T) := by
  obtain ⟨_, _, hle, hge⟩ := floor_u_bounds n P T
  have hθpos : 0 < sectorAngle n := sectorAngle_pos n
  have hα : polarAngle (T - P) = Real.arcsin (pointY (T - P) / ‖T - P‖) :=
    polarAngle_of_nonneg hx
  rw [div_le_iff₀ hθpos] at hge
  rw [le_div_iff₀ hθpos] at hle
  rw [rightRayAngle_eq, rightRayAngle_eq, hα]
  push_cast
  constructor <;> linarith

theorem sectorIndex_left_bounds (n : ℕ) {P T : Plane} (hx : pointX (T - P) < 0) :
    leftRayAngle n (sectorIndex n P T) ≤ polarAngle (T - P) ∧
      polarAngle (T - P) < leftRayAngle n (sectorIndex n P T + 1) := by
  have hθpos : 0 < sectorAngle n := sectorAngle_pos n
  have hα : polarAngle (T - P) = Real.pi - Real.arcsin (pointY (T - P) / ‖T - P‖) :=
    polarAngle_of_neg hx
  obtain ⟨hlo_a, hhi_a⟩ := polarAngle_mem_left hx
  set u := (Real.pi / 2 - Real.arcsin (pointY (T - P) / ‖T - P‖)) / sectorAngle n
  have hu_eq : u = (polarAngle (T - P) - Real.pi / 2) / sectorAngle n := by
    rw [hα]; ring
  have hu0 : 0 ≤ u := by
    rw [hu_eq]
    exact div_nonneg (by linarith) (le_of_lt hθpos)
  have huLt : u < ((2 ^ n : ℕ) : ℝ) := by
    rw [hu_eq, div_lt_iff₀ hθpos]
    push_cast
    linarith [two_pow_mul_sectorAngle n]
  have hflLt : ⌊u⌋₊ < 2 ^ n := (Nat.floor_lt hu0).mpr huLt
  have hΔeq : sectorIndex n P T = ⌊u⌋₊ := by
    rw [sectorIndex_eq]
    exact Nat.min_eq_right (Nat.le_sub_one_of_lt hflLt)
  have h1 : (⌊u⌋₊ : ℝ) * sectorAngle n ≤ polarAngle (T - P) - Real.pi / 2 := by
    have hfl := Nat.floor_le hu0
    have hle : (⌊u⌋₊ : ℝ) ≤ (polarAngle (T - P) - Real.pi / 2) / sectorAngle n := by
      rwa [← hu_eq]
    exact (le_div_iff₀ hθpos).mp hle
  have h2 : polarAngle (T - P) - Real.pi / 2 < ((⌊u⌋₊ : ℝ) + 1) * sectorAngle n := by
    have hfl := Nat.lt_floor_add_one u
    have hlt : (polarAngle (T - P) - Real.pi / 2) / sectorAngle n < (⌊u⌋₊ : ℝ) + 1 := by
      rwa [← hu_eq]
    exact (div_lt_iff₀ hθpos).mp hlt
  rw [leftRayAngle_eq, leftRayAngle_eq, hΔeq]
  push_cast
  constructor <;> linarith

theorem sectorIndex_mid_lt_of_y_pos {n : ℕ} (hn : 1 ≤ n) {P T : Plane}
    (hy : 0 < pointY (T - P)) : sectorIndex n P T + 1 ≤ 2 ^ (n - 1) := by
  have hv : T - P ≠ 0 := by intro h; rw [h, pointY_zero] at hy; linarith
  have hpos : 0 < ‖T - P‖ := norm_pos_iff.mpr hv
  have hhi : pointY (T - P) / ‖T - P‖ ≤ 1 := (div_norm_mem_Icc (T - P)).2
  have harc : 0 < Real.arcsin (pointY (T - P) / ‖T - P‖) := by
    rw [← Real.arcsin_zero]
    exact Real.arcsin_lt_arcsin (by norm_num) (div_pos hy hpos) hhi
  have hθpos : 0 < sectorAngle n := sectorAngle_pos n
  set u := (Real.pi / 2 - Real.arcsin (pointY (T - P) / ‖T - P‖)) / sectorAngle n
  have hu_lt : u < ((2 ^ (n - 1) : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hθpos]
    push_cast
    linarith [two_pow_pred_mul_sectorAngle hn]
  have hu0 : 0 ≤ u := (floor_u_bounds n P T).1
  have hfl : ⌊u⌋₊ < 2 ^ (n - 1) := (Nat.floor_lt hu0).mpr hu_lt
  have hle : sectorIndex n P T ≤ ⌊u⌋₊ := by
    rw [sectorIndex_eq]
    exact Nat.min_le_right _ _
  omega

theorem sectorIndex_mid_le_of_y_nonpos {n : ℕ} (hn : 1 ≤ n) {P T : Plane}
    (hy : pointY (T - P) ≤ 0) : 2 ^ (n - 1) ≤ sectorIndex n P T := by
  have harc : Real.arcsin (pointY (T - P) / ‖T - P‖) ≤ 0 := by
    rw [← Real.arcsin_zero]
    exact Real.arcsin_le_arcsin (div_nonpos_of_nonpos_of_nonneg hy (norm_nonneg _))
  have hθpos : 0 < sectorAngle n := sectorAngle_pos n
  set u := (Real.pi / 2 - Real.arcsin (pointY (T - P) / ‖T - P‖)) / sectorAngle n
  have hu_ge : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ u := by
    rw [le_div_iff₀ hθpos]
    push_cast
    linarith [two_pow_pred_mul_sectorAngle hn]
  have hfl : 2 ^ (n - 1) ≤ ⌊u⌋₊ := Nat.le_floor hu_ge
  have hsub : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have h1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [pow_succ, mul_comm]
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  rw [sectorIndex_eq]
  exact le_min hsub hfl

/-! ### Lemma 1 (`noconflict`, `main.tex:647-660`) and Generalized 4-Region Separation -/

/-- **Lemma 1 (`noconflict`, `main.tex:647-660`)**: If `T ∈ upperStrip P` (i.e. `0 ≤ x_T - x_P ≤ 1`
and `y_T - y_P > 1`), then the foot of the perpendicular `F` from `T` onto `L_Δ` lies strictly
outside `unitBox P` (in fact `pointY (F - P) > 1`). -/
theorem lemma_noconflict {k : ℕ} (hk : 9 ≤ k) {P T : Plane} (hT : T ∈ upperStrip P) :
    perpFoot P T (rightRayAngle (k - 8) (sectorIndex (k - 8) P T)) ∉ unitBox P := by
  rcases mem_upperStrip.mp hT with ⟨hx0, _, hy1⟩
  have hn : 1 ≤ k - 8 := by omega
  set n := k - 8
  set Δ := sectorIndex n P T
  set φ := rightRayAngle n Δ
  set v := T - P
  have hv : v ≠ 0 := by intro h; rw [h, pointY_zero] at hy1; linarith
  have hα_bounds := sectorIndex_right_bounds n hx0
  have hφ_le : φ ≤ Real.pi / 2 := by
    rw [show φ = rightRayAngle n Δ from rfl, rightRayAngle_eq]
    have : 0 ≤ (Δ : ℝ) * sectorAngle n :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt (sectorAngle_pos n))
    linarith
  have hΔ_mid : Δ + 1 ≤ 2 ^ (n - 1) := sectorIndex_mid_lt_of_y_pos hn (by linarith)
  have hφ_nonneg : 0 ≤ φ := by
    have hle := rightRayAngle_anti n (by omega : Δ ≤ 2 ^ (n - 1))
    rwa [rightRayAngle_mid hn] at hle
  have hα_nonneg : 0 ≤ polarAngle v := by
    have hle := rightRayAngle_anti n hΔ_mid
    rw [rightRayAngle_mid hn] at hle
    linarith [hα_bounds.1]
  have hdiff_nonneg : 0 ≤ φ - polarAngle v := by linarith [hα_bounds.2]
  have hcos_nonneg : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ_le⟩
  have hsin_nonneg : 0 ≤ Real.sin (φ - polarAngle v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hdiff_nonneg (by linarith [Real.pi_pos])
  have hyF : pointY (perpFoot P T φ - P) =
      pointY v + ‖v‖ * Real.cos φ * Real.sin (φ - polarAngle v) := by
    rw [perpFoot_sub, pointY_smul, pointY_unitDir, inner_sub_unitDir_eq (sub_ne_zero.mp hv) φ]
    have hy_eq : pointY v = ‖v‖ * Real.sin (polarAngle v) := by
      conv_lhs => rw [eq_norm_smul_unitDir_polarAngle hv]
      simp
    rw [hy_eq]
    have htrig : Real.cos (polarAngle v - φ) * Real.sin φ =
        Real.sin (polarAngle v) + Real.cos φ * Real.sin (φ - polarAngle v) := by
      rw [Real.cos_sub, Real.sin_sub]
      have hcs : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.cos_sq_add_sin_sq φ]
      have : (Real.cos (polarAngle v) * Real.cos φ + Real.sin (polarAngle v) * Real.sin φ) *
          Real.sin φ - (Real.sin (polarAngle v) + Real.cos φ *
            (Real.sin φ * Real.cos (polarAngle v) - Real.cos φ * Real.sin (polarAngle v))) =
          Real.sin (polarAngle v) * (Real.sin φ ^ 2 - (1 - Real.cos φ ^ 2)) := by ring
      rw [hcs, sub_self, mul_zero] at this
      linarith
    have hcalc : ‖v‖ * Real.cos (polarAngle v - φ) * Real.sin φ =
        ‖v‖ * (Real.cos (polarAngle v - φ) * Real.sin φ) := by ring
    rw [hcalc, htrig]
    ring
  have hyF_gt : 1 < pointY (perpFoot P T φ - P) := by
    have hterm : 0 ≤ ‖v‖ * Real.cos φ * Real.sin (φ - polarAngle v) := by positivity
    linarith
  intro hbox
  have hle1 := (mem_unitBox.mp hbox).2
  linarith [le_abs_self (pointY (perpFoot P T φ - P))]

/-- Under the repaired `useUpperRay` rule, for every `k ≥ 9` and every `T ∉ unitBox P`, the
projection coordinate `inner (T - P) (unitDir (targetRayAngle k P T))` is strictly greater than `1`,
and the angular separation `|polarAngle (T - P) - targetRayAngle k P T|` is at most
`sectorAngle (k - 8)`. -/
theorem targetFoot_geometry {k : ℕ} (hk : 9 ≤ k) {P T : Plane} (hT : T ∉ unitBox P) :
    let θ := targetRayAngle k P T
    let α := polarAngle (T - P)
    1 < inner ℝ (T - P) (unitDir θ) ∧ |α - θ| ≤ sectorAngle (k - 8) ∧
    (0 ≤ pointX (T - P) → 0 ≤ pointX (targetFoot k P T - P)) ∧
    (pointX (T - P) < 0 → pointX (targetFoot k P T - P) ≤ 0) := by
  classical
  dsimp only
  set n := k - 8
  have hn : 1 ≤ n := by omega
  set v := T - P
  have hnotB : 1 < |pointX v| ∨ 1 < |pointY v| := by
    by_contra h
    push Not at h
    exact hT (mem_unitBox.mpr h)
  have hv : v ≠ 0 := by
    intro h
    rw [h, pointX_zero, pointY_zero, abs_zero] at hnotB
    norm_num at hnotB
  have hPT : T ≠ P := sub_ne_zero.mp hv
  set α := polarAngle v
  set Δ := sectorIndex n P T
  set θ := targetRayAngle k P T
  have hinner_eq : inner ℝ v (unitDir θ) = ‖v‖ * Real.cos (α - θ) := inner_sub_unitDir_eq hPT θ
  have hx_eq : pointX v = ‖v‖ * Real.cos α := by
    conv_lhs => rw [eq_norm_smul_unitDir_polarAngle hv]; simp
  have hy_eq : pointY v = ‖v‖ * Real.sin α := by
    conv_lhs => rw [eq_norm_smul_unitDir_polarAngle hv]; simp
  by_cases hx : 0 ≤ pointX v
  · obtain ⟨hα_lo, hα_hi⟩ := sectorIndex_right_bounds n hx
    obtain ⟨hα_negpi, hα_pi⟩ := polarAngle_mem_right hx
    have hθ_def : θ = rightRayAngle n (if useUpperRay P T then Δ + 1 else Δ) :=
      targetRayAngle_of_nonneg hx
    have hangle : |α - θ| ≤ sectorAngle n := by
      rw [hθ_def]
      split_ifs
      · rw [abs_of_nonneg (by linarith)]
        have hstep := rightRayAngle_succ n Δ
        linarith
      · rw [abs_of_nonpos (by linarith)]
        have hstep := rightRayAngle_succ n Δ
        linarith
    have hθ_in_right : -(Real.pi / 2) ≤ θ ∧ θ ≤ Real.pi / 2 := by
      rw [hθ_def]
      split_ifs
      · have hle : Δ + 1 ≤ 2 ^ n := sectorIndex_lt n P T
        refine ⟨?_, ?_⟩
        · have := rightRayAngle_anti n hle
          rwa [rightRayAngle_top] at this
        · rw [rightRayAngle_eq]
          have : 0 ≤ ((Δ + 1 : ℕ) : ℝ) * sectorAngle n :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt (sectorAngle_pos n))
          linarith
      · have hle : Δ ≤ 2 ^ n := le_of_lt (sectorIndex_lt n P T)
        refine ⟨?_, ?_⟩
        · have := rightRayAngle_anti n hle
          rwa [rightRayAngle_top] at this
        · rw [rightRayAngle_eq]
          have : 0 ≤ (Δ : ℝ) * sectorAngle n :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt (sectorAngle_pos n))
          linarith
    have hinner_gt : 1 < inner ℝ v (unitDir θ) := by
      rw [hinner_eq]
      by_cases hcase1 : |pointX v| ≤ 1 ∧ 1 < pointY v
      · have hflag : useUpperRay P T = false := useUpperRay_eq_false_iff.mpr (Or.inl hcase1)
        have hθ_eq : θ = rightRayAngle n Δ := by rw [hθ_def, hflag]; rfl
        have hcos_ge : Real.cos (Real.pi / 2 - α) ≤ Real.cos (θ - α) := by
          apply Real.cos_le_cos_of_nonneg_of_le_pi
          · linarith [hθ_eq ▸ hα_hi]
          · linarith [Real.pi_pos]
          · linarith [hθ_in_right.2]
        rw [← Real.cos_neg (α - θ), neg_sub]
        have hsin_eq : Real.cos (Real.pi / 2 - α) = Real.sin α := Real.cos_pi_div_two_sub α
        have hmul : ‖v‖ * Real.sin α ≤ ‖v‖ * Real.cos (θ - α) :=
          mul_le_mul_of_nonneg_left (hsin_eq ▸ hcos_ge) (norm_nonneg v)
        linarith [hy_eq, hcase1.2]
      · by_cases hcase2 : 1 < |pointX v| ∧ pointY v ≤ 0
        · have hflag : useUpperRay P T = false := useUpperRay_eq_false_iff.mpr (Or.inr hcase2)
          have hθ_eq : θ = rightRayAngle n Δ := by rw [hθ_def, hflag]; rfl
          have hΔ_ge : 2 ^ (n - 1) ≤ Δ := sectorIndex_mid_le_of_y_nonpos hn hcase2.2
          have hθ_le0 : θ ≤ 0 := by
            have := rightRayAngle_anti n hΔ_ge
            rwa [← hθ_eq, rightRayAngle_mid hn] at this
          have hcos_ge : Real.cos (-α) ≤ Real.cos (θ - α) := by
            apply Real.cos_le_cos_of_nonneg_of_le_pi
            · linarith [hθ_eq ▸ hα_hi]
            · linarith [Real.pi_pos]
            · linarith
          rw [← Real.cos_neg (α - θ), neg_sub]
          rw [Real.cos_neg] at hcos_ge
          have hmul : ‖v‖ * Real.cos α ≤ ‖v‖ * Real.cos (θ - α) :=
            mul_le_mul_of_nonneg_left hcos_ge (norm_nonneg v)
          have hx1 : 1 < pointX v := by
            have h21 := hcase2.1
            rwa [abs_of_nonneg hx] at h21
          linarith [hx_eq]
        · have hflag : useUpperRay P T = true :=
            useUpperRay_eq_true_iff.mpr (not_or.mpr ⟨hcase1, hcase2⟩)
          have hθ_eq : θ = rightRayAngle n (Δ + 1) := by rw [hθ_def, hflag]; rfl
          by_cases hx1 : 1 < pointX v
          · have hypos : 0 < pointY v := by
              by_contra hle; push Not at hle
              exact hcase2 ⟨by rwa [abs_of_nonneg hx], hle⟩
            have hΔ_lt : Δ + 1 ≤ 2 ^ (n - 1) := sectorIndex_mid_lt_of_y_pos hn hypos
            have hθ_ge0 : 0 ≤ θ := by
              have := rightRayAngle_anti n hΔ_lt
              rwa [← hθ_eq, rightRayAngle_mid hn] at this
            have hcos_ge : Real.cos α ≤ Real.cos (α - θ) := by
              apply Real.cos_le_cos_of_nonneg_of_le_pi
              · linarith [hθ_eq ▸ hα_lo]
              · linarith [Real.pi_pos]
              · linarith
            have hmul : ‖v‖ * Real.cos α ≤ ‖v‖ * Real.cos (α - θ) :=
              mul_le_mul_of_nonneg_left hcos_ge (norm_nonneg v)
            linarith [hx_eq]
          · push Not at hx1
            have habsx : |pointX v| ≤ 1 := by rwa [abs_of_nonneg hx]
            have habsy : 1 < |pointY v| := hnotB.resolve_left (not_lt.mpr habsx)
            have hyneg : pointY v < -1 := by
              by_contra hge; push Not at hge
              have hy1 : 1 < pointY v := by
                rcases lt_or_ge (pointY v) 0 with hlt | hnn
                · rw [abs_of_neg hlt] at habsy; linarith
                · rwa [abs_of_nonneg hnn] at habsy
              exact hcase1 ⟨habsx, hy1⟩
            have hcos_ge : Real.cos (α + Real.pi / 2) ≤ Real.cos (α - θ) := by
              apply Real.cos_le_cos_of_nonneg_of_le_pi
              · linarith [hθ_eq ▸ hα_lo]
              · linarith [Real.pi_pos]
              · linarith [hθ_in_right.1]
            have hsin_eq : Real.cos (α + Real.pi / 2) = -Real.sin α := Real.cos_add_pi_div_two α
            have hmul : ‖v‖ * (-Real.sin α) ≤ ‖v‖ * Real.cos (α - θ) :=
              mul_le_mul_of_nonneg_left (hsin_eq ▸ hcos_ge) (norm_nonneg v)
            linarith [hy_eq]
    refine ⟨hinner_gt, hangle, ?_, fun hlt ↦ absurd hx (not_le.mpr hlt)⟩
    intro _
    rw [targetFoot_eq, perpFoot_sub, pointX_smul, pointX_unitDir]
    exact mul_nonneg (by linarith) (Real.cos_nonneg_of_mem_Icc hθ_in_right)
  · push Not at hx
    obtain ⟨hα_lo, hα_hi⟩ := sectorIndex_left_bounds n hx
    obtain ⟨hα_pi2, hα_3pi2⟩ := polarAngle_mem_left hx
    have hθ_def : θ = leftRayAngle n (if useUpperRay P T then Δ + 1 else Δ) :=
      targetRayAngle_of_neg hx
    have hangle : |α - θ| ≤ sectorAngle n := by
      rw [hθ_def]
      split_ifs
      · rw [abs_of_nonpos (by linarith)]
        have hstep := leftRayAngle_succ n Δ
        linarith
      · rw [abs_of_nonneg (by linarith)]
        have hstep := leftRayAngle_succ n Δ
        linarith
    have hθ_in_left : Real.pi / 2 ≤ θ ∧ θ ≤ 3 * Real.pi / 2 := by
      rw [hθ_def]
      split_ifs
      · have hle : Δ + 1 ≤ 2 ^ n := sectorIndex_lt n P T
        refine ⟨?_, ?_⟩
        · rw [leftRayAngle_eq]
          have : 0 ≤ ((Δ + 1 : ℕ) : ℝ) * sectorAngle n :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt (sectorAngle_pos n))
          linarith
        · have := leftRayAngle_mono n hle
          rwa [leftRayAngle_top] at this
      · have hle : Δ ≤ 2 ^ n := le_of_lt (sectorIndex_lt n P T)
        refine ⟨?_, ?_⟩
        · rw [leftRayAngle_eq]
          have : 0 ≤ (Δ : ℝ) * sectorAngle n :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt (sectorAngle_pos n))
          linarith
        · have := leftRayAngle_mono n hle
          rwa [leftRayAngle_top] at this
    have hinner_gt : 1 < inner ℝ v (unitDir θ) := by
      rw [hinner_eq]
      by_cases hcase1 : |pointX v| ≤ 1 ∧ 1 < pointY v
      · have hflag : useUpperRay P T = false := useUpperRay_eq_false_iff.mpr (Or.inl hcase1)
        have hθ_eq : θ = leftRayAngle n Δ := by rw [hθ_def, hflag]; rfl
        have hcos_ge : Real.cos (α - Real.pi / 2) ≤ Real.cos (α - θ) := by
          apply Real.cos_le_cos_of_nonneg_of_le_pi
          · linarith [hθ_eq ▸ hα_lo]
          · linarith [Real.pi_pos]
          · linarith [hθ_in_left.1]
        have hsin_eq : Real.cos (α - Real.pi / 2) = Real.sin α := Real.cos_sub_pi_div_two α
        have hmul : ‖v‖ * Real.sin α ≤ ‖v‖ * Real.cos (α - θ) :=
          mul_le_mul_of_nonneg_left (hsin_eq ▸ hcos_ge) (norm_nonneg v)
        linarith [hy_eq, hcase1.2]
      · by_cases hcase2 : 1 < |pointX v| ∧ pointY v ≤ 0
        · have hflag : useUpperRay P T = false := useUpperRay_eq_false_iff.mpr (Or.inr hcase2)
          have hθ_eq : θ = leftRayAngle n Δ := by rw [hθ_def, hflag]; rfl
          have hΔ_ge : 2 ^ (n - 1) ≤ Δ := sectorIndex_mid_le_of_y_nonpos hn hcase2.2
          have hθ_gepi : Real.pi ≤ θ := by
            have := leftRayAngle_mono n hΔ_ge
            rwa [← hθ_eq, leftRayAngle_mid hn] at this
          have hcos_ge : Real.cos (α - Real.pi) ≤ Real.cos (α - θ) := by
            apply Real.cos_le_cos_of_nonneg_of_le_pi
            · linarith [hθ_eq ▸ hα_lo]
            · linarith [Real.pi_pos]
            · linarith
          have hcospi : Real.cos (α - Real.pi) = -Real.cos α := Real.cos_sub_pi α
          have hmul : ‖v‖ * (-Real.cos α) ≤ ‖v‖ * Real.cos (α - θ) :=
            mul_le_mul_of_nonneg_left (hcospi ▸ hcos_ge) (norm_nonneg v)
          have hxneg1 : pointX v < -1 := by
            have h21 := hcase2.1
            rw [abs_of_neg hx] at h21
            linarith
          linarith [hx_eq]
        · have hflag : useUpperRay P T = true :=
            useUpperRay_eq_true_iff.mpr (not_or.mpr ⟨hcase1, hcase2⟩)
          have hθ_eq : θ = leftRayAngle n (Δ + 1) := by rw [hθ_def, hflag]; rfl
          by_cases hxneg1 : pointX v < -1
          · have hypos : 0 < pointY v := by
              by_contra hle; push Not at hle
              exact hcase2 ⟨by rw [abs_of_neg hx]; linarith, hle⟩
            have hΔ_lt : Δ + 1 ≤ 2 ^ (n - 1) := sectorIndex_mid_lt_of_y_pos hn hypos
            have hθ_lepi : θ ≤ Real.pi := by
              have := leftRayAngle_mono n hΔ_lt
              rwa [← hθ_eq, leftRayAngle_mid hn] at this
            have hcos_ge : Real.cos (Real.pi - α) ≤ Real.cos (θ - α) := by
              apply Real.cos_le_cos_of_nonneg_of_le_pi
              · linarith [hθ_eq ▸ hα_hi]
              · linarith [Real.pi_pos]
              · linarith
            rw [← Real.cos_neg (α - θ), neg_sub]
            have hcospi : Real.cos (Real.pi - α) = -Real.cos α := Real.cos_pi_sub α
            have hmul : ‖v‖ * (-Real.cos α) ≤ ‖v‖ * Real.cos (θ - α) :=
              mul_le_mul_of_nonneg_left (hcospi ▸ hcos_ge) (norm_nonneg v)
            linarith [hx_eq]
          · push Not at hxneg1
            have habsx : |pointX v| ≤ 1 := by rw [abs_of_neg hx]; linarith
            have habsy : 1 < |pointY v| := hnotB.resolve_left (not_lt.mpr habsx)
            have hyneg : pointY v < -1 := by
              by_contra hge; push Not at hge
              have hy1 : 1 < pointY v := by
                rcases lt_or_ge (pointY v) 0 with hlt | hnn
                · rw [abs_of_neg hlt] at habsy; linarith
                · rwa [abs_of_nonneg hnn] at habsy
              exact hcase1 ⟨habsx, hy1⟩
            have hcos_ge : Real.cos (3 * Real.pi / 2 - α) ≤ Real.cos (θ - α) := by
              apply Real.cos_le_cos_of_nonneg_of_le_pi
              · linarith [hθ_eq ▸ hα_hi]
              · linarith [Real.pi_pos]
              · linarith [hθ_in_left.2]
            rw [← Real.cos_neg (α - θ), neg_sub]
            have hsin_eq : Real.cos (3 * Real.pi / 2 - α) = -Real.sin α := by
              rw [show (3 * Real.pi / 2 - α : ℝ) = (Real.pi / 2 - α) + Real.pi by ring,
                Real.cos_add_pi, Real.cos_pi_div_two_sub]
            have hmul : ‖v‖ * (-Real.sin α) ≤ ‖v‖ * Real.cos (θ - α) :=
              mul_le_mul_of_nonneg_left (hsin_eq ▸ hcos_ge) (norm_nonneg v)
            linarith [hy_eq]
    refine ⟨hinner_gt, hangle, fun hge ↦ absurd hx (not_lt.mpr hge), ?_⟩
    intro _
    rw [targetFoot_eq, perpFoot_sub, pointX_smul, pointX_unitDir]
    have hcos_nonpos : Real.cos θ ≤ 0 := by
      have : 0 ≤ Real.cos (θ - Real.pi) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ_in_left.1], by linarith [hθ_in_left.2]⟩
      rw [Real.cos_sub_pi] at this
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hcos_nonpos

/-! ### Oracle Validity (`card ≤ k` and Pairwise Separation `≥ 1`) -/

private theorem dist_ge_one_of_pointX_abs {p q : Plane} (h : 1 ≤ |pointX p - pointX q|) :
    1 ≤ dist p q := h.trans (abs_pointX_sub_le_dist p q)

private theorem dist_ge_one_of_pointY_abs {p q : Plane} (h : 1 ≤ |pointY p - pointY q|) :
    1 ≤ dist p q := h.trans (abs_pointY_sub_le_dist p q)

theorem squarePebbles_card_and_separated {P T : Plane} (hT : T ∈ unitBox P) :
    (squarePebbles P T).card ≤ 4 ∧
    (0 ≤ pointX (T - P) → (squarePebbles P T).card ≤ 3) ∧
    IsSeparated (squarePebbles P T) := by
  classical
  rcases mem_unitBox.mp hT with ⟨hxB, hyB⟩
  rw [abs_le] at hxB hyB
  set x := pointX (T - P)
  set y := pointY (T - P)
  by_cases hx : 0 ≤ x
  · have hS := squarePebbles_of_nonneg hx
    rw [hS]
    set a1 := P + mkPoint 3 0
    set a2 := P + mkPoint 5 0
    set a3 := P + boxPointS' x y
    have hcard3 : ({a1, a2, a3} : Finset Plane).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    refine ⟨hcard3.trans (by norm_num), fun _ ↦ hcard3, ?_⟩
    have hy3 : 1 ≤ pointY (boxPointS' x y) := by
      simp only [pointY_boxPointS']; linarith [hxB.2, hyB.1]
    have h12 : 1 ≤ dist a1 a2 := dist_ge_one_of_pointX_abs (by
      simp only [a1, a2, pointX_add, pointX_mkPoint]
      rw [show pointX P + 3 - (pointX P + 5) = -2 by ring]; norm_num)
    have h13 : 1 ≤ dist a1 a3 := dist_ge_one_of_pointY_abs (by
      simp only [a1, a3, pointY_add, pointY_mkPoint]
      rw [show pointY P + 0 - (pointY P + pointY (boxPointS' x y)) =
        -pointY (boxPointS' x y) by ring, abs_neg, abs_of_nonneg (by linarith)]
      exact hy3)
    have h23 : 1 ≤ dist a2 a3 := dist_ge_one_of_pointY_abs (by
      simp only [a2, a3, pointY_add, pointY_mkPoint]
      rw [show pointY P + 0 - (pointY P + pointY (boxPointS' x y)) =
        -pointY (boxPointS' x y) by ring, abs_neg, abs_of_nonneg (by linarith)]
      exact hy3)
    rw [isSeparated_iff]
    intro p hp q hq hpq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact h12
    · exact h13
    · rw [dist_comm]; exact h12
    · exact absurd rfl hpq
    · exact h23
    · rw [dist_comm]; exact h13
    · rw [dist_comm]; exact h23
    · exact absurd rfl hpq
  · push Not at hx
    have hS := squarePebbles_of_neg hx
    rw [hS]
    set a0 := P
    set a1 := P + mkPoint (-3) 0
    set a2 := P + mkPoint (-5) 0
    set a3 := P - boxPointS' (-x) (-y)
    have hcard4 : ({a0, a1, a2, a3} : Finset Plane).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
    refine ⟨hcard4, fun hge ↦ absurd hx (not_lt.mpr hge), ?_⟩
    have hy3 : 1 ≤ pointY (boxPointS' (-x) (-y)) := by
      simp only [pointY_boxPointS']; linarith [hxB.1, hyB.2]
    have h01 : 1 ≤ dist a0 a1 := dist_ge_one_of_pointX_abs (by
      simp only [a0, a1, pointX_add, pointX_mkPoint]
      rw [show pointX P - (pointX P + -3) = 3 by ring]; norm_num)
    have h02 : 1 ≤ dist a0 a2 := dist_ge_one_of_pointX_abs (by
      simp only [a0, a2, pointX_add, pointX_mkPoint]
      rw [show pointX P - (pointX P + -5) = 5 by ring]; norm_num)
    have h12 : 1 ≤ dist a1 a2 := dist_ge_one_of_pointX_abs (by
      simp only [a1, a2, pointX_add, pointX_mkPoint]
      rw [show pointX P + -3 - (pointX P + -5) = 2 by ring]; norm_num)
    have h03 : 1 ≤ dist a0 a3 := dist_ge_one_of_pointY_abs (by
      simp only [a0, a3, pointY_sub]
      rw [show pointY P - (pointY P - pointY (boxPointS' (-x) (-y))) =
        pointY (boxPointS' (-x) (-y)) by ring, abs_of_nonneg (by linarith)]
      exact hy3)
    have h13 : 1 ≤ dist a1 a3 := dist_ge_one_of_pointY_abs (by
      simp only [a1, a3, pointY_add, pointY_sub, pointY_mkPoint]
      rw [show pointY P + 0 - (pointY P - pointY (boxPointS' (-x) (-y))) =
        pointY (boxPointS' (-x) (-y)) by ring, abs_of_nonneg (by linarith)]
      exact hy3)
    have h23 : 1 ≤ dist a2 a3 := dist_ge_one_of_pointY_abs (by
      simp only [a2, a3, pointY_add, pointY_sub, pointY_mkPoint]
      rw [show pointY P + 0 - (pointY P - pointY (boxPointS' (-x) (-y))) =
        pointY (boxPointS' (-x) (-y)) by ring, abs_of_nonneg (by linarith)]
      exact hy3)
    rw [isSeparated_iff]
    intro p hp q hq hpq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact h01
    · exact h02
    · exact h03
    · rw [dist_comm]; exact h01
    · exact absurd rfl hpq
    · exact h12
    · exact h13
    · rw [dist_comm]; exact h02
    · rw [dist_comm]; exact h12
    · exact absurd rfl hpq
    · exact h23
    · rw [dist_comm]; exact h03
    · rw [dist_comm]; exact h13
    · rw [dist_comm]; exact h23
    · exact absurd rfl hpq

private theorem dist_sidePoint_int {P : Plane} {negSide : Bool} {a b c d : ℤ}
    (hne : sidePoint P negSide (a : ℝ) (b : ℝ) ≠ sidePoint P negSide (c : ℝ) (d : ℝ)) :
    (1 : ℝ) ≤ dist (sidePoint P negSide (a : ℝ) (b : ℝ)) (sidePoint P negSide (c : ℝ) (d : ℝ)) := by
  have hs : |sideSign negSide| = 1 := abs_sideSign negSide
  have hne_pair : a ≠ c ∨ b ≠ d := by
    by_contra h
    push Not at h
    exact hne (by rw [h.1, h.2])
  rcases hne_pair with hac | hbd
  · have hge1 : (1 : ℝ) ≤ |(a : ℝ) - (c : ℝ)| := by
      have : (1 : ℤ) ≤ |a - c| := Int.one_le_abs (sub_ne_zero.mpr hac)
      exact_mod_cast this
    have hd := abs_pointX_sub_le_dist (sidePoint P negSide a b) (sidePoint P negSide c d)
    simp only [pointX_sidePoint] at hd
    have heq : pointX P + sideSign negSide * ↑a - (pointX P + sideSign negSide * ↑c) =
        sideSign negSide * (↑a - ↑c) := by ring
    rw [heq, abs_mul, hs, one_mul] at hd
    linarith
  · have hge1 : (1 : ℝ) ≤ |(b : ℝ) - (d : ℝ)| := by
      have : (1 : ℤ) ≤ |b - d| := Int.one_le_abs (sub_ne_zero.mpr hbd)
      exact_mod_cast this
    have hd := abs_pointY_sub_le_dist (sidePoint P negSide a b) (sidePoint P negSide c d)
    simp only [pointY_sidePoint] at hd
    have heq : pointY P + sideSign negSide * ↑b - (pointY P + sideSign negSide * ↑d) =
        sideSign negSide * (↑b - ↑d) := by ring
    rw [heq, abs_mul, hs, one_mul] at hd
    linarith

private theorem mem_encodingPebbles_int_coords {P q : Plane} {negSide : Bool} {μ : List Bool}
    (hq : q ∈ encodingPebbles P negSide μ) :
    ∃ a b : ℤ, q = sidePoint P negSide (a : ℝ) (b : ℝ) ∧ (q ≠ P → 1 ≤ a) := by
  have hPeq : P = sidePoint P negSide ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) := by
    ext <;> simp
  rcases mem_encodingPebbles_iff.mp hq with
    ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨i, _, rfl⟩
  · exact ⟨0, 0, hPeq, fun h ↦ absurd rfl h⟩
  · exact ⟨1, 0, by simp, fun _ ↦ by omega⟩
  · exact ⟨1, 1, by simp, fun _ ↦ by omega⟩
  · exact ⟨2, 1, by simp, fun _ ↦ by omega⟩
  · cases hhd : μ.headD false
    · rw [termPebble1_of_false hhd]; exact ⟨5, 1, by simp, fun _ ↦ by omega⟩
    · rw [termPebble1_of_true hhd]; exact ⟨4, 1, by simp, fun _ ↦ by omega⟩
  · cases hhd : μ.headD false
    · rw [termPebble2_of_false hhd]
      refine ⟨2 * (μ.length : ℤ) + 7, 0, ?_, fun _ ↦ by omega⟩
      push_cast; rfl
    · rw [termPebble2_of_true hhd]
      refine ⟨2 * (μ.length : ℤ) + 6, 0, ?_, fun _ ↦ by omega⟩
      push_cast; rfl
  · cases hbit : μ.getD i false
    · rw [bitPebble_of_false hbit]
      refine ⟨2 * ((i : ℤ) + 1) + 2, 0, ?_, fun _ ↦ by omega⟩
      push_cast; rfl
    · rw [bitPebble_of_true hbit]
      refine ⟨2 * ((i : ℤ) + 1) + 1, 0, ?_, fun _ ↦ by omega⟩
      push_cast; rfl

theorem encodingPebbles_card_and_separated (P : Plane) (negSide : Bool) (μ : List Bool) :
    (encodingPebbles P negSide μ).card ≤ (if negSide then 1 else 0) + 5 + μ.length ∧
    IsSeparated (encodingPebbles P negSide μ) := by
  refine ⟨encodingPebbles_card_le P negSide μ, ?_⟩
  rw [isSeparated_iff]
  intro p hp q hq hpq
  obtain ⟨a, b, rfl, _⟩ := mem_encodingPebbles_int_coords hp
  obtain ⟨c, d, rfl, _⟩ := mem_encodingPebbles_int_coords hq
  exact dist_sidePoint_int hpq

/-- **Oracle validity**: For every `k ≥ 9`, `multiPebbleOracle k` places at most `k` pairwise
`1`-separated pebbles for all start/treasure pairs `(P, T)`. -/
theorem multiPebbleOracle_valid {k : ℕ} (hk : 9 ≤ k) : ValidOracle k (multiPebbleOracle k) := by
  classical
  rw [validOracle_iff]
  intro P T
  by_cases hB : T ∈ unitBox P
  · rw [multiPebbleOracle_of_mem_unitBox hB]
    obtain ⟨hcard4, _, hsep⟩ := squarePebbles_card_and_separated hB
    exact ⟨hcard4.trans (by omega), hsep⟩
  · rw [multiPebbleOracle_of_notMem_unitBox hB]
    set negSide := decide (0 ≤ pointX (T - P))
    set μ := encodeBits (k - 8) (useUpperRay P T) (sectorIndex (k - 8) P T)
    obtain ⟨hcardE, hsepE⟩ := encodingPebbles_card_and_separated P negSide μ
    have hμlen : μ.length = (k - 8) + 1 := encodeBits_length _ _ _
    have hcard : (insert (targetFoot k P T) (encodingPebbles P negSide μ)).card ≤ k := by
      have h1 := Finset.card_insert_le (targetFoot k P T) (encodingPebbles P negSide μ)
      have h2 : (if negSide = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    refine ⟨hcard, ?_⟩
    obtain ⟨hinner, _, hxR, hxL⟩ := targetFoot_geometry hk hB
    have hfoot_distP : 1 < dist P (targetFoot k P T) := by
      rw [dist_comm, dist_eq_norm, targetFoot_eq, perpFoot_sub, norm_smul, norm_unitDir, mul_one,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact hinner
    have hfoot_sep : ∀ q ∈ encodingPebbles P negSide μ, 1 ≤ dist (targetFoot k P T) q := by
      intro q hq
      obtain ⟨a, b, rfl, ha⟩ := mem_encodingPebbles_int_coords hq
      by_cases hqP : sidePoint P negSide (a : ℝ) (b : ℝ) = P
      · rw [hqP, dist_comm]
        exact le_of_lt hfoot_distP
      · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha hqP
        have hd := abs_pointX_sub_le_dist (targetFoot k P T) (sidePoint P negSide a b)
        by_cases hx : 0 ≤ pointX (T - P)
        · have hns : negSide = true := decide_eq_true hx
          have hfx : 0 ≤ pointX (targetFoot k P T - P) := hxR hx
          simp only [pointX_sub] at hfx
          rw [hns] at hd ⊢
          simp only [pointX_sidePoint, sideSign_true] at hd
          have hge : 1 ≤ pointX (targetFoot k P T) - (pointX P + (-1) * (a : ℝ)) := by linarith
          linarith [le_abs_self (pointX (targetFoot k P T) - (pointX P + (-1) * (a : ℝ)))]
        · push Not at hx
          have hns : negSide = false := decide_eq_false (not_le.mpr hx)
          have hfx : pointX (targetFoot k P T - P) ≤ 0 := hxL hx
          simp only [pointX_sub] at hfx
          rw [hns] at hd ⊢
          simp only [pointX_sidePoint, sideSign_false] at hd
          have hge : 1 ≤ (pointX P + 1 * (a : ℝ)) - pointX (targetFoot k P T) := by linarith
          linarith [neg_le_abs (pointX (targetFoot k P T) - (pointX P + 1 * (a : ℝ)))]
    rw [isSeparated_iff]
    intro p hp q hq hpq
    simp only [Finset.mem_insert] at hp hq
    rcases hp with rfl | hpE <;> rcases hq with rfl | hqE
    · exact absurd rfl hpq
    · exact hfoot_sep q hqE
    · rw [dist_comm]; exact hfoot_sep p hpE
    · exact isSeparated_iff.mp hsepE p hpE q hqE hpq

/-! ### Sector Cost Trigonometric Bounds -/

/-- For `0 ≤ γ ≤ θ ≤ π / 4`, `sin γ + cos γ ≤ sin θ + cos θ` (used for `k ≥ 10`). -/
theorem sin_add_cos_le_of_le_pi_div_four {γ θ : ℝ} (hγ0 : 0 ≤ γ) (hγθ : γ ≤ θ)
    (hθ : θ ≤ Real.pi / 4) : Real.sin γ + Real.cos γ ≤ Real.sin θ + Real.cos θ := by
  have hid : ∀ t : ℝ, Real.sin t + Real.cos t = Real.sqrt 2 * Real.sin (t + Real.pi / 4) := by
    intro t
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hfac : Real.sqrt 2 * (Real.sin t * (Real.sqrt 2 / 2) + Real.cos t * (Real.sqrt 2 / 2)) =
        (Real.sqrt 2 ^ 2 / 2) * (Real.sin t + Real.cos t) := by ring
    rw [hfac, hsq2]
    ring
  rw [hid γ, hid θ]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith) (by linarith)

/-- Universal bound `sin γ + cos γ ≤ √2` for all `γ : ℝ` (sharp for `k = 9`). -/
theorem sin_add_cos_le_sqrt_two (γ : ℝ) : Real.sin γ + Real.cos γ ≤ Real.sqrt 2 := by
  have hid : Real.sin γ + Real.cos γ = Real.sqrt 2 * Real.sin (γ + Real.pi / 4) := by
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hfac : Real.sqrt 2 * (Real.sin γ * (Real.sqrt 2 / 2) + Real.cos γ * (Real.sqrt 2 / 2)) =
        (Real.sqrt 2 ^ 2 / 2) * (Real.sin γ + Real.cos γ) := by ring
    rw [hfac, hsq2]
    ring
  rw [hid]
  nlinarith [Real.sin_le_one (γ + Real.pi / 4), Real.sqrt_nonneg 2]

/-! ### Formalization-Note Counterexamples (Discrepancies 3 & 4) -/

/-- **Formalization-note counterexample (Discrepancy 3, `k = 9`)**: Under the paper's unpatched
Case-1 rule (`paperUseUpperRay`, `main.tex:327, 389`), for `k = 9` and `T = P + (2, 0) ∉ unitBox P`,
the foot `paperTargetFoot 9 P T` coincides with `P` itself (distance `0 < 1` from `p_0 = P`). -/
theorem paper_case1_k9_collision (P : Plane) :
    let T := P + mkPoint 2 0
    T ∉ unitBox P ∧ paperTargetFoot 9 P T = P := by
  classical
  dsimp only
  set T := P + mkPoint 2 0
  have hTP : T - P = mkPoint 2 0 := by simp [T]
  have hnotB : T ∉ unitBox P := by
    intro h
    have hx := (mem_unitBox.mp h).1
    rw [hTP] at hx
    simp at hx
  have hΔ : sectorIndex 1 P T = 1 := by
    rw [sectorIndex_eq, hTP, sectorAngle_one]
    simp only [pointY_mkPoint, zero_div, Real.arcsin_zero, sub_zero]
    have hdiv : (Real.pi / 2) / (Real.pi / 2) = 1 :=
      div_self (ne_of_gt (by positivity))
    rw [hdiv]
    norm_num
  have hflag : paperUseUpperRay P T = true := by
    rw [paperUseUpperRay_eq_true_iff, hTP]
    simp
  have hθ : paperTargetRayAngle 9 P T = -(Real.pi / 2) := by
    rw [paperTargetRayAngle_of_nonneg (by rw [hTP]; simp)]
    rw [show (9 - 8 : ℕ) = 1 by rfl, hΔ, hflag]
    simp only [↓reduceIte]
    simpa using rightRayAngle_top 1
  refine ⟨hnotB, ?_⟩
  rw [paperTargetFoot_eq, perpFoot_eq_add, hθ, hTP, unitDir_neg_pi_div_two, inner_eq]
  simp

/-- **Formalization-note counterexample (Discrepancy 3, all `k ≥ 9`)**: Under the paper's unpatched
Case-1 rule (`paperUseUpperRay`, `main.tex:327, 389`), for every `k ≥ 9` there exists
`T ∉ unitBox P` with `pointX (T - P) > 1` such that `dist P (paperTargetFoot k P T) < 1`, violating
the minimum separation `≥ 1` between `p_T` and `p_0 = P`. -/
theorem paper_case1_separation_counterexample {k : ℕ} (hk : 9 ≤ k) (P : Plane) :
    ∃ T : Plane, T ∉ unitBox P ∧ 1 < pointX (T - P) ∧ dist P (paperTargetFoot k P T) < 1 := by
  classical
  by_cases hk9 : k = 9
  · subst hk9
    obtain ⟨hnotB, hfoot⟩ := paper_case1_k9_collision P
    refine ⟨P + mkPoint 2 0, hnotB, by simp, ?_⟩
    rw [hfoot, dist_self]
    norm_num
  · have hk10 : 10 ≤ k := by omega
    set n := k - 8
    have hn2 : 2 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    set θ' := sectorAngle n
    have hθpos : 0 < θ' := sectorAngle_pos n
    have hθle : θ' ≤ Real.pi / 4 := sectorAngle_le_pi_div_four hn2
    have hcos_pos : 0 < Real.cos θ' :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_lt1 : Real.cos θ' < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hθpos
    set x := (1 + 1 / Real.cos θ') / 2
    have hx_gt1 : 1 < x := by
      have h1 : 1 < 1 / Real.cos θ' := (one_lt_div hcos_pos).mpr hcos_lt1
      dsimp only [x]
      linarith
    have hx_mul_lt1 : x * Real.cos θ' < 1 := by
      have hne : Real.cos θ' ≠ 0 := ne_of_gt hcos_pos
      have hcalc : x * Real.cos θ' = (Real.cos θ' + 1) / 2 := by
        unfold x; field_simp
      rw [hcalc]
      linarith
    set T := P + mkPoint x 0
    have hTP : T - P = mkPoint x 0 := by simp [T]
    have hnotB : T ∉ unitBox P := by
      intro h
      have hxb := (mem_unitBox.mp h).1
      rw [hTP, pointX_mkPoint, abs_of_pos (by linarith)] at hxb
      linarith
    have hΔ : sectorIndex n P T = 2 ^ (n - 1) := by
      rw [sectorIndex_eq, hTP]
      simp only [pointY_mkPoint, zero_div, Real.arcsin_zero, sub_zero]
      have hdiv : Real.pi / 2 / sectorAngle n = ((2 ^ (n - 1) : ℕ) : ℝ) := by
        rw [div_eq_iff (ne_of_gt hθpos)]
        push_cast
        exact (two_pow_pred_mul_sectorAngle hn1).symm
      rw [hdiv, Nat.floor_natCast]
      have hsub : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by
          have h1 : n = (n - 1) + 1 := by omega
          conv_lhs => rw [h1]
          rw [pow_succ, mul_comm]
        have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
        omega
      exact Nat.min_eq_right hsub
    have hflag : paperUseUpperRay P T = true := by
      rw [paperUseUpperRay_eq_true_iff, hTP]
      simp
    have hθ : paperTargetRayAngle k P T = -θ' := by
      rw [paperTargetRayAngle_of_nonneg (by rw [hTP, pointX_mkPoint]; linarith)]
      change rightRayAngle n (if paperUseUpperRay P T then sectorIndex n P T + 1
          else sectorIndex n P T) = -θ'
      rw [hΔ, hflag]
      simp only [↓reduceIte]
      rw [rightRayAngle_succ, rightRayAngle_mid hn1]
      ring
    refine ⟨T, hnotB, by rw [hTP, pointX_mkPoint]; exact hx_gt1, ?_⟩
    rw [dist_comm, dist_eq_norm, paperTargetFoot_eq, perpFoot_sub, hθ, hTP]
    have hinner : inner ℝ (mkPoint x 0) (unitDir (-θ')) = x * Real.cos θ' := by
      rw [inner_eq]
      simp [Real.cos_neg]
    rw [hinner, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by linarith) hcos_pos)]
    exact hx_mul_lt1

/-- **Formalization-note counterexample (Discrepancy 4, Lemma `NotBox-sector` at `k = 9`)**:
At `k = 9`, `θ' = π / 2` satisfies `sin θ' + cos θ' = 1`, whereas for every `r > 1` the treasure
`T = P + (r, r) ∉ unitBox P` incurs orthogonal sector path cost `√2 * dist P T > dist P T`. -/
theorem sector_cost_k9_counterexample (P : Plane) {r : ℝ} (hr : 1 < r) :
    let T := P + mkPoint r r
    T ∉ unitBox P ∧
    dist P (targetFoot 9 P T) + dist (targetFoot 9 P T) T = Real.sqrt 2 * dist P T ∧
    dist P T * (Real.sin (sectorAngle 1) + Real.cos (sectorAngle 1)) <
      dist P (targetFoot 9 P T) + dist (targetFoot 9 P T) T := by
  classical
  dsimp only
  set T := P + mkPoint r r
  have hTP : T - P = mkPoint r r := by simp [T]
  have hrpos : 0 < r := by linarith
  have hnotB : T ∉ unitBox P := by
    intro h
    have hx := (mem_unitBox.mp h).1
    rw [hTP, pointX_mkPoint, abs_of_pos hrpos] at hx
    linarith
  have hnorm : ‖T - P‖ = r * Real.sqrt 2 := by
    rw [hTP, norm_eq_sqrt]
    simp only [pointX_mkPoint, pointY_mkPoint]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : r ^ 2 + r ^ 2 = (r * Real.sqrt 2) ^ 2 := by nlinarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hdistPT : dist P T = r * Real.sqrt 2 := by
    rw [dist_comm, dist_eq_norm, hnorm]
  have hΔ : sectorIndex 1 P T = 0 := by
    have hlt := sectorIndex_mid_lt_of_y_pos (n := 1) le_rfl (P := P) (T := T)
      (by rw [hTP, pointY_mkPoint]; exact hrpos)
    omega
  have hflag : useUpperRay P T = true := by
    rw [useUpperRay_eq_true_iff, hTP]
    simp only [pointX_mkPoint, pointY_mkPoint, abs_of_pos hrpos, not_or, not_and]
    exact ⟨fun h ↦ absurd h (not_le.mpr hr), fun _ h ↦ absurd h (not_le.mpr hrpos)⟩
  have hθ : targetRayAngle 9 P T = 0 := by
    rw [targetRayAngle_of_nonneg (by rw [hTP, pointX_mkPoint]; exact le_of_lt hrpos)]
    rw [show (9 - 8 : ℕ) = 1 by rfl, hΔ, hflag]
    simp only [↓reduceIte]
    simpa using rightRayAngle_mid (n := 1) le_rfl
  have hfoot : targetFoot 9 P T = P + mkPoint r 0 := by
    rw [targetFoot_eq, perpFoot_eq_add, hθ, hTP, unitDir_zero, inner_eq]
    ext <;> simp
  have hd1 : dist P (targetFoot 9 P T) = r := by
    rw [hfoot, dist_eq_sqrt]
    simp only [pointX_add, pointY_add, pointX_mkPoint, pointY_mkPoint]
    have hsq : (pointX P - (pointX P + r)) ^ 2 + (pointY P - (pointY P + 0)) ^ 2 = r ^ 2 := by
      ring
    rw [hsq, Real.sqrt_sq (le_of_lt hrpos)]
  have hd2 : dist (targetFoot 9 P T) T = r := by
    rw [hfoot, dist_eq_sqrt]
    simp only [T, pointX_add, pointY_add, pointX_mkPoint, pointY_mkPoint]
    have hsq : (pointX P + r - (pointX P + r)) ^ 2 + (pointY P + 0 - (pointY P + r)) ^ 2 =
        r ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (le_of_lt hrpos)]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcost_eq : dist P (targetFoot 9 P T) + dist (targetFoot 9 P T) T =
      Real.sqrt 2 * dist P T := by
    rw [hd1, hd2, hdistPT]
    nlinarith
  have htrig : Real.sin (sectorAngle 1) + Real.cos (sectorAngle 1) = 1 := by
    rw [sectorAngle_one]
    simp
  have hsq2_gt1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨hnotB, hcost_eq, ?_⟩
  rw [htrig, mul_one, hcost_eq, hdistPT]
  have hdpos : 0 < r * Real.sqrt 2 := by positivity
  nlinarith

end Papers.arxiv_2305_06067

end
