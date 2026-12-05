module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, "Tetrationally Compact
   Entanglement Purification", arXiv:2311.10971, https://arxiv.org/abs/2311.10971. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10971.FullConstruction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Time Complexity Analysis: Refutation of `Õ(log(1/ε))` and `Õ((log(1/ε))²)` Upper Bound

Formalization of the time-complexity analysis in the Abstract (`main.tex:116`), Introduction
(`main.tex:150`), Section 2.7 (`main.tex:613-615`), and Conclusion (`main.tex:655`) of Craig
Gidney, *Tetrationally Compact Entanglement Purification* (`arXiv:2311.10971`).

## Main definitions

* `Papers.arxiv_2311_10971.roundsToStages`: converts a list of `(m₁, m₂)` alternating
  Bias-Boosting and Bias-Busting round counts into its `List StageSpec`.
* `Papers.arxiv_2311_10971.ValidAltRounds`: standing-regime predicate requiring `1 ≤ m₁` and
  every intermediate state to have infidelity `≤ 1/2`.
* `Papers.arxiv_2311_10971.altRoundsSeq`: the paper's exact sequence of `(m₁, m₂)` alternating
  rounds following Stage 8 (`roundsToStages (altRoundsSeq r) = altStagesSeq r`).

## Main results

* `alternating_boost_bust_quadratic_lower_bound`: for any valid alternating Bias-Boosting +
  Bias-Busting protocol starting from `u₀` (`0 < u₀.y`, `0 < u₀.z`),
  `(log(1 / u_out.infidelity))² ≤ idealChannelUses * log(8 / u₀.zRatio) * log(4 / u₀.yRatio)`.
* `validAltRounds_nonvacuity_witness`: concrete non-vacuity witness showing the post-bootstrap
  state `A = [1, 1/1000, 1/1000, 1/1000]` with round `(9, 2)` inhabits all hypotheses.
* `refutation_quasilinear_time_alternating_boost_bust` and
  `refutation_paper_schedule_quasilinear_time`: formal refutations under standard Lean axioms of
  the claimed `Õ(log(1/ε))` time complexity (`main.tex:116, 150, 613-615, 655`), both for arbitrary
  valid alternating Bias-Boosting + Bias-Busting schedules and specialized unconditionally to the
  paper's concrete schedule `eightStagePrefix ++ altStagesSeq r`.
* `time_upper_bound_quadratic_polylog`: sharp true upper bound proving that the paper's
  construction with a truncated final round achieves both `storageQubits ≤ 4 * Nat.logStar ⌈1/ε⌉₊
  + 9` (`O(log*(1/ε))`) AND expected channel uses `O((log(1/ε))² * (log log(1/ε))²) =
  Õ((log(1/ε))²)` for every `ε > 0`.
-/

public section

namespace Papers.arxiv_2311_10971

/-! ### Refutation of `Õ(log(1/ε))` Time Complexity (`main.tex:116, 150, 613-615, 655`) -/

/-- Exact lower bound on a Bias-Boosting stage (`m₁` self `Y`-boosts): for any `u : PosOdds` with
`u.yRatio ≤ 1`, `B = biasBoostIter u u m₁` satisfies `B.zRatio ≥ (u.zRatio / 2)^m₁ * u.zRatio` and
`u.yRatio ≤ B.yRatio ≤ 1`. -/
private theorem biasBoostIter_lower_bounds {u : PosOdds} (hy1 : u.yRatio ≤ 1) (m₁ : ℕ) :
    (u.zRatio / 2) ^ m₁ * u.zRatio ≤ (biasBoostIter u u m₁).zRatio ∧
    u.yRatio ≤ (biasBoostIter u u m₁).yRatio ∧
    (biasBoostIter u u m₁).yRatio ≤ 1 := by
  have hy0 : 0 ≤ u.yRatio := u.yRatio_nonneg
  have hz0 : 0 ≤ u.zRatio := u.zRatio_nonneg
  induction m₁ with
  | zero =>
    simp only [biasBoostIter_zero, pow_zero, one_mul]
    exact ⟨le_rfl, le_rfl, hy1⟩
  | succ m₁ ih =>
    rcases ih with ⟨ihz, ihy_ge, ihy_le⟩
    set v := biasBoostIter u u m₁
    have hvw := v.w_pos
    have huw := u.w_pos
    have hv_y : v.y ≤ v.w := (div_le_one hvw).1 (by rwa [← OddsVec.yRatio_eq])
    have hu_y : u.y ≤ u.w := (div_le_one huw).1 (by rwa [← OddsVec.yRatio_eq])
    have hw_le : (PosOdds.distill .Y v u).w ≤ 2 * (v.w * u.w) := by
      rw [PosOdds.distill_Y_w]; nlinarith [v.y_nonneg, u.y_nonneg]
    have hw_pos : 0 < (PosOdds.distill .Y v u).w := (PosOdds.distill .Y v u).w_pos
    refine ⟨?_, ?_, ?_⟩
    · rw [biasBoostIter_succ]
      change _ ≤ (PosOdds.distill .Y v u).zRatio
      rw [OddsVec.zRatio_eq (PosOdds.distill .Y v u).toOddsVec, PosOdds.distill_Y_z]
      have hnum : v.z * u.z ≤ v.x * u.x + v.z * u.z := by nlinarith [v.x_nonneg, u.x_nonneg]
      have h1 : (v.z * u.z) / (2 * (v.w * u.w)) ≤
          (v.x * u.x + v.z * u.z) / (PosOdds.distill .Y v u).w :=
        le_trans (div_le_div_of_nonneg_left (mul_nonneg v.z_nonneg u.z_nonneg) hw_pos hw_le)
          (div_le_div_of_nonneg_right hnum (le_of_lt hw_pos))
      have h2 : (v.z * u.z) / (2 * (v.w * u.w)) = v.zRatio * (u.zRatio / 2) := by
        rw [OddsVec.zRatio_eq, OddsVec.zRatio_eq]
        field_simp [ne_of_gt hvw, ne_of_gt huw]
      rw [h2] at h1
      calc (u.zRatio / 2) ^ (m₁ + 1) * u.zRatio
          = ((u.zRatio / 2) ^ m₁ * u.zRatio) * (u.zRatio / 2) := by rw [pow_succ]; ring
        _ ≤ v.zRatio * (u.zRatio / 2) := mul_le_mul_of_nonneg_right ihz (by positivity)
        _ ≤ _ := h1
    · rw [biasBoostIter_succ]
      change u.yRatio ≤ (PosOdds.distill .Y v u).yRatio
      rw [OddsVec.yRatio_eq u.toOddsVec, OddsVec.yRatio_eq (PosOdds.distill .Y v u).toOddsVec,
        div_le_div_iff₀ huw hw_pos, PosOdds.distill_Y_y, PosOdds.distill_Y_w]
      have hsq : 0 ≤ u.w ^ 2 - u.y ^ 2 := by nlinarith [u.y_nonneg]
      nlinarith [mul_nonneg v.y_nonneg hsq]
    · rw [biasBoostIter_succ]
      change (PosOdds.distill .Y v u).yRatio ≤ 1
      rw [OddsVec.yRatio_eq (PosOdds.distill .Y v u).toOddsVec, div_le_one hw_pos,
        PosOdds.distill_Y_y, PosOdds.distill_Y_w]
      nlinarith

/-- Exact lower bound on a Bias-Busting stage (`m₂` alternating `XZ`-boost pairs) assuming all
intermediate states stay at infidelity `≤ 1/2` (`x + y + z ≤ w`). -/
private theorem biasBustIter_lower_bounds {B : PosOdds} (hB_inf : B.infidelity ≤ 1 / 2) (m₂ : ℕ)
    (hstep_inf : ∀ j < m₂, (biasBustIter B B j).infidelity ≤ 1 / 2) :
    (if m₂ = 0 then B.zRatio else B.zRatio / 2) ≤ (biasBustIter B B m₂).zRatio ∧
    (B.yRatio ^ 2 / 2) ^ m₂ * B.yRatio ≤ (biasBustIter B B m₂).yRatio := by
  have hBsum : B.x + B.y + B.z ≤ B.w := (OddsVec.infidelity_le_half_iff B.toOddsVec).1 hB_inf
  have hBw := B.w_pos
  have hpair : ∀ v : PosOdds, v.infidelity ≤ 1 / 2 →
      B.zRatio / 2 ≤ (biasBustPair v B).zRatio ∧
      v.yRatio * (B.yRatio ^ 2 / 2) ≤ (biasBustPair v B).yRatio := by
    intro v hv_inf
    have hvsum : v.x + v.y + v.z ≤ v.w := (OddsVec.infidelity_le_half_iff v.toOddsVec).1 hv_inf
    have hvw := v.w_pos
    have hw_out_eq :
        (biasBustPair v B).w =
          v.w * B.w ^ 2 + v.x * B.x * B.w + v.y * B.z ^ 2 + v.z * B.y * B.z := by
      simp only [biasBustPair_eq_distill, PosOdds.distill_Z_w, PosOdds.distill_X_w,
        PosOdds.distill_X_z]
      ring
    have hw_out_le : (biasBustPair v B).w ≤ 2 * (v.w * B.w ^ 2) := by
      rw [hw_out_eq]
      have h1 : B.x * B.w ≤ B.w ^ 2 := by nlinarith [B.y_nonneg, B.z_nonneg]
      have h2 : B.z ^ 2 ≤ B.w ^ 2 := by nlinarith [B.x_nonneg, B.y_nonneg, B.z_nonneg]
      have h3 : B.y * B.z ≤ B.w ^ 2 := by nlinarith [B.x_nonneg, B.y_nonneg, B.z_nonneg]
      have h4 : v.x * B.x * B.w + v.y * B.z ^ 2 + v.z * B.y * B.z ≤
          (v.x + v.y + v.z) * B.w ^ 2 := by
        nlinarith [v.x_nonneg, v.y_nonneg, v.z_nonneg]
      nlinarith [sq_nonneg B.w]
    have hw_pos := (biasBustPair v B).w_pos
    have hvx := v.x_nonneg; have hvy := v.y_nonneg; have hvz := v.z_nonneg
    have hBx := B.x_nonneg; have hBy := B.y_nonneg; have hBz := B.z_nonneg
    refine ⟨?_, ?_⟩
    · rw [OddsVec.zRatio_eq (biasBustPair v B).toOddsVec]
      have hz_eq : (biasBustPair v B).z =
          (v.w * B.w + v.x * B.x) * B.z + (v.y * B.z + v.z * B.y) * B.w := by
        simp only [biasBustPair_eq_distill, PosOdds.distill_Z_z, PosOdds.distill_X_w,
          PosOdds.distill_X_z]
      have hz_ge : v.w * B.w * B.z ≤ (biasBustPair v B).z := by
        rw [hz_eq]
        have hrem : 0 ≤ v.x * B.x * B.z + (v.y * B.z + v.z * B.y) * B.w := by positivity
        linarith
      have h1 : (v.w * B.w * B.z) / (2 * (v.w * B.w ^ 2)) ≤
          (biasBustPair v B).z / (biasBustPair v B).w :=
        le_trans (div_le_div_of_nonneg_left (by positivity) hw_pos hw_out_le)
          (div_le_div_of_nonneg_right hz_ge (le_of_lt hw_pos))
      have h2 : (v.w * B.w * B.z) / (2 * (v.w * B.w ^ 2)) = B.zRatio / 2 := by
        rw [OddsVec.zRatio_eq]; field_simp [ne_of_gt hvw, ne_of_gt hBw]
      linarith
    · rw [OddsVec.yRatio_eq (biasBustPair v B).toOddsVec]
      have hy_eq : (biasBustPair v B).y =
          (v.w * B.x + v.x * B.w) * B.x + (v.y * B.y + v.z * B.z) * B.y := by
        simp only [biasBustPair_eq_distill, PosOdds.distill_Z_y, PosOdds.distill_X_x,
          PosOdds.distill_X_y]
      have hy_ge : v.y * B.y ^ 2 ≤ (biasBustPair v B).y := by
        rw [hy_eq]
        have hrem : 0 ≤ (v.w * B.x + v.x * B.w) * B.x + v.z * B.z * B.y := by positivity
        linarith
      have h1 : (v.y * B.y ^ 2) / (2 * (v.w * B.w ^ 2)) ≤
          (biasBustPair v B).y / (biasBustPair v B).w :=
        le_trans (div_le_div_of_nonneg_left (by positivity) hw_pos hw_out_le)
          (div_le_div_of_nonneg_right hy_ge (le_of_lt hw_pos))
      have h2 : (v.y * B.y ^ 2) / (2 * (v.w * B.w ^ 2)) = v.yRatio * (B.yRatio ^ 2 / 2) := by
        rw [OddsVec.yRatio_eq, OddsVec.yRatio_eq]; field_simp [ne_of_gt hvw, ne_of_gt hBw]
      linarith
  induction m₂ with
  | zero =>
    simp [biasBustIter_zero]
  | succ m₂ ih =>
    have ⟨_, ihy⟩ := ih (fun j hj => hstep_inf j (Nat.lt_succ_of_lt hj))
    have ⟨hz_step, hy_step⟩ := hpair (biasBustIter B B m₂) (hstep_inf m₂ (Nat.lt_succ_self m₂))
    simp only [Nat.succ_ne_zero, ite_false, biasBustIter_succ]
    refine ⟨hz_step, ?_⟩
    calc (B.yRatio ^ 2 / 2) ^ (m₂ + 1) * B.yRatio
        = ((B.yRatio ^ 2 / 2) ^ m₂ * B.yRatio) * (B.yRatio ^ 2 / 2) := by rw [pow_succ]; ring
      _ ≤ (biasBustIter B B m₂).yRatio * (B.yRatio ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ihy (by positivity)
      _ ≤ (biasBustPair (biasBustIter B B m₂) B).yRatio := hy_step

/-- Convert a list of alternating `(m₁, m₂)` round counts into its `List StageSpec`. -/
def roundsToStages : List (ℕ × ℕ) → List StageSpec
  | [] => []
  | (m₁, m₂) :: rest => .biasBoost m₁ :: .biasBust m₂ :: roundsToStages rest

@[simp] theorem roundsToStages_nil : roundsToStages [] = [] := by rw [roundsToStages]

@[simp] theorem roundsToStages_cons (m₁ m₂ : ℕ) (rest : List (ℕ × ℕ)) :
    roundsToStages ((m₁, m₂) :: rest) = .biasBoost m₁ :: .biasBust m₂ :: roundsToStages rest := by
  rw [roundsToStages]

theorem roundsToStages_append (r₁ r₂ : List (ℕ × ℕ)) :
    roundsToStages (r₁ ++ r₂) = roundsToStages r₁ ++ roundsToStages r₂ := by
  induction r₁ with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨m₁, m₂⟩
    simp [ih]

/-- Regularity predicate stating that every intermediate state during a sequence of alternating
`(m₁, m₂)` Bias-Boost / Bias-Bust rounds has infidelity `≤ 1/2` (the standing regime of the paper)
and every Bias-Boosting stage performs at least `1` boost (`1 ≤ m₁`). -/
def ValidAltRounds : PosOdds → List (ℕ × ℕ) → Prop
  | u, [] => u.infidelity ≤ 1 / 2
  | u, (m₁, m₂) :: rest =>
      1 ≤ m₁ ∧
      u.infidelity ≤ 1 / 2 ∧
      (∀ j ≤ m₂,
        (biasBustIter (biasBoostIter u u m₁) (biasBoostIter u u m₁) j).infidelity ≤ 1 / 2) ∧
      ValidAltRounds
        (biasBustIter (biasBoostIter u u m₁) (biasBoostIter u u m₁) m₂) rest

theorem validAltRounds_nil_iff (u : PosOdds) : ValidAltRounds u [] ↔ u.infidelity ≤ 1 / 2 := by
  rw [ValidAltRounds]

theorem validAltRounds_append {u : PosOdds} {r₁ r₂ : List (ℕ × ℕ)}
    (h₁ : ValidAltRounds u r₁)
    (h₂ : ValidAltRounds (evalProtocol u (roundsToStages r₁)) r₂) :
    ValidAltRounds u (r₁ ++ r₂) := by
  induction r₁ generalizing u with
  | nil => simpa using h₂
  | cons p rest ih =>
    rcases p with ⟨m₁, m₂⟩
    rcases h₁ with ⟨hm₁, hu, hmid, hrest⟩
    refine ⟨hm₁, hu, hmid, ih hrest ?_⟩
    simpa [roundsToStages_cons, evalProtocol_cons, StageSpec.eval_biasBoost,
      StageSpec.eval_biasBust] using h₂

/-- Quadratic Lower Bound Theorem for Alternating Bias-Boosting + Bias-Busting Protocols:
for ANY initial state `u₀ : PosOdds` with `0 < u₀.y`, `0 < u₀.z` and ANY valid sequence of
alternating `(biasBoost m₁, biasBust m₂)` rounds (`m₁ ≥ 1`, intermediate infidelities `≤ 1/2`),
letting `stages = roundsToStages rounds` and `u_out = evalProtocol u₀ stages`, the discard-free
channel uses satisfy
`(log (1 / u_out.infidelity))² ≤ idealChannelUses stages * log (8 / u₀.zRatio) *
log (4 / u₀.yRatio)`.

This is the core structural obstruction behind the refutation of the `Õ(log(1/ε))` time
claim (`main.tex:116, 150, 613-615, 655`): Bias Boosting and Bias Busting multiply `log(1/ε)` by
`O(m₁)` and `O(m₂)` respectively while multiplying channel uses by `(m₁ + 1)(2 m₂ + 1)`, so their
product does not telescope linearly. -/
theorem alternating_boost_bust_quadratic_lower_bound {u₀ : PosOdds}
    (hy0 : 0 < u₀.y) (hz0 : 0 < u₀.z)
    (rounds : List (ℕ × ℕ)) (hvalid : ValidAltRounds u₀ rounds) :
    let stages := roundsToStages rounds
    let u_out := evalProtocol u₀ stages
    0 < u_out.infidelity ∧
    (Real.log (1 / u_out.infidelity)) ^ 2 ≤
      (idealChannelUses stages : ℝ) *
        Real.log (8 / u₀.zRatio) * Real.log (4 / u₀.yRatio) := by
  have hinv : ∀ (u : PosOdds) (rs : List (ℕ × ℕ)),
      0 < u.y → 0 < u.z → ValidAltRounds u rs →
      let out := evalProtocol u (roundsToStages rs)
      0 < out.y ∧ 0 < out.z ∧ out.infidelity ≤ 1 / 2 ∧
      Real.log (8 / out.zRatio) * Real.log (4 / out.yRatio) ≤
        (idealChannelUses (roundsToStages rs) : ℝ) *
          (Real.log (8 / u.zRatio) * Real.log (4 / u.yRatio)) := by
    intro u rs
    induction rs generalizing u with
    | nil =>
      intro hy hz hv
      simp only [roundsToStages_nil, evalProtocol_nil, idealChannelUses_nil, Nat.cast_one, one_mul]
      exact ⟨hy, hz, (validAltRounds_nil_iff u).1 hv, le_rfl⟩
    | cons r rest ih =>
      intro hy hz hv
      rcases r with ⟨m₁, m₂⟩
      rcases hv with ⟨hm₁, hu_inf, hmid_inf, hrest⟩
      set B := biasBoostIter u u m₁
      set u' := biasBustIter B B m₂
      have hu_y1 : u.yRatio ≤ 1 := by
        have hsum := (OddsVec.infidelity_le_half_iff u.toOddsVec).1 hu_inf
        rw [OddsVec.yRatio_eq, div_le_one u.w_pos]; linarith [u.x_nonneg, u.z_nonneg]
      have hu_z1 : u.zRatio ≤ 1 := by
        have hsum := (OddsVec.infidelity_le_half_iff u.toOddsVec).1 hu_inf
        rw [OddsVec.zRatio_eq, div_le_one u.w_pos]; linarith [u.x_nonneg, u.y_nonneg]
      have hu_y_pos : 0 < u.yRatio := by rw [OddsVec.yRatio_eq]; exact div_pos hy u.w_pos
      have hu_z_pos : 0 < u.zRatio := by rw [OddsVec.zRatio_eq]; exact div_pos hz u.w_pos
      have ⟨hBz_lb, hBy_lb, _⟩ := biasBoostIter_lower_bounds hu_y1 m₁
      have hB_inf : B.infidelity ≤ 1 / 2 := by
        simpa [biasBustIter_zero] using hmid_inf 0 (Nat.zero_le m₂)
      have ⟨hu'z_lb, hu'y_lb⟩ := biasBustIter_lower_bounds hB_inf m₂
        (fun j hj => hmid_inf j (le_of_lt hj))
      have hz_combined : (u.zRatio / 2) ^ (m₁ + 1) ≤ u'.zRatio := by
        have h1 : (u.zRatio / 2) ^ m₁ * u.zRatio / 2 ≤ u'.zRatio := by
          split_ifs at hu'z_lb with hm₂0
          · linarith [B.zRatio_nonneg]
          · linarith
        calc (u.zRatio / 2) ^ (m₁ + 1)
            = (u.zRatio / 2) ^ m₁ * u.zRatio / 2 := by rw [pow_succ]; ring
          _ ≤ u'.zRatio := h1
      have hy_combined : (u.yRatio ^ 2 / 2) ^ m₂ * u.yRatio ≤ u'.yRatio := by
        have h1 : (u.yRatio ^ 2 / 2) ^ m₂ * u.yRatio ≤ (B.yRatio ^ 2 / 2) ^ m₂ * B.yRatio := by
          have hsq : u.yRatio ^ 2 / 2 ≤ B.yRatio ^ 2 / 2 := by nlinarith
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) hsq m₂) hBy_lb (le_of_lt hu_y_pos)
            (by positivity)
        exact le_trans h1 hu'y_lb
      have hu'z_pos_r : 0 < u'.zRatio := lt_of_lt_of_le (by positivity) hz_combined
      have hu'y_pos_r : 0 < u'.yRatio := lt_of_lt_of_le (by positivity) hy_combined
      have hu'z_pos : 0 < u'.z := by
        rw [OddsVec.zRatio_eq, div_pos_iff_of_pos_right u'.w_pos] at hu'z_pos_r; exact hu'z_pos_r
      have hu'y_pos : 0 < u'.y := by
        rw [OddsVec.yRatio_eq, div_pos_iff_of_pos_right u'.w_pos] at hu'y_pos_r; exact hu'y_pos_r
      have hLZ : Real.log (8 / u'.zRatio) ≤ ((m₁ + 1 : ℕ) : ℝ) * Real.log (8 / u.zRatio) := by
        have hdiv : 8 / u'.zRatio ≤ 8 / (u.zRatio / 2) ^ (m₁ + 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hz_combined
        have hlog_le : Real.log (8 / u'.zRatio) ≤ Real.log (8 / (u.zRatio / 2) ^ (m₁ + 1)) :=
          Real.log_le_log (by positivity) hdiv
        have h8 : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
        have hlog_rhs :
            Real.log (8 / (u.zRatio / 2) ^ (m₁ + 1)) =
              3 * Real.log 2 + ((m₁ + 1 : ℕ) : ℝ) * (Real.log 2 - Real.log u.zRatio) := by
          rw [Real.log_div (by norm_num) (by positivity), h8, Real.log_pow,
            Real.log_div (ne_of_gt hu_z_pos) (by norm_num)]
          ring
        have hlog_u : Real.log (8 / u.zRatio) = 3 * Real.log 2 - Real.log u.zRatio := by
          rw [Real.log_div (by norm_num) (ne_of_gt hu_z_pos), h8]
        have hm₁_r : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [hlog_rhs] at hlog_le
        rw [hlog_u]
        push_cast at hlog_le ⊢
        nlinarith
      have hLY : Real.log (4 / u'.yRatio) ≤ ((2 * m₂ + 1 : ℕ) : ℝ) * Real.log (4 / u.yRatio) := by
        have hdiv : 4 / u'.yRatio ≤ 4 / ((u.yRatio ^ 2 / 2) ^ m₂ * u.yRatio) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hy_combined
        have hlog_le : Real.log (4 / u'.yRatio) ≤
            Real.log (4 / ((u.yRatio ^ 2 / 2) ^ m₂ * u.yRatio)) :=
          Real.log_le_log (by positivity) hdiv
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
        have hlog_rhs :
            Real.log (4 / ((u.yRatio ^ 2 / 2) ^ m₂ * u.yRatio)) =
              (2 + (m₂ : ℝ)) * Real.log 2 - (2 * (m₂ : ℝ) + 1) * Real.log u.yRatio := by
          rw [Real.log_div (by norm_num) (by positivity), h4,
            Real.log_mul (by positivity) (ne_of_gt hu_y_pos), Real.log_pow,
            Real.log_div (by positivity) (by norm_num), Real.log_pow]
          push_cast
          ring
        have hlog_u : Real.log (4 / u.yRatio) = 2 * Real.log 2 - Real.log u.yRatio := by
          rw [Real.log_div (by norm_num) (ne_of_gt hu_y_pos), h4]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [hlog_rhs] at hlog_le
        rw [hlog_u]
        push_cast at hlog_le ⊢
        nlinarith
      have hLZ_u'_nn : 0 ≤ Real.log (8 / u'.zRatio) := by
        have hu'_inf : u'.infidelity ≤ 1 / 2 := hmid_inf m₂ le_rfl
        have hu'_z1 : u'.zRatio ≤ 1 := by
          have hsum := (OddsVec.infidelity_le_half_iff u'.toOddsVec).1 hu'_inf
          rw [OddsVec.zRatio_eq, div_le_one u'.w_pos]; linarith [u'.x_nonneg, u'.y_nonneg]
        exact Real.log_nonneg ((one_le_div hu'z_pos_r).2 (by linarith))
      have hLY_u'_nn : 0 ≤ Real.log (4 / u'.yRatio) := by
        have hu'_inf : u'.infidelity ≤ 1 / 2 := hmid_inf m₂ le_rfl
        have hu'_y1 : u'.yRatio ≤ 1 := by
          have hsum := (OddsVec.infidelity_le_half_iff u'.toOddsVec).1 hu'_inf
          rw [OddsVec.yRatio_eq, div_le_one u'.w_pos]; linarith [u'.x_nonneg, u'.z_nonneg]
        exact Real.log_nonneg ((one_le_div hu'y_pos_r).2 (by linarith))
      have hprod_step :
          Real.log (8 / u'.zRatio) * Real.log (4 / u'.yRatio) ≤
            (((m₁ + 1 : ℕ) : ℝ) * ((2 * m₂ + 1 : ℕ) : ℝ)) *
              (Real.log (8 / u.zRatio) * Real.log (4 / u.yRatio)) := by
        have hmul := mul_le_mul hLZ hLY hLY_u'_nn (mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg ((one_le_div hu_z_pos).2 (by linarith))))
        linarith
      have ⟨hry, hrz, hrinf, hrih⟩ := ih u' hu'y_pos hu'z_pos hrest
      have heval_eq : evalProtocol u (roundsToStages ((m₁, m₂) :: rest)) =
          evalProtocol u' (roundsToStages rest) := by
        simp [roundsToStages_cons, evalProtocol_cons, StageSpec.eval_biasBoost,
          StageSpec.eval_biasBust, u', B]
      have hcost_eq : (idealChannelUses (roundsToStages ((m₁, m₂) :: rest)) : ℝ) =
          (((m₁ + 1 : ℕ) : ℝ) * ((2 * m₂ + 1 : ℕ) : ℝ)) *
            (idealChannelUses (roundsToStages rest) : ℝ) := by
        simp [roundsToStages_cons, idealChannelUses_cons, StageSpec.fanIn_biasBoost,
          StageSpec.fanIn_biasBust, mul_assoc]
      rw [heval_eq, hcost_eq]
      refine ⟨hry, hrz, hrinf, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hprod_step
        (Nat.cast_nonneg (idealChannelUses (roundsToStages rest)))
      linarith
  have ⟨hoy, hoz, hoinf, hbound⟩ := hinv u₀ rounds hy0 hz0 hvalid
  set stages := roundsToStages rounds
  set u_out := evalProtocol u₀ stages
  have hinf_pos : 0 < u_out.infidelity := by
    rw [OddsVec.infidelity_eq]
    exact div_pos (by linarith [u_out.x_nonneg]) u_out.total_pos'
  have htot_le : u_out.total ≤ 2 * u_out.w := by
    have hsum := (OddsVec.infidelity_le_half_iff u_out.toOddsVec).1 hoinf
    rw [OddsVec.total_eq]; linarith
  have hinf_ge_z : u_out.zRatio / 2 ≤ u_out.infidelity := by
    rw [OddsVec.infidelity_eq, OddsVec.zRatio_eq, div_div]
    calc u_out.z / (u_out.w * 2)
        ≤ u_out.z / u_out.total :=
          div_le_div_of_nonneg_left u_out.z_nonneg u_out.total_pos' (by linarith)
      _ ≤ (u_out.x + u_out.y + u_out.z) / u_out.total :=
          div_le_div_of_nonneg_right (by linarith [u_out.x_nonneg, u_out.y_nonneg])
            (le_of_lt u_out.total_pos')
  have hinf_ge_y : u_out.yRatio / 2 ≤ u_out.infidelity := by
    rw [OddsVec.infidelity_eq, OddsVec.yRatio_eq, div_div]
    calc u_out.y / (u_out.w * 2)
        ≤ u_out.y / u_out.total :=
          div_le_div_of_nonneg_left u_out.y_nonneg u_out.total_pos' (by linarith)
      _ ≤ (u_out.x + u_out.y + u_out.z) / u_out.total :=
          div_le_div_of_nonneg_right (by linarith [u_out.x_nonneg, u_out.z_nonneg])
            (le_of_lt u_out.total_pos')
  have hlog_le_Z : Real.log (1 / u_out.infidelity) ≤ Real.log (8 / u_out.zRatio) := by
    have hz_pos : 0 < u_out.zRatio := by rw [OddsVec.zRatio_eq]; exact div_pos hoz u_out.w_pos
    apply Real.log_le_log (by positivity)
    have h1 : 1 / u_out.infidelity ≤ 2 / u_out.zRatio := by
      rw [div_le_div_iff₀ hinf_pos hz_pos]
      have h2 := mul_le_mul_of_nonneg_left hinf_ge_z (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have h2 : 2 / u_out.zRatio ≤ 8 / u_out.zRatio :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hz_pos)
    linarith
  have hlog_le_Y : Real.log (1 / u_out.infidelity) ≤ Real.log (4 / u_out.yRatio) := by
    have hy_pos : 0 < u_out.yRatio := by rw [OddsVec.yRatio_eq]; exact div_pos hoy u_out.w_pos
    apply Real.log_le_log (by positivity)
    have h1 : 1 / u_out.infidelity ≤ 2 / u_out.yRatio := by
      rw [div_le_div_iff₀ hinf_pos hy_pos]
      have h2 := mul_le_mul_of_nonneg_left hinf_ge_y (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have h2 : 2 / u_out.yRatio ≤ 4 / u_out.yRatio :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hy_pos)
    linarith
  have hlog_nn : 0 ≤ Real.log (1 / u_out.infidelity) :=
    Real.log_nonneg ((one_le_div hinf_pos).2 u_out.infidelity_le_one)
  have hsq : (Real.log (1 / u_out.infidelity)) ^ 2 ≤
      Real.log (8 / u_out.zRatio) * Real.log (4 / u_out.yRatio) := by
    rw [sq]
    exact mul_le_mul hlog_le_Z hlog_le_Y hlog_nn (le_trans hlog_nn hlog_le_Z)
  refine ⟨hinf_pos, ?_⟩
  linarith

/-- Joint non-vacuity witness for `alternating_boost_bust_quadratic_lower_bound`: the paper's
post-bootstrap starting state `A = [1, 1/1000, 1/1000, 1/1000]` with one paper alternation round
`(9, 2)` inhabits all hypotheses of `alternating_boost_bust_quadratic_lower_bound`. -/
theorem validAltRounds_nonvacuity_witness :
    let A := PosOdds.depolarizing (1 / 1000) (by norm_num)
    0 < A.y ∧ 0 < A.z ∧ ValidAltRounds A [(9, 2)] := by
  intro A
  have hAy : 0 < A.y := by simp [A]
  have hAz : 0 < A.z := by simp [A]
  have hA_inf : A.infidelity ≤ 1 / 2 := by
    rw [OddsVec.infidelity_le_half_iff]; simp [A]; norm_num
  have hAx : A.xRatio ≤ 1 / 1000 := by rw [OddsVec.xRatio_eq]; simp [A]
  have hAy' : A.yRatio ≤ 1 / 1000 := by rw [OddsVec.yRatio_eq]; simp [A]
  have hAz' : A.zRatio ≤ 1 / 1000 := by rw [OddsVec.zRatio_eq]; simp [A]
  have h9 : biasBoostReps (1 / 1000) = 9 := by
    rw [biasBoostReps_eq_floor_sub_one]
    have h10 : (1 / (1 / 1000 : ℝ)) ^ (1 / 3 : ℝ) = 10 := by
      rw [show (1 / (1 / 1000 : ℝ)) = (10 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
    rw [h10]; norm_num
  have ⟨hBx, hBy, hBz⟩ := biasBoostStage_self_bounds (by norm_num : (0 : ℝ) < 1 / 1000)
    (by norm_num) hAx hAy' hAz'
  rw [h9] at hBx hBy hBz
  have ⟨h20, hβ100⟩ := biasBoost_alpha_le_beta_div_twenty (by norm_num : (0 : ℝ) < 1 / 1000) le_rfl
  have hmid : ∀ j ≤ 2,
      (biasBustIter (biasBoostIter A A 9) (biasBoostIter A A 9) j).infidelity ≤ 1 / 2 := by
    intro j _
    have ⟨hx, hy, hz⟩ := biasBustIter_ratio_bounds (le_of_lt (Real.exp_pos _)) (by linarith)
      (by linarith) hBx hBy hBz j
    have hinf := OddsVec.infidelity_le_sum_ratios
      (biasBustIter (biasBoostIter A A 9) (biasBoostIter A A 9) j).w_pos
    have hpow : ((1 / 1000 : ℝ) ^ (2 / 3 : ℝ)) ^ (2 * j + 1) ≤ (1 / 1000 : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 := pow_le_pow_of_le_one
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) (2 / 3 : ℝ)) (by linarith)
        (show 1 ≤ 2 * j + 1 by omega)
      simpa using h1
    linarith
  refine ⟨hAy, hAz, ?_⟩
  exact ⟨by omega, hA_inf, hmid, (validAltRounds_nil_iff _).2 (hmid 2 le_rfl)⟩

/-- Formal refutation of the `Õ(log(1/ε))` time-complexity claim (`main.tex:116, 150, 613-615,
655`) for alternating Bias-Boosting + Bias-Busting protocols: for ANY fixed initial noisy state
`u₀` (`0 < u₀.y`, `0 < u₀.z`, `u₀.infidelity ≤ 1/2`), ANY constant `C > 0`, and ANY polylog
exponent `d : ℕ`, there exists a threshold `ε₀ > 0` such that for EVERY `ε ∈ (0, ε₀]`, NO valid
alternating Bias-Boosting + Bias-Busting protocol starting from `u₀` can achieve infidelity `≤ ε`
in at most `C * log(1/ε) * (log (log (1/ε)))^d` channel uses. -/
theorem refutation_quasilinear_time_alternating_boost_bust {u₀ : PosOdds}
    (hy0 : 0 < u₀.y) (hz0 : 0 < u₀.z) (hu₀ : u₀.infidelity ≤ 1 / 2)
    (C : ℝ) (hC : 0 < C) (d : ℕ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ rounds : List (ℕ × ℕ), ValidAltRounds u₀ rounds →
        (evalProtocol u₀ (roundsToStages rounds)).infidelity ≤ ε →
        C * Real.log (1 / ε) * (Real.log (Real.log (1 / ε))) ^ d <
          expectedChannelUses u₀ (roundsToStages rounds) := by
  have hu_y1 : u₀.yRatio ≤ 1 := by
    have hsum := (OddsVec.infidelity_le_half_iff u₀.toOddsVec).1 hu₀
    rw [OddsVec.yRatio_eq, div_le_one u₀.w_pos]; linarith [u₀.x_nonneg, u₀.z_nonneg]
  have hu_z1 : u₀.zRatio ≤ 1 := by
    have hsum := (OddsVec.infidelity_le_half_iff u₀.toOddsVec).1 hu₀
    rw [OddsVec.zRatio_eq, div_le_one u₀.w_pos]; linarith [u₀.x_nonneg, u₀.y_nonneg]
  have hy_pos : 0 < u₀.yRatio := by rw [OddsVec.yRatio_eq]; exact div_pos hy0 u₀.w_pos
  have hz_pos : 0 < u₀.zRatio := by rw [OddsVec.zRatio_eq]; exact div_pos hz0 u₀.w_pos
  set K₀ : ℝ := Real.log (8 / u₀.zRatio) * Real.log (4 / u₀.yRatio)
  have hK₀_pos : 0 < K₀ :=
    mul_pos (Real.log_pos ((one_lt_div hz_pos).2 (by linarith)))
      (Real.log_pos ((one_lt_div hy_pos).2 (by linarith)))
  set M : ℝ := max 1 (C * K₀ * ((2 * (d + 1 : ℕ) : ℝ) ^ d))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set L₀ : ℝ := (M + 1) ^ 2 + 2
  have hL₀_ge : 2 < L₀ := by dsimp only [L₀]; nlinarith
  refine ⟨Real.exp (-L₀), Real.exp_pos _, ?_⟩
  intro ε hε hε_le rounds hvalid hinf_le
  have hL_ge : L₀ ≤ Real.log (1 / ε) := by
    have h1 : Real.exp L₀ ≤ 1 / ε := by
      rw [le_div_iff₀ hε]
      have hmul := mul_le_mul_of_nonneg_left hε_le (le_of_lt (Real.exp_pos L₀))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    rw [← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos L₀) h1
  set L := Real.log (1 / ε)
  have hL_pos : 0 < L := by linarith
  have hlogL_le : Real.log L ≤ (2 * (d + 1 : ℕ) : ℝ) * L ^ (1 / (2 * (d + 1 : ℕ) : ℝ)) := by
    set k : ℝ := 2 * (d + 1 : ℕ)
    have hk_pos : 0 < k := by positivity
    have h1 : Real.log (L ^ (1 / k)) ≤ L ^ (1 / k) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1 / k))]
    rw [Real.log_rpow hL_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hk_pos)
    have hcancel : k * (1 / k * Real.log L) = Real.log L := by field_simp [ne_of_gt hk_pos]
    linarith
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hpow_le : (Real.log L) ^ d ≤ ((2 * (d + 1 : ℕ) : ℝ) ^ d) * Real.sqrt L := by
    have h1 : (Real.log L) ^ d ≤
        ((2 * (d + 1 : ℕ) : ℝ) * L ^ (1 / (2 * (d + 1 : ℕ) : ℝ))) ^ d :=
      pow_le_pow_left₀ hlogL_nn hlogL_le d
    rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul (le_of_lt hL_pos)] at h1
    have hexp : 1 / (2 * (d + 1 : ℕ) : ℝ) * (d : ℝ) ≤ 1 / 2 := by
      have hd_pos : (0 : ℝ) < (d + 1 : ℕ) := by positivity
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      push_cast
      linarith
    have h2 : L ^ (1 / (2 * (d + 1 : ℕ) : ℝ) * (d : ℝ)) ≤ L ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    rw [← Real.sqrt_eq_rpow] at h2
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hCK_lt : C * K₀ * (Real.log L) ^ d < L := by
    have h1 : C * K₀ * (Real.log L) ^ d ≤ M * Real.sqrt L := by
      have hM_ge : C * K₀ * ((2 * (d + 1 : ℕ) : ℝ) ^ d) ≤ M := le_max_right _ _
      calc C * K₀ * (Real.log L) ^ d
          ≤ C * K₀ * (((2 * (d + 1 : ℕ) : ℝ) ^ d) * Real.sqrt L) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (C * K₀ * ((2 * (d + 1 : ℕ) : ℝ) ^ d)) * Real.sqrt L := by ring
        _ ≤ M * Real.sqrt L := mul_le_mul_of_nonneg_right hM_ge (Real.sqrt_nonneg L)
    have hsqrt_gt : M < Real.sqrt L := by
      have hsq : M ^ 2 < L := by dsimp only [L₀] at hL_ge; nlinarith
      rw [← Real.sqrt_sq (le_of_lt hM_pos)]
      exact Real.sqrt_lt_sqrt (sq_nonneg M) hsq
    have h2 : M * Real.sqrt L < L := by
      have h3 := mul_lt_mul_of_pos_right hsqrt_gt (Real.sqrt_pos.2 hL_pos)
      rwa [Real.mul_self_sqrt (le_of_lt hL_pos)] at h3
    exact lt_of_le_of_lt h1 h2
  have ⟨hinf_pos, hquad⟩ := alternating_boost_bust_quadratic_lower_bound hy0 hz0 rounds hvalid
  have hlog_mono : L ≤ Real.log (1 / (evalProtocol u₀ (roundsToStages rounds)).infidelity) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left zero_le_one hinf_pos hinf_le
  have hsq_mono :
      L ^ 2 ≤ (Real.log (1 / (evalProtocol u₀ (roundsToStages rounds)).infidelity)) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hL_pos) hlog_mono 2
  have hideal := idealChannelUses_le_expectedChannelUses u₀ (roundsToStages rounds)
  have hK_ineq : L ^ 2 ≤ expectedChannelUses u₀ (roundsToStages rounds) * K₀ := by
    have : (idealChannelUses (roundsToStages rounds) : ℝ) * K₀ ≤
        expectedChannelUses u₀ (roundsToStages rounds) * K₀ :=
      mul_le_mul_of_nonneg_right hideal (le_of_lt hK₀_pos)
    dsimp only [K₀] at this hquad ⊢
    linarith
  have hmul := mul_lt_mul_of_pos_left hCK_lt hL_pos
  have hfin :
      (C * L * (Real.log L) ^ d) * K₀ < expectedChannelUses u₀ (roundsToStages rounds) * K₀ := by
    nlinarith
  exact lt_of_mul_lt_mul_right hfin (le_of_lt hK₀_pos)

/-! ### Unconditional Refutation Specialized to the Paper's Concrete Schedule -/

private theorem distill_coords_pos (B : RepBasis) {u v : PosOdds}
    (hu : 0 < u.x ∧ 0 < u.y ∧ 0 < u.z) (hv : 0 < v.x ∧ 0 < v.y ∧ 0 < v.z) :
    0 < (PosOdds.distill B u v).x ∧
    0 < (PosOdds.distill B u v).y ∧
    0 < (PosOdds.distill B u v).z := by
  rcases hu with ⟨hux, huy, huz⟩
  rcases hv with ⟨hvx, hvy, hvz⟩
  have huw := u.w_pos
  have hvw := v.w_pos
  cases B
  · rw [PosOdds.distill_X_x, PosOdds.distill_X_y, PosOdds.distill_X_z]
    exact ⟨by positivity, by positivity, by positivity⟩
  · rw [PosOdds.distill_Y_x, PosOdds.distill_Y_y, PosOdds.distill_Y_z]
    exact ⟨by positivity, by positivity, by positivity⟩
  · rw [PosOdds.distill_Z_x, PosOdds.distill_Z_y, PosOdds.distill_Z_z]
    exact ⟨by positivity, by positivity, by positivity⟩

private theorem evalProtocol_coords_pos {u : PosOdds} (hu : 0 < u.x ∧ 0 < u.y ∧ 0 < u.z)
    (stages : List StageSpec) :
    0 < (evalProtocol u stages).x ∧
    0 < (evalProtocol u stages).y ∧
    0 < (evalProtocol u stages).z := by
  have hboost : ∀ (v A : PosOdds) (n : ℕ),
      (0 < v.x ∧ 0 < v.y ∧ 0 < v.z) → (0 < A.x ∧ 0 < A.y ∧ 0 < A.z) →
      0 < (biasBoostIter v A n).x ∧ 0 < (biasBoostIter v A n).y ∧ 0 < (biasBoostIter v A n).z := by
    intro v A n hv hA
    induction n with
    | zero => simpa [biasBoostIter_zero] using hv
    | succ n ih => simpa [biasBoostIter_succ] using distill_coords_pos .Y ih hA
  have hbust : ∀ (v B : PosOdds) (n : ℕ),
      (0 < v.x ∧ 0 < v.y ∧ 0 < v.z) → (0 < B.x ∧ 0 < B.y ∧ 0 < B.z) →
      0 < (biasBustIter v B n).x ∧ 0 < (biasBustIter v B n).y ∧ 0 < (biasBustIter v B n).z := by
    intro v B n hv hB
    induction n with
    | zero => simpa [biasBustIter_zero] using hv
    | succ n ih =>
      rw [biasBustIter_succ, biasBustPair_eq_distill]
      exact distill_coords_pos .Z (distill_coords_pos .X ih hB) hB
  induction stages generalizing u with
  | nil => simpa using hu
  | cons s rest ih =>
    rw [evalProtocol_cons]
    apply ih
    cases s with
    | unboosted B =>
      rw [StageSpec.eval_unboosted, stageStep_eq_distill]
      exact distill_coords_pos B hu hu
    | biasBoost reps =>
      rw [StageSpec.eval_biasBoost]
      exact hboost u u reps hu hu
    | biasBust pairs =>
      rw [StageSpec.eval_biasBust]
      exact hbust u u pairs hu hu

/-- The paper's exact sequence of `(m₁, m₂)` alternating Bias-Boost + Bias-Bust rounds after
Stage 8. -/
noncomputable def altRoundsSeq : ℕ → List (ℕ × ℕ)
  | 0 => []
  | r + 1 =>
      altRoundsSeq r ++
        [(biasBoostReps (altErrSeq r),
          biasBustReps (Real.exp (-((1 / altErrSeq r) ^ (1 / 3 : ℝ))))
            ((altErrSeq r) ^ (2 / 3 : ℝ)))]

theorem roundsToStages_altRoundsSeq (r : ℕ) :
    roundsToStages (altRoundsSeq r) = altStagesSeq r := by
  induction r with
  | zero => simp [altRoundsSeq]
  | succ r ih =>
    simp [altRoundsSeq, roundsToStages_append, ih, altStagesSeq_succ, altRoundStages_eq_pair]

theorem validAltRounds_altRoundsSeq (r : ℕ) :
    ValidAltRounds (evalProtocol initialOneThird eightStagePrefix) (altRoundsSeq r) := by
  set u₈ := evalProtocol initialOneThird eightStagePrefix
  induction r with
  | zero =>
    rw [altRoundsSeq, validAltRounds_nil_iff]
    have ⟨hx, hy, hz⟩ := eightStagePrefix_ratios_le
    have hinf := OddsVec.infidelity_le_sum_ratios u₈.w_pos
    have h60 : (10 : ℝ) ^ (-60 : ℤ) ≤ 1 / 10 :=
      le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega : (-60 : ℤ) ≤ -1)) (by norm_num)
    have hx' : u₈.xRatio ≤ 1 / 10 := le_trans hx h60
    have hy' : u₈.yRatio ≤ 1 / 10 := le_trans hy h60
    have hz' : u₈.zRatio ≤ 1 / 10 := le_trans hz h60
    linarith only [hx', hy', hz', hinf]
  | succ r ih =>
    rw [altRoundsSeq]
    apply validAltRounds_append ih
    rw [roundsToStages_altRoundsSeq]
    set u := evalProtocol u₈ (altStagesSeq r)
    set a := altErrSeq r
    have ⟨hux, huy, huz, _⟩ := altStagesSeq_bounds r
    have ⟨ha0, ha60, _⟩ := altErrSeq_props r
    change 0 < a at ha0
    change a ≤ (10 : ℝ) ^ (-60 : ℤ) at ha60
    change u.xRatio ≤ a at hux
    change u.yRatio ≤ a at huy
    change u.zRatio ≤ a at huz
    have ha1000 : a ≤ 1 / 1000 :=
      le_trans ha60 (le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega : (-60 : ℤ) ≤ -3))
        (by norm_num))
    have hu_inf : u.infidelity ≤ 1 / 2 := by
      have hinf := OddsVec.infidelity_le_sum_ratios u.w_pos
      linarith only [hinf, hux, huy, huz, ha1000]
    have ⟨hm4, _, _⟩ := biasBoost_exp_ineq_sharp ha0 (by linarith only [ha1000])
    have hm1_ge : 1 ≤ biasBoostReps a := by rw [biasBoostReps_eq_floor_sub_one]; omega
    have ⟨hBx, hBy, hBz⟩ := biasBoostStage_self_bounds ha0 (by linarith only [ha1000]) hux huy huz
    have ⟨h20, hβ100⟩ := biasBoost_alpha_le_beta_div_twenty ha0 ha1000
    set α := Real.exp (-((1 / a) ^ (1 / 3 : ℝ)))
    set β := a ^ (2 / 3 : ℝ)
    have hα_pos : 0 < α := Real.exp_pos _
    have hmid : ∀ j ≤ biasBustReps α β,
        (biasBustIter (biasBoostIter u u (biasBoostReps a))
          (biasBoostIter u u (biasBoostReps a)) j).infidelity ≤ 1 / 2 := by
      intro j _
      have ⟨hx, hy, hz⟩ := biasBustIter_ratio_bounds (le_of_lt hα_pos)
        (by linarith only [h20, hα_pos]) (by linarith only [hβ100]) hBx hBy hBz j
      have hinf := OddsVec.infidelity_le_sum_ratios
        (biasBustIter (biasBoostIter u u (biasBoostReps a))
          (biasBoostIter u u (biasBoostReps a)) j).w_pos
      have hpow : β ^ (2 * j + 1) ≤ β := by
        have h1 := pow_le_pow_of_le_one (Real.rpow_nonneg (le_of_lt ha0) (2 / 3 : ℝ))
          (by linarith only [hβ100]) (show 1 ≤ 2 * j + 1 by omega)
        simpa using h1
      linarith only [hx, hy, hz, hinf, hpow, h20, hβ100, hα_pos]
    exact ⟨hm1_ge, hu_inf, hmid, (validAltRounds_nil_iff _).2 (hmid _ le_rfl)⟩

/-- Unconditional formal refutation on the paper's concrete protocol family
`eightStagePrefix ++ altStagesSeq r` starting from depolarizing infidelity `1/3`: for every
constant `C > 0` and every polylog exponent `d : ℕ`, for all sufficiently large `r`, the protocol's
actual achieved infidelity `ε_r > 0` and expected channel uses strictly violate
`expectedChannelUses ≤ C * log(1 / ε_r) * (log (log (1 / ε_r)))^d`. -/
theorem refutation_paper_schedule_quasilinear_time (C : ℝ) (hC : 0 < C) (d : ℕ) :
    ∃ R₀ : ℕ, ∀ r ≥ R₀,
      let stages := eightStagePrefix ++ altStagesSeq r
      let ε := (evalProtocol initialOneThird stages).infidelity
      0 < ε ∧
      C * Real.log (1 / ε) * (Real.log (Real.log (1 / ε))) ^ d <
        expectedChannelUses initialOneThird stages := by
  set u₈ := evalProtocol initialOneThird eightStagePrefix
  have ⟨_, hu₈y, hu₈z⟩ := evalProtocol_coords_pos initialOneThird_coords_pos eightStagePrefix
  have hu₈_inf : u₈.infidelity ≤ 1 / 2 := by
    have ⟨hx, hy, hz⟩ := eightStagePrefix_ratios_le
    have hinf := OddsVec.infidelity_le_sum_ratios u₈.w_pos
    have h60 : (10 : ℝ) ^ (-60 : ℤ) ≤ 1 / 10 :=
      le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega : (-60 : ℤ) ≤ -1)) (by norm_num)
    have hx' : u₈.xRatio ≤ 1 / 10 := le_trans hx h60
    have hy' : u₈.yRatio ≤ 1 / 10 := le_trans hy h60
    have hz' : u₈.zRatio ≤ 1 / 10 := le_trans hz h60
    linarith only [hx', hy', hz', hinf]
  have ⟨ε₀, hε₀_pos, href⟩ :=
    refutation_quasilinear_time_alternating_boost_bust hu₈y hu₈z hu₈_inf C hC d
  set k₀ := Nat.logStar ⌈1 / ε₀⌉₊
  refine ⟨2 * k₀, ?_⟩
  intro r hr stages ε
  have hcoords := evalProtocol_coords_pos initialOneThird_coords_pos stages
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    rw [OddsVec.infidelity_eq]
    exact div_pos (by linarith [hcoords.1, hcoords.2.1, hcoords.2.2])
      (evalProtocol initialOneThird stages).total_pos'
  have hε_le_ε₀ : ε ≤ ε₀ := by
    have hmono : ∀ i j : ℕ, i ≤ j → altErrSeq j ≤ altErrSeq i := by
      intro i j hij
      induction hij with
      | refl => exact le_rfl
      | @step m _ ih =>
        have ⟨hm0, hm60, _⟩ := altErrSeq_props m
        have hm12 : altErrSeq m ≤ (10 : ℝ) ^ (-12 : ℤ) :=
          le_trans hm60 (zpow_le_zpow_right₀ (by norm_num) (by omega))
        rw [altErrSeq_succ]
        exact le_trans (twoAlternations_err_le hm0 hm12).1 ih
    have ⟨hux, huy, huz, _⟩ := altStagesSeq_bounds r
    have hε_3 : ε ≤ 3 * altErrSeq r := by
      dsimp only [ε, stages]
      rw [evalProtocol_append]
      have hinf := OddsVec.infidelity_le_sum_ratios
        (evalProtocol (evalProtocol initialOneThird eightStagePrefix) (altStagesSeq r)).w_pos
      linarith only [hinf, hux, huy, huz]
    have h3_2k : 3 * altErrSeq (2 * k₀) ≤ ε₀ := by
      have htw : (⌈1 / ε₀⌉₊ : ℝ) ≤ (Nat.twoTower k₀ : ℝ) := by
        exact_mod_cast Nat.le_twoTower_logStar ⌈1 / ε₀⌉₊
      have hceil : 1 / ε₀ ≤ (⌈1 / ε₀⌉₊ : ℝ) := Nat.le_ceil (1 / ε₀)
      have hinv := twoTower_le_inv_altErrSeq k₀
      have ⟨hpos, _, _⟩ := altErrSeq_props (2 * k₀)
      have h3 : 3 * (1 / ε₀) ≤ 1 / altErrSeq (2 * k₀) := by linarith
      rw [le_div_iff₀ hpos] at h3
      have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hε₀_pos)
      have hcancel : ε₀ * (3 * (1 / ε₀)) = 3 := by field_simp [ne_of_gt hε₀_pos]
      nlinarith
    have hle_r := hmono (2 * k₀) r hr
    linarith
  have hlt := href ε hε_pos hε_le_ε₀ (altRoundsSeq r) (validAltRounds_altRoundsSeq r) (by
    dsimp only [ε, stages]
    rw [roundsToStages_altRoundsSeq, evalProtocol_append])
  rw [roundsToStages_altRoundsSeq] at hlt
  have hpre_ge : 1 ≤ expectedChannelUses initialOneThird eightStagePrefix := by
    have h1 : (1 : ℝ) ≤ (idealChannelUses eightStagePrefix : ℝ) := by
      exact_mod_cast idealChannelUses_pos eightStagePrefix
    exact le_trans h1 (idealChannelUses_le_expectedChannelUses initialOneThird eightStagePrefix)
  have htail_pos : 0 < expectedChannelUses u₈ (altStagesSeq r) :=
    expectedChannelUses_pos u₈ (altStagesSeq r)
  have hfull : expectedChannelUses u₈ (altStagesSeq r) ≤
      expectedChannelUses initialOneThird stages := by
    dsimp only [stages]
    rw [expectedChannelUses_append]
    nlinarith
  exact ⟨hε_pos, lt_of_lt_of_le hlt hfull⟩

/-! ### Sharp True Time Upper Bound: `Õ((log(1/ε))²)` with `O(log*(1/ε))` Space -/

/-- Log-inverse error bound `L_r = log(1 / altErrSeq r)` along the alternating round sequence. -/
private noncomputable def altLogInv (r : ℕ) : ℝ :=
  Real.log (1 / altErrSeq r)

private theorem altLogInv_ge_120 (r : ℕ) : (120 : ℝ) ≤ altLogInv r := by
  have ⟨hpos, h60, _⟩ := altErrSeq_props r
  have h1 : (10 : ℝ) ^ (60 : ℕ) ≤ 1 / altErrSeq r := by
    rw [le_div_iff₀ hpos]
    have hmul : (10 : ℝ) ^ (60 : ℕ) * (10 : ℝ) ^ (-60 : ℤ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    nlinarith
  have hlog : Real.log ((10 : ℝ) ^ (60 : ℕ)) ≤ altLogInv r :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at hlog
  have hlog10 : (2 : ℝ) ≤ Real.log 10 := by
    have h8 : Real.log 8 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h8' : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  push_cast at hlog
  linarith

private theorem altLogInv_succ (r : ℕ) :
    altLogInv (r + 1) = (1 / altErrSeq r) ^ (1 / 3 : ℝ) - Real.log 4 := by
  rw [altLogInv, altErrSeq_succ, altNextErr_eq_four_mul_exp]
  have hexp : 0 < Real.exp (-((1 / altErrSeq r) ^ (1 / 3 : ℝ))) := Real.exp_pos _
  rw [Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub,
    Real.log_mul (by norm_num) (ne_of_gt hexp), Real.log_exp]
  ring

private theorem altLogInv_exp_eq (r : ℕ) :
    (1 / altErrSeq r) ^ (1 / 3 : ℝ) = Real.exp (altLogInv r / 3) := by
  have ⟨hpos, _, _⟩ := altErrSeq_props r
  rw [altLogInv, Real.rpow_def_of_pos (by positivity)]
  congr 1
  ring

private theorem altLogInv_growth (r : ℕ) :
    6 * (altLogInv r) ^ 2 ≤ altLogInv (r + 1) := by
  have hL : (120 : ℝ) ≤ altLogInv r := altLogInv_ge_120 r
  rw [altLogInv_succ, altLogInv_exp_eq]
  have htay : (altLogInv r / 3) ^ 4 / 24 ≤ Real.exp (altLogInv r / 3) := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ altLogInv r / 3) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h
    nlinarith [sq_nonneg (altLogInv r / 3), pow_nonneg (by linarith : 0 ≤ altLogInv r / 3) 3]
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have h7 : 7 * (altLogInv r) ^ 2 ≤ (altLogInv r / 3) ^ 4 / 24 := by
    have hsq : (14400 : ℝ) ≤ (altLogInv r) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (altLogInv r)]
  nlinarith

private theorem altLogInv_prev_le (r : ℕ) :
    altLogInv r ≤ 6 * Real.log (altLogInv (r + 1)) := by
  have hL : (120 : ℝ) ≤ altLogInv r := altLogInv_ge_120 r
  have hL1 : (120 : ℝ) ≤ altLogInv (r + 1) := altLogInv_ge_120 (r + 1)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hexp_le : Real.exp (altLogInv r / 3) ≤ 2 * altLogInv (r + 1) := by
    rw [← altLogInv_exp_eq]
    have := altLogInv_succ r
    linarith
  have hlog_le : altLogInv r / 3 ≤ Real.log (2 * altLogInv (r + 1)) := by
    rw [← Real.log_exp (altLogInv r / 3)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_mul (by norm_num) (by linarith)] at hlog_le
  have hlog2_le : Real.log 2 ≤ Real.log (altLogInv (r + 1)) :=
    Real.log_le_log (by norm_num) (by linarith)
  linarith

private theorem idealChannelUses_altRoundStages_le (r : ℕ) :
    (idealChannelUses (altRoundStages (altErrSeq r)) : ℝ) ≤
      6 * (altLogInv (r + 1)) ^ 2 / altLogInv r := by
  set a := altErrSeq r
  set t := (1 / a) ^ (1 / 3 : ℝ)
  set α := Real.exp (-t)
  set β := a ^ (2 / 3 : ℝ)
  have ⟨ha0, ha60, _⟩ := altErrSeq_props r
  have hL : (120 : ℝ) ≤ altLogInv r := altLogInv_ge_120 r
  have hL1 : (120 : ℝ) ≤ altLogInv (r + 1) := altLogInv_ge_120 (r + 1)
  have hgrow := altLogInv_growth r
  have hsucc : t = altLogInv (r + 1) + Real.log 4 := by
    have := altLogInv_succ r; dsimp only [t, a]; linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have ht_pos : 0 < t := by positivity
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have ht_ge1 : 1 ≤ ⌊t⌋₊ := (Nat.one_le_floor_iff t).2 (by linarith)
  have hfan1 : ((biasBoostReps a + 1 : ℕ) : ℝ) ≤ 2 * altLogInv (r + 1) := by
    rw [biasBoostReps_eq_floor_sub_one, Nat.sub_add_cancel ht_ge1]
    exact le_trans (Nat.floor_le (le_of_lt ht_pos)) (by linarith)
  have hlogβ : Real.log β = -(2 / 3 : ℝ) * altLogInv r := by
    dsimp only [β]
    rw [Real.log_rpow ha0, altLogInv, one_div, Real.log_inv]
    ring
  have hratio : (1 / 2 : ℝ) * (Real.log α / Real.log β) = (3 / 4 : ℝ) * t / altLogInv r := by
    dsimp only [α]
    rw [Real.log_exp, hlogβ]
    field_simp [show altLogInv r ≠ 0 by linarith]
    ring
  have hfan2 : ((2 * biasBustReps α β + 1 : ℕ) : ℝ) ≤ 3 * altLogInv (r + 1) / altLogInv r := by
    rw [biasBustReps_eq_ceil, hratio]
    have hceil : (⌈(3 / 4 : ℝ) * t / altLogInv r⌉₊ : ℝ) < (3 / 4 : ℝ) * t / altLogInv r + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    push_cast
    have hmul2 : 2 * ((3 / 4 : ℝ) * t / altLogInv r) = (3 / 2 : ℝ) * t / altLogInv r := by ring
    have h1 : (3 / 2 : ℝ) * t / altLogInv r + 3 ≤ 3 * altLogInv (r + 1) / altLogInv r := by
      rw [div_add' _ _ _ (by linarith : altLogInv r ≠ 0),
        div_le_div_iff_of_pos_right (by linarith : 0 < altLogInv r)]
      nlinarith
    linarith
  have huses_eq : (idealChannelUses (altRoundStages a) : ℝ) =
      ((biasBoostReps a + 1 : ℕ) : ℝ) * ((2 * biasBustReps α β + 1 : ℕ) : ℝ) := by
    simp only [altRoundStages_eq_pair, idealChannelUses_cons, idealChannelUses_nil,
      StageSpec.fanIn_biasBoost, StageSpec.fanIn_biasBust, mul_one, Nat.cast_mul]
    rfl
  rw [huses_eq]
  have hmul := mul_le_mul hfan1 hfan2 (Nat.cast_nonneg _) (by linarith)
  calc ((biasBoostReps a + 1 : ℕ) : ℝ) * ((2 * biasBustReps α β + 1 : ℕ) : ℝ)
      ≤ (2 * altLogInv (r + 1)) * (3 * altLogInv (r + 1) / altLogInv r) := hmul
    _ = 6 * (altLogInv (r + 1)) ^ 2 / altLogInv r := by ring

private theorem idealChannelUses_altStagesSeq_le (k : ℕ) (hk : 1 ≤ k) :
    (idealChannelUses (altStagesSeq k) : ℝ) ≤ (altLogInv k) ^ 2 * (altLogInv (k - 1)) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_self, altStagesSeq_succ, altStagesSeq_zero, List.nil_append]
    have h0 := idealChannelUses_altRoundStages_le 0
    have hL0 := altLogInv_ge_120 0
    have h1 : 6 * (altLogInv 1) ^ 2 / altLogInv 0 ≤ (altLogInv 1) ^ 2 * (altLogInv 0) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have hcube : (6 : ℝ) ≤ (altLogInv 0) ^ 2 * altLogInv 0 := by
        have hsq : (14400 : ℝ) ≤ (altLogInv 0) ^ 2 := by nlinarith
        nlinarith
      nlinarith [sq_nonneg (altLogInv 1)]
    exact le_trans h0 h1
  | succ m ih =>
    have hih := ih (by omega)
    rw [Nat.add_sub_cancel] at hih
    rw [show m + 1 + 1 = (m + 1) + 1 by omega, altStagesSeq_succ, idealChannelUses_append,
      Nat.cast_mul, Nat.add_sub_cancel]
    have hstep := idealChannelUses_altRoundStages_le (m + 1)
    have hgrow := altLogInv_growth m
    have hLm1 := altLogInv_ge_120 (m + 1)
    have hmul := mul_le_mul hih hstep (Nat.cast_nonneg _) (by positivity)
    have hsimp :
        ((altLogInv (m + 1)) ^ 2 * (altLogInv m) ^ 2) *
          (6 * (altLogInv (m + 1 + 1)) ^ 2 / altLogInv (m + 1)) =
        (altLogInv (m + 1 + 1)) ^ 2 * altLogInv (m + 1) * (6 * (altLogInv m) ^ 2) := by
      field_simp [show altLogInv (m + 1) ≠ 0 by linarith]
    rw [hsimp] at hmul
    have hfin : (altLogInv (m + 1 + 1)) ^ 2 * altLogInv (m + 1) * (6 * (altLogInv m) ^ 2) ≤
        (altLogInv (m + 1 + 1)) ^ 2 * (altLogInv (m + 1)) ^ 2 := by
      have hsq : altLogInv (m + 1) * (6 * (altLogInv m) ^ 2) ≤ (altLogInv (m + 1)) ^ 2 := by
        nlinarith
      nlinarith [sq_nonneg (altLogInv (m + 1 + 1))]
    exact le_trans hmul hfin

private theorem idealChannelUses_altStagesSeq_log_bound (k : ℕ) (hk : 1 ≤ k) :
    (idealChannelUses (altStagesSeq k) : ℝ) ≤
      36 * (altLogInv k) ^ 2 * (Real.log (altLogInv k)) ^ 2 := by
  have h1 := idealChannelUses_altStagesSeq_le k hk
  have hprev : altLogInv (k - 1) ≤ 6 * Real.log (altLogInv k) := by
    have := altLogInv_prev_le (k - 1)
    rwa [Nat.sub_add_cancel hk] at this
  have hprev_nn : 0 ≤ altLogInv (k - 1) := by linarith [altLogInv_ge_120 (k - 1)]
  have hsq : (altLogInv (k - 1)) ^ 2 ≤ 36 * (Real.log (altLogInv k)) ^ 2 := by
    have := pow_le_pow_left₀ hprev_nn hprev 2
    linarith [show (6 * Real.log (altLogInv k)) ^ 2 = 36 * (Real.log (altLogInv k)) ^ 2 by ring]
  have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (altLogInv k))
  linarith

/-- Sharp True Time-and-Space Complexity Upper Bound for the Paper's Construction:
there exists an explicit universal constant `C > 0` such that for EVERY target infidelity `ε > 0`,
starting from depolarizing entanglement of infidelity `1/3`, the paper's staged + boosted
construction (with a truncated final alternating Bias-Boost + Bias-Bust round) achieves:
1. infidelity `≤ ε`;
2. noiseless storage `storageQubits ≤ 4 * Nat.logStar ⌈1 / ε⌉₊ + 9` (`O(log*(1/ε))`);
3. expected raw channel uses (including all retry overhead)
   `≤ C * (max 2 (log (1 / ε)))² * (max 2 (log (max 2 (log (1 / ε)))))²`
   (`Õ((log(1/ε))²)`), matching the quadratic lower bound up to a `(log log (1/ε))²` factor. -/
theorem time_upper_bound_quadratic_polylog :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε →
      ∃ stages : List StageSpec,
        storageQubits stages ≤ 4 * Nat.logStar ⌈1 / ε⌉₊ + 9 ∧
        (evalProtocol initialOneThird stages).infidelity ≤ ε ∧
        expectedChannelUses initialOneThird stages ≤
          C * (max 2 (Real.log (1 / ε))) ^ 2 *
            (max 2 (Real.log (max 2 (Real.log (1 / ε))))) ^ 2 := by
  set C₈ := expectedChannelUses initialOneThird eightStagePrefix
  have hC₈_pos : 0 < C₈ := expectedChannelUses_pos initialOneThird eightStagePrefix
  refine ⟨50400 * C₈, by positivity, ?_⟩
  intro ε hε
  set L := max 2 (Real.log (1 / ε))
  set LL := max 2 (Real.log L)
  have hL_ge2 : 2 ≤ L := le_max_left _ _
  have hLL_ge2 : 2 ≤ LL := le_max_left _ _
  by_cases hbig : 3 * altErrSeq 0 ≤ ε
  · -- Regime 1: `ε ≥ 3 * 10^(-60)`, solved directly by `eightStagePrefix` alone.
    refine ⟨eightStagePrefix, ?_, ?_, ?_⟩
    · rw [storageQubits_eq_length_add_one, eightStagePrefix_length]; omega
    · have ⟨hx, hy, hz⟩ := eightStagePrefix_ratios_le
      have hinf := OddsVec.infidelity_le_sum_ratios
        (evalProtocol initialOneThird eightStagePrefix).w_pos
      rw [altErrSeq_zero] at hbig
      linarith
    · have hL4 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
      have hLL4 : (4 : ℝ) ≤ LL ^ 2 := by nlinarith
      have h16 : (16 : ℝ) ≤ L ^ 2 * LL ^ 2 := by nlinarith
      nlinarith
  · -- Regime 2: `ε < 3 * 10^(-60)`. Pick `k` with `3 * altErrSeq (k + 1) ≤ ε < 3 * altErrSeq k`.
    have hε_lt0 : ε < 3 * altErrSeq 0 := lt_of_not_ge hbig
    have hex : ∀ n : ℕ, 3 * altErrSeq n ≤ ε →
        ∃ k : ℕ, 3 * altErrSeq (k + 1) ≤ ε ∧ ε < 3 * altErrSeq k := by
      intro n
      induction n with
      | zero => intro h; linarith
      | succ n ih =>
        intro hn
        by_cases hprev : 3 * altErrSeq n ≤ ε
        · exact ih hprev
        · exact ⟨n, hn, lt_of_not_ge hprev⟩
    set s := Nat.logStar ⌈1 / ε⌉₊
    have h_at_2s : 3 * altErrSeq (2 * s) ≤ ε := by
      have htw : (⌈1 / ε⌉₊ : ℝ) ≤ (Nat.twoTower s : ℝ) := by
        exact_mod_cast Nat.le_twoTower_logStar ⌈1 / ε⌉₊
      have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
      have hinv := twoTower_le_inv_altErrSeq s
      have ⟨hpos, _, _⟩ := altErrSeq_props (2 * s)
      have h3 : 3 * (1 / ε) ≤ 1 / altErrSeq (2 * s) := by linarith
      rw [le_div_iff₀ hpos] at h3
      have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hε)
      have hcancel : ε * (3 * (1 / ε)) = 3 := by field_simp [ne_of_gt hε]
      nlinarith
    obtain ⟨k, hk_lo, hk_hi⟩ := hex (2 * s) h_at_2s
    have hk_lt_2s : k < 2 * s := by
      by_contra hge
      push Not at hge
      have hmono : ∀ i j : ℕ, i ≤ j → altErrSeq j ≤ altErrSeq i := by
        intro i j hij
        induction hij with
        | refl => exact le_rfl
        | @step m _ ih =>
          have ⟨hm0, hm60, _⟩ := altErrSeq_props m
          have hm12 : altErrSeq m ≤ (10 : ℝ) ^ (-12 : ℤ) :=
            le_trans hm60 (zpow_le_zpow_right₀ (by norm_num) (by omega))
          rw [altErrSeq_succ]
          exact le_trans (twoAlternations_err_le hm0 hm12).1 ih
      have := hmono (2 * s) k hge
      linarith
    set a := altErrSeq k
    set L_k := altLogInv k
    set t := (1 / a) ^ (1 / 3 : ℝ)
    have hLk_eq : L_k = Real.log (1 / a) := rfl
    have ⟨ha0, ha60, _⟩ := altErrSeq_props k
    change 0 < a at ha0
    change a ≤ (10 : ℝ) ^ (-60 : ℤ) at ha60
    have hLk_ge : (120 : ℝ) ≤ L_k := altLogInv_ge_120 k
    have ha1000 : a ≤ 1 / 1000 :=
      le_trans ha60 (le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega : (-60 : ℤ) ≤ -3))
        (by norm_num))
    have ht_ge : (10 ^ 20 : ℝ) ≤ t := by
      have h60' : (10 ^ 20 : ℝ) ^ (3 : ℕ) ≤ 1 / a := by
        rw [le_div_iff₀ ha0]
        have hmul : (10 ^ 20 : ℝ) ^ (3 : ℕ) * (10 : ℝ) ^ (-60 : ℤ) = 1 := by
          rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
        have := mul_le_mul_of_nonneg_left ha60 (by positivity : (0 : ℝ) ≤ (10 ^ 20 : ℝ) ^ (3 : ℕ))
        linarith only [hmul, this]
      have heq : (10 ^ 20 : ℝ) = ((10 ^ 20 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast ((10 ^ 20 : ℝ)) 3, ← Real.rpow_mul (by positivity)]; norm_num
      rw [heq]
      exact Real.rpow_le_rpow (by positivity) h60' (by norm_num)
    have hlog3 : Real.log 3 ≤ 2 := by
      have h1 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_lt_d9]
    have hlog6 : Real.log 6 ≤ 3 := by
      have h1 : Real.log 6 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
      have h2 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_lt_d9]
    have hlog1ε_ge : L_k - 2 ≤ Real.log (1 / ε) := by
      have hdiv : 1 / (3 * a) ≤ 1 / ε :=
        div_le_div_of_nonneg_left zero_le_one hε (le_of_lt hk_hi)
      have hlog := Real.log_le_log (by positivity) hdiv
      rw [show (1 : ℝ) / (3 * a) = (1 / a) / 3 by ring, Real.log_div (by positivity) (by norm_num)]
        at hlog
      rw [hLk_eq]
      linarith only [hlog, hlog3]
    have hL_eq : L = Real.log (1 / ε) := max_eq_right (by linarith only [hLk_ge, hlog1ε_ge])
    have hLL_eq : LL = Real.log L := by
      apply max_eq_right
      have h1 : Real.log 8 ≤ Real.log L :=
        Real.log_le_log (by norm_num) (by linarith only [hLk_ge, hlog1ε_ge, hL_eq])
      have h8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
      linarith only [h1, h8, Real.log_two_gt_d9]
    -- Truncated final round parameters `m` and `m₂`.
    set m : ℕ := ⌈(2 * Real.log (6 / ε)) / L_k⌉₊
    set α : ℝ := (1 / 2 : ℝ) * (2 * a) ^ m
    set β : ℝ := a ^ (2 / 3 : ℝ)
    set m₂ : ℕ := biasBustReps α β
    set tail : List StageSpec := [.biasBoost (m - 1), .biasBust m₂]
    set stages : List StageSpec := eightStagePrefix ++ altStagesSeq k ++ tail
    have hlog6ε_pos : 0 < Real.log (6 / ε) := by
      apply Real.log_pos
      rw [one_lt_div hε]
      linarith only [hk_hi, ha1000]
    have hm_pos : 1 ≤ m := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      have hle0 : (2 * Real.log (6 / ε)) / L_k ≤ 0 := by
        have hle := Nat.le_ceil ((2 * Real.log (6 / ε)) / L_k)
        change (2 * Real.log (6 / ε)) / L_k ≤ (m : ℝ) at hle
        rw [h0, Nat.cast_zero] at hle
        exact hle
      have hpos' : 0 < (2 * Real.log (6 / ε)) / L_k := by positivity
      linarith only [hle0, hpos']
    have hlog6ε_eq : Real.log (6 / ε) = Real.log 6 + L := by
      rw [hL_eq, show (6 : ℝ) / ε = 6 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hm_le_t : (m : ℝ) ≤ t := by
      have hlog6ε_le_t : Real.log (6 / ε) ≤ t := by
        have h12 : 12 * Real.exp (-t) ≤ ε := by
          have := hk_lo
          rw [altErrSeq_succ, altNextErr_eq_four_mul_exp] at this
          change 3 * (4 * Real.exp (-t)) ≤ ε at this
          linarith only [this]
        have hdiv : 6 / ε ≤ Real.exp t := by
          rw [div_le_iff₀ hε]
          have hmul := mul_le_mul_of_nonneg_right h12 (le_of_lt (Real.exp_pos t))
          have hcancel : Real.exp (-t) * Real.exp t = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          have h12' : 12 ≤ ε * Real.exp t := by
            have : 12 * (Real.exp (-t) * Real.exp t) ≤ ε * Real.exp t := by linarith only [hmul]
            rwa [hcancel, mul_one] at this
          linarith only [h12']
        rw [← Real.log_exp t]
        exact Real.log_le_log (by positivity) hdiv
      have hceil : (m : ℝ) < (2 * Real.log (6 / ε)) / L_k + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h60 : (2 * Real.log (6 / ε)) / L_k ≤ t / 60 := by
        rw [div_le_div_iff₀ (by linarith only [hLk_ge]) (by norm_num : (0 : ℝ) < 60)]
        nlinarith only [hlog6ε_le_t, hLk_ge, hlog6ε_pos]
      have ht2 : (2 : ℝ) ≤ t := le_trans (by norm_num) ht_ge
      linarith only [hceil, h60, ht2]
    have hm_le_5 : (m : ℝ) ≤ 5 * L / L_k := by
      have hceil : (m : ℝ) < (2 * Real.log (6 / ε)) / L_k + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [hlog6ε_eq] at hceil
      have h1 : (2 * (Real.log 6 + L)) / L_k + 1 ≤ 5 * L / L_k := by
        rw [div_add' _ _ _ (by linarith only [hLk_ge] : L_k ≠ 0),
          div_le_div_iff_of_pos_right (by linarith only [hLk_ge] : 0 < L_k)]
        linarith only [hlog6, hLk_ge, hlog1ε_ge, hL_eq]
      linarith only [hceil, h1]
    have hta : t * a = β := by
      dsimp only [t, β]
      rw [one_div, Real.inv_rpow (le_of_lt ha0), ← Real.rpow_neg (le_of_lt ha0),
        ← Real.rpow_add_one (ne_of_gt ha0)]
      norm_num
    have hα_pos : 0 < α := by positivity
    have h20α : 20 * α ≤ β := by
      have hpow : (2 * a) ^ m ≤ 2 * a := by
        have h1 : (2 * a) ^ m ≤ (2 * a) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by linarith only [ha1000]) hm_pos
        simpa using h1
      have h20a : 20 * a ≤ β := by
        rw [← hta]
        have ht20 : (20 : ℝ) ≤ t := le_trans (by norm_num) ht_ge
        exact mul_le_mul_of_nonneg_right ht20 (le_of_lt ha0)
      dsimp only [α]
      linarith only [hpow, h20a]
    have hβ100 : β ≤ 1 / 100 := (biasBoost_alpha_le_beta_div_twenty ha0 ha1000).2
    have h12α_le_ε : 12 * α ≤ ε := by
      have hlog2a : L_k / 2 ≤ Real.log (1 / (2 * a)) := by
        rw [show (1 : ℝ) / (2 * a) = (1 / a) / 2 by ring,
          Real.log_div (by positivity) (by norm_num), ← hLk_eq]
        linarith only [hLk_ge, Real.log_two_lt_d9]
      have hm_ge : (2 * Real.log (6 / ε)) / L_k ≤ (m : ℝ) := Nat.le_ceil _
      have hprod : Real.log (6 / ε) ≤ (m : ℝ) * Real.log (1 / (2 * a)) := by
        have h1 : Real.log (6 / ε) = ((2 * Real.log (6 / ε)) / L_k) * (L_k / 2) := by
          field_simp [show L_k ≠ 0 by linarith only [hLk_ge]]
        rw [h1]
        exact mul_le_mul hm_ge hlog2a (by linarith only [hLk_ge]) (Nat.cast_nonneg m)
      have hlog_pow : Real.log (6 / ε) ≤ Real.log ((1 / (2 * a)) ^ m) := by
        rw [Real.log_pow]; exact hprod
      have hpow_ge : 6 / ε ≤ ((2 * a) ^ m)⁻¹ := by
        have h := (Real.log_le_log_iff (by positivity) (by positivity)).1 hlog_pow
        rwa [one_div, inv_pow] at h
      rw [div_le_iff₀ hε] at hpow_ge
      have hmul := mul_le_mul_of_nonneg_right hpow_ge (pow_nonneg (by positivity : 0 ≤ 2 * a) m)
      have hcancel : ((2 * a) ^ m)⁻¹ * (2 * a) ^ m = 1 :=
        inv_mul_cancel₀ (ne_of_gt (pow_pos (by positivity : 0 < 2 * a) m))
      dsimp only [α]
      have h6 : 6 * (2 * a) ^ m ≤ ε := by
        calc 6 * (2 * a) ^ m ≤ ((2 * a) ^ m)⁻¹ * ε * (2 * a) ^ m := hmul
          _ = ε * (((2 * a) ^ m)⁻¹ * (2 * a) ^ m) := by ring
          _ = ε := by rw [hcancel, mul_one]
      linarith only [h6]
    have hm₂_le : (m₂ : ℝ) ≤ (3 / 4 : ℝ) * (m : ℝ) + 2 := by
      have hlogβ : Real.log β = -(2 / 3 : ℝ) * L_k := by
        dsimp only [β]
        rw [Real.log_rpow ha0, hLk_eq, one_div, Real.log_inv]
        ring
      have h1α_le : 1 / α ≤ 2 * (1 / a) ^ m := by
        dsimp only [α]
        have hpow_le : a ^ m ≤ (2 * a) ^ m :=
          pow_le_pow_left₀ (le_of_lt ha0) (by linarith only [ha0]) m
        rw [one_div_pow, div_le_iff₀ (by positivity)]
        have h2 : 1 ≤ 2 * (a ^ m)⁻¹ * ((1 / 2 : ℝ) * (2 * a) ^ m) := by
          have hc : a ^ m * (a ^ m)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt (pow_pos ha0 m))
          have hmul := mul_le_mul_of_nonneg_right hpow_le
            (inv_nonneg.2 (pow_nonneg (le_of_lt ha0) m))
          have : 1 ≤ (2 * a) ^ m * (a ^ m)⁻¹ := by linarith only [hc, hmul]
          linarith only [this, show 2 * (a ^ m)⁻¹ * ((1 / 2 : ℝ) * (2 * a) ^ m) =
            (2 * a) ^ m * (a ^ m)⁻¹ by ring]
        simpa [one_div] using h2
      have hlog1α : Real.log (1 / α) ≤ Real.log 2 + (m : ℝ) * L_k := by
        have h1 := Real.log_le_log (by positivity) h1α_le
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, ← hLk_eq] at h1
        exact h1
      have hratio : (1 / 2 : ℝ) * (Real.log α / Real.log β) ≤ (3 / 4 : ℝ) * (m : ℝ) + 1 := by
        have hneg : Real.log α = -Real.log (1 / α) := by rw [one_div, Real.log_inv, neg_neg]
        rw [hneg, hlogβ]
        have hsimp : (1 / 2 : ℝ) * (-Real.log (1 / α) / (-(2 / 3 : ℝ) * L_k)) =
            (3 / 4 : ℝ) * Real.log (1 / α) / L_k := by
          field_simp [show L_k ≠ 0 by linarith only [hLk_ge]]; ring
        rw [hsimp, div_le_iff₀ (by linarith only [hLk_ge])]
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith only [hlog1α, hlog2, hLk_ge]
      have hnn : 0 ≤ (1 / 2 : ℝ) * (Real.log α / Real.log β) := by
        have hα1 : α < 1 := by linarith only [h20α, hβ100, hα_pos]
        have hβ1 : β < 1 := by linarith only [hβ100]
        have h1 : Real.log α < 0 := Real.log_neg hα_pos hα1
        have h2 : Real.log β < 0 := Real.log_neg (by positivity) hβ1
        exact mul_nonneg (by norm_num) (div_nonneg_of_nonpos (le_of_lt h1) (le_of_lt h2))
      have hceil := Nat.ceil_lt_add_one hnn
      dsimp only [m₂]
      rw [biasBustReps_eq_ceil]
      linarith only [hratio, hceil]
    -- Shared stage state & ratio bounds for conclusions 2 and 3.
    set u₈ := evalProtocol initialOneThird eightStagePrefix
    set u_k := evalProtocol u₈ (altStagesSeq k)
    have ⟨hux, huy, huz, _⟩ := altStagesSeq_bounds k
    change u_k.xRatio ≤ a at hux
    change u_k.yRatio ≤ a at huy
    change u_k.zRatio ≤ a at huz
    have ⟨hBx, hBy0, hBz⟩ := biasBoostIter_self_bounds hux huy huz hm_pos
    set B := biasBoostIter u_k u_k (m - 1)
    change B.xRatio ≤ α at hBx
    change B.yRatio ≤ a * (m : ℝ) at hBy0
    change B.zRatio ≤ α at hBz
    have hBy : B.yRatio ≤ β := by
      calc B.yRatio
          ≤ a * (m : ℝ) := hBy0
        _ ≤ a * t := mul_le_mul_of_nonneg_left hm_le_t (le_of_lt ha0)
        _ = t * a := mul_comm a t
        _ = β := hta
    -- Verify the three conclusions on `stages = eightStagePrefix ++ altStagesSeq k ++ tail`.
    refine ⟨stages, ?_, ?_, ?_⟩
    · -- 1. Space bound: `9 + 2*k + 2 = 2*k + 11 ≤ 4*s + 9`.
      simp only [stages, storageQubits_eq_length_add_one, List.length_append,
        eightStagePrefix_length, altStagesSeq_length, tail, List.length_cons, List.length_nil]
      omega
    · -- 2. Infidelity bound `≤ ε`.
      have ⟨hAx, hAy, hAz⟩ :=
        biasBustStage_four_alpha_reps hα_pos (by linarith only [h20α, hα_pos])
          (by linarith only [hβ100]) hBx hBy hBz
      have heval : evalProtocol initialOneThird stages = biasBustIter B B m₂ := by
        simp only [stages, tail, evalProtocol_append, evalProtocol_cons, evalProtocol_nil,
          StageSpec.eval_biasBoost, StageSpec.eval_biasBust, B, u_k, u₈]
      rw [heval]
      have hinf := OddsVec.infidelity_le_sum_ratios (biasBustIter B B m₂).w_pos
      linarith only [hinf, hAx, hAy, hAz, h12α_le_ε]
    · -- 3. Expected channel uses bound `≤ 50400 * C₈ * L^2 * LL^2`.
      have hsum_pre : sumFailProbs u₈ (altStagesSeq k) < 1 / 100 :=
        discard_sum_uniformly_bounded k
      have hfail1 : biasBoostFailProb u_k u_k (m - 1) ≤ 1 / 100 := by
        have h1 := biasBoostIter_failProb_le (le_of_lt ha0) (by linarith only [ha1000])
          hux huy huz (m - 1)
        have hsub : ((m - 1 : ℕ) : ℝ) ≤ t := by
          have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
          linarith only [this, hm_le_t]
        have h2 : 4 * a * ((m - 1 : ℕ) : ℝ) ≤ 4 * β := by
          have := mul_le_mul_of_nonneg_left hsub (by linarith only [ha0] : 0 ≤ 4 * a)
          linarith only [this, show 4 * a * t = 4 * (t * a) by ring, hta]
        have hβ_tiny : β ≤ 1 / 400 := by
          have h10 : β = (t ^ 2)⁻¹ := by
            have ht3 : t ^ (3 : ℝ) = 1 / a := by
              dsimp only [t]; rw [← Real.rpow_mul (by positivity)]; norm_num
            have ha_eq : a = (t ^ (3 : ℝ))⁻¹ := by rw [ht3, one_div, inv_inv]
            dsimp only [β]
            rw [ha_eq, Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity)]
            norm_num
          rw [h10, one_div]
          have ht20 : (20 : ℝ) ≤ t := le_trans (by norm_num) ht_ge
          exact inv_anti₀ (by norm_num) (by nlinarith only [ht20] : (400 : ℝ) ≤ t ^ 2)
        linarith only [h1, h2, hβ_tiny]
      have hfail2 : biasBustFailProb B B m₂ ≤ 1 / 100 := by
        have h1 := biasBustIter_failProb_le (le_of_lt hα_pos) h20α (by linarith only [hβ100])
          hBx hBy hBz m₂
        have ht2 : (2 : ℝ) ≤ t := le_trans (by norm_num) ht_ge
        have hm₂_le_3t : (m₂ : ℝ) ≤ 3 * t := by linarith only [hm₂_le, hm_le_t, ht2]
        have hprod : β * t = a ^ (1 / 3 : ℝ) := by
          dsimp only [β, t]
          rw [one_div, Real.inv_rpow (le_of_lt ha0), ← Real.rpow_neg (le_of_lt ha0),
            ← Real.rpow_add ha0]
          norm_num
        have ha13_le : a ^ (1 / 3 : ℝ) ≤ 1 / 3000 := by
          have hinv_eq : a ^ (1 / 3 : ℝ) = t⁻¹ := by
            dsimp only [t]
            rw [one_div a, Real.inv_rpow (le_of_lt ha0), inv_inv]
          rw [hinv_eq, one_div]
          have ht3000 : (3000 : ℝ) ≤ t := le_trans (by norm_num) ht_ge
          exact inv_anti₀ (by norm_num) ht3000
        have hβ_nn : 0 ≤ β := by positivity
        have h2 : 10 * β * (m₂ : ℝ) ≤ 30 * (β * t) := by
          have := mul_le_mul_of_nonneg_left hm₂_le_3t (by linarith only [hβ_nn] : 0 ≤ 10 * β)
          linarith only [this]
        linarith only [h1, h2, hprod, ha13_le]
      have hsum_tail : sumFailProbs u₈ (altStagesSeq k ++ tail) ≤ 1 / 2 := by
        rw [sumFailProbs_append]
        simp only [tail, sumFailProbs_cons, sumFailProbs_nil, StageSpec.failProb_biasBoost,
          StageSpec.failProb_biasBust, StageSpec.eval_biasBoost, add_zero]
        change sumFailProbs u₈ (altStagesSeq k) +
          (biasBoostFailProb u_k u_k (m - 1) + biasBustFailProb B B m₂) ≤ 1 / 2
        linarith only [hsum_pre, hfail1, hfail2]
      have hexp_tail : expectedChannelUses u₈ (altStagesSeq k ++ tail) ≤
          2 * (idealChannelUses (altStagesSeq k ++ tail) : ℝ) := by
        have h := expectedChannelUses_le_of_sumFailProbs u₈ (altStagesSeq k ++ tail)
          (by linarith only [hsum_tail])
        have h1m : (1 / 2 : ℝ) ≤ 1 - sumFailProbs u₈ (altStagesSeq k ++ tail) := by
          linarith only [hsum_tail]
        have hid_nn : (0 : ℝ) ≤ (idealChannelUses (altStagesSeq k ++ tail) : ℝ) := Nat.cast_nonneg _
        have hdiv : (idealChannelUses (altStagesSeq k ++ tail) : ℝ) /
            (1 - sumFailProbs u₈ (altStagesSeq k ++ tail)) ≤
            (idealChannelUses (altStagesSeq k ++ tail) : ℝ) / (1 / 2) :=
          div_le_div_of_nonneg_left hid_nn (by norm_num) h1m
        linarith only [h, hdiv]
      -- Bound `idealChannelUses tail ≤ 175 * L^2 / L_k^2`.
      have htail_ideal : (idealChannelUses tail : ℝ) ≤ 175 * L ^ 2 / L_k ^ 2 := by
        have hfan : (idealChannelUses tail : ℝ) = (m : ℝ) * (2 * (m₂ : ℝ) + 1) := by
          simp only [tail, idealChannelUses_cons, idealChannelUses_nil, StageSpec.fanIn_biasBoost,
            StageSpec.fanIn_biasBust, Nat.sub_add_cancel hm_pos, mul_one, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        rw [hfan]
        have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have h2m2 : 2 * (m₂ : ℝ) + 1 ≤ 7 * (m : ℝ) := by linarith only [hm₂_le, hm1_r]
        have h7m2 : (m : ℝ) * (2 * (m₂ : ℝ) + 1) ≤ 7 * (m : ℝ) ^ 2 := by
          nlinarith only [h2m2, hm1_r]
        have hm_sq : (m : ℝ) ^ 2 ≤ 25 * L ^ 2 / L_k ^ 2 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_5 2
          calc (m : ℝ) ^ 2 ≤ (5 * L / L_k) ^ 2 := this
            _ = 25 * L ^ 2 / L_k ^ 2 := by ring
        have h175 : 7 * (25 * L ^ 2 / L_k ^ 2) = 175 * L ^ 2 / L_k ^ 2 := by ring
        linarith only [h7m2, hm_sq, h175]
      -- Combine `idealChannelUses (altStagesSeq k)` and `idealChannelUses tail`.
      have hcomb : (idealChannelUses (altStagesSeq k ++ tail) : ℝ) ≤ 25200 * L ^ 2 * LL ^ 2 := by
        rw [idealChannelUses_append, Nat.cast_mul]
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp only [altStagesSeq_zero, idealChannelUses_nil, Nat.cast_one, one_mul]
          have h1 : 175 * L ^ 2 / L_k ^ 2 ≤ 175 * L ^ 2 := by
            rw [div_le_iff₀ (by positivity)]
            have hLk2 : (1 : ℝ) ≤ L_k ^ 2 := by nlinarith only [hLk_ge]
            nlinarith only [hLk2, sq_nonneg L]
          have hLL2 : (1 : ℝ) ≤ LL ^ 2 := by nlinarith only [hLL_ge2]
          nlinarith only [htail_ideal, h1, hLL2, sq_nonneg L]
        · have hk_bound := idealChannelUses_altStagesSeq_log_bound k hk_pos
          have hmul := mul_le_mul hk_bound htail_ideal (Nat.cast_nonneg _) (by positivity)
          have hcancel :
              (36 * L_k ^ 2 * (Real.log L_k) ^ 2) * (175 * L ^ 2 / L_k ^ 2) =
                6300 * L ^ 2 * (Real.log L_k) ^ 2 := by
            field_simp [show L_k ≠ 0 by linarith only [hLk_ge]]
            ring
          rw [hcancel] at hmul
          have hlogLk_le : Real.log L_k ≤ 2 * LL := by
            have hLk_le_2L : L_k ≤ 2 * L := by linarith only [hLk_ge, hlog1ε_ge, hL_eq]
            have h1 : Real.log L_k ≤ Real.log (2 * L) :=
              Real.log_le_log (by linarith only [hLk_ge]) hLk_le_2L
            rw [Real.log_mul (by norm_num) (by linarith only [hL_ge2])] at h1
            have hlog2 : Real.log 2 ≤ LL := by linarith only [hLL_ge2, Real.log_two_lt_d9]
            rw [hLL_eq] at hlog2 ⊢
            linarith only [h1, hlog2]
          have hlogLk_nn : 0 ≤ Real.log L_k := Real.log_nonneg (by linarith only [hLk_ge])
          have hsq : (Real.log L_k) ^ 2 ≤ 4 * LL ^ 2 := by
            have := pow_le_pow_left₀ hlogLk_nn hlogLk_le 2
            linarith only [this, show (2 * LL) ^ 2 = 4 * LL ^ 2 by ring]
          nlinarith only [hmul, hsq, sq_nonneg L]
      -- Multiply by `C₈ = expectedChannelUses initialOneThird eightStagePrefix`.
      have hsplit : expectedChannelUses initialOneThird stages =
          C₈ * expectedChannelUses u₈ (altStagesSeq k ++ tail) := by
        dsimp only [stages]
        rw [List.append_assoc, expectedChannelUses_append]
      rw [hsplit]
      nlinarith only [hexp_tail, hcomb, hC₈_pos]

end Papers.arxiv_2311_10971
