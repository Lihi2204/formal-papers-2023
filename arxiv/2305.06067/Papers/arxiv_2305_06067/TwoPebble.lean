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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2305_06067.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Cost Treasure Hunt with Two Pebbles (Theorem 2)

Formalizes the two-pebble placement strategy, deterministic agent traversal, and Theorem 2 of
Section 2 (`main.tex:160-245`) of Adri Bhattacharya, Barun Gorain, and Partha Sarathi Mandal,
*Pebble guided Treasure Hunt in Plane* (`arXiv:2305.06067`).

## Main definitions

- `twoPebbleParam`: diagonal coordinate `a = max(|x_T|, |y_T|) + 1` (if `x_T > 0` or `y_T > 0`)
  and `a = 1` (if `x_T ≤ 0` and `y_T ≤ 0`).
- `twoPebbleOracle`: places two `1`-separated pebbles at `P + (a, a)` and `P + (x_T, a)`.
- `twoPebbleAlg`: moves along compass angles `π / 4` (NE), then `π` (W, relative turn `π - π / 4`),
  then `3π / 2` (S, relative turn `π / 2`).

## Main results

- `twoPebbleOracle_valid`: `twoPebbleOracle` places at most `2` pairwise `1`-separated pebbles.
- `twoPebble_finds_treasure_bound`: finds every treasure `T` at cost at most
  `(√2 + 3) * dist P T + (√2 + 2)`.
- `twoPebble_cost_le_four_point_five`: achieves cost at most `4.5 * dist P T` whenever
  `40 ≤ dist P T`.
- `twoPebble_cost_isBigO`: asymptotic `O(D)` cost bound as `D → ∞`.
-/

public section

namespace Papers.arxiv_2305_06067

/-- The diagonal offset `a` for the two-pebble placement (`main.tex:163`), extended cleanly to the
non-positive axes `x ≤ 0 ∧ y ≤ 0`. -/
noncomputable def twoPebbleParam (x y : ℝ) : ℝ :=
  if 0 < x ∨ 0 < y then max |x| |y| + 1 else 1

/-- The two-pebble oracle of Section 2 (`main.tex:163`): places `p₁ = P + (a, a)` and
`p₂ = P + (x_T, a)` relative to `P`. -/
noncomputable def twoPebbleOracle (P T : Plane) : Finset Plane := by
  classical
  let x := pointX (T - P)
  let y := pointY (T - P)
  let a := twoPebbleParam x y
  exact {P + mkPoint a a, P + mkPoint x a}

/-- The two-pebble deterministic algorithm of Section 2 (`main.tex:165`): moves at angle `π / 4`
until reaching `p₁`, turns counterclockwise by `π - π / 4` (heading `π`, due West) until `p₂`, and
turns counterclockwise by `π / 2` (heading `3π / 2`, due South) until reaching `T`. -/
noncomputable def twoPebbleAlg : Algorithm where
  nextAngle _ hist :=
    match hist.length with
    | 0 => some (Real.pi / 4)
    | 1 => some Real.pi
    | _ => some (3 * Real.pi / 2)

private theorem one_le_twoPebbleParam (x y : ℝ) : 1 ≤ twoPebbleParam x y := by
  unfold twoPebbleParam
  split_ifs
  · linarith [le_max_left |x| |y|, abs_nonneg x]
  · exact le_rfl

private theorem add_one_le_twoPebbleParam_left (x y : ℝ) : x + 1 ≤ twoPebbleParam x y := by
  unfold twoPebbleParam
  split_ifs with h
  · linarith [le_abs_self x, le_max_left |x| |y|]
  · push Not at h
    linarith [h.1]

private theorem add_one_le_twoPebbleParam_right (x y : ℝ) : y + 1 ≤ twoPebbleParam x y := by
  unfold twoPebbleParam
  split_ifs with h
  · linarith [le_abs_self y, le_max_right |x| |y|]
  · push Not at h
    linarith [h.2]

private theorem unitDir_pi_div_four :
    unitDir (Real.pi / 4) = mkPoint (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) := by
  ext <;> simp [Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- The two-pebble oracle always places at most `2` pebbles at pairwise Euclidean distance `≥ 1`. -/
theorem twoPebbleOracle_valid : ValidOracle 2 twoPebbleOracle := by
  classical
  rw [validOracle_iff]
  intro P T
  let x := pointX (T - P)
  let y := pointY (T - P)
  let a := twoPebbleParam x y
  let p₁ := P + mkPoint a a
  let p₂ := P + mkPoint x a
  have hS : twoPebbleOracle P T = {p₁, p₂} := rfl
  rw [hS]
  refine ⟨Finset.card_le_two, ?_⟩
  rw [isSeparated_iff]
  intro p hp q hq hpq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  have hxa : 1 ≤ a - x := by linarith [add_one_le_twoPebbleParam_left x y]
  have hdist : dist p₁ p₂ = a - x := by
    rw [dist_eq_sqrt]
    simp only [p₁, p₂, pointX_add, pointY_add, pointX_mkPoint, pointY_mkPoint]
    have hsub : (pointX P + a - (pointX P + x)) ^ 2 + (pointY P + a - (pointY P + a)) ^ 2 =
        (a - x) ^ 2 := by ring
    rw [hsub, Real.sqrt_sq (by linarith)]
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact absurd rfl hpq
  · linarith
  · rw [dist_comm]; linarith
  · exact absurd rfl hpq

private theorem twoPebble_cost_algebra (x y : ℝ) :
    let a := twoPebbleParam x y
    a * Real.sqrt 2 + (a - x) + (a - y) ≤
      (Real.sqrt 2 + 3) * ‖mkPoint x y‖ + (Real.sqrt 2 + 2) := by
  dsimp only
  have hxn : |x| ≤ ‖mkPoint x y‖ := by simpa using abs_pointX_le_norm (mkPoint x y)
  have hyn : |y| ≤ ‖mkPoint x y‖ := by simpa using abs_pointY_le_norm (mkPoint x y)
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold twoPebbleParam
  split_ifs with h
  · have hmax : max |x| |y| ≤ ‖mkPoint x y‖ := max_le hxn hyn
    have hneg : -x - y ≤ ‖mkPoint x y‖ := by
      rcases h with hx | hy
      · linarith [neg_le_abs y]
      · linarith [neg_le_abs x]
    have hmul : (Real.sqrt 2 + 2) * max |x| |y| ≤ (Real.sqrt 2 + 2) * ‖mkPoint x y‖ :=
      mul_le_mul_of_nonneg_left hmax (by positivity)
    linarith
  · push Not at h
    have h1 : -x ≤ ‖mkPoint x y‖ := (neg_le_abs x).trans hxn
    have h2 : -y ≤ ‖mkPoint x y‖ := (neg_le_abs y).trans hyn
    have hnorm : 0 ≤ ‖mkPoint x y‖ := norm_nonneg _
    nlinarith

private theorem twoPebble_finds_zero (T : Plane) :
    ∃ c : ℝ, FindsTreasureAtCost twoPebbleAlg 0 T (twoPebbleOracle 0 T) c ∧
      c ≤ (Real.sqrt 2 + 3) * ‖T‖ + (Real.sqrt 2 + 2) := by
  classical
  let x := pointX T
  let y := pointY T
  let a := twoPebbleParam x y
  let p₁ := mkPoint a a
  let p₂ := mkPoint x a
  have hTeq : T = mkPoint x y := (mkPoint_eta T).symm
  have hS : twoPebbleOracle 0 T = {p₁, p₂} := by
    simp [twoPebbleOracle, x, y, a, p₁, p₂]
  have ha1 : 1 ≤ a := one_le_twoPebbleParam x y
  have hxa : x + 1 ≤ a := add_one_le_twoPebbleParam_left x y
  have hya : y + 1 ≤ a := add_one_le_twoPebbleParam_right x y
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0notS : (0 : Plane) ∉ ({p₁, p₂} : Finset Plane) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hy0 := congrArg pointY h; simp [p₁] at hy0; linarith
    · have hy0 := congrArg pointY h; simp [p₂] at hy0; linarith
  have hb0 : (0 : Plane) ∈ ({p₁, p₂} : Finset Plane) ↔ false = true := by simp [h0notS]
  by_cases hT0 : T = 0
  · refine ⟨0, hT0 ▸ findsTreasureAtCost_of_eq twoPebbleAlg 0 _, ?_⟩
    rw [hT0, norm_zero]
    positivity
  · by_cases hdiag : 0 < x ∧ x = y
    · rcases hdiag with ⟨hxpos, hxy⟩
      have hhitT : IsFirstHit 0 T {p₁, p₂} 0 (Real.pi / 4) T (x * Real.sqrt 2) := by
        refine ⟨by simp, ⟨by positivity, ?_⟩, ?_⟩
        · ext
          · simp only [zero_add, pointX_smul, pointX_unitDir, Real.cos_pi_div_four]
            nlinarith [hsq2_sq]
          · simp only [zero_add, pointY_smul, pointY_unitDir, Real.sin_pi_div_four]
            nlinarith [hsq2_sq, hxy]
        · intro q hq t ⟨ht, hqeq⟩
          rw [zero_add, unitDir_pi_div_four, smul_mkPoint] at hqeq
          simp only [mem_landmarks, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · have hx0 := congrArg pointX hqeq
            simp only [pointX_zero, pointX_mkPoint] at hx0
            nlinarith
          · have hxT := congrArg pointX hqeq
            simp only [pointX_mkPoint] at hxT
            nlinarith [hsq2_sq]
          · have hxp1 := congrArg pointX hqeq
            simp only [p₁, pointX_mkPoint] at hxp1
            nlinarith [hsq2_sq]
          · have hxp2 := congrArg pointX hqeq
            have hyp2 := congrArg pointY hqeq
            simp only [p₂, pointX_mkPoint, pointY_mkPoint] at hxp2 hyp2
            linarith
      refine ⟨x * Real.sqrt 2, findsTreasureAtCost_iff.mpr ⟨1, ?_⟩, ?_⟩
      · rw [execN_succ, execN_zero, initState_of_ne (Ne.symm hT0), hS]
        have hstep := execStep_running_of_hit_treasure hb0 (b₀ := false)
          (alg := twoPebbleAlg) (P := 0) (T := T) (x := 0) (c := 0) (hist := [])
          (θ := Real.pi / 4) (t := x * Real.sqrt 2) rfl hhitT
        simpa using hstep
      · have hnorm : ‖T‖ = x * Real.sqrt 2 := by
          rw [norm_eq_sqrt]
          have hsq : pointX T ^ 2 + pointY T ^ 2 = (x * Real.sqrt 2) ^ 2 := by
            have : y = x := hxy.symm
            nlinarith [hsq2_sq]
          rw [hsq, Real.sqrt_sq (by positivity)]
        rw [hnorm]
        nlinarith [hsq2_pos]
    · have hp1T : p₁ ≠ T := by
        intro h
        have hx1 := congrArg pointX h
        simp only [p₁, pointX_mkPoint] at hx1
        linarith
      have hp2T : p₂ ≠ T := by
        intro h
        have hy2 := congrArg pointY h
        simp only [p₂, pointY_mkPoint] at hy2
        linarith
      have hp10 : p₁ ≠ 0 := by
        intro h
        have hy1 := congrArg pointY h
        simp [p₁] at hy1
        linarith
      have hp20 : p₂ ≠ 0 := by
        intro h
        have hy2 := congrArg pointY h
        simp [p₂] at hy2
        linarith
      have hhit1 : IsFirstHit 0 T {p₁, p₂} 0 (Real.pi / 4) p₁ (a * Real.sqrt 2) := by
        refine ⟨by simp, ⟨by positivity, ?_⟩, ?_⟩
        · ext
          · simp only [p₁, zero_add, pointX_mkPoint, pointX_smul, pointX_unitDir,
              Real.cos_pi_div_four]
            nlinarith [hsq2_sq]
          · simp only [p₁, zero_add, pointY_mkPoint, pointY_smul, pointY_unitDir,
              Real.sin_pi_div_four]
            nlinarith [hsq2_sq]
        · intro q hq t ⟨ht, hqeq⟩
          rw [zero_add, unitDir_pi_div_four, smul_mkPoint] at hqeq
          simp only [mem_landmarks, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · have hx0 := congrArg pointX hqeq
            simp only [pointX_zero, pointX_mkPoint] at hx0
            nlinarith
          · have hxT := congrArg pointX hqeq
            have hyT := congrArg pointY hqeq
            simp only [pointX_mkPoint, pointY_mkPoint] at hxT hyT
            exact absurd ⟨by nlinarith, by linarith⟩ hdiag
          · have hxp1 := congrArg pointX hqeq
            simp only [p₁, pointX_mkPoint] at hxp1
            nlinarith [hsq2_sq]
          · have hxp2 := congrArg pointX hqeq
            have hyp2 := congrArg pointY hqeq
            simp only [p₂, pointX_mkPoint, pointY_mkPoint] at hxp2 hyp2
            linarith
      have hhit2 : IsFirstHit 0 T {p₁, p₂} p₁ Real.pi p₂ (a - x) := by
        refine ⟨by simp, ⟨by linarith, ?_⟩, ?_⟩
        · ext
          · simp only [p₁, p₂, pointX_add, pointX_mkPoint, pointX_smul, pointX_unitDir,
              Real.cos_pi]
            ring
          · simp only [p₁, p₂, pointY_add, pointY_mkPoint, pointY_smul, pointY_unitDir,
              Real.sin_pi]
            ring
        · intro q hq t ⟨ht, hqeq⟩
          simp only [mem_landmarks, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · have hy0 := congrArg pointY hqeq
            simp only [p₁, pointY_zero, pointY_add, pointY_mkPoint, pointY_smul, pointY_unitDir,
              Real.sin_pi] at hy0
            linarith
          · have hyT := congrArg pointY hqeq
            simp only [p₁, pointY_add, pointY_mkPoint, pointY_smul, pointY_unitDir,
              Real.sin_pi] at hyT
            linarith
          · have hxp1 := congrArg pointX hqeq
            simp only [p₁, pointX_add, pointX_mkPoint, pointX_smul, pointX_unitDir,
              Real.cos_pi] at hxp1
            linarith
          · have hxp2 := congrArg pointX hqeq
            simp only [p₁, p₂, pointX_add, pointX_mkPoint, pointX_smul, pointX_unitDir,
              Real.cos_pi] at hxp2
            linarith
      have hstate1 : execN twoPebbleAlg 0 T {p₁, p₂} 1 =
          .running p₁ (a * Real.sqrt 2) [⟨false, true⟩] := by
        rw [execN_succ, execN_zero, initState_of_ne (Ne.symm hT0)]
        have hstep := execStep_running_of_hit_ne hb0 (b₀ := false) (bP := false) (bS := true)
          (alg := twoPebbleAlg) (P := 0) (T := T) (x := 0) (c := 0) (hist := [])
          (θ := Real.pi / 4) (q := p₁) (t := a * Real.sqrt 2)
          rfl hhit1 hp1T (by simp [hp10]) (by simp)
        simpa using hstep
      have hstate2 : execN twoPebbleAlg 0 T {p₁, p₂} 2 =
          .running p₂ (a * Real.sqrt 2 + (a - x)) [⟨false, true⟩, ⟨false, true⟩] := by
        rw [execN_succ, hstate1]
        exact execStep_running_of_hit_ne hb0 (b₀ := false) (bP := false) (bS := true)
          (alg := twoPebbleAlg) (P := 0) (T := T) (x := p₁) (c := a * Real.sqrt 2)
          (θ := Real.pi) (q := p₂) (t := a - x)
          rfl hhit2 hp2T (by simp [hp20]) (by simp)
      have hbound : a * Real.sqrt 2 + (a - x) + (a - y) ≤
          (Real.sqrt 2 + 3) * ‖T‖ + (Real.sqrt 2 + 2) := by
        simpa [hTeq.symm] using twoPebble_cost_algebra x y
      by_cases hnegYaxis : x = 0 ∧ y < 0
      · rcases hnegYaxis with ⟨hx0, hyneg⟩
        have hhit3 : IsFirstHit 0 T {p₁, p₂} p₂ (3 * Real.pi / 2) 0 a := by
          refine ⟨by simp, ⟨by linarith, ?_⟩, ?_⟩
          · rw [unitDir_three_pi_div_two]
            ext
            · simp [p₂, hx0]
            · simp [p₂]
          · intro q hq t ⟨ht, hqeq⟩
            rw [unitDir_three_pi_div_two] at hqeq
            simp only [mem_landmarks, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · have hy0 := congrArg pointY hqeq
              simp only [p₂, pointY_zero, pointY_add, pointY_mkPoint, pointY_smul] at hy0
              linarith
            · have hyT := congrArg pointY hqeq
              simp only [p₂, pointY_add, pointY_mkPoint, pointY_smul] at hyT
              linarith
            · have hxp1 := congrArg pointX hqeq
              simp only [p₁, p₂, pointX_add, pointX_mkPoint, pointX_smul] at hxp1
              linarith
            · have hyp2 := congrArg pointY hqeq
              simp only [p₂, pointY_add, pointY_mkPoint, pointY_smul] at hyp2
              linarith
        have hhit4 : IsFirstHit 0 T {p₁, p₂} 0 (3 * Real.pi / 2) T (-y) := by
          refine ⟨by simp, ⟨by linarith, ?_⟩, ?_⟩
          · rw [unitDir_three_pi_div_two]
            ext
            · simp [x, hx0]
            · simp [y]
          · intro q hq t ⟨ht, hqeq⟩
            rw [unitDir_three_pi_div_two] at hqeq
            simp only [mem_landmarks, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · have hy0 := congrArg pointY hqeq
              simp only [zero_add, pointY_zero, pointY_smul, pointY_mkPoint] at hy0
              linarith
            · have hyT := congrArg pointY hqeq
              simp only [zero_add, pointY_smul, pointY_mkPoint] at hyT
              linarith
            · have hyp1 := congrArg pointY hqeq
              simp only [p₁, zero_add, pointY_mkPoint, pointY_smul] at hyp1
              linarith
            · have hyp2 := congrArg pointY hqeq
              simp only [p₂, zero_add, pointY_mkPoint, pointY_smul] at hyp2
              linarith
        have hst3 : execN twoPebbleAlg 0 T {p₁, p₂} 3 =
            .running 0 (a * Real.sqrt 2 + (a - x) + a)
              [⟨false, true⟩, ⟨false, true⟩, ⟨true, false⟩] := by
          rw [execN_succ, hstate2]
          exact execStep_running_of_hit_ne hb0 (b₀ := false) (bP := true) (bS := false)
            rfl hhit3 (Ne.symm hT0) (by simp) (by simp [h0notS])
        refine ⟨a * Real.sqrt 2 + (a - x) + (a - y), findsTreasureAtCost_iff.mpr ⟨4, ?_⟩, hbound⟩
        rw [hS, execN_succ, hst3, execStep_running_of_hit_treasure hb0 (b₀ := false) rfl hhit4]
        congr 1
        ring
      · have hhit3 : IsFirstHit 0 T {p₁, p₂} p₂ (3 * Real.pi / 2) T (a - y) := by
          refine ⟨by simp, ⟨by linarith, ?_⟩, ?_⟩
          · rw [unitDir_three_pi_div_two]
            ext
            · simp [p₂, x]
            · simp [p₂, y]
          · intro q hq t ⟨ht, hqeq⟩
            rw [unitDir_three_pi_div_two] at hqeq
            simp only [mem_landmarks, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · have hx0 := congrArg pointX hqeq
              have hy0 := congrArg pointY hqeq
              simp only [p₂, pointX_zero, pointY_zero, pointX_add, pointY_add,
                pointX_mkPoint, pointY_mkPoint, pointX_smul, pointY_smul] at hx0 hy0
              have hxzero : x = 0 := by linarith
              have hyge : 0 ≤ y := by
                by_contra hlt
                push Not at hlt
                exact hnegYaxis ⟨hxzero, hlt⟩
              linarith
            · have hyT := congrArg pointY hqeq
              simp only [p₂, pointY_add, pointY_mkPoint, pointY_smul] at hyT
              linarith
            · have hxp1 := congrArg pointX hqeq
              simp only [p₁, p₂, pointX_add, pointX_mkPoint, pointX_smul] at hxp1
              linarith
            · have hyp2 := congrArg pointY hqeq
              simp only [p₂, pointY_add, pointY_mkPoint, pointY_smul] at hyp2
              linarith
        refine ⟨a * Real.sqrt 2 + (a - x) + (a - y), findsTreasureAtCost_iff.mpr ⟨3, ?_⟩, hbound⟩
        rw [hS, execN_succ, hstate2]
        exact execStep_running_of_hit_treasure hb0 (b₀ := false) rfl hhit3

/-- **Theorem 2** (`main.tex:167–245`, exact bound): Using `twoPebbleOracle` (two `1`-separated
pebbles) and `twoPebbleAlg`, the agent finds any treasure `T` from any start point `P` with cost
at most `(√2 + 3) * dist P T + (√2 + 2)`. -/
theorem twoPebble_finds_treasure_bound (P T : Plane) :
    ∃ c : ℝ, FindsTreasureAtCost twoPebbleAlg P T (twoPebbleOracle P T) c ∧
      c ≤ (Real.sqrt 2 + 3) * dist P T + (Real.sqrt 2 + 2) := by
  classical
  obtain ⟨c, hfinds, hle⟩ := twoPebble_finds_zero (T - P)
  have hSimg : (twoPebbleOracle 0 (T - P)).image (· + P) = twoPebbleOracle P T := by
    simp only [twoPebbleOracle, sub_zero, Finset.image_insert, Finset.image_singleton]
    congr 1 <;> abel_nf
  have hfindsP : FindsTreasureAtCost twoPebbleAlg P T (twoPebbleOracle P T) c := by
    have htr := (findsTreasureAtCost_translate_iff twoPebbleAlg 0 (T - P) P
      (twoPebbleOracle 0 (T - P)) c).mpr hfinds
    simpa [zero_add, sub_add_cancel, hSimg] using htr
  refine ⟨c, hfindsP, ?_⟩
  rwa [dist_comm, dist_eq_norm]

/-- **Theorem 2** (`main.tex:119`, `240`, explicit `4.5 D` bound): Whenever `40 ≤ dist P T`, the
two-pebble algorithm finds `T` at cost at most `4.5 * dist P T`. -/
theorem twoPebble_cost_le_four_point_five (P T : Plane) (hD : 40 ≤ dist P T) :
    ∃ c : ℝ, FindsTreasureAtCost twoPebbleAlg P T (twoPebbleOracle P T) c ∧
      c ≤ (9 / 2 : ℝ) * dist P T := by
  obtain ⟨c, hfinds, hle⟩ := twoPebble_finds_treasure_bound P T
  have hsq2 : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨c, hfinds, ?_⟩
  nlinarith

/-- **Theorem 2** (`main.tex:167–169`, linear-in-`D` formulation): For all `D ≥ 1` and all
treasures `T` at distance at most `D` from `P`, the two-pebble algorithm finds `T` at cost at most
`8 * D` (i.e. `O(D)`). -/
theorem twoPebble_finds_treasure_linear (P : Plane) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D → ∀ T : Plane, dist P T ≤ D →
      ∃ c : ℝ, FindsTreasureAtCost twoPebbleAlg P T (twoPebbleOracle P T) c ∧ c ≤ C * D := by
  refine ⟨8, by norm_num, ?_⟩
  intro D hD T hTD
  obtain ⟨c, hfinds, hle⟩ := twoPebble_finds_treasure_bound P T
  have hsq2 : Real.sqrt 2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨c, hfinds, ?_⟩
  nlinarith [dist_nonneg (x := P) (y := T)]

/-- Asymptotic `O(D)` statement of **Theorem 2** (`main.tex:167–169`): the worst-case two-pebble
cost over all treasures within distance `D` of `P` is `O(D)` as `D → ∞`. -/
theorem twoPebble_cost_isBigO (P : Plane) :
    (fun D : ℝ ↦ sSup {c : ℝ | ∃ T : Plane, dist P T ≤ D ∧
        FindsTreasureAtCost twoPebbleAlg P T (twoPebbleOracle P T) c})
      =O[Filter.atTop] (fun D : ℝ ↦ D) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨8, Filter.eventually_atTop.mpr ⟨1, fun D hD ↦ ?_⟩⟩
  set S : Set ℝ := {c : ℝ | ∃ T : Plane, dist P T ≤ D ∧
      FindsTreasureAtCost twoPebbleAlg P T (twoPebbleOracle P T) c}
  have h0mem : (0 : ℝ) ∈ S :=
    ⟨P, by simp; linarith, findsTreasureAtCost_of_eq twoPebbleAlg P (twoPebbleOracle P P)⟩
  have hne : S.Nonempty := ⟨0, h0mem⟩
  have hsq2 : Real.sqrt 2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hupper : ∀ c ∈ S, c ≤ 8 * D := by
    rintro c ⟨T, hTD, hc⟩
    obtain ⟨c', hc', hle⟩ := twoPebble_finds_treasure_bound P T
    have heq : c = c' := findsTreasureAtCost_unique hc hc'
    rw [heq]
    nlinarith [dist_nonneg (x := P) (y := T)]
  have hnonneg : 0 ≤ sSup S := le_csSup_of_le ⟨8 * D, hupper⟩ h0mem le_rfl
  have hle8D : sSup S ≤ 8 * D := csSup_le hne hupper
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by linarith)]
  exact hle8D

end Papers.arxiv_2305_06067

end
