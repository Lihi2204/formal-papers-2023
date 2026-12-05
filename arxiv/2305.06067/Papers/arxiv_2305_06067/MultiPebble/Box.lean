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

public import Papers.arxiv_2305_06067.MultiPebble.Geometry

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 2 (Treasure Inside Box `B`): Correctness, Constant Cost Bound, and Counterexamples

Formalizes Lemmas 2 and 3 (`Box-correct` and `Box-complex`, `main.tex:691-728`) of
Adri Bhattacharya, Barun Gorain, and Partha Sarathi Mandal,
*Pebble guided Treasure Hunt in Plane* (`arXiv:2305.06067`), together with public
standard-Lean-axioms counterexamples documenting two statement/construction discrepancies:

1. `paper_box_collision_counterexample`: under the paper's unpatched Case-2 placement
   `paperSquarePebbles` (`p₁ = P + (1, 0)`), for `T = P + (1/2, -1/2) ∈ unitBox P`, the ray from
   `p₃ = s'` toward `T` hits `p₁` prematurely, causing `multiPebbleAlg` to diverge and never find
   `T`.
2. `paper_box_cost_not_O_D` and `box_cost_not_O_D`: no constant `C` satisfies
   `cost(T) ≤ C * dist P T` uniformly on `unitBox P \ {P}`, since `dist P T` can be arbitrarily
   small while off-axis points incur cost `> 5`.

## Main results

- `box_finds_treasure_bound`: repaired **Lemma 2 (`Box-correct`)** and **Lemma 3 (`Box-complex`)**:
  using `squarePebbles` (at most `4` pebbles, `3` when `x_T ≥ x_P`), `multiPebbleAlg` finds every
  `T ∈ unitBox P` at cost at most `5 + 2√5 + (8/3)√2 < 14`.
- `box_cost_le_linear_of_lower_bound`: on any region bounded away from `P` (`0 < D₀ ≤ dist P T`),
  the box cost is at most `(14 / D₀) * dist P T`.
- `paper_box_collision_counterexample`, `paper_box_cost_not_O_D`, `box_cost_not_O_D`:
  formalization-note counterexamples under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_06067

/-! ### Repaired Case 2 (`squarePebbles`) Correctness and Constant Cost Bound -/

private theorem box_finds_side_zero (negSide : Bool) {T : Plane}
    (hu0 : 0 ≤ sideSign negSide * pointX T) (hu1 : sideSign negSide * pointX T ≤ 1)
    (hvlo : -1 ≤ sideSign negSide * pointY T) (hvhi : sideSign negSide * pointY T ≤ 1) :
    let u := sideSign negSide * pointX T
    let v := sideSign negSide * pointY T
    let S : Finset Plane := by
      classical
      let p1 := sidePoint 0 negSide 3 0
      let p2 := sidePoint 0 negSide 5 0
      let p3 := sidePoint 0 negSide ((5 + 2 * u - 2 * v) / 3) ((5 - u + v) / 3)
      exact if negSide then {0, p1, p2, p3} else {p1, p2, p3}
    ∃ c : ℝ, FindsTreasureAtCost multiPebbleAlg 0 T S c ∧
      c ≤ 5 + 2 * Real.sqrt 5 + 8 * Real.sqrt 2 / 3 := by
  classical
  dsimp only
  set s := sideSign negSide
  set u := s * pointX T
  set v := s * pointY T
  set q1' := (5 + 2 * u - 2 * v) / 3
  set q2' := (5 - u + v) / 3
  set p1 := sidePoint 0 negSide 3 0
  set p2 := sidePoint 0 negSide 5 0
  set p3 := sidePoint 0 negSide q1' q2'
  set S : Finset Plane := if negSide then {0, p1, p2, p3} else {p1, p2, p3}
  have hs_sq : s * s = 1 := sideSign_mul_self negSide
  have hss (x : ℝ) : s * (s * x) = x := by rw [← mul_assoc, hs_sq, one_mul]
  have hxT : pointX T = s * u := by simp only [u, hss]
  have hyT : pointY T = s * v := by simp only [v, hss]
  have hq2_ge : 1 ≤ q2' := by unfold q2'; linarith
  have hq2_le : q2' ≤ 2 := by unfold q2'; linarith
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h0S : ((0 : Plane) ∈ S) ↔ negSide = true := by
    cases negSide with
    | true => simp [S]
    | false =>
        simp only [S, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
          iff_false, not_or]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · have := congrArg pointX h; simp [p1] at this
        · have := congrArg pointX h; simp [p2] at this
        · have := congrArg pointY h
          simp only [p3, pointY_zero, pointY_sidePoint, sideSign_false, one_mul, zero_add] at this
          linarith
  have hmemS_cases : ∀ q ∈ S, q = 0 ∨ q = p1 ∨ q = p2 ∨ q = p3 := by
    intro q hq
    cases negSide with
    | true =>
        simp only [S, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hq
        exact hq
    | false =>
        simp only [S, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hq
        exact Or.inr hq
  have hp1_mem : p1 ∈ S := by cases negSide <;> simp [S]
  have hp2_mem : p2 ∈ S := by cases negSide <;> simp [S]
  have hp3_mem : p3 ∈ S := by cases negSide <;> simp [S]
  have hp1_ne0 : p1 ≠ 0 := by
    intro h; have := congrArg pointX h; cases negSide <;> simp [p1] at this
  have hp2_ne0 : p2 ≠ 0 := by
    intro h; have := congrArg pointX h; cases negSide <;> simp [p2] at this
  have hp3_ne0 : p3 ≠ 0 := by
    intro h; have := congrArg (fun p ↦ s * pointY p) h
    simp only [p3, pointY_sidePoint, pointY_zero, zero_add, mul_zero, s, hss] at this
    linarith
  have hdir_seek : unitDir (phaseAngle negSide (.seekBitPebble 1 0 [])) = mkPoint s 0 := by
    cases negSide <;> simp [s, unitDir_pi, unitDir_zero]
  have hdir_seek1 : unitDir (phaseAngle negSide (.seekBitPebble 1 1 [])) = mkPoint s 0 := by
    cases negSide <;> simp [s, unitDir_pi, unitDir_zero]
  have hdir_bit : unitDir (phaseAngle negSide (.fromBitPebble 1 [])) =
      (1 / Real.sqrt 5) • mkPoint (-2 * s) s := by
    cases negSide with
    | true =>
        have h := unitDir_neg_arctan (a := 2) (by norm_num)
        simp only [phaseAngle_fromBitPebble, ↓reduceIte, Nat.cast_one, mul_one, s, sideSign_true]
        rw [h]
        ext <;> simp [show (2 : ℝ) ^ 2 + 1 = 5 by norm_num]
    | false =>
        have h := unitDir_pi_sub_arctan (a := 2) (by norm_num)
        simp only [phaseAngle_fromBitPebble, Bool.false_eq_true, ↓reduceIte, Nat.cast_one,
          mul_one, s, sideSign_false]
        rw [h]
        ext <;> simp [show (2 : ℝ) ^ 2 + 1 = 5 by norm_num]
  have hdir_ctrl : unitDir (phaseAngle negSide (.fromControlPebble 1 [])) =
      (1 / Real.sqrt 2) • mkPoint (-s) (-s) := by
    cases negSide with
    | true =>
        simp only [phaseAngle_fromControlPebble, ↓reduceIte, s, sideSign_true]
        rw [unitDir_pi_div_four_eq]
        ext <;> simp
    | false =>
        simp only [phaseAngle_fromControlPebble, Bool.false_eq_true, ↓reduceIte, s, sideSign_false]
        rw [unitDir_pi_add_pi_div_four_eq]
  by_cases hT0 : T = 0
  · refine ⟨0, hT0 ▸ findsTreasureAtCost_of_eq multiPebbleAlg 0 S, by positivity⟩
  · by_cases hv0 : v = 0
    · have hu_pos : 0 < u := by
        rcases eq_or_lt_of_le hu0 with heq | hlt
        · exfalso
          apply hT0
          ext
          · simp [hxT, ← heq]
          · simp [hyT, hv0]
        · exact hlt
      have hhitT : IsFirstHit 0 T S 0 (phaseAngle negSide (.seekBitPebble 1 0 [])) T u := by
        refine ⟨by simp, ⟨hu_pos, ?_⟩, ?_⟩
        · rw [hdir_seek]
          ext
          · simp [hxT, mul_comm]
          · simp [hyT, hv0]
        · intro q hq t ⟨ht, hqeq⟩
          rw [zero_add, hdir_seek, smul_mkPoint] at hqeq
          simp only [mem_landmarks] at hq
          have hqcases : q = 0 ∨ q = T ∨ q = p1 ∨ q = p2 ∨ q = p3 := by
            rcases hq with rfl | rfl | hqS
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · rcases hmemS_cases q hqS with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          rcases hqcases with rfl | rfl | rfl | rfl | rfl
          · have h := congrArg (fun p ↦ s * pointX p) hqeq
            simp only [pointX_zero, mul_zero, pointX_mkPoint] at h
            have : s * (t * s) = t := by rw [mul_comm t s, hss]
            linarith
          · have h := congrArg (fun p ↦ s * pointX p) hqeq
            simp only [pointX_mkPoint] at h
            have : s * (t * s) = t := by rw [mul_comm t s, hss]
            linarith
          · have h := congrArg (fun p ↦ s * pointX p) hqeq
            simp only [p1, pointX_sidePoint, pointX_zero, zero_add, pointX_mkPoint,
              show sideSign negSide = s from rfl, hss] at h
            have : s * (t * s) = t := by rw [mul_comm t s, hss]
            linarith
          · have h := congrArg (fun p ↦ s * pointX p) hqeq
            simp only [p2, pointX_sidePoint, pointX_zero, zero_add, pointX_mkPoint,
              show sideSign negSide = s from rfl, hss] at h
            have : s * (t * s) = t := by rw [mul_comm t s, hss]
            linarith
          · have h := congrArg (fun p ↦ s * pointY p) hqeq
            simp only [p3, pointY_sidePoint, pointY_zero, zero_add, pointY_mkPoint, mul_zero,
              show sideSign negSide = s from rfl, hss] at h
            linarith
      refine ⟨u, findsTreasureAtCost_iff.mpr ⟨1, ?_⟩, by linarith [hsq5_pos, hsq2_pos]⟩
      rw [execN_succ, execN_zero, initState_of_ne (Ne.symm hT0)]
      have hstep := execStep_running_of_hit_treasure h0S (b₀ := negSide)
        (alg := multiPebbleAlg) (P := 0) (T := T) (x := 0) (c := 0) (hist := [])
        (by rw [multiPebbleAlg_nextAngle, parseHist_nil]) hhitT
      simpa using hstep
    · -- Off-axis case (`v ≠ 0`): 4 steps `0 → p1 → p2 → p3 → T`.
      have hp1T : p1 ≠ T := by
        intro h
        have := congrArg (fun p ↦ s * pointY p) h
        simp only [p1, pointY_sidePoint, pointY_zero, zero_add, mul_zero] at this
        exact hv0 this.symm
      have hp2T : p2 ≠ T := by
        intro h
        have := congrArg (fun p ↦ s * pointY p) h
        simp only [p2, pointY_sidePoint, pointY_zero, zero_add, mul_zero] at this
        exact hv0 this.symm
      have hp3T : p3 ≠ T := by
        intro h
        have := congrArg (fun p ↦ s * pointX p + 2 * s * pointY p) h
        simp only [p3, pointX_sidePoint, pointY_sidePoint, pointX_zero, pointY_zero, zero_add,
          show sideSign negSide = s from rfl] at this
        have hlhs : s * (s * q1') + 2 * s * (s * q2') = q1' + 2 * q2' := by
          calc s * (s * q1') + 2 * s * (s * q2') = s * (s * q1') + 2 * (s * (s * q2')) := by ring
            _ = q1' + 2 * q2' := by rw [hss, hss]
        have hrhs : s * pointX T + 2 * s * pointY T = u + 2 * v := by unfold u v; ring
        have h5 : q1' + 2 * q2' = 5 := by unfold q1' q2'; ring
        linarith
      have hhit1 : IsFirstHit 0 T S 0 (phaseAngle negSide (.seekBitPebble 1 0 [])) p1 3 := by
        refine ⟨(mem_landmarks _ _ _ _).mpr (Or.inr (Or.inr hp1_mem)), ⟨by norm_num, ?_⟩, ?_⟩
        · rw [hdir_seek]; ext <;> simp [p1, s, mul_comm]
        · intro q hq t ⟨ht, hqeq⟩
          rw [zero_add, hdir_seek, smul_mkPoint] at hqeq
          simp only [mem_landmarks] at hq
          have hqcases : q = 0 ∨ q = T ∨ q = p1 ∨ q = p2 ∨ q = p3 := by
            rcases hq with rfl | rfl | hqS
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · rcases hmemS_cases q hqS with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          rcases hqcases with rfl | rfl | rfl | rfl | rfl
          · have h := congrArg (fun p ↦ s * pointX p) hqeq
            simp only [pointX_zero, mul_zero, pointX_mkPoint] at h
            have : s * (t * s) = t := by rw [mul_comm t s, hss]
            linarith
          · have h := congrArg (fun p ↦ s * pointY p) hqeq
            simp only [pointY_mkPoint, mul_zero] at h
            exact absurd h hv0
          · have h := congrArg (fun p ↦ s * pointX p) hqeq
            simp only [p1, pointX_sidePoint, pointX_zero, zero_add, pointX_mkPoint,
              show sideSign negSide = s from rfl, hss] at h
            have : s * (t * s) = t := by rw [mul_comm t s, hss]
            linarith
          · have h := congrArg (fun p ↦ s * pointX p) hqeq
            simp only [p2, pointX_sidePoint, pointX_zero, zero_add, pointX_mkPoint,
              show sideSign negSide = s from rfl, hss] at h
            have : s * (t * s) = t := by rw [mul_comm t s, hss]
            linarith
          · have h := congrArg (fun p ↦ s * pointY p) hqeq
            simp only [p3, pointY_sidePoint, pointY_zero, zero_add, pointY_mkPoint, mul_zero,
              show sideSign negSide = s from rfl, hss] at h
            linarith
      have hhit2 : IsFirstHit 0 T S p1 (phaseAngle negSide (.seekBitPebble 1 1 [])) p2 2 := by
        refine ⟨(mem_landmarks _ _ _ _).mpr (Or.inr (Or.inr hp2_mem)), ⟨by norm_num, ?_⟩, ?_⟩
        · rw [hdir_seek1]
          ext
          · simp [p1, p2, s]; ring
          · simp [p1, p2]
        · intro q hq t ⟨ht, hqeq⟩
          rw [hdir_seek1, smul_mkPoint] at hqeq
          simp only [mem_landmarks] at hq
          have hqcases : q = 0 ∨ q = T ∨ q = p1 ∨ q = p2 ∨ q = p3 := by
            rcases hq with rfl | rfl | hqS
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · rcases hmemS_cases q hqS with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          rcases hqcases with rfl | rfl | rfl | rfl | rfl
          · have h := congrArg (fun p ↦ s * pointX p) hqeq
            simp only [p1, pointX_sidePoint, pointX_zero, zero_add, mul_zero, pointX_add,
              pointX_mkPoint, show sideSign negSide = s from rfl] at h
            have : s * (s * 3 + t * s) = 3 + t := by
              calc s * (s * 3 + t * s) = (s * s) * (3 + t) := by ring
                _ = 3 + t := by rw [hs_sq, one_mul]
            linarith
          · have h := congrArg (fun p ↦ s * pointY p) hqeq
            simp only [p1, pointY_sidePoint, pointY_zero, pointY_add, pointY_mkPoint,
              mul_zero, add_zero] at h
            exact absurd h hv0
          · have h := congrArg (fun p ↦ s * pointX p) hqeq
            simp only [p1, pointX_sidePoint, pointX_zero, zero_add, pointX_add, pointX_mkPoint,
              show sideSign negSide = s from rfl] at h
            have : s * (s * 3 + t * s) = 3 + t := by
              calc s * (s * 3 + t * s) = (s * s) * (3 + t) := by ring
                _ = 3 + t := by rw [hs_sq, one_mul]
            have : s * (s * 3) = 3 := hss 3
            linarith
          · have h := congrArg (fun p ↦ s * pointX p) hqeq
            simp only [p1, p2, pointX_sidePoint, pointX_zero, zero_add, pointX_add, pointX_mkPoint,
              show sideSign negSide = s from rfl] at h
            have : s * (s * 3 + t * s) = 3 + t := by
              calc s * (s * 3 + t * s) = (s * s) * (3 + t) := by ring
                _ = 3 + t := by rw [hs_sq, one_mul]
            have : s * (s * 5) = 5 := hss 5
            linarith
          · have h := congrArg (fun p ↦ s * pointY p) hqeq
            simp only [p1, p3, pointY_sidePoint, pointY_zero, zero_add, pointY_add, pointY_mkPoint,
              mul_zero, add_zero, show sideSign negSide = s from rfl, hss] at h
            linarith
      have hhit3 : IsFirstHit 0 T S p2 (phaseAngle negSide (.fromBitPebble 1 []))
          p3 (q2' * Real.sqrt 5) := by
        refine ⟨(mem_landmarks _ _ _ _).mpr (Or.inr (Or.inr hp3_mem)), ⟨by positivity, ?_⟩, ?_⟩
        · rw [hdir_bit, smul_smul]
          have hcoef : q2' * Real.sqrt 5 * (1 / Real.sqrt 5) = q2' := by
            have hne : Real.sqrt 5 ≠ 0 := ne_of_gt hsq5_pos
            field_simp
          rw [hcoef]
          ext
          · simp only [p2, p3, pointX_sidePoint, pointX_zero, zero_add, pointX_add, pointX_smul,
              pointX_mkPoint, show sideSign negSide = s from rfl]
            have hrel : q1' = 5 - 2 * q2' := by unfold q1' q2'; ring
            rw [hrel]; ring
          · simp only [p2, p3, pointY_sidePoint, pointY_zero, zero_add, pointY_add, pointY_smul,
              pointY_mkPoint, mul_zero, show sideSign negSide = s from rfl]
            ring
        · intro q hq t ⟨ht, hqeq⟩
          rw [hdir_bit, smul_smul] at hqeq
          simp only [mem_landmarks] at hq
          have hqcases : q = 0 ∨ q = T ∨ q = p1 ∨ q = p2 ∨ q = p3 := by
            rcases hq with rfl | rfl | hqS
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · rcases hmemS_cases q hqS with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          rcases hqcases with rfl | rfl | rfl | rfl | rfl
          · have h := congrArg (fun p ↦ s * pointY p) hqeq
            simp only [p2, pointY_sidePoint, pointY_zero, mul_zero, zero_add, pointY_add,
              pointY_smul, pointY_mkPoint] at h
            have hrhs : s * (t * (1 / Real.sqrt 5) * s) = t * (1 / Real.sqrt 5) := by
              rw [mul_comm (t * (1 / Real.sqrt 5)) s, hss]
            have hpos : 0 < t * (1 / Real.sqrt 5) := by positivity
            linarith
          · have h := congrArg (fun p ↦ s * pointX p + 2 * s * pointY p) hqeq
            simp only [p2, pointX_sidePoint, pointY_sidePoint, pointX_zero, pointY_zero, zero_add,
              pointX_add, pointY_add, pointX_smul, pointY_smul, pointX_mkPoint, pointY_mkPoint,
              mul_zero, show sideSign negSide = s from rfl] at h
            have hlhs : s * pointX q + 2 * s * pointY q = u + 2 * v := by unfold u v; ring
            have hrhs : s * (s * 5 + t * (1 / Real.sqrt 5) * (-2 * s)) +
                2 * s * (t * (1 / Real.sqrt 5) * s) = 5 := by
              calc s * (s * 5 + t * (1 / Real.sqrt 5) * (-2 * s)) +
                    2 * s * (t * (1 / Real.sqrt 5) * s)
                  = 5 * (s * s) := by ring
                _ = 5 := by rw [hs_sq, mul_one]
            linarith
          · have h := congrArg (fun p ↦ s * pointY p) hqeq
            simp only [p1, p2, pointY_sidePoint, pointY_zero, zero_add, pointY_add, pointY_smul,
              pointY_mkPoint, mul_zero] at h
            have hrhs : s * (t * (1 / Real.sqrt 5) * s) = t * (1 / Real.sqrt 5) := by
              rw [mul_comm (t * (1 / Real.sqrt 5)) s, hss]
            have hpos : 0 < t * (1 / Real.sqrt 5) := by positivity
            linarith
          · have h := congrArg (fun p ↦ s * pointY p) hqeq
            simp only [p2, pointY_sidePoint, pointY_zero, zero_add, pointY_add, pointY_smul,
              pointY_mkPoint, mul_zero] at h
            have hrhs : s * (t * (1 / Real.sqrt 5) * s) = t * (1 / Real.sqrt 5) := by
              rw [mul_comm (t * (1 / Real.sqrt 5)) s, hss]
            have hpos : 0 < t * (1 / Real.sqrt 5) := by positivity
            linarith
          · have h := congrArg (fun p ↦ s * pointY p) hqeq
            simp only [p2, p3, pointY_sidePoint, pointY_zero, zero_add, pointY_add, pointY_smul,
              pointY_mkPoint, mul_zero, show sideSign negSide = s from rfl, hss] at h
            have hrhs : s * (t * (1 / Real.sqrt 5) * s) = t * (1 / Real.sqrt 5) := by
              rw [mul_comm (t * (1 / Real.sqrt 5)) s, hss]
            have hne : Real.sqrt 5 ≠ 0 := ne_of_gt hsq5_pos
            have hts : t * (1 / Real.sqrt 5) = q2' := by linarith
            have hteq : t = q2' * Real.sqrt 5 := by
              calc t = t * (1 / Real.sqrt 5) * Real.sqrt 5 := by field_simp
                _ = q2' * Real.sqrt 5 := by rw [hts]
            exact le_of_eq hteq.symm
      set d4 := (5 - u - 2 * v) / 3
      have hd4_pos : 0 < d4 := by unfold d4; linarith
      have hd4_le : d4 ≤ 8 / 3 := by unfold d4; linarith
      have hhit4 : IsFirstHit 0 T S p3 (phaseAngle negSide (.fromControlPebble 1 []))
          T (d4 * Real.sqrt 2) := by
        refine ⟨by simp, ⟨by positivity, ?_⟩, ?_⟩
        · rw [hdir_ctrl, smul_smul]
          have hcoef : d4 * Real.sqrt 2 * (1 / Real.sqrt 2) = d4 := by
            have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2_pos
            field_simp
          rw [hcoef]
          ext
          · simp only [p3, pointX_sidePoint, pointX_zero, zero_add, pointX_add, pointX_smul,
              pointX_mkPoint, hxT, show sideSign negSide = s from rfl]
            have hrel : q1' - d4 = u := by unfold q1' d4; ring
            calc s * u = s * (q1' - d4) := by rw [hrel]
              _ = s * q1' + d4 * -s := by ring
          · simp only [p3, pointY_sidePoint, pointY_zero, zero_add, pointY_add, pointY_smul,
              pointY_mkPoint, hyT, show sideSign negSide = s from rfl]
            have hrel : q2' - d4 = v := by unfold q2' d4; ring
            calc s * v = s * (q2' - d4) := by rw [hrel]
              _ = s * q2' + d4 * -s := by ring
        · intro q hq t ⟨ht, hqeq⟩
          rw [hdir_ctrl, smul_smul] at hqeq
          simp only [mem_landmarks] at hq
          have hqcases : q = 0 ∨ q = T ∨ q = p1 ∨ q = p2 ∨ q = p3 := by
            rcases hq with rfl | rfl | hqS
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · rcases hmemS_cases q hqS with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          have hdiff : q1' - q2' = u - v := by unfold q1' q2'; ring
          rcases hqcases with rfl | rfl | rfl | rfl | rfl
          · have hxy := congrArg (fun p ↦ s * pointX p - s * pointY p) hqeq
            simp only [p3, pointX_sidePoint, pointY_sidePoint, pointX_zero, pointY_zero, zero_add,
              mul_zero, sub_self, pointX_add, pointY_add, pointX_smul, pointY_smul, pointX_mkPoint,
              pointY_mkPoint, show sideSign negSide = s from rfl] at hxy
            have hxy' : s * (s * q1' + t * (1 / Real.sqrt 2) * -s) -
                s * (s * q2' + t * (1 / Real.sqrt 2) * -s) = q1' - q2' := by
              calc s * (s * q1' + t * (1 / Real.sqrt 2) * -s) -
                    s * (s * q2' + t * (1 / Real.sqrt 2) * -s)
                  = (s * s) * (q1' - q2') := by ring
                _ = q1' - q2' := by rw [hs_sq, one_mul]
            have huv : u = v := by linarith
            have hvpos : 0 < v := by
              rcases eq_or_lt_of_le hu0 with heq | hlt
              · exfalso; exact hv0 (by linarith)
              · linarith
            have hy0 := congrArg (fun p ↦ s * pointY p) hqeq
            simp only [p3, pointY_sidePoint, pointY_zero, zero_add, mul_zero, pointY_add,
              pointY_smul, pointY_mkPoint, show sideSign negSide = s from rfl] at hy0
            have hy0' : s * (s * q2' + t * (1 / Real.sqrt 2) * -s) =
                q2' - t * (1 / Real.sqrt 2) := by
              calc s * (s * q2' + t * (1 / Real.sqrt 2) * -s)
                  = (s * s) * (q2' - t * (1 / Real.sqrt 2)) := by ring
                _ = q2' - t * (1 / Real.sqrt 2) := by rw [hs_sq, one_mul]
            have hts : t * (1 / Real.sqrt 2) = q2' := by linarith
            have hq2_d4 : d4 = q2' - v := by unfold d4 q2'; ring
            have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2_pos
            have hteq : t = q2' * Real.sqrt 2 := by
              calc t = t * (1 / Real.sqrt 2) * Real.sqrt 2 := by field_simp
                _ = q2' * Real.sqrt 2 := by rw [hts]
            rw [hteq, hq2_d4]
            nlinarith [hsq2_pos]
          · have hyT' := congrArg (fun p ↦ s * pointY p) hqeq
            simp only [p3, pointY_sidePoint, pointY_zero, zero_add, pointY_add, pointY_smul,
              pointY_mkPoint, show sideSign negSide = s from rfl] at hyT'
            have hrhs : s * (s * q2' + t * (1 / Real.sqrt 2) * -s) =
                q2' - t * (1 / Real.sqrt 2) := by
              calc s * (s * q2' + t * (1 / Real.sqrt 2) * -s)
                  = (s * s) * (q2' - t * (1 / Real.sqrt 2)) := by ring
                _ = q2' - t * (1 / Real.sqrt 2) := by rw [hs_sq, one_mul]
            have hts : t * (1 / Real.sqrt 2) = q2' - v := by linarith
            have hq2_d4 : d4 = q2' - v := by unfold d4 q2'; ring
            have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2_pos
            have hteq : t = d4 * Real.sqrt 2 := by
              calc t = t * (1 / Real.sqrt 2) * Real.sqrt 2 := by field_simp
                _ = d4 * Real.sqrt 2 := by rw [hts, hq2_d4]
            exact le_of_eq hteq.symm
          · have hxy := congrArg (fun p ↦ s * pointX p - s * pointY p) hqeq
            simp only [p1, p3, pointX_sidePoint, pointY_sidePoint, pointX_zero, pointY_zero,
              zero_add, pointX_add, pointY_add, pointX_smul, pointY_smul, pointX_mkPoint,
              pointY_mkPoint, mul_zero, sub_zero, show sideSign negSide = s from rfl, hss] at hxy
            have hrhs : s * (s * q1' + t * (1 / Real.sqrt 2) * -s) -
                s * (s * q2' + t * (1 / Real.sqrt 2) * -s) = q1' - q2' := by
              calc s * (s * q1' + t * (1 / Real.sqrt 2) * -s) -
                    s * (s * q2' + t * (1 / Real.sqrt 2) * -s)
                  = (s * s) * (q1' - q2') := by ring
                _ = q1' - q2' := by rw [hs_sq, one_mul]
            linarith
          · have hxy := congrArg (fun p ↦ s * pointX p - s * pointY p) hqeq
            simp only [p2, p3, pointX_sidePoint, pointY_sidePoint, pointX_zero, pointY_zero,
              zero_add, pointX_add, pointY_add, pointX_smul, pointY_smul, pointX_mkPoint,
              pointY_mkPoint, mul_zero, sub_zero, show sideSign negSide = s from rfl, hss] at hxy
            have hrhs : s * (s * q1' + t * (1 / Real.sqrt 2) * -s) -
                s * (s * q2' + t * (1 / Real.sqrt 2) * -s) = q1' - q2' := by
              calc s * (s * q1' + t * (1 / Real.sqrt 2) * -s) -
                    s * (s * q2' + t * (1 / Real.sqrt 2) * -s)
                  = (s * s) * (q1' - q2') := by ring
                _ = q1' - q2' := by rw [hs_sq, one_mul]
            linarith
          · have hy3 := congrArg (fun p ↦ s * pointY p) hqeq
            simp only [p3, pointY_sidePoint, pointY_zero, zero_add, pointY_add, pointY_smul,
              pointY_mkPoint, show sideSign negSide = s from rfl, hss] at hy3
            have hrhs : s * (s * q2' + t * (1 / Real.sqrt 2) * -s) =
                q2' - t * (1 / Real.sqrt 2) := by
              calc s * (s * q2' + t * (1 / Real.sqrt 2) * -s)
                  = (s * s) * (q2' - t * (1 / Real.sqrt 2)) := by ring
                _ = q2' - t * (1 / Real.sqrt 2) := by rw [hs_sq, one_mul]
            have hpos : 0 < t * (1 / Real.sqrt 2) := by positivity
            linarith
      have hst1 : execN multiPebbleAlg 0 T S 1 = .running p1 3 [⟨false, true⟩] := by
        rw [execN_succ, execN_zero, initState_of_ne (Ne.symm hT0)]
        have h := execStep_running_of_hit_ne h0S (c := 0) (b₀ := negSide) (bP := false)
          (bS := true) (by rw [multiPebbleAlg_nextAngle, parseHist_nil]) hhit1 hp1T
          (by simp [hp1_ne0]) (by simp [hp1_mem])
        simpa using h
      have hst2 : execN multiPebbleAlg 0 T S 2 =
          .running p2 (3 + 2) [⟨false, true⟩, ⟨false, true⟩] := by
        rw [execN_succ, hst1]
        have hph : parseHist [⟨false, true⟩] = .seekBitPebble 1 1 [] := by
          rw [show ([⟨false, true⟩] : List Observation) = [] ++ [⟨false, true⟩] by rfl,
            parseHist_append_singleton, parseHist_nil, stepPhase_seekBitPebble]
          norm_num
        exact execStep_running_of_hit_ne h0S (b₀ := negSide) (bP := false) (bS := true)
          (by rw [multiPebbleAlg_nextAngle, hph]) hhit2 hp2T (by simp [hp2_ne0]) (by simp [hp2_mem])
      have hst3 : execN multiPebbleAlg 0 T S 3 =
          .running p3 (3 + 2 + q2' * Real.sqrt 5)
            [⟨false, true⟩, ⟨false, true⟩, ⟨false, true⟩] := by
        rw [execN_succ, hst2]
        have hph : parseHist [⟨false, true⟩, ⟨false, true⟩] = .fromBitPebble 1 [] := by
          rw [show ([⟨false, true⟩, ⟨false, true⟩] : List Observation) =
              ([⟨false, true⟩] : List Observation) ++ [⟨false, true⟩] by rfl,
            parseHist_append_singleton,
            show ([⟨false, true⟩] : List Observation) = [] ++ [⟨false, true⟩] by rfl,
            parseHist_append_singleton, parseHist_nil]
          simp
        exact execStep_running_of_hit_ne h0S (b₀ := negSide) (bP := false) (bS := true)
          (by rw [multiPebbleAlg_nextAngle, hph]) hhit3 hp3T (by simp [hp3_ne0]) (by simp [hp3_mem])
      have hst4 : execN multiPebbleAlg 0 T S 4 =
          .found (3 + 2 + q2' * Real.sqrt 5 + d4 * Real.sqrt 2) := by
        rw [execN_succ, hst3]
        have hph : parseHist [⟨false, true⟩, ⟨false, true⟩, ⟨false, true⟩] =
            .fromControlPebble 1 [] := by
          rw [show ([⟨false, true⟩, ⟨false, true⟩, ⟨false, true⟩] : List Observation) =
              ([⟨false, true⟩, ⟨false, true⟩] : List Observation) ++ [⟨false, true⟩] by rfl,
            parseHist_append_singleton,
            show ([⟨false, true⟩, ⟨false, true⟩] : List Observation) =
              ([⟨false, true⟩] : List Observation) ++ [⟨false, true⟩] by rfl,
            parseHist_append_singleton,
            show ([⟨false, true⟩] : List Observation) = [] ++ [⟨false, true⟩] by rfl,
            parseHist_append_singleton, parseHist_nil]
          simp
        exact execStep_running_of_hit_treasure h0S (b₀ := negSide)
          (by rw [multiPebbleAlg_nextAngle, hph]) hhit4
      refine ⟨3 + 2 + q2' * Real.sqrt 5 + d4 * Real.sqrt 2, findsTreasureAtCost_iff.mpr ⟨4, hst4⟩,
        ?_⟩
      nlinarith [hsq5_pos, hsq2_pos]

/-- **Repaired Lemma 2 (`Box-correct`, `main.tex:691-706`) & Lemma 3 (`Box-complex`,
`main.tex:719-728`)**: Using `squarePebbles` (at most `4` pebbles, `3` when `x_T ≥ x_P`),
`multiPebbleAlg` finds every `T ∈ unitBox P` at cost at most `5 + 2√5 + (8/3)√2 < 14`. -/
theorem box_finds_treasure_bound {P T : Plane} (hT : T ∈ unitBox P) :
    ∃ c : ℝ, FindsTreasureAtCost multiPebbleAlg P T (squarePebbles P T) c ∧
      c ≤ 5 + 2 * Real.sqrt 5 + 8 * Real.sqrt 2 / 3 := by
  classical
  rcases mem_unitBox.mp hT with ⟨hxB, hyB⟩
  rw [abs_le] at hxB hyB
  set v := T - P
  have hbox_step : ∃ c : ℝ, FindsTreasureAtCost multiPebbleAlg 0 v (squarePebbles 0 v) c ∧
      c ≤ 5 + 2 * Real.sqrt 5 + 8 * Real.sqrt 2 / 3 := by
    by_cases hx : 0 ≤ pointX v
    · have h := box_finds_side_zero false (T := v) (by simp [hx])
        (by simp [hxB.2]) (by simp [hyB.1]) (by simp [hyB.2])
      have hSeq : squarePebbles 0 v =
          {sidePoint 0 false 3 0, sidePoint 0 false 5 0,
           sidePoint 0 false ((5 + 2 * (sideSign false * pointX v) -
             2 * (sideSign false * pointY v)) / 3)
             ((5 - (sideSign false * pointX v) + (sideSign false * pointY v)) / 3)} := by
        rw [squarePebbles_of_nonneg (by simpa using hx)]
        congr 1
        · ext <;> simp
        · congr 1
          · ext <;> simp
          · congr 1; ext <;> simp
      simpa [hSeq] using h
    · push Not at hx
      have h := box_finds_side_zero true (T := v) (by simp; linarith)
        (by simp; linarith [hxB.1]) (by simp; linarith [hyB.2])
        (by simp; linarith [hyB.1])
      have hSeq : squarePebbles 0 v =
          {0, sidePoint 0 true 3 0, sidePoint 0 true 5 0,
           sidePoint 0 true ((5 + 2 * (sideSign true * pointX v) -
             2 * (sideSign true * pointY v)) / 3)
             ((5 - (sideSign true * pointX v) + (sideSign true * pointY v)) / 3)} := by
        rw [squarePebbles_of_neg (by simpa using hx)]
        congr 1; congr 1
        · ext <;> simp
        · congr 1
          · ext <;> simp
          · congr 1; ext <;> simp
      simpa [hSeq] using h
  obtain ⟨c, hfinds, hle⟩ := hbox_step
  have hSimg : (squarePebbles 0 v).image (· + P) = squarePebbles P T := by
    simpa [v, add_sub_cancel] using squarePebbles_image_add P v
  have hfindsP : FindsTreasureAtCost multiPebbleAlg P T (squarePebbles P T) c := by
    have htr := (findsTreasureAtCost_translate_iff multiPebbleAlg 0 v P
      (squarePebbles 0 v) c).mpr hfinds
    simpa [v, zero_add, sub_add_cancel, hSimg] using htr
  exact ⟨c, hfindsP, hle⟩

/-- Explicit numeric bound `< 14` for the box case. -/
theorem box_cost_lt_fourteen {P T : Plane} (hT : T ∈ unitBox P) :
    ∃ c : ℝ, FindsTreasureAtCost multiPebbleAlg P T (squarePebbles P T) c ∧ c < 14 := by
  obtain ⟨c, hfinds, hle⟩ := box_finds_treasure_bound hT
  have hsq5 : Real.sqrt 5 < 2.25 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2 : Real.sqrt 2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨c, hfinds, by linarith⟩

/-- On any subset of `unitBox P` bounded away from `P` (`0 < D₀ ≤ dist P T`), the box cost is
linear in `dist P T` (specifically `≤ (14 / D₀) * dist P T`). -/
theorem box_cost_le_linear_of_lower_bound {P T : Plane} {D₀ : ℝ} (hD₀ : 0 < D₀)
    (hT : T ∈ unitBox P) (hdist : D₀ ≤ dist P T) :
    ∃ c : ℝ, FindsTreasureAtCost multiPebbleAlg P T (squarePebbles P T) c ∧
      c ≤ (14 / D₀) * dist P T := by
  obtain ⟨c, hfinds, hlt⟩ := box_cost_lt_fourteen hT
  refine ⟨c, hfinds, ?_⟩
  have h1 : (14 : ℝ) ≤ (14 / D₀) * dist P T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hD₀]
    nlinarith
  linarith

/-! ### Formalization-Note Counterexamples (Discrepancies 1 & 2) -/

/-- **Formalization-note counterexample (Discrepancy 1, Lemma `Box-correct`, `main.tex:341, 691`)**:
Under the paper's unpatched `paperSquarePebbles` (`p₁ = P + (1, 0)`), for
`T = P + (1/2, -1/2) ∈ unitBox P`, the ray from `p₃ = s' = P + (7/3, 4/3)` toward `T` hits `p₁`
first; `multiPebbleAlg` then misclassifies the encounter as bit `0`, returns to `P`, and diverges
searching for a nonexistent third pebble on the positive `x`-axis. -/
theorem paper_box_collision_counterexample (P : Plane) :
    let T := P + mkPoint (1 / 2) (-(1 / 2))
    T ∈ unitBox P ∧ ¬ FindsTreasure multiPebbleAlg P T (paperSquarePebbles P T) := by
  classical
  dsimp only
  set T₀ : Plane := mkPoint (1 / 2) (-(1 / 2))
  set T : Plane := P + T₀
  have hTP : T - P = T₀ := by simp [T]
  have hTbox : T ∈ unitBox P := by
    rw [mem_unitBox, hTP]
    simp [T₀]; norm_num
  refine ⟨hTbox, ?_⟩
  set p1 := mkPoint 1 0
  set p2 := mkPoint 5 0
  set p3 := mkPoint (7 / 3) (4 / 3)
  set S₀ : Finset Plane := {p1, p2, p3}
  have hS_img : S₀.image (· + P) = paperSquarePebbles P T := by
    rw [paperSquarePebbles_of_nonneg_lt (by rw [hTP]; simp [T₀])
      (by rw [hTP]; simp [T₀]; norm_num)]
    simp only [S₀, p1, p2, p3, Finset.image_insert, Finset.image_singleton, hTP, T₀]
    congr 1
    · abel_nf
    · congr 1
      · abel_nf
      · congr 1; ext <;> simp <;> ring
  have hT_eq : T = T₀ + P := by simp only [T, add_comm]
  suffices h0 : ¬ FindsTreasure multiPebbleAlg 0 T₀ S₀ by
    rwa [← findsTreasure_translate_iff multiPebbleAlg 0 T₀ P S₀, zero_add, ← hT_eq, hS_img] at h0
  have hT0ne : T₀ ≠ 0 := by intro h; have := congrArg pointX h; simp [T₀] at this
  have hp1ne0 : p1 ≠ 0 := by intro h; have := congrArg pointX h; simp [p1] at this
  have hp2ne0 : p2 ≠ 0 := by intro h; have := congrArg pointX h; simp [p2] at this
  have hp3ne0 : p3 ≠ 0 := by intro h; have := congrArg pointX h; simp [p3] at this
  have hp1neT : p1 ≠ T₀ := by intro h; have := congrArg pointY h; simp [p1, T₀] at this
  have hp2neT : p2 ≠ T₀ := by intro h; have := congrArg pointY h; simp [p2, T₀] at this
  have hp3neT : p3 ≠ T₀ := by
    intro h; have := congrArg pointY h
    simp only [p3, T₀, pointY_mkPoint] at this; norm_num at this
  have h0notS : (0 : Plane) ∉ S₀ := by
    simp [S₀, hp1ne0.symm, hp2ne0.symm, hp3ne0.symm]
  have hb0 : (0 : Plane) ∈ S₀ ↔ false = true := by simp [h0notS]
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hhit_0_p1 : IsFirstHit 0 T₀ S₀ 0 0 p1 1 := by
    refine ⟨by simp [S₀], ⟨by norm_num, by rw [unitDir_zero]; ext <;> simp [p1]⟩, ?_⟩
    intro q hq t ⟨ht, hqeq⟩
    rw [zero_add, unitDir_zero, smul_mkPoint] at hqeq
    simp only [mem_landmarks, S₀, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · have := congrArg pointX hqeq
      simp only [pointX_zero, pointX_mkPoint, mul_one] at this; linarith
    · have := congrArg pointY hqeq; simp [T₀] at this
    · have := congrArg pointX hqeq
      simp only [p1, pointX_mkPoint, mul_one] at this; linarith
    · have := congrArg pointX hqeq
      simp only [p2, pointX_mkPoint, mul_one] at this; linarith
    · have := congrArg pointY hqeq; simp [p3] at this
  have hhit_p1_p2 : IsFirstHit 0 T₀ S₀ p1 0 p2 4 := by
    refine ⟨by simp [S₀], ⟨by norm_num, by rw [unitDir_zero]; ext <;> simp [p1, p2]; norm_num⟩,
      ?_⟩
    intro q hq t ⟨ht, hqeq⟩
    rw [unitDir_zero, smul_mkPoint] at hqeq
    simp only [mem_landmarks, S₀, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · have := congrArg pointX hqeq
      simp only [p1, pointX_zero, pointX_add, pointX_mkPoint, mul_one] at this; linarith
    · have := congrArg pointY hqeq; simp [p1, T₀] at this
    · have := congrArg pointX hqeq
      simp only [p1, pointX_add, pointX_mkPoint, mul_one] at this; linarith
    · have := congrArg pointX hqeq
      simp only [p1, p2, pointX_add, pointX_mkPoint, mul_one] at this; linarith
    · have := congrArg pointY hqeq; simp [p1, p3] at this
  have hdir2 : unitDir (Real.pi - Real.arctan (1 / 2)) =
      (1 / Real.sqrt 5) • mkPoint (-2) 1 := by
    have h := unitDir_pi_sub_arctan (a := 2) (by norm_num)
    simpa [show (2 : ℝ) ^ 2 + 1 = 5 by norm_num] using h
  have hhit_p2_p3 : IsFirstHit 0 T₀ S₀ p2 (Real.pi - Real.arctan (1 / 2))
      p3 ((4 / 3) * Real.sqrt 5) := by
    refine ⟨by simp [S₀], ⟨by positivity, ?_⟩, ?_⟩
    · rw [hdir2, smul_smul]
      have hne : Real.sqrt 5 ≠ 0 := ne_of_gt hsq5_pos
      have hc : (4 / 3) * Real.sqrt 5 * (1 / Real.sqrt 5) = 4 / 3 := by field_simp
      rw [hc]
      ext <;> simp [p2, p3]; norm_num
    · intro q hq t ⟨ht, hqeq⟩
      rw [hdir2, smul_smul] at hqeq
      simp only [mem_landmarks, S₀, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · have := congrArg pointY hqeq
        simp only [p2, pointY_zero, pointY_add, pointY_smul, pointY_mkPoint, mul_one,
          zero_add] at this
        have hpos : 0 < t * (1 / Real.sqrt 5) := by positivity
        linarith
      · have := congrArg pointY hqeq
        simp only [p2, T₀, pointY_add, pointY_smul, pointY_mkPoint, mul_one, zero_add] at this
        have hpos : 0 < t * (1 / Real.sqrt 5) := by positivity
        linarith
      · have := congrArg pointY hqeq
        simp only [p1, p2, pointY_add, pointY_smul, pointY_mkPoint, mul_one, zero_add] at this
        have hpos : 0 < t * (1 / Real.sqrt 5) := by positivity
        linarith
      · have := congrArg pointY hqeq
        simp only [p2, pointY_add, pointY_smul, pointY_mkPoint, mul_one, zero_add] at this
        have hpos : 0 < t * (1 / Real.sqrt 5) := by positivity
        linarith
      · have hy := congrArg pointY hqeq
        simp only [p2, p3, pointY_add, pointY_smul, pointY_mkPoint, mul_one, zero_add] at hy
        have hne : Real.sqrt 5 ≠ 0 := ne_of_gt hsq5_pos
        have hteq : t = (4 / 3) * Real.sqrt 5 := by
          calc t = (t * (1 / Real.sqrt 5)) * Real.sqrt 5 := by field_simp
            _ = (4 / 3) * Real.sqrt 5 := by rw [← hy]
        exact le_of_eq hteq.symm
  -- Step 3: from `p3 = (7/3, 4/3)` moving SW (`π + π/4`), the ray hits `p1 = (1, 0)` at
  -- `t = (4/3)√2` strictly before `T₀ = (1/2, -1/2)` at `t = (11/6)√2`.
  have hhit_p3_p1 : IsFirstHit 0 T₀ S₀ p3 (Real.pi + Real.pi / 4)
      p1 ((4 / 3) * Real.sqrt 2) := by
    refine ⟨by simp [S₀], ⟨by positivity, ?_⟩, ?_⟩
    · rw [unitDir_pi_add_pi_div_four_eq, smul_smul]
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2_pos
      have hc : (4 / 3) * Real.sqrt 2 * (1 / Real.sqrt 2) = 4 / 3 := by field_simp
      rw [hc]
      ext <;> simp [p1, p3]; norm_num
    · intro q hq t ⟨ht, hqeq⟩
      rw [unitDir_pi_add_pi_div_four_eq, smul_smul] at hqeq
      simp only [mem_landmarks, S₀, Finset.mem_insert, Finset.mem_singleton] at hq
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2_pos
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · have hx := congrArg pointX hqeq; have hy := congrArg pointY hqeq
        simp only [p3, pointX_zero, pointY_zero, pointX_add, pointY_add, pointX_smul, pointY_smul,
          pointX_mkPoint, pointY_mkPoint] at hx hy
        linarith
      · have hy := congrArg pointY hqeq
        simp only [p3, T₀, pointY_add, pointY_smul, pointY_mkPoint] at hy
        have hts : t * (1 / Real.sqrt 2) = 11 / 6 := by linarith
        have hteq : t = (11 / 6) * Real.sqrt 2 := by
          calc t = (t * (1 / Real.sqrt 2)) * Real.sqrt 2 := by field_simp
            _ = (11 / 6) * Real.sqrt 2 := by rw [hts]
        rw [hteq]; nlinarith [hsq2_pos]
      · have hy := congrArg pointY hqeq
        simp only [p1, p3, pointY_add, pointY_smul, pointY_mkPoint] at hy
        have hts : t * (1 / Real.sqrt 2) = 4 / 3 := by linarith
        have hteq : t = (4 / 3) * Real.sqrt 2 := by
          calc t = (t * (1 / Real.sqrt 2)) * Real.sqrt 2 := by field_simp
            _ = (4 / 3) * Real.sqrt 2 := by rw [hts]
        exact le_of_eq hteq.symm
      · have hx := congrArg pointX hqeq; have hy := congrArg pointY hqeq
        simp only [p2, p3, pointX_add, pointY_add, pointX_smul, pointY_smul, pointX_mkPoint,
          pointY_mkPoint] at hx hy
        linarith
      · have hy := congrArg pointY hqeq
        simp only [p3, pointY_add, pointY_smul, pointY_mkPoint] at hy
        have hpos : 0 < t * (1 / Real.sqrt 2) := by positivity
        linarith
  have hhit_p1_0 : IsFirstHit 0 T₀ S₀ p1 Real.pi 0 1 := by
    refine ⟨by simp, ⟨by norm_num, by rw [unitDir_pi]; ext <;> simp [p1]⟩, ?_⟩
    intro q hq t ⟨ht, hqeq⟩
    rw [unitDir_pi, smul_mkPoint] at hqeq
    simp only [mem_landmarks, S₀, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · have := congrArg pointX hqeq
      simp only [p1, pointX_zero, pointX_add, pointX_mkPoint] at this; linarith
    · have := congrArg pointY hqeq; simp [p1, T₀] at this
    · have := congrArg pointX hqeq
      simp only [p1, pointX_add, pointX_mkPoint] at this; linarith
    · have := congrArg pointX hqeq
      simp only [p1, p2, pointX_add, pointX_mkPoint] at this; linarith
    · have := congrArg pointY hqeq; simp [p1, p3] at this
  have hmiss_p2 : ∀ q ∈ landmarks 0 T₀ S₀, ∀ t, ¬ IsRayHit p2 0 t q := by
    intro q hq t ⟨ht, hqeq⟩
    rw [unitDir_zero, smul_mkPoint] at hqeq
    simp only [mem_landmarks, S₀, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · have := congrArg pointX hqeq
      simp only [p2, pointX_zero, pointX_add, pointX_mkPoint] at this; linarith
    · have := congrArg pointX hqeq
      simp only [p2, T₀, pointX_add, pointX_mkPoint] at this; linarith
    · have := congrArg pointX hqeq
      simp only [p1, p2, pointX_add, pointX_mkPoint] at this; linarith
    · have := congrArg pointX hqeq
      simp only [p2, pointX_add, pointX_mkPoint] at this; linarith
    · have := congrArg pointX hqeq
      simp only [p2, p3, pointX_add, pointX_mkPoint] at this; linarith
  -- Execute 8 steps to reach `.diverged`.
  let oP : Observation := ⟨false, true⟩
  let oS : Observation := ⟨true, false⟩
  have hph1 : parseHist [oP] = .seekBitPebble 1 1 [] := by
    rw [show [oP] = [] ++ [oP] by rfl, parseHist_append_singleton]; simp [oP]
  have hph2 : parseHist [oP, oP] = .fromBitPebble 1 [] := by
    rw [show [oP, oP] = [oP] ++ [oP] by rfl, parseHist_append_singleton, hph1]; simp [oP]
  have hph3 : parseHist [oP, oP, oP] = .fromControlPebble 1 [] := by
    rw [show [oP, oP, oP] = [oP, oP] ++ [oP] by rfl, parseHist_append_singleton, hph2]; simp [oP]
  have hph4 : parseHist [oP, oP, oP, oP] = .returnToStart 1 [] false := by
    rw [show [oP, oP, oP, oP] = [oP, oP, oP] ++ [oP] by rfl, parseHist_append_singleton, hph3]
    simp [oP]
  have hph5 : parseHist [oP, oP, oP, oP, oS] = .seekBitPebble 2 0 [false] := by
    rw [show [oP, oP, oP, oP, oS] = [oP, oP, oP, oP] ++ [oS] by rfl, parseHist_append_singleton,
      hph4]
    simp [oS]
  have hph6 : parseHist [oP, oP, oP, oP, oS, oP] = .seekBitPebble 2 1 [false] := by
    rw [show [oP, oP, oP, oP, oS, oP] = [oP, oP, oP, oP, oS] ++ [oP] by rfl,
      parseHist_append_singleton, hph5]
    simp [oP]
  have hph7 : parseHist [oP, oP, oP, oP, oS, oP, oP] = .seekBitPebble 2 2 [false] := by
    rw [show [oP, oP, oP, oP, oS, oP, oP] = [oP, oP, oP, oP, oS, oP] ++ [oP] by rfl,
      parseHist_append_singleton, hph6]
    simp [oP]
  have hst1 : execN multiPebbleAlg 0 T₀ S₀ 1 = .running p1 1 [oP] := by
    rw [execN_succ, execN_zero, initState_of_ne (Ne.symm hT0ne)]
    have h := execStep_running_of_hit_ne hb0 (c := 0) (b₀ := false) (bP := false) (bS := true)
      (by rw [multiPebbleAlg_nextAngle, parseHist_nil]; simp) hhit_0_p1 hp1neT
      (by simp [hp1ne0]) (by simp [S₀])
    simpa [oP] using h
  have hst2 : execN multiPebbleAlg 0 T₀ S₀ 2 = .running p2 (1 + 4) [oP, oP] := by
    rw [execN_succ, hst1]
    exact execStep_running_of_hit_ne hb0 (b₀ := false) (bP := false) (bS := true)
      (by rw [multiPebbleAlg_nextAngle, hph1]; simp)
      hhit_p1_p2 hp2neT (by simp [hp2ne0]) (by simp [S₀])
  have hst3 : execN multiPebbleAlg 0 T₀ S₀ 3 =
      .running p3 (1 + 4 + (4 / 3) * Real.sqrt 5) [oP, oP, oP] := by
    rw [execN_succ, hst2]
    exact execStep_running_of_hit_ne hb0 (b₀ := false) (bP := false) (bS := true)
      (by rw [multiPebbleAlg_nextAngle, hph2]; simp)
      hhit_p2_p3 hp3neT (by simp [hp3ne0]) (by simp [S₀])
  have hst4 : execN multiPebbleAlg 0 T₀ S₀ 4 =
      .running p1 (1 + 4 + (4 / 3) * Real.sqrt 5 + (4 / 3) * Real.sqrt 2) [oP, oP, oP, oP] := by
    rw [execN_succ, hst3]
    exact execStep_running_of_hit_ne hb0 (b₀ := false) (bP := false) (bS := true)
      (by rw [multiPebbleAlg_nextAngle, hph3]; simp)
      hhit_p3_p1 hp1neT (by simp [hp1ne0]) (by simp [S₀])
  have hst5 : execN multiPebbleAlg 0 T₀ S₀ 5 =
      .running 0 (1 + 4 + (4 / 3) * Real.sqrt 5 + (4 / 3) * Real.sqrt 2 + 1)
        [oP, oP, oP, oP, oS] := by
    rw [execN_succ, hst4]
    exact execStep_running_of_hit_ne hb0 (b₀ := false) (bP := true) (bS := false)
      (by rw [multiPebbleAlg_nextAngle, hph4]; simp)
      hhit_p1_0 hT0ne.symm (by simp) (by simp [h0notS])
  have hst6 : execN multiPebbleAlg 0 T₀ S₀ 6 =
      .running p1 (1 + 4 + (4 / 3) * Real.sqrt 5 + (4 / 3) * Real.sqrt 2 + 1 + 1)
        [oP, oP, oP, oP, oS, oP] := by
    rw [execN_succ, hst5]
    exact execStep_running_of_hit_ne hb0 (b₀ := false) (bP := false) (bS := true)
      (by rw [multiPebbleAlg_nextAngle, hph5]; simp)
      hhit_0_p1 hp1neT (by simp [hp1ne0]) (by simp [S₀])
  have hst7 : execN multiPebbleAlg 0 T₀ S₀ 7 =
      .running p2 (1 + 4 + (4 / 3) * Real.sqrt 5 + (4 / 3) * Real.sqrt 2 + 1 + 1 + 4)
        [oP, oP, oP, oP, oS, oP, oP] := by
    rw [execN_succ, hst6]
    exact execStep_running_of_hit_ne hb0 (b₀ := false) (bP := false) (bS := true)
      (by rw [multiPebbleAlg_nextAngle, hph6]; simp)
      hhit_p1_p2 hp2neT (by simp [hp2ne0]) (by simp [S₀])
  have hst8 : execN multiPebbleAlg 0 T₀ S₀ 8 = .diverged := by
    rw [execN_succ, hst7]
    exact execStep_running_of_miss hb0 (b₀ := false)
      (by rw [multiPebbleAlg_nextAngle, hph7]; simp)
      hmiss_p2
  exact not_findsTreasure_of_diverged hst8

private theorem box_diag_cost_gt_five (P : Plane) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (x1 : ℝ) (hx1_lo : 1 ≤ x1) (hx1_hi : x1 < 5) :
    let T := P + mkPoint ε ε
    let S : Finset Plane := by
      classical
      exact {P + mkPoint x1 0, P + mkPoint 5 0, P + mkPoint (5 / 3) (5 / 3)}
    ∃ c : ℝ, FindsTreasureAtCost multiPebbleAlg P T S c ∧ 5 < c := by
  classical
  dsimp only
  set T₀ : Plane := mkPoint ε ε
  set p1 := mkPoint x1 0
  set p2 := mkPoint 5 0
  set p3 := mkPoint (5 / 3) (5 / 3)
  set S₀ : Finset Plane := {p1, p2, p3}
  have hT0ne : T₀ ≠ 0 := by intro h; have := congrArg pointX h; simp [T₀] at this; linarith
  have hp1ne0 : p1 ≠ 0 := by intro h; have := congrArg pointX h; simp [p1] at this; linarith
  have hp2ne0 : p2 ≠ 0 := by intro h; have := congrArg pointX h; simp [p2] at this
  have hp3ne0 : p3 ≠ 0 := by intro h; have := congrArg pointX h; simp [p3] at this
  have hp1neT : p1 ≠ T₀ := by intro h; have := congrArg pointY h; simp [p1, T₀] at this; linarith
  have hp2neT : p2 ≠ T₀ := by intro h; have := congrArg pointY h; simp [p2, T₀] at this; linarith
  have hp3neT : p3 ≠ T₀ := by intro h; have := congrArg pointX h; simp [p3, T₀] at this; linarith
  have h0notS : (0 : Plane) ∉ S₀ := by simp [S₀, hp1ne0.symm, hp2ne0.symm, hp3ne0.symm]
  have hb0 : (0 : Plane) ∈ S₀ ↔ false = true := by simp [h0notS]
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hhit1 : IsFirstHit 0 T₀ S₀ 0 0 p1 x1 := by
    refine ⟨by simp [S₀], ⟨by linarith, by rw [unitDir_zero]; ext <;> simp [p1]⟩, ?_⟩
    intro q hq t ⟨ht, hqeq⟩
    rw [zero_add, unitDir_zero, smul_mkPoint] at hqeq
    simp only [mem_landmarks, S₀, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · have := congrArg pointX hqeq; simp at this; linarith
    · have := congrArg pointY hqeq; simp [T₀] at this; linarith
    · have := congrArg pointX hqeq; simp [p1] at this; linarith
    · have := congrArg pointX hqeq; simp [p2] at this; linarith
    · have := congrArg pointY hqeq; simp [p3] at this
  have hhit2 : IsFirstHit 0 T₀ S₀ p1 0 p2 (5 - x1) := by
    refine ⟨by simp [S₀], ⟨by linarith, by rw [unitDir_zero]; ext <;> simp [p1, p2]⟩, ?_⟩
    intro q hq t ⟨ht, hqeq⟩
    rw [unitDir_zero, smul_mkPoint] at hqeq
    simp only [mem_landmarks, S₀, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · have := congrArg pointX hqeq; simp [p1] at this; linarith
    · have := congrArg pointY hqeq; simp [p1, T₀] at this; linarith
    · have := congrArg pointX hqeq; simp [p1] at this; linarith
    · have := congrArg pointX hqeq; simp [p1, p2] at this; linarith
    · have := congrArg pointY hqeq; simp [p1, p3] at this
  have hdir2 : unitDir (Real.pi - Real.arctan (1 / 2)) =
      (1 / Real.sqrt 5) • mkPoint (-2) 1 := by
    have h := unitDir_pi_sub_arctan (a := 2) (by norm_num)
    simpa [show (2 : ℝ) ^ 2 + 1 = 5 by norm_num] using h
  have hhit3 : IsFirstHit 0 T₀ S₀ p2 (Real.pi - Real.arctan (1 / 2))
      p3 ((5 / 3) * Real.sqrt 5) := by
    refine ⟨by simp [S₀], ⟨by positivity, ?_⟩, ?_⟩
    · rw [hdir2, smul_smul]
      have hne : Real.sqrt 5 ≠ 0 := ne_of_gt hsq5_pos
      have hc : (5 / 3) * Real.sqrt 5 * (1 / Real.sqrt 5) = 5 / 3 := by field_simp
      rw [hc]
      ext <;> simp [p2, p3]; norm_num
    · intro q hq t ⟨ht, hqeq⟩
      rw [hdir2, smul_smul] at hqeq
      simp only [mem_landmarks, S₀, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · have := congrArg pointY hqeq
        simp only [p2, pointY_zero, pointY_add, pointY_smul, pointY_mkPoint, mul_one,
          zero_add] at this
        have hpos : 0 < t * (1 / Real.sqrt 5) := by positivity
        linarith
      · have hx := congrArg pointX hqeq; have hy := congrArg pointY hqeq
        simp only [p2, T₀, pointX_add, pointY_add, pointX_smul, pointY_smul, pointX_mkPoint,
          pointY_mkPoint, mul_one, zero_add] at hx hy
        linarith
      · have := congrArg pointY hqeq
        simp only [p1, p2, pointY_add, pointY_smul, pointY_mkPoint, mul_one, zero_add] at this
        have hpos : 0 < t * (1 / Real.sqrt 5) := by positivity
        linarith
      · have := congrArg pointY hqeq
        simp only [p2, pointY_add, pointY_smul, pointY_mkPoint, mul_one, zero_add] at this
        have hpos : 0 < t * (1 / Real.sqrt 5) := by positivity
        linarith
      · have hy := congrArg pointY hqeq
        simp only [p2, p3, pointY_add, pointY_smul, pointY_mkPoint, mul_one, zero_add] at hy
        have hne : Real.sqrt 5 ≠ 0 := ne_of_gt hsq5_pos
        have hteq : t = (5 / 3) * Real.sqrt 5 := by
          calc t = (t * (1 / Real.sqrt 5)) * Real.sqrt 5 := by field_simp
            _ = (5 / 3) * Real.sqrt 5 := by rw [← hy]
        exact le_of_eq hteq.symm
  have hhit4 : IsFirstHit 0 T₀ S₀ p3 (Real.pi + Real.pi / 4)
      T₀ ((5 / 3 - ε) * Real.sqrt 2) := by
    refine ⟨by simp, ⟨by nlinarith [hsq2_pos], ?_⟩, ?_⟩
    · rw [unitDir_pi_add_pi_div_four_eq, smul_smul]
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2_pos
      have hc : (5 / 3 - ε) * Real.sqrt 2 * (1 / Real.sqrt 2) = 5 / 3 - ε := by field_simp
      rw [hc]
      ext <;> simp [p3, T₀]
    · intro q hq t ⟨ht, hqeq⟩
      rw [unitDir_pi_add_pi_div_four_eq, smul_smul] at hqeq
      simp only [mem_landmarks, S₀, Finset.mem_insert, Finset.mem_singleton] at hq
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2_pos
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · have hy := congrArg pointY hqeq
        simp only [p3, pointY_zero, pointY_add, pointY_smul, pointY_mkPoint] at hy
        have hts : t * (1 / Real.sqrt 2) = 5 / 3 := by linarith
        have hteq : t = (5 / 3) * Real.sqrt 2 := by
          calc t = (t * (1 / Real.sqrt 2)) * Real.sqrt 2 := by field_simp
            _ = (5 / 3) * Real.sqrt 2 := by rw [hts]
        rw [hteq]; nlinarith [hsq2_pos]
      · have hy := congrArg pointY hqeq
        simp only [p3, T₀, pointY_add, pointY_smul, pointY_mkPoint] at hy
        have hts : t * (1 / Real.sqrt 2) = 5 / 3 - ε := by linarith
        have hteq : t = (5 / 3 - ε) * Real.sqrt 2 := by
          calc t = (t * (1 / Real.sqrt 2)) * Real.sqrt 2 := by field_simp
            _ = (5 / 3 - ε) * Real.sqrt 2 := by rw [hts]
        exact le_of_eq hteq.symm
      · have hx := congrArg pointX hqeq; have hy := congrArg pointY hqeq
        simp only [p1, p3, pointX_add, pointY_add, pointX_smul, pointY_smul, pointX_mkPoint,
          pointY_mkPoint] at hx hy
        linarith
      · have hx := congrArg pointX hqeq; have hy := congrArg pointY hqeq
        simp only [p2, p3, pointX_add, pointY_add, pointX_smul, pointY_smul, pointX_mkPoint,
          pointY_mkPoint] at hx hy
        linarith
      · have hy := congrArg pointY hqeq
        simp only [p3, pointY_add, pointY_smul, pointY_mkPoint] at hy
        have hpos : 0 < t * (1 / Real.sqrt 2) := by positivity
        linarith
  let oP : Observation := ⟨false, true⟩
  have hph1 : parseHist [oP] = .seekBitPebble 1 1 [] := by
    rw [show [oP] = [] ++ [oP] by rfl, parseHist_append_singleton]; simp [oP]
  have hph2 : parseHist [oP, oP] = .fromBitPebble 1 [] := by
    rw [show [oP, oP] = [oP] ++ [oP] by rfl, parseHist_append_singleton, hph1]; simp [oP]
  have hph3 : parseHist [oP, oP, oP] = .fromControlPebble 1 [] := by
    rw [show [oP, oP, oP] = [oP, oP] ++ [oP] by rfl, parseHist_append_singleton, hph2]; simp [oP]
  have hst1 : execN multiPebbleAlg 0 T₀ S₀ 1 = .running p1 x1 [oP] := by
    rw [execN_succ, execN_zero, initState_of_ne (Ne.symm hT0ne)]
    have h := execStep_running_of_hit_ne hb0 (c := 0) (b₀ := false) (bP := false) (bS := true)
      (by rw [multiPebbleAlg_nextAngle, parseHist_nil]; simp) hhit1 hp1neT
      (by simp [hp1ne0]) (by simp [S₀])
    simpa [oP] using h
  have hst2 : execN multiPebbleAlg 0 T₀ S₀ 2 = .running p2 (x1 + (5 - x1)) [oP, oP] := by
    rw [execN_succ, hst1]
    exact execStep_running_of_hit_ne hb0 (b₀ := false) (bP := false) (bS := true)
      (by rw [multiPebbleAlg_nextAngle, hph1]; simp)
      hhit2 hp2neT (by simp [hp2ne0]) (by simp [S₀])
  have hst3 : execN multiPebbleAlg 0 T₀ S₀ 3 =
      .running p3 (x1 + (5 - x1) + (5 / 3) * Real.sqrt 5) [oP, oP, oP] := by
    rw [execN_succ, hst2]
    exact execStep_running_of_hit_ne hb0 (b₀ := false) (bP := false) (bS := true)
      (by rw [multiPebbleAlg_nextAngle, hph2]; simp)
      hhit3 hp3neT (by simp [hp3ne0]) (by simp [S₀])
  have hst4 : execN multiPebbleAlg 0 T₀ S₀ 4 =
      .found (x1 + (5 - x1) + (5 / 3) * Real.sqrt 5 + (5 / 3 - ε) * Real.sqrt 2) := by
    rw [execN_succ, hst3]
    exact execStep_running_of_hit_treasure hb0 (b₀ := false)
      (by rw [multiPebbleAlg_nextAngle, hph3]; simp)
      hhit4
  set c := x1 + (5 - x1) + (5 / 3) * Real.sqrt 5 + (5 / 3 - ε) * Real.sqrt 2
  have hfinds0 : FindsTreasureAtCost multiPebbleAlg 0 T₀ S₀ c :=
    findsTreasureAtCost_iff.mpr ⟨4, hst4⟩
  have hSimg : S₀.image (· + P) =
      {P + mkPoint x1 0, P + mkPoint 5 0, P + mkPoint (5 / 3) (5 / 3)} := by
    simp only [S₀, p1, p2, p3, Finset.image_insert, Finset.image_singleton]
    congr 1 <;> abel_nf
  have hfindsP := (findsTreasureAtCost_translate_iff multiPebbleAlg 0 T₀ P S₀ c).mpr hfinds0
  rw [zero_add, show T₀ + P = P + T₀ by abel_nf, hSimg] at hfindsP
  refine ⟨c, hfindsP, ?_⟩
  unfold c
  nlinarith [hsq5_pos, hsq2_pos]

/-- **Formalization-note counterexample (Discrepancy 2, Lemma `Box-complex`, `main.tex:719-728`)**:
Under the paper's `paperSquarePebbles`, there is no constant `C` such that every treasure
`T ∈ unitBox P \ {P}` is found at cost `≤ C * dist P T` (the cost stays `> 5` as `dist P T → 0`). -/
theorem paper_box_cost_not_O_D (P : Plane) :
    ¬ ∃ C : ℝ, ∀ T ∈ unitBox P, T ≠ P →
      ∀ c : ℝ, FindsTreasureAtCost multiPebbleAlg P T (paperSquarePebbles P T) c →
        c ≤ C * dist P T := by
  classical
  rintro ⟨C, hC⟩
  set ε : ℝ := min (1 / 2) (1 / (max C 1 + 1))
  have hε0 : 0 < ε := by
    unfold ε
    exact lt_min (by norm_num) (by positivity)
  have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
  have hεC : ε ≤ 1 / (max C 1 + 1) := min_le_right _ _
  set T := P + mkPoint ε ε
  have hTP : T - P = mkPoint ε ε := by simp [T]
  have hTbox : T ∈ unitBox P := by
    rw [mem_unitBox, hTP]
    simp only [pointX_mkPoint, pointY_mkPoint, abs_of_pos hε0]
    constructor <;> linarith
  have hTne : T ≠ P := by
    intro h
    have := congrArg pointX (sub_eq_zero.mpr h)
    rw [hTP] at this; simp at this; linarith
  have hS : paperSquarePebbles P T =
      {P + mkPoint 1 0, P + mkPoint 5 0, P + mkPoint (5 / 3) (5 / 3)} := by
    rw [paperSquarePebbles_of_nonneg_lt (by rw [hTP]; simp; linarith)
      (by rw [hTP]; simp; norm_num)]
    rw [hTP]
    congr 1; congr 1; congr 1
    ext <;> simp
  obtain ⟨c, hfinds, hc5⟩ := box_diag_cost_gt_five P hε0 (by linarith) 1 le_rfl (by norm_num)
  rw [← hS] at hfinds
  have hle := hC T hTbox hTne c hfinds
  have hdist : dist P T ≤ 2 * ε := by
    rw [dist_comm, dist_eq_norm, hTP, norm_eq_sqrt]
    simp only [pointX_mkPoint, pointY_mkPoint]
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hprod : max C 1 * ε ≤ 1 := by
    have hpos : 0 < max C 1 + 1 := by linarith [le_max_right C 1]
    have h1 : (max C 1 + 1) * ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hεC (le_of_lt hpos)
      rwa [mul_one_div_cancel (ne_of_gt hpos)] at this
    nlinarith
  have hCdist : C * dist P T ≤ 2 := by
    have h1 : C * dist P T ≤ max C 1 * dist P T :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) dist_nonneg
    have h2 : max C 1 * dist P T ≤ max C 1 * (2 * ε) :=
      mul_le_mul_of_nonneg_left hdist (by linarith [le_max_right C 1])
    linarith
  linarith

/-- **Formalization-note counterexample (Discrepancy 2, repaired `squarePebbles`)**:
Even after repairing the collision in `squarePebbles`, the box cost is `Θ(1)` rather than `O(D)`
as `dist P T → 0`: no constant `C` bounds `cost(T) ≤ C * dist P T` on `unitBox P \ {P}`. -/
theorem box_cost_not_O_D (P : Plane) :
    ¬ ∃ C : ℝ, ∀ T ∈ unitBox P, T ≠ P →
      ∀ c : ℝ, FindsTreasureAtCost multiPebbleAlg P T (squarePebbles P T) c →
        c ≤ C * dist P T := by
  classical
  rintro ⟨C, hC⟩
  set ε : ℝ := min (1 / 2) (1 / (max C 1 + 1))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
  have hεC : ε ≤ 1 / (max C 1 + 1) := min_le_right _ _
  set T := P + mkPoint ε ε
  have hTP : T - P = mkPoint ε ε := by simp [T]
  have hTbox : T ∈ unitBox P := by
    rw [mem_unitBox, hTP]
    simp only [pointX_mkPoint, pointY_mkPoint, abs_of_pos hε0]
    constructor <;> linarith
  have hTne : T ≠ P := by
    intro h
    have := congrArg pointX (sub_eq_zero.mpr h)
    rw [hTP] at this; simp at this; linarith
  have hS : squarePebbles P T =
      {P + mkPoint 3 0, P + mkPoint 5 0, P + mkPoint (5 / 3) (5 / 3)} := by
    rw [squarePebbles_of_nonneg (by rw [hTP]; simp; linarith)]
    rw [hTP]
    congr 1; congr 1; congr 1
    ext <;> simp
  obtain ⟨c, hfinds, hc5⟩ := box_diag_cost_gt_five P hε0 (by linarith) 3 (by norm_num) (by norm_num)
  rw [← hS] at hfinds
  have hle := hC T hTbox hTne c hfinds
  have hdist : dist P T ≤ 2 * ε := by
    rw [dist_comm, dist_eq_norm, hTP, norm_eq_sqrt]
    simp only [pointX_mkPoint, pointY_mkPoint]
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hprod : max C 1 * ε ≤ 1 := by
    have hpos : 0 < max C 1 + 1 := by linarith [le_max_right C 1]
    have h1 : (max C 1 + 1) * ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hεC (le_of_lt hpos)
      rwa [mul_one_div_cancel (ne_of_gt hpos)] at this
    nlinarith
  have hCdist : C * dist P T ≤ 2 := by
    have h1 : C * dist P T ≤ max C 1 * dist P T :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) dist_nonneg
    have h2 : max C 1 * dist P T ≤ max C 1 * (2 * ε) :=
      mul_le_mul_of_nonneg_left hdist (by linarith [le_max_right C 1])
    linarith
  linarith

end Papers.arxiv_2305_06067

end
