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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Papers.arxiv_2305_06067.MultiPebble.Box
public import Papers.arxiv_2305_06067.MultiPebble.Encoding
public import Papers.arxiv_2305_06067.TwoPebble

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sector Traversal, Main `k`-Pebble Theorem (Theorem 3), Remark 1, and Witnesses

Formalizes Lemmas 6 and 7 (`NotBox-Sectorcorrect` and `NotBox-sector`, `main.tex:787-826`),
Theorem 3 (`main.tex:846-848`), Remark 1 (`main.tex:850-852`), the `k = 9` Theorem-3 counterexample,
and concrete non-degenerate joint witnesses for Adri Bhattacharya, Barun Gorain, and Partha Sarathi
Mandal, *Pebble guided Treasure Hunt in Plane* (`arXiv:2305.06067`).

## Main results

- `notBox_sector_travel`: **Lemma 6 (`NotBox-Sectorcorrect`)** & **Lemma 7 (`NotBox-sector`)**:
  from phase `.sectorRay μ` at `P`, `multiPebbleAlg` reaches `T` with exact added cost
  `dist P (targetFoot k P T) + dist (targetFoot k P T) T`.
- `notBox_sector_cost_bound`: for `k ≥ 10`, the added sector cost is at most
  `dist P T * (sin θ' + cos θ')` where `θ' = π / 2^(k - 8)`.
- `multiPebble_treasure_hunt`: **Theorem 3 (`main.tex:846-848`)** for all `k ≥ 10`: cost at most
  `2 * k^2 + dist P T * (sin θ' + cos θ')` for every `P, T`.
- `multiPebble_treasure_hunt_k9`: sharp bound `2 * 9^2 + √2 * dist P T` for `k = 9`.
- `theorem3_k9_asymptotic_counterexample`: formalization-note counterexample showing that at
  `k = 9`, no constant `C` bounds the cost by `C * 9^2 + D * (sin (π / 2) + cos (π / 2))`.
- `remark_ratio_tendsto_one`, `remark_cube_root_tendsto_one`: **Remark 1 (`main.tex:850-852`)**.
- `witness_twoPebble_nontrivial`, `witness_multiPebble_example1`: non-degenerate joint witnesses.
-/

public section

namespace Papers.arxiv_2305_06067

/-! ### Lemmas 6 and 7 (`NotBox-Sectorcorrect` and `NotBox-sector`) -/

private theorem encoding_x_bound {P q : Plane} {negSide : Bool} {μ : List Bool}
    (hq : q ∈ encodingPebbles P negSide μ) (hqP : q ≠ P) :
    1 ≤ sideSign negSide * pointX (q - P) := by
  have hs := sideSign_mul_self negSide
  rcases mem_encodingPebbles_iff.mp hq with
    ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨i, _, rfl⟩
  · exact absurd rfl hqP
  · simp [hs]
  · simp [hs]
  · simp only [pointX_sub, pointX_sidePoint]; nlinarith [hs]
  · cases hhd : μ.headD false
    · rw [termPebble1_of_false hhd]; simp only [pointX_sub, pointX_sidePoint]; nlinarith [hs]
    · rw [termPebble1_of_true hhd]; simp only [pointX_sub, pointX_sidePoint]; nlinarith [hs]
  · cases hhd : μ.headD false
    · rw [termPebble2_of_false hhd]; simp only [pointX_sub, pointX_sidePoint]
      have : (0 : ℝ) ≤ (μ.length : ℝ) := Nat.cast_nonneg _
      nlinarith [hs]
    · rw [termPebble2_of_true hhd]; simp only [pointX_sub, pointX_sidePoint]
      have : (0 : ℝ) ≤ (μ.length : ℝ) := Nat.cast_nonneg _
      nlinarith [hs]
  · cases hb : μ.getD i false
    · rw [bitPebble_of_false hb]; simp only [pointX_sub, pointX_sidePoint]
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
      nlinarith [hs]
    · rw [bitPebble_of_true hb]; simp only [pointX_sub, pointX_sidePoint]
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
      nlinarith [hs]

/-- **Lemma 6 (`NotBox-Sectorcorrect`, `main.tex:787-811`) & exact sector cost**: Starting from
`P` in phase `.sectorRay μ` at accumulated cost `c`, `multiPebbleAlg` reaches `T` in at most `2`
steps with exact added cost `dist P (targetFoot k P T) + dist (targetFoot k P T) T`. -/
theorem notBox_sector_travel {k : ℕ} (hk : 9 ≤ k) {P T : Plane} (hB : T ∉ unitBox P)
    {c : ℝ} {hist : List Observation}
    (hph : parseHist hist =
      .sectorRay (encodeBits (k - 8) (useUpperRay P T) (sectorIndex (k - 8) P T))) :
    ∃ steps : ℕ, steps ≤ 2 ∧
      (execStep multiPebbleAlg P T (multiPebbleOracle k P T))^[steps] (.running P c hist) =
        .found (c + dist P (targetFoot k P T) + dist (targetFoot k P T) T) := by
  classical
  set n := k - 8
  have hn : 1 ≤ n := by omega
  set negSide := decide (0 ≤ pointX (T - P))
  set flag := useUpperRay P T
  set Δ := sectorIndex n P T
  set μ := encodeBits n flag Δ
  set F := targetFoot k P T
  set θ := targetRayAngle k P T
  set S := multiPebbleOracle k P T
  have hS : S = insert F (encodingPebbles P negSide μ) :=
    multiPebbleOracle_of_notMem_unitBox hB
  obtain ⟨hinner, hangle, hxR, hxL⟩ := targetFoot_geometry hk hB
  have hPT : T ≠ P := by
    intro h; rw [h] at hB
    exact hB (mem_unitBox.mpr ⟨by simp, by simp⟩)
  have hFP : F ≠ P := by
    intro h
    have h1 : inner ℝ (T - P) (unitDir θ) = 0 := by
      have hsub : F - P = 0 := sub_eq_zero.mpr h
      rw [show F = targetFoot k P T from rfl, targetFoot_eq, perpFoot_sub] at hsub
      rcases smul_eq_zero.mp hsub with h0 | hu
      · exact h0
      · exact absurd hu (unitDir_ne_zero θ)
    linarith
  have hb0 : (P ∈ S) ↔ negSide = true := by
    rw [hS, Finset.mem_insert]
    simp only [hFP.symm, false_or]
    constructor
    · intro hP
      by_contra hns
      have hns' : negSide = false := Bool.eq_false_iff.mpr hns
      rcases mem_encodingPebbles_iff.mp hP with ⟨ht, _⟩ | hrest
      · rw [hns'] at ht; cases ht
      · rcases hrest with h | h | h | h | h | ⟨i, _, h⟩
        · have := congrArg pointX h
          simp only [pointX_sidePoint, hns', sideSign_false, one_mul] at this; linarith
        · have := congrArg pointX h
          simp only [pointX_sidePoint, hns', sideSign_false, one_mul] at this; linarith
        · have := congrArg pointX h
          simp only [pointX_sidePoint, hns', sideSign_false, one_mul] at this; linarith
        · cases hhd : μ.headD false
          · rw [termPebble1_of_false hhd] at h; have := congrArg pointX h
            simp only [pointX_sidePoint, hns', sideSign_false, one_mul] at this; linarith
          · rw [termPebble1_of_true hhd] at h; have := congrArg pointX h
            simp only [pointX_sidePoint, hns', sideSign_false, one_mul] at this; linarith
        · cases hhd : μ.headD false
          · rw [termPebble2_of_false hhd] at h
            have := congrArg pointX h
            simp only [pointX_sidePoint, hns', sideSign_false, one_mul] at this
            linarith [Nat.cast_nonneg (α := ℝ) μ.length]
          · rw [termPebble2_of_true hhd] at h
            have := congrArg pointX h
            simp only [pointX_sidePoint, hns', sideSign_false, one_mul] at this
            linarith [Nat.cast_nonneg (α := ℝ) μ.length]
        · cases hb : μ.getD i false
          · rw [bitPebble_of_false hb] at h
            have := congrArg pointX h
            simp only [pointX_sidePoint, hns', sideSign_false, one_mul] at this
            linarith [Nat.cast_nonneg (α := ℝ) i]
          · rw [bitPebble_of_true hb] at h
            have := congrArg pointX h
            simp only [pointX_sidePoint, hns', sideSign_false, one_mul] at this
            linarith [Nat.cast_nonneg (α := ℝ) i]
    · intro hns
      exact mem_encodingPebbles_iff.mpr (Or.inl ⟨hns, rfl⟩)
  -- Verify `phaseAngle negSide (.sectorRay μ) = θ`.
  have hdec : decodeNat μ.tail = Δ := by
    rw [show μ = encodeBits n flag Δ from rfl, encodeBits_tail]
    exact decodeNat_encodeNat (sectorIndex_lt n P T)
  have htlen : μ.tail.length = n := by
    rw [show μ = encodeBits n flag Δ from rfl, encodeBits_tail, encodeNat_length]
  have hhead : μ.headD false = flag := encodeBits_headD n flag Δ
  have hθ_eq : phaseAngle negSide (.sectorRay μ) = θ := by
    rw [phaseAngle_sectorRay, hhead, hdec, htlen]
    by_cases hx : 0 ≤ pointX (T - P)
    · have hns : negSide = true := decide_eq_true hx
      rw [hns, show θ = targetRayAngle k P T from rfl, targetRayAngle_of_nonneg hx]
      rfl
    · push Not at hx
      have hns : negSide = false := decide_eq_false (not_le.mpr hx)
      rw [hns, show θ = targetRayAngle k P T from rfl, targetRayAngle_of_neg hx]
      rfl
  set d1 := inner ℝ (T - P) (unitDir θ)
  have hd1_pos : 0 < d1 := by linarith
  have hd1_dist : dist P F = d1 := by
    rw [dist_comm, dist_eq_norm, show F = targetFoot k P T from rfl, targetFoot_eq, perpFoot_sub,
      norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_of_pos hd1_pos]
  have hF_ray : IsRayHit P θ d1 F :=
    ⟨hd1_pos, by rw [show F = targetFoot k P T from rfl, targetFoot_eq, perpFoot_eq_add]⟩
  -- Sign of `cos θ` matches the half-plane of `T - P`.
  have hcos_side : sideSign negSide * Real.cos θ ≤ 0 := by
    by_cases hx : 0 ≤ pointX (T - P)
    · have hns : negSide = true := decide_eq_true hx
      have hfx := hxR hx
      rw [targetFoot_eq, perpFoot_sub, pointX_smul, pointX_unitDir] at hfx
      have hcos0 : 0 ≤ Real.cos θ := nonneg_of_mul_nonneg_right hfx hd1_pos
      rw [hns, sideSign_true]; linarith
    · push Not at hx
      have hns : negSide = false := decide_eq_false (not_le.mpr hx)
      have hfx := hxL hx
      rw [targetFoot_eq, perpFoot_sub, pointX_smul, pointX_unitDir] at hfx
      have hcos0 : Real.cos θ ≤ 0 := nonpos_of_mul_nonpos_right hfx hd1_pos
      rw [hns, sideSign_false]; linarith
  have hno_enc_on_ray : ∀ q ∈ encodingPebbles P negSide μ, ∀ t, ¬ IsRayHit P θ t q := by
    intro q hq t ⟨ht, hqeq⟩
    by_cases hqP : q = P
    · subst hqP
      have h0 : t • unitDir θ = 0 := by simpa using sub_eq_zero.mpr hqeq.symm
      rcases smul_eq_zero.mp h0 with rfl | hu
      · linarith
      · exact unitDir_ne_zero θ hu
    · have hx1 := encoding_x_bound hq hqP
      have hsub : q - P = t • unitDir θ := by rw [hqeq]; abel
      rw [hsub, pointX_smul, pointX_unitDir] at hx1
      have hle0 : sideSign negSide * (t * Real.cos θ) ≤ 0 := by
        rw [show sideSign negSide * (t * Real.cos θ) = t * (sideSign negSide * Real.cos θ) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hcos_side
      linarith
  by_cases hTF : T = F
  · have hhitT : IsFirstHit P T S P θ T d1 := by
      refine ⟨by simp, hTF ▸ hF_ray, ?_⟩
      intro q hq t ht
      rw [hS, mem_landmarks, Finset.mem_insert] at hq
      rcases hq with rfl | rfl | rfl | hqE
      · exfalso
        have h0 : t • unitDir θ = 0 := by simpa using sub_eq_zero.mpr ht.eq_add.symm
        rcases smul_eq_zero.mp h0 with rfl | hu
        · exact lt_irrefl 0 ht.pos
        · exact unitDir_ne_zero θ hu
      · exact le_of_eq (isRayHit_unique_dist (hTF ▸ hF_ray) ht)
      · exact le_of_eq (isRayHit_unique_dist hF_ray ht)
      · exact absurd ht (hno_enc_on_ray q hqE t)
    refine ⟨1, by norm_num, ?_⟩
    rw [Function.iterate_one, execStep_running_of_hit_treasure hb0 (b₀ := negSide)
      (by rw [multiPebbleAlg_nextAngle, hph, hθ_eq]) hhitT]
    rw [← hTF, dist_self, add_zero, ← hd1_dist, ← hTF]
  · -- `T ≠ F`: step 1 hits `F`, step 2 moves orthogonally from `F` to `T`.
    have hhitF : IsFirstHit P T S P θ F d1 := by
      refine ⟨by rw [hS]; simp, hF_ray, ?_⟩
      intro q hq t ht
      rw [hS, mem_landmarks, Finset.mem_insert] at hq
      rcases hq with rfl | rfl | rfl | hqE
      · exfalso
        have h0 : t • unitDir θ = 0 := by simpa using sub_eq_zero.mpr ht.eq_add.symm
        rcases smul_eq_zero.mp h0 with rfl | hu
        · exact lt_irrefl 0 ht.pos
        · exact unitDir_ne_zero θ hu
      · exfalso
        apply hTF
        have hsub : q - P = t • unitDir θ := by rw [ht.eq_add]; abel
        have hd1_eq : d1 = t := by
          unfold d1
          rw [hsub, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, norm_unitDir]
          ring
        rw [ht.eq_add, ← hd1_eq, show F = targetFoot k P q from rfl, targetFoot_eq]
        exact (perpFoot_eq_add P q θ).symm
      · exact le_of_eq (isRayHit_unique_dist hF_ray ht)
      · exact absurd ht (hno_enc_on_ray q hqE t)
    have hF_neT : F ≠ T := Ne.symm hTF
    have hF_memS : F ∈ S := by rw [hS]; simp
    have hstep1 : execStep multiPebbleAlg P T S (.running P c hist) =
        .running F (c + d1) (hist ++ [⟨false, true⟩]) :=
      execStep_running_of_hit_ne hb0 (b₀ := negSide) (bP := false) (bS := true)
        (by rw [multiPebbleAlg_nextAngle, hph, hθ_eq]) hhitF hF_neT
        (by simp [hFP]) (by simp [hF_memS])
    have hph2 : parseHist (hist ++ [⟨false, true⟩]) = .sectorPerp μ := by
      rw [parseHist_append_singleton, hph, stepPhase_sectorRay]
    set θp := phaseAngle negSide (.sectorPerp μ)
    set d2 := dist F T
    have hd2_pos : 0 < d2 := dist_pos.mpr hF_neT
    -- Prove `T = F + d2 • unitDir θp` in all 4 `(negSide, flag)` cases.
    have hT_ray : IsRayHit F θp d2 T := by
      refine ⟨hd2_pos, ?_⟩
      set α := polarAngle (T - P)
      have hsub_F := sub_perpFoot_eq_sin_smul hPT θ
      have hd2_eq : d2 = ‖T - P‖ * |Real.sin (α - θ)| := by
        rw [show d2 = dist (targetFoot k P T) T from rfl, targetFoot_eq]
        exact dist_perpFoot_treasure_eq hPT θ
      have hθle_pi2 : sectorAngle n ≤ Real.pi / 2 := sectorAngle_le_pi_div_two hn
      have hdiff_le : |α - θ| ≤ Real.pi / 2 := hangle.trans hθle_pi2
      have hθp_eq : θp =
          if negSide then (if flag then θ + Real.pi / 2 else θ - Real.pi / 2)
          else (if flag then θ - Real.pi / 2 else θ + Real.pi / 2) := by
        unfold θp
        rw [phaseAngle_sectorPerp, hhead, hdec, htlen]
        by_cases hx : 0 ≤ pointX (T - P)
        · have hns : negSide = true := decide_eq_true hx
          rw [hns, show θ = targetRayAngle k P T from rfl, targetRayAngle_of_nonneg hx]
          cases hfl : flag <;> simp [show useUpperRay P T = _ from hfl, n, Δ]
        · push Not at hx
          have hns : negSide = false := decide_eq_false (not_le.mpr hx)
          rw [hns, show θ = targetRayAngle k P T from rfl, targetRayAngle_of_neg hx]
          cases hfl : flag <;> simp [show useUpperRay P T = _ from hfl, n, Δ]
      have hT_sub_F : T - F = d2 • unitDir θp := by
        rw [show F = targetFoot k P T from rfl, targetFoot_eq, hsub_F, hd2_eq, hθp_eq]
        by_cases hx : 0 ≤ pointX (T - P)
        · have hns : negSide = true := decide_eq_true hx
          obtain ⟨hlo, hhi⟩ := sectorIndex_right_bounds n hx
          rw [hns]
          cases hfl : flag
          · simp only [↓reduceIte, Bool.false_eq_true]
            have hθr : θ = rightRayAngle n Δ := by
              rw [show θ = targetRayAngle k P T from rfl, targetRayAngle_of_nonneg hx,
                show useUpperRay P T = false from hfl]; rfl
            have hle0 : α - θ ≤ 0 := by rw [hθr]; linarith
            have hsin_nonpos : Real.sin (α - θ) ≤ 0 := by
              have h1 : 0 ≤ θ - α := by linarith
              have h2 : θ - α ≤ Real.pi := by
                have := (abs_le.mp hdiff_le).1; linarith [Real.pi_pos]
              have := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
              rw [show θ - α = -(α - θ) by ring, Real.sin_neg] at this
              linarith
            rw [abs_of_nonpos hsin_nonpos,
              show θ - Real.pi / 2 = (θ + Real.pi / 2) - Real.pi by ring, unitDir_sub_pi]
            simp only [smul_neg, mul_neg, neg_smul, neg_neg]
            rfl
          · simp only [↓reduceIte]
            have hθr : θ = rightRayAngle n (Δ + 1) := by
              rw [show θ = targetRayAngle k P T from rfl, targetRayAngle_of_nonneg hx,
                show useUpperRay P T = true from hfl]; rfl
            have hge0 : 0 ≤ α - θ := by rw [hθr]; linarith
            have hsin_nonneg : 0 ≤ Real.sin (α - θ) :=
              Real.sin_nonneg_of_nonneg_of_le_pi hge0
                (by linarith [(abs_le.mp hdiff_le).2, Real.pi_pos])
            rw [abs_of_nonneg hsin_nonneg]
        · push Not at hx
          have hns : negSide = false := decide_eq_false (not_le.mpr hx)
          obtain ⟨hlo, hhi⟩ := sectorIndex_left_bounds n hx
          rw [hns]
          cases hfl : flag
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hθl : θ = leftRayAngle n Δ := by
              rw [show θ = targetRayAngle k P T from rfl, targetRayAngle_of_neg hx,
                show useUpperRay P T = false from hfl]; rfl
            have hge0 : 0 ≤ α - θ := by rw [hθl]; linarith
            have hsin_nonneg : 0 ≤ Real.sin (α - θ) :=
              Real.sin_nonneg_of_nonneg_of_le_pi hge0
                (by linarith [(abs_le.mp hdiff_le).2, Real.pi_pos])
            rw [abs_of_nonneg hsin_nonneg]
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hθl : θ = leftRayAngle n (Δ + 1) := by
              rw [show θ = targetRayAngle k P T from rfl, targetRayAngle_of_neg hx,
                show useUpperRay P T = true from hfl]; rfl
            have hle0 : α - θ ≤ 0 := by rw [hθl]; linarith
            have hsin_nonpos : Real.sin (α - θ) ≤ 0 := by
              have h1 : 0 ≤ θ - α := by linarith
              have h2 : θ - α ≤ Real.pi := by
                have := (abs_le.mp hdiff_le).1; linarith [Real.pi_pos]
              have := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
              rw [show θ - α = -(α - θ) by ring, Real.sin_neg] at this
              linarith
            rw [abs_of_nonpos hsin_nonpos,
              show θ - Real.pi / 2 = (θ + Real.pi / 2) - Real.pi by ring, unitDir_sub_pi]
            simp only [smul_neg, mul_neg, neg_smul, neg_neg]
            rfl
      calc T = F + (T - F) := by abel
        _ = F + d2 • unitDir θp := by rw [hT_sub_F]
    -- Show `unitDir θp` is orthogonal to `unitDir θ`, so `P` is never hit, and convexity excludes
    -- all encoding pebbles on the open segment `(F, T)`.
    have horth : inner ℝ (unitDir θp) (unitDir θ) = 0 := by
      have hθp_eq : θp = θ + Real.pi / 2 ∨ θp = θ - Real.pi / 2 := by
        unfold θp
        rw [phaseAngle_sectorPerp, hhead, hdec, htlen]
        by_cases hx : 0 ≤ pointX (T - P)
        · have hns : negSide = true := decide_eq_true hx
          rw [hns, show θ = targetRayAngle k P T from rfl, targetRayAngle_of_nonneg hx]
          cases hfl : flag
          · exact Or.inr (by simp [show useUpperRay P T = false from hfl, n, Δ])
          · exact Or.inl (by simp [show useUpperRay P T = true from hfl, n, Δ])
        · push Not at hx
          have hns : negSide = false := decide_eq_false (not_le.mpr hx)
          rw [hns, show θ = targetRayAngle k P T from rfl, targetRayAngle_of_neg hx]
          cases hfl : flag
          · exact Or.inl (by simp [show useUpperRay P T = false from hfl, n, Δ])
          · exact Or.inr (by simp [show useUpperRay P T = true from hfl, n, Δ])
      rw [inner_unitDir_unitDir]
      rcases hθp_eq with h | h
      · rw [h, show θ + Real.pi / 2 - θ = Real.pi / 2 by ring, Real.cos_pi_div_two]
      · rw [h, show θ - Real.pi / 2 - θ = -(Real.pi / 2) by ring, Real.cos_neg,
          Real.cos_pi_div_two]
    have hhitT : IsFirstHit P T S F θp T d2 := by
      refine ⟨by simp, hT_ray, ?_⟩
      intro q hq t ⟨ht, hqeq⟩
      by_contra hlt
      push Not at hlt
      rw [hS, mem_landmarks, Finset.mem_insert] at hq
      rcases hq with rfl | rfl | rfl | hqE
      · have hinner_q : inner ℝ (q - q) (unitDir θ) = d1 := by
          have hsub : q - q = (F - q) + t • unitDir θp := by rw [hqeq]; abel
          rw [hsub, inner_add_left, inner_smul_left, conj_trivial, horth, mul_zero, add_zero,
            show F = targetFoot k q T from rfl, targetFoot_eq, perpFoot_sub, inner_smul_left,
            conj_trivial, real_inner_self_eq_norm_sq, norm_unitDir]
          ring
        simp only [sub_self, inner_zero_left] at hinner_q
        linarith
      · exact lt_irrefl t (by rw [isRayHit_unique_dist hT_ray ⟨ht, hqeq⟩] at hlt; exact hlt)
      · have h0 : t • unitDir θp = 0 := by simpa using sub_eq_zero.mpr hqeq.symm
        rcases smul_eq_zero.mp h0 with rfl | hu
        · linarith
        · exact unitDir_ne_zero θp hu
      · by_cases hqP : q = P
        · subst hqP
          have hinner_q : inner ℝ (q - q) (unitDir θ) = d1 := by
            have hsub : q - q = (F - q) + t • unitDir θp := by rw [hqeq]; abel
            rw [hsub, inner_add_left, inner_smul_left, conj_trivial, horth, mul_zero, add_zero,
              show F = targetFoot k q T from rfl, targetFoot_eq, perpFoot_sub, inner_smul_left,
              conj_trivial, real_inner_self_eq_norm_sq, norm_unitDir]
            ring
          simp only [sub_self, inner_zero_left] at hinner_q
          linarith
        · have hx1 := encoding_x_bound hqE hqP
          set lam := t / d2
          have hlam0 : 0 < lam := div_pos ht hd2_pos
          have hlam1 : lam < 1 := (div_lt_one hd2_pos).mpr hlt
          have hconv : q - P = (1 - lam) • (F - P) + lam • (T - P) := by
            have hT_sub_F : T - F = d2 • unitDir θp := by rw [hT_ray.eq_add]; abel
            have htd : t • unitDir θp = lam • (T - F) := by
              rw [hT_sub_F, smul_smul]
              have hne : d2 ≠ 0 := ne_of_gt hd2_pos
              rw [show lam * d2 = t by unfold lam; field_simp]
            have hq_sub : q - P = (F - P) + lam • (T - F) := by
              rw [hqeq, ← htd]; abel
            rw [hq_sub, show T - F = (T - P) - (F - P) by abel, smul_sub, sub_smul, one_smul]
            abel
          have hFx_side : sideSign negSide * pointX (F - P) ≤ 0 := by
            by_cases hx : 0 ≤ pointX (T - P)
            · have hns : negSide = true := decide_eq_true hx
              rw [hns, sideSign_true]; linarith [hxR hx]
            · push Not at hx
              have hns : negSide = false := decide_eq_false (not_le.mpr hx)
              rw [hns, sideSign_false]; linarith [hxL hx]
          have hTx_side : sideSign negSide * pointX (T - P) ≤ 0 := by
            by_cases hx : 0 ≤ pointX (T - P)
            · have hns : negSide = true := decide_eq_true hx
              rw [hns, sideSign_true]; linarith
            · push Not at hx
              have hns : negSide = false := decide_eq_false (not_le.mpr hx)
              rw [hns, sideSign_false]; linarith
          have hqx_side : sideSign negSide * pointX (q - P) ≤ 0 := by
            rw [hconv, pointX_add, pointX_smul, pointX_smul]
            have h1 : sideSign negSide * ((1 - lam) * pointX (F - P) + lam * pointX (T - P)) =
                (1 - lam) * (sideSign negSide * pointX (F - P)) +
                  lam * (sideSign negSide * pointX (T - P)) := by ring
            rw [h1]
            have ha : (1 - lam) * (sideSign negSide * pointX (F - P)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) hFx_side
            have hb : lam * (sideSign negSide * pointX (T - P)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam0) hTx_side
            linarith
          linarith
    have hstep2 : execStep multiPebbleAlg P T S
        (.running F (c + d1) (hist ++ [⟨false, true⟩])) = .found (c + d1 + d2) :=
      execStep_running_of_hit_treasure hb0 (b₀ := negSide)
        (by rw [multiPebbleAlg_nextAngle, hph2]) hhitT
    refine ⟨2, le_rfl, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_one, hstep1, hstep2, hd1_dist]

/-- **Lemma 7 (`NotBox-sector`, `main.tex:819-826`, repaired for `k ≥ 10`)**: For every `k ≥ 10`
and `T ∉ unitBox P`, the sector traversal cost satisfies
`dist P (targetFoot k P T) + dist (targetFoot k P T) T ≤ dist P T * (sin θ' + cos θ')`, where
`θ' = π / 2^(k - 8)`. -/
theorem notBox_sector_cost_bound {k : ℕ} (hk : 10 ≤ k) {P T : Plane} (hB : T ∉ unitBox P) :
    dist P (targetFoot k P T) + dist (targetFoot k P T) T ≤
      dist P T * (Real.sin (sectorAngle (k - 8)) + Real.cos (sectorAngle (k - 8))) := by
  have hPT : T ≠ P := by
    intro h; rw [h] at hB; exact hB (mem_unitBox.mpr ⟨by simp, by simp⟩)
  obtain ⟨_, hangle, _, _⟩ := targetFoot_geometry (k := k) (by omega) hB
  have hθ4 : sectorAngle (k - 8) ≤ Real.pi / 4 := sectorAngle_le_pi_div_four (by omega)
  set γ := |polarAngle (T - P) - targetRayAngle k P T|
  have hγ0 : 0 ≤ γ := abs_nonneg _
  have hγ4 : γ ≤ Real.pi / 4 := hangle.trans hθ4
  have hcos_eq : |Real.cos (polarAngle (T - P) - targetRayAngle k P T)| = Real.cos γ := by
    rw [← Real.cos_abs, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)]
  have hsin_eq : |Real.sin (polarAngle (T - P) - targetRayAngle k P T)| = Real.sin γ := by
    have h1 : |Real.sin (polarAngle (T - P) - targetRayAngle k P T)| = |Real.sin γ| := by
      rcases le_or_gt 0 (polarAngle (T - P) - targetRayAngle k P T) with h | h
      · simp [γ, abs_of_nonneg h]
      · rw [show γ = -(polarAngle (T - P) - targetRayAngle k P T) by
          simp only [γ, abs_of_neg h], Real.sin_neg, abs_neg]
    rw [h1, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hγ0 (by linarith [Real.pi_pos]))]
  rw [targetFoot_eq, dist_perpFoot_eq hPT, dist_perpFoot_treasure_eq hPT, hcos_eq, hsin_eq]
  have htrig := sin_add_cos_le_of_le_pi_div_four hγ0 hangle hθ4
  have hnorm_eq : ‖T - P‖ = dist P T := by rw [dist_comm, dist_eq_norm]
  rw [hnorm_eq]
  calc dist P T * Real.cos γ + dist P T * Real.sin γ
      = dist P T * (Real.sin γ + Real.cos γ) := by ring
    _ ≤ dist P T * (Real.sin (sectorAngle (k - 8)) + Real.cos (sectorAngle (k - 8))) :=
        mul_le_mul_of_nonneg_left htrig dist_nonneg

/-- Sharp sector cost bound for `k = 9` (`θ' = π / 2`): at most `√2 * dist P T`. -/
theorem notBox_sector_cost_bound_k9 {P T : Plane} (hB : T ∉ unitBox P) :
    dist P (targetFoot 9 P T) + dist (targetFoot 9 P T) T ≤ Real.sqrt 2 * dist P T := by
  have hPT : T ≠ P := by
    intro h; rw [h] at hB; exact hB (mem_unitBox.mpr ⟨by simp, by simp⟩)
  obtain ⟨_, hangle, _, _⟩ := targetFoot_geometry (k := 9) le_rfl hB
  have hθ2 : sectorAngle 1 = Real.pi / 2 := sectorAngle_one
  set γ := |polarAngle (T - P) - targetRayAngle 9 P T|
  have hγ0 : 0 ≤ γ := abs_nonneg _
  have hγ2 : γ ≤ Real.pi / 2 := by simpa [hθ2] using hangle
  have hcos_eq : |Real.cos (polarAngle (T - P) - targetRayAngle 9 P T)| = Real.cos γ := by
    rw [← Real.cos_abs, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], hγ2⟩)]
  have hsin_eq : |Real.sin (polarAngle (T - P) - targetRayAngle 9 P T)| = Real.sin γ := by
    have h1 : |Real.sin (polarAngle (T - P) - targetRayAngle 9 P T)| = |Real.sin γ| := by
      rcases le_or_gt 0 (polarAngle (T - P) - targetRayAngle 9 P T) with h | h
      · simp [γ, abs_of_nonneg h]
      · rw [show γ = -(polarAngle (T - P) - targetRayAngle 9 P T) by
          simp only [γ, abs_of_neg h], Real.sin_neg, abs_neg]
    rw [h1, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hγ0 (by linarith [Real.pi_pos]))]
  rw [targetFoot_eq, dist_perpFoot_eq hPT, dist_perpFoot_treasure_eq hPT, hcos_eq, hsin_eq]
  have hnorm_eq : ‖T - P‖ = dist P T := by rw [dist_comm, dist_eq_norm]
  rw [hnorm_eq]
  calc dist P T * Real.cos γ + dist P T * Real.sin γ
      = dist P T * (Real.sin γ + Real.cos γ) := by ring
    _ ≤ dist P T * Real.sqrt 2 := mul_le_mul_of_nonneg_left (sin_add_cos_le_sqrt_two γ) dist_nonneg
    _ = Real.sqrt 2 * dist P T := by ring

/-! ### Theorem 3 (`main.tex:846-848`) and `k = 9` Counterexample -/

/-- **Theorem 3** (`main.tex:846-848`, repaired to `k ≥ 10`): Given `k ≥ 10` pebbles placed by
`multiPebbleOracle k` (which satisfies `ValidOracle k`), the uniform deterministic algorithm
`multiPebbleAlg` starting from any `P` finds every treasure `T` with total cost at most
`2 * k^2 + dist P T * (sin θ' + cos θ')`, where `θ' = π / 2^(k - 8)`. -/
theorem multiPebble_treasure_hunt {k : ℕ} (hk : 10 ≤ k) (P T : Plane) :
    ∃ c : ℝ, FindsTreasureAtCost multiPebbleAlg P T (multiPebbleOracle k P T) c ∧
      c ≤ 2 * (k : ℝ) ^ 2 +
        dist P T * (Real.sin (sectorAngle (k - 8)) + Real.cos (sectorAngle (k - 8))) := by
  by_cases hB : T ∈ unitBox P
  · rw [multiPebbleOracle_of_mem_unitBox hB]
    obtain ⟨c, hfinds, hlt14⟩ := box_cost_lt_fourteen hB
    have hk10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hθpos : 0 < sectorAngle (k - 8) := sectorAngle_pos _
    have hθ4 : sectorAngle (k - 8) ≤ Real.pi / 4 := sectorAngle_le_pi_div_four (by omega)
    have htrig_nn : 0 ≤ Real.sin (sectorAngle (k - 8)) + Real.cos (sectorAngle (k - 8)) := by
      have h1 : 0 ≤ Real.sin (sectorAngle (k - 8)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθpos) (by linarith [Real.pi_pos])
      have h2 : 0 ≤ Real.cos (sectorAngle (k - 8)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      linarith
    have hprod_nn :
        0 ≤ dist P T * (Real.sin (sectorAngle (k - 8)) + Real.cos (sectorAngle (k - 8))) :=
      mul_nonneg dist_nonneg htrig_nn
    exact ⟨c, hfinds, by nlinarith⟩
  · obtain ⟨s1, c1, hist1, hph1, hrun1, _, hc1⟩ := notBox_binary_decode (k := k) (by omega) hB
    obtain ⟨s2, _, hrun2⟩ := notBox_sector_travel (k := k) (by omega) hB hph1
    have hsec := notBox_sector_cost_bound hk hB
    refine ⟨c1 + dist P (targetFoot k P T) + dist (targetFoot k P T) T,
      findsTreasureAtCost_iff.mpr ⟨s1 + s2, by rw [execN_add, hrun1, hrun2]⟩, ?_⟩
    linarith

/-- Sharp Theorem-3 companion for `k = 9`: using `multiPebbleOracle 9`, `multiPebbleAlg` finds
every treasure `T` with total cost at most `2 * 9^2 + √2 * dist P T`. -/
theorem multiPebble_treasure_hunt_k9 (P T : Plane) :
    ∃ c : ℝ, FindsTreasureAtCost multiPebbleAlg P T (multiPebbleOracle 9 P T) c ∧
      c ≤ 2 * (9 : ℝ) ^ 2 + Real.sqrt 2 * dist P T := by
  by_cases hB : T ∈ unitBox P
  · rw [multiPebbleOracle_of_mem_unitBox hB]
    obtain ⟨c, hfinds, hlt14⟩ := box_cost_lt_fourteen hB
    have hprod_nn : 0 ≤ Real.sqrt 2 * dist P T := mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg
    exact ⟨c, hfinds, by nlinarith⟩
  · obtain ⟨s1, c1, hist1, hph1, hrun1, _, hc1⟩ := notBox_binary_decode (k := 9) le_rfl hB
    obtain ⟨s2, _, hrun2⟩ := notBox_sector_travel (k := 9) le_rfl hB hph1
    have hsec := notBox_sector_cost_bound_k9 hB
    refine ⟨c1 + dist P (targetFoot 9 P T) + dist (targetFoot 9 P T) T,
      findsTreasureAtCost_iff.mpr ⟨s1 + s2, by rw [execN_add, hrun1, hrun2]⟩, ?_⟩
    norm_num at hc1 ⊢
    linarith

/-- **Formalization-note counterexample (Discrepancy 4, Theorem 3 at `k = 9`)**:
At `k = 9`, `sin (π / 2) + cos (π / 2) = 1`, so there is no constant `C : ℝ` such that the cost of
`multiPebbleAlg` on `multiPebbleOracle 9` is bounded by
`C * 9^2 + dist P T * (sin (sectorAngle 1) + cos (sectorAngle 1))` for all `T`. -/
theorem theorem3_k9_asymptotic_counterexample (P : Plane) :
    ¬ ∃ C : ℝ, ∀ T : Plane, ∀ c : ℝ,
      FindsTreasureAtCost multiPebbleAlg P T (multiPebbleOracle 9 P T) c →
        c ≤ C * (9 : ℝ) ^ 2 +
          dist P T * (Real.sin (sectorAngle 1) + Real.cos (sectorAngle 1)) := by
  rintro ⟨C, hC⟩
  have hsq2_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hgap : 0 < Real.sqrt 2 - 1 := by linarith
  set r : ℝ := max 2 ((max C 0 * 81 + 1) / (Real.sqrt 2 - 1))
  have hr1 : 1 < r := by
    have : (2 : ℝ) ≤ r := le_max_left _ _
    linarith
  have hr_ge : (max C 0 * 81 + 1) / (Real.sqrt 2 - 1) ≤ r := le_max_right _ _
  obtain ⟨hnotB, hcost_eq, _⟩ := sector_cost_k9_counterexample P hr1
  set T := P + mkPoint r r
  obtain ⟨s1, c1, hist1, hph1, hrun1, hc1_nn, _⟩ := notBox_binary_decode (k := 9) le_rfl hnotB
  obtain ⟨s2, _, hrun2⟩ := notBox_sector_travel (k := 9) le_rfl hnotB hph1
  set c := c1 + dist P (targetFoot 9 P T) + dist (targetFoot 9 P T) T
  have hfinds : FindsTreasureAtCost multiPebbleAlg P T (multiPebbleOracle 9 P T) c :=
    findsTreasureAtCost_iff.mpr ⟨s1 + s2, by rw [execN_add, hrun1, hrun2]⟩
  have hle := hC T c hfinds
  have htrig : Real.sin (sectorAngle 1) + Real.cos (sectorAngle 1) = 1 := by
    rw [sectorAngle_one]; simp
  rw [htrig, mul_one] at hle
  have hdist_ge_r : r ≤ dist P T := by
    have hr0 : 0 < r := by linarith
    have h1 := abs_pointX_sub_le_dist T P
    rw [dist_comm] at h1
    simp only [T, pointX_add, pointX_mkPoint, add_sub_cancel_left, abs_of_pos hr0] at h1
    exact h1
  have hmul_gap : max C 0 * 81 + 1 ≤ (Real.sqrt 2 - 1) * dist P T := by
    have h1 : max C 0 * 81 + 1 ≤ (Real.sqrt 2 - 1) * r := by
      have := mul_le_mul_of_nonneg_left hr_ge (le_of_lt hgap)
      rwa [mul_div_cancel₀ _ (ne_of_gt hgap)] at this
    nlinarith
  have hC_le : C * (9 : ℝ) ^ 2 ≤ max C 0 * 81 := by
    nlinarith [le_max_left C 0]
  have hc_ge : Real.sqrt 2 * dist P T ≤ c := by
    unfold c; linarith
  linarith

/-! ### Remark 1 (`main.tex:850-852`): Asymptotic Optimality as `D, k → ∞` with `k = o(√D)` -/

/-- **Remark 1 (`main.tex:850-852`, general sequence form)**: For any constant `C : ℝ` and any
sequences `k : ℕ → ℕ` and `D : ℕ → ℝ` with `k n → ∞`, `D n → ∞`, and `k n / √(D n) → 0`, the ratio
`(C * (k n)^2 + D n * (sin θ'_n + cos θ'_n)) / D n` converges to `1`. -/
theorem remark_ratio_tendsto_one (C : ℝ) (k : ℕ → ℕ) (D : ℕ → ℝ)
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hD : Filter.Tendsto D Filter.atTop Filter.atTop)
    (ho : Filter.Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt (D n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n ↦ (C * (k n : ℝ) ^ 2 +
        D n * (Real.sin (sectorAngle (k n - 8)) + Real.cos (sectorAngle (k n - 8)))) / D n)
      Filter.atTop (nhds 1) := by
  have hD_pos : ∀ᶠ n in Filter.atTop, 0 < D n :=
    hD.eventually (Filter.eventually_gt_atTop 0)
  have hterm1 : Filter.Tendsto (fun n ↦ C * ((k n : ℝ) ^ 2 / D n)) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto
        (fun n ↦ ((k n : ℝ) / Real.sqrt (D n)) ^ 2) Filter.atTop (nhds 0) := by
      simpa using ho.pow 2
    have hsq' : Filter.Tendsto (fun n ↦ (k n : ℝ) ^ 2 / D n) Filter.atTop (nhds 0) := by
      refine hsq.congr' ?_
      filter_upwards [hD_pos] with n hn
      rw [div_pow, Real.sq_sqrt (le_of_lt hn)]
    simpa using hsq'.const_mul C
  have hθ_zero : Filter.Tendsto (fun n ↦ sectorAngle (k n - 8)) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun n ↦ k n - 8) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop] at hk ⊢
      intro b
      obtain ⟨N, hN⟩ := hk (b + 8)
      exact ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
    have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcomp : Filter.Tendsto
        (fun n ↦ Real.pi * (1 / 2 : ℝ) ^ (k n - 8)) Filter.atTop (nhds 0) := by
      simpa using (hpow.comp hsub).const_mul Real.pi
    refine hcomp.congr (fun n ↦ ?_)
    have h2ne : (2 : ℝ) ^ (k n - 8) ≠ 0 := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, eq_comm, eq_div_iff h2ne, mul_comm,
      two_pow_mul_sectorAngle]
  have hsin : Filter.Tendsto (fun n ↦ Real.sin (sectorAngle (k n - 8))) Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sin.tendsto 0).comp hθ_zero
    rw [Real.sin_zero] at h
    exact h
  have hcos : Filter.Tendsto (fun n ↦ Real.cos (sectorAngle (k n - 8))) Filter.atTop (nhds 1) := by
    have h := (Real.continuous_cos.tendsto 0).comp hθ_zero
    rw [Real.cos_zero] at h
    exact h
  have hsum : Filter.Tendsto
      (fun n ↦ C * ((k n : ℝ) ^ 2 / D n) +
        (Real.sin (sectorAngle (k n - 8)) + Real.cos (sectorAngle (k n - 8))))
      Filter.atTop (nhds 1) := by
    simpa using hterm1.add (hsin.add hcos)
  refine hsum.congr' ?_
  filter_upwards [hD_pos] with n hn
  have hne : D n ≠ 0 := ne_of_gt hn
  field_simp

/-- **Remark 1 (`main.tex:850-852`, explicit `k = ⌊D^(1/3)⌋` specialization)**: Setting
`k(n) = ⌊(n : ℝ)^(1/3)⌋₊` with `D(n) = n`, the normalized Theorem-3 cost ratio converges to `1`. -/
theorem remark_cube_root_tendsto_one (C : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        let D : ℝ := n
        let k : ℕ := Nat.floor (D ^ (1 / 3 : ℝ))
        (C * (k : ℝ) ^ 2 +
          D * (Real.sin (sectorAngle (k - 8)) + Real.cos (sectorAngle (k - 8)))) / D)
      Filter.atTop (nhds 1) := by
  refine remark_ratio_tendsto_one C (fun n ↦ Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ))) (fun n ↦ (n : ℝ))
    ?_ tendsto_natCast_atTop_atTop ?_
  · rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨(b + 1) ^ 3, fun n hn ↦ ?_⟩
    have hcast : ((b + 1 : ℕ) : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) := by
      have : ((b + 1) ^ 3 : ℕ) ≤ n := hn
      have h1 : (((b + 1) ^ 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      simpa [Real.rpow_natCast] using h1
    have hpow : ((b + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have hb0 : (0 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 := Real.rpow_le_rpow (by positivity) hcast (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul hb0] at h1
      simpa [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num] using h1
    have hfl : b + 1 ≤ Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ)) := Nat.le_floor hpow
    omega
  · have hpow_zero : Filter.Tendsto
        (fun n : ℕ ↦ ((n : ℝ) ^ (-(1 / 6 : ℝ)))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' ?_ ?_ hpow_zero
    · filter_upwards with n
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hfl : (Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        Nat.floor_le (by positivity)
      have hdiv : (Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ)) : ℝ) / Real.sqrt (n : ℝ) ≤
          (n : ℝ) ^ (1 / 3 : ℝ) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right hfl (Real.sqrt_nonneg _)
      have heq : (n : ℝ) ^ (1 / 3 : ℝ) / Real.sqrt (n : ℝ) = (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
        norm_num
      linarith

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate joint witness for **Theorem 2**: at `P = (1, 2)` and `T = (5, -1)`
(`dist P T = 5`), `twoPebbleOracle` is valid (`≤ 2` pebbles, `1`-separated) and `twoPebbleAlg`
finds `T` at cost `≤ (√2 + 3) * 5 + (√2 + 2)`. -/
theorem witness_twoPebble_nontrivial :
    let P := mkPoint 1 2
    let T := mkPoint 5 (-1)
    dist P T = 5 ∧ (twoPebbleOracle P T).card ≤ 2 ∧ IsSeparated (twoPebbleOracle P T) ∧
      ∃ c : ℝ, FindsTreasureAtCost twoPebbleAlg P T (twoPebbleOracle P T) c ∧
        c ≤ (Real.sqrt 2 + 3) * 5 + (Real.sqrt 2 + 2) := by
  dsimp only
  set P := mkPoint 1 2
  set T := mkPoint 5 (-1)
  have hdist : dist P T = 5 := by
    rw [dist_eq_sqrt]
    simp only [P, T, pointX_mkPoint, pointY_mkPoint]
    rw [show (1 - 5 : ℝ) ^ 2 + (2 - -1) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨hcard, hsep⟩ := validOracle_iff.mp twoPebbleOracle_valid P T
  obtain ⟨c, hfinds, hle⟩ := twoPebble_finds_treasure_bound P T
  rw [hdist] at hle
  exact ⟨hdist, hcard, hsep, c, hfinds, hle⟩

/-- Non-degenerate joint witness for **Theorem 3** matching **Example 1** (`main.tex:675-681`):
with `k = 11` pebbles (`2^3 = 8` sectors), `P = 0`, and `T = (4, -2)` (lying outside `unitBox 0`
in sector `5`), `multiPebbleOracle 11` is valid (`≤ 11` pebbles, `1`-separated) and
`multiPebbleAlg` finds `T` at cost at most
`2 * 11^2 + dist 0 T * (sin (π / 8) + cos (π / 8))`. -/
theorem witness_multiPebble_example1 :
    let P := (0 : Plane)
    let T := mkPoint 4 (-2)
    T ∉ unitBox P ∧ (multiPebbleOracle 11 P T).card ≤ 11 ∧
      IsSeparated (multiPebbleOracle 11 P T) ∧
      ∃ c : ℝ, FindsTreasureAtCost multiPebbleAlg P T (multiPebbleOracle 11 P T) c ∧
        c ≤ 2 * (11 : ℝ) ^ 2 +
          dist P T * (Real.sin (sectorAngle 3) + Real.cos (sectorAngle 3)) := by
  dsimp only
  set P := (0 : Plane)
  set T := mkPoint 4 (-2)
  have hnotB : T ∉ unitBox P := by
    intro h
    have hx := (mem_unitBox.mp h).1
    simp only [P, T, sub_zero, pointX_mkPoint] at hx
    norm_num at hx
  obtain ⟨hcard, hsep⟩ := validOracle_iff.mp (multiPebbleOracle_valid (k := 11) (by norm_num)) P T
  obtain ⟨c, hfinds, hle⟩ := multiPebble_treasure_hunt (k := 11) (by norm_num) P T
  exact ⟨hnotB, hcard, hsep, c, hfinds, hle⟩

end Papers.arxiv_2305_06067

end
