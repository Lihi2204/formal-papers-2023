module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Kızıldere Mutlu, Maohua Le, Gökhan
   Soydan, "An elementary approach to the generalized Ramanujan-Nagell equation",
   arXiv:2301.05431, https://arxiv.org/abs/2301.05431. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_05431/README.md.
-/

public import Papers.arxiv_2301_05431.PolyBounds

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eight Polynomial Diophantine Equations (Lemma 2.3) for `arXiv:2301.05431`

This module formalizes Lemma 2.3 (, –) of the
paper, proving that each of the eight polynomial equations $X^2 = F(Y)$ has no positive integer
solutions $(X, Y)$, together with the exact `lem22Bound` values and Case-1 threshold repairs for
items `(i)`, `(iv)`, `(v)`, and `(vii)`.

## Main declarations

- `Papers.arxiv_2301_05431.eq2_15_no_sol`–`Papers.arxiv_2301_05431.eq2_22_no_sol`:
  nonexistence of positive integer solutions for –.
- `Papers.arxiv_2301_05431.lemma2_3`: bundled conjunction of all eight equations.
- `Papers.arxiv_2301_05431.eq2_15_lem22Bound`–`Papers.arxiv_2301_05431.eq2_22_lem22Bound`:
  exact `lem22Bound` values `(16, 6, 27041, 43, 6, 39, 168, 40)` for all eight equations.
- `Papers.arxiv_2301_05431.eq2_16_twoG_sub_R_threshold`,
  `Papers.arxiv_2301_05431.eq2_19_twoG_sub_R_threshold`,
  `Papers.arxiv_2301_05431.eq2_20_twoG_sub_R_threshold`,
  `Papers.arxiv_2301_05431.eq2_22_twoG_sub_R_threshold`: exact `polyPosThreshold (2 * G - R)`
  values `(6, 6, 39, 40)` and corresponding `*_ne_one` counterexamples against `m(2G - R) = 1`.

## Source correspondence

- `main.tex` lines 207–254 (,
  –).

## Formalization Notes

- In `main.tex:239,245,247,251`, items `(i)`, `(iv)`, `(v)`, and `(vii)` report `m(2G - R) = 1`,
  whereas `(2G - R)(2) < 0` in all four cases (`-13`, `-57`, `-493`, `-13977`) and the exact
  thresholds are `6, 6, 39, 40`. All eight equations remain insoluble in positive integers.
-/

public section

namespace Papers.arxiv_2301_05431

open Polynomial

section Helpers

private def powMod (a : ℤ) : ℕ → ℤ → ℤ
  | 0, m => 1 % m
  | n + 1, m => (a * powMod a n m) % m

private lemma powMod_eq (a : ℤ) (n : ℕ) (m : ℤ) : powMod a n m = a ^ n % m := by
  induction n with
  | zero => simp [powMod]
  | succ n ih => simp [powMod, ih, pow_succ', Int.mul_emod]

private lemma emod_pow_int (x : ℤ) (n : ℕ) (m : ℤ) : (x % m) ^ n % m = x ^ n % m := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ', Int.mul_emod, ih]

private def evalDiffMod (a d b m Y : ℕ) : ℤ :=
  let y : ℤ := (Y : ℤ) % (m : ℤ)
  let t : ℤ := (2 * powMod y d (m : ℤ) - 1) % (m : ℤ)
  (powMod y a (m : ℤ) - powMod t b (m : ℤ)) % (m : ℤ)

private lemma evalDiffMod_eq (a d b m Y : ℕ) :
    evalDiffMod a d b m Y = ((Y : ℤ) ^ a - (2 * (Y : ℤ) ^ d - 1) ^ b) % (m : ℤ) := by
  dsimp only [evalDiffMod]
  rw [powMod_eq, powMod_eq, powMod_eq, emod_pow_int (Y : ℤ) d (m : ℤ),
    emod_pow_int (Y : ℤ) a (m : ℤ)]
  have hinner : (2 * ((Y : ℤ) ^ d % (m : ℤ)) - 1) % (m : ℤ) =
      (2 * (Y : ℤ) ^ d - 1) % (m : ℤ) := by
    rw [Int.sub_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.sub_emod]
  rw [hinner, emod_pow_int, Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]

private def hasQR (m : ℕ) (r : ℤ) : Bool :=
  (List.range m).any fun k ↦ ((k : ℤ) ^ 2 - r) % (m : ℤ) == 0

private lemma hasQR_of_sq {m : ℕ} (hm : 0 < m) {X v : ℤ} (h : X ^ 2 = v) :
    hasQR m (v % (m : ℤ)) = true := by
  dsimp only [hasQR]
  rw [List.any_eq_true]
  have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hnonneg : 0 ≤ X % (m : ℤ) := Int.emod_nonneg X (ne_of_gt hm_pos)
  have hlt : X % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos X hm_pos
  refine ⟨(X % (m : ℤ)).toNat, List.mem_range.mpr ?_, ?_⟩
  · exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hnonneg]; exact hlt)
  · rw [Int.toNat_of_nonneg hnonneg, beq_iff_eq]
    rw [Int.sub_emod, emod_pow_int, h, Int.emod_emod, ← Int.sub_emod, sub_self, Int.zero_emod]

private def checkRangeFuel (a d b : ℕ) (mods : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len =>
      if len = 0 then true
      else !mods.all fun m ↦ hasQR m (evalDiffMod a d b m lo)
  | fuel + 1, lo, len =>
      if len ≤ 1 then
        if len = 0 then true
        else !mods.all fun m ↦ hasQR m (evalDiffMod a d b m lo)
      else
        let half := len / 2
        checkRangeFuel a d b mods fuel lo half &&
          checkRangeFuel a d b mods fuel (lo + half) (len - half)

private lemma exists_false_of_not_all {a d b Y : ℕ} {mods : List ℕ}
    (h : (!mods.all fun m ↦ hasQR m (evalDiffMod a d b m Y)) = true) :
    ∃ m ∈ mods, hasQR m (evalDiffMod a d b m Y) = false := by
  have hfalse : (mods.all fun m ↦ hasQR m (evalDiffMod a d b m Y)) = false := by
    cases hq : mods.all fun m ↦ hasQR m (evalDiffMod a d b m Y)
    · rfl
    · rw [hq] at h; cases h
  by_contra hnone
  have hall : ∀ m ∈ mods, hasQR m (evalDiffMod a d b m Y) = true := by
    intro m hm
    cases hq : hasQR m (evalDiffMod a d b m Y)
    · exact absurd ⟨m, hm, hq⟩ hnone
    · rfl
  rw [List.all_eq_true.mpr hall] at hfalse
  cases hfalse

private lemma checkRangeFuel_spec (a d b : ℕ) (mods : List ℕ) :
    ∀ (fuel lo len Y : ℕ), len ≤ 2 ^ fuel → checkRangeFuel a d b mods fuel lo len = true →
      lo ≤ Y → Y < lo + len →
        ∃ m ∈ mods, hasQR m (evalDiffMod a d b m Y) = false
  | 0, lo, len, Y, hlen, hchk, hlo, hhi => by
      have hlen1 : len = 1 := by simp at hlen; omega
      subst hlen1
      have hY : Y = lo := by omega
      subst hY
      simpa [checkRangeFuel] using exists_false_of_not_all (by simpa [checkRangeFuel] using hchk)
  | fuel + 1, lo, len, Y, hlen, hchk, hlo, hhi => by
      unfold checkRangeFuel at hchk
      split_ifs at hchk with hle h0
      · omega
      · have hY : Y = lo := by omega
        subst hY
        exact exists_false_of_not_all hchk
      · rw [Bool.and_eq_true] at hchk
        set half := len / 2
        have hpow : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ _ _
        have hhalf_le : half ≤ 2 ^ fuel := by omega
        have hrem_le : len - half ≤ 2 ^ fuel := by omega
        by_cases hleft : Y < lo + half
        · exact checkRangeFuel_spec a d b mods fuel lo half Y hhalf_le hchk.1 hlo hleft
        · exact checkRangeFuel_spec a d b mods fuel (lo + half) (len - half) Y hrem_le hchk.2
            (by omega) (by omega)

private lemma no_sol_of_sieve {a d b lo hi fuel : ℕ} {mods : List ℕ}
    (hmods : ∀ m ∈ mods, 0 < m)
    (hlen : hi - lo ≤ 2 ^ fuel)
    (hsieve : checkRangeFuel a d b mods fuel lo (hi - lo) = true)
    {X Y : ℕ} (hlo : lo ≤ Y) (hhi : Y < hi)
    (hXY : (X : ℤ) ^ 2 = (Y : ℤ) ^ a - (2 * (Y : ℤ) ^ d - 1) ^ b) : False := by
  obtain ⟨m, hm_mem, hm_false⟩ :=
    checkRangeFuel_spec a d b mods fuel lo (hi - lo) Y hlen hsieve hlo (by omega)
  have hm_qr := hasQR_of_sq (hmods m hm_mem) hXY
  rw [← evalDiffMod_eq a d b m Y, hm_false] at hm_qr
  exact Bool.false_ne_true hm_qr

private lemma not_sq_between {F A X : ℤ} (h1 : A ^ 2 < F) (h2 : F < (A + 1) ^ 2)
    (hX : X ^ 2 = F) : False := by
  have hA1 : A ^ 2 < X ^ 2 := hX.symm ▸ h1
  have hA2 : X ^ 2 < (A + 1) ^ 2 := hX.symm ▸ h2
  rcases le_or_gt 0 A with hA | hA
  · have hlt1 : A < |X| := by
      by_contra hle
      have hle' : |X| ≤ A := not_lt.mp hle
      have hsq : |X| ^ 2 ≤ A ^ 2 := by nlinarith [abs_nonneg X]
      rw [sq_abs] at hsq
      omega
    have hlt2 : |X| < A + 1 := by
      by_contra hle
      have hle' : A + 1 ≤ |X| := not_lt.mp hle
      have hsq : (A + 1) ^ 2 ≤ |X| ^ 2 := by nlinarith [abs_nonneg X]
      rw [sq_abs] at hsq
      omega
    omega
  · have hneg : (A + 1) ^ 2 < A ^ 2 := by nlinarith
    linarith

private def f17Val (Y : ℤ) : ℤ :=
  Y ^ 6 - 32 * Y ^ 5 + 80 * Y ^ 4 - 80 * Y ^ 3 + 40 * Y ^ 2 - 10 * Y + 1

private def g17Val (Y : ℤ) : ℤ :=
  Y ^ 3 - 16 * Y ^ 2 - 88 * Y - 1448

private def l1Coeff17 (a s : ℤ) : ℤ :=
  2 * (3 * a ^ 2 * s - 32 * a * s - 54040 * a - 88 * s - 127429)

private def l2Coeff17 (a s : ℤ) : ℤ :=
  2 * (3 * a * s - 16 * s - 27020)

private def u1Coeff17 (b s : ℤ) : ℤ :=
  2 * (3 * b ^ 2 * s - 3 * b ^ 2 - 32 * b * s - 54008 * b - 88 * s - 127341)

private def u2Coeff17 (b s : ℤ) : ℤ :=
  -2 * (3 * b * s - 3 * b - 16 * s - 27004)

private lemma eq2_17_L_expand (a s u : ℤ) :
    f17Val (a + u) - (g17Val (a + u) - s) ^ 2 =
      (f17Val a - (g17Val a - s) ^ 2) + l1Coeff17 a s * u + l2Coeff17 a s * u ^ 2 +
        (2 * s) * u ^ 3 := by
  dsimp only [f17Val, g17Val, l1Coeff17, l2Coeff17]
  ring

private lemma eq2_17_U_expand (b s v : ℤ) :
    (g17Val (b - v) - (s - 1)) ^ 2 - f17Val (b - v) =
      ((g17Val b - (s - 1)) ^ 2 - f17Val b) + u1Coeff17 b s * v + u2Coeff17 b s * v ^ 2 +
        (2 * (s - 1)) * v ^ 3 := by
  dsimp only [f17Val, g17Val, u1Coeff17, u2Coeff17]
  ring

private def interval17Ok (p : ℤ × ℤ × ℤ) : Bool :=
  let a := p.1
  let b := p.2.1
  let s := p.2.2
  decide (a ≤ b) &&
  decide (0 < f17Val a - (g17Val a - s) ^ 2) &&
  decide (0 ≤ l1Coeff17 a s) &&
  decide (0 ≤ l2Coeff17 a s) &&
  decide (0 ≤ s) &&
  decide (0 < (g17Val b - (s - 1)) ^ 2 - f17Val b) &&
  decide (u2Coeff17 b s ≤ 0) &&
  decide (0 ≤ u1Coeff17 b s + u2Coeff17 b s * (b - a)) &&
  decide (1 ≤ s)

private lemma interval17Ok_spec {a b s : ℤ} (hok : interval17Ok (a, b, s) = true)
    {X Y : ℤ} (ha : a ≤ Y) (hb : Y ≤ b) (hX : X ^ 2 = f17Val Y) : False := by
  simp only [interval17Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨_, hl0⟩, hl1⟩, hl2⟩, hs0⟩, hu0⟩, hu2⟩, hu12⟩, hs1⟩
  set u : ℤ := Y - a
  have hu_nonneg : 0 ≤ u := sub_nonneg.mpr ha
  have hY_u : Y = a + u := by dsimp only [u]; ring
  have hlow : (g17Val Y - s) ^ 2 < f17Val Y := by
    have hexp := eq2_17_L_expand a s u
    rw [← hY_u] at hexp
    have h1 : 0 ≤ l1Coeff17 a s * u := mul_nonneg hl1 hu_nonneg
    have h2 : 0 ≤ l2Coeff17 a s * u ^ 2 := mul_nonneg hl2 (sq_nonneg u)
    have h3 : 0 ≤ (2 * s) * u ^ 3 := mul_nonneg (by linarith) (pow_nonneg hu_nonneg 3)
    linarith
  set v : ℤ := b - Y
  have hv_nonneg : 0 ≤ v := sub_nonneg.mpr hb
  have hv_le : v ≤ b - a := by dsimp only [v]; linarith
  have hY_v : Y = b - v := by dsimp only [v]; ring
  have hhigh : f17Val Y < (g17Val Y - s + 1) ^ 2 := by
    have hexp := eq2_17_U_expand b s v
    rw [← hY_v] at hexp
    have hlin : u2Coeff17 b s * (b - a) ≤ u2Coeff17 b s * v :=
      mul_le_mul_of_nonpos_left hv_le hu2
    have hsum : 0 ≤ u1Coeff17 b s + u2Coeff17 b s * v := le_trans hu12 (by linarith)
    have h12 : 0 ≤ u1Coeff17 b s * v + u2Coeff17 b s * v ^ 2 := by
      have hfac : u1Coeff17 b s * v + u2Coeff17 b s * v ^ 2 =
          (u1Coeff17 b s + u2Coeff17 b s * v) * v := by ring
      rw [hfac]
      exact mul_nonneg hsum hv_nonneg
    have h3 : 0 ≤ (2 * (s - 1)) * v ^ 3 :=
      mul_nonneg (by linarith) (pow_nonneg hv_nonneg 3)
    have hpos : 0 < (g17Val Y - (s - 1)) ^ 2 - f17Val Y := by linarith
    linarith
  exact not_sq_between hlow hhigh hX

private def coversContig (cur hi : ℤ) : List (ℤ × ℤ × ℤ) → Bool
  | [] => decide (hi < cur)
  | (a, b, _) :: rest => decide (a ≤ cur ∧ cur ≤ b) && coversContig (b + 1) hi rest

private lemma coversContig_spec :
    ∀ (L : List (ℤ × ℤ × ℤ)) (cur hi Y : ℤ),
      coversContig cur hi L = true → cur ≤ Y → Y ≤ hi →
        ∃ p ∈ L, p.1 ≤ Y ∧ Y ≤ p.2.1
  | [], cur, hi, Y, hcov, h1, h2 => by
      simp only [coversContig, decide_eq_true_eq] at hcov
      omega
  | (a, b, s) :: rest, cur, hi, Y, hcov, h1, h2 => by
      simp only [coversContig, Bool.and_eq_true, decide_eq_true_eq] at hcov
      by_cases hYb : Y ≤ b
      · exact ⟨(a, b, s), List.mem_cons_self, by omega, hYb⟩
      · have hrest := coversContig_spec rest (b + 1) hi Y hcov.2 (by omega) h2
        rcases hrest with ⟨p, hp_mem, hp1, hp2⟩
        exact ⟨p, List.mem_cons_of_mem _ hp_mem, hp1, hp2⟩

private def intervals17 : List (ℤ × ℤ × ℤ) :=
  [ (1200, 1248, 23), (1249, 1307, 22), (1308, 1371, 21), (1372, 1442, 20),
    (1443, 1521, 19), (1522, 1610, 18), (1611, 1709, 17), (1710, 1822, 16),
    (1823, 1950, 15), (1951, 2099, 14), (2100, 2272, 13), (2273, 2477, 12),
    (2478, 2722, 11), (2723, 3022, 10), (3023, 3398, 9),  (3399, 3880, 8),
    (3881, 4524, 7),  (4525, 5424, 6),  (5425, 6775, 5),  (6776, 9027, 4),
    (9028, 13530, 3), (13531, 27040, 2) ]

private lemma eq2_17_intervals_ok : intervals17.all interval17Ok = true := by decide

private lemma eq2_17_intervals_cover : coversContig 1200 27040 intervals17 = true := by decide

private lemma eq2_17_range_no_sol {X Y : ℤ} (hlo : 1200 ≤ Y) (hhi : Y ≤ 27040)
    (hX : X ^ 2 = f17Val Y) : False := by
  obtain ⟨⟨a, b, s⟩, hmem, ha, hb⟩ :=
    coversContig_spec intervals17 1200 27040 Y eq2_17_intervals_cover hlo hhi
  have hok := List.all_eq_true.mp eq2_17_intervals_ok (a, b, s) hmem
  exact interval17Ok_spec hok ha hb hX

private lemma lt_lem22Bound_of_sub {F Q R : ℤ[X]} {n Y₀ X Y : ℕ}
    (hn : 0 < n) (hQ_deg : Q.natDegree < n) (hR0 : R.eval 0 ≠ 0) (hR_deg : R.natDegree < n)
    (hF : F = (Polynomial.X ^ n - Q) ^ 2 + R) (hbd : lem22Bound (Polynomial.X ^ n - Q) R = Y₀)
    (hX : 0 < X) (hY : 0 < Y) (hXY : (X : ℤ) ^ 2 = F.eval (Y : ℤ)) : Y < Y₀ := by
  have hR_ne : R ≠ 0 := fun h0 ↦ hR0 (by rw [h0, eval_zero])
  have hb := lemma2_2 hn (natDegree_X_pow_sub_of_natDegree_lt hQ_deg)
    (monic_X_pow_sub_of_natDegree_lt hQ_deg) hR_ne hR_deg hF hX hY hXY
  rwa [hbd] at hb

private lemma lt_lem22Bound_of_add {F Q R : ℤ[X]} {n Y₀ X Y : ℕ}
    (hn : 0 < n) (hQ_deg : Q.natDegree < n) (hR0 : R.eval 0 ≠ 0) (hR_deg : R.natDegree < n)
    (hF : F = (Polynomial.X ^ n + Q) ^ 2 + R) (hbd : lem22Bound (Polynomial.X ^ n + Q) R = Y₀)
    (hX : 0 < X) (hY : 0 < Y) (hXY : (X : ℤ) ^ 2 = F.eval (Y : ℤ)) : Y < Y₀ := by
  have hR_ne : R ≠ 0 := fun h0 ↦ hR0 (by rw [h0, eval_zero])
  have hb := lemma2_2 hn (natDegree_X_pow_add_of_natDegree_lt hQ_deg)
    (monic_X_pow_add_of_natDegree_lt hQ_deg) hR_ne hR_deg hF hX hY hXY
  rwa [hbd] at hb

end Helpers

section Thresholds

/-- Exact `lem22Bound` for `eq.2.15` (`lem.2.3`). -/
theorem eq2_15_lem22Bound :
    lem22Bound (X ^ 2 - 4 * X - 2 : ℤ[X]) (-22 * X - 3 : ℤ[X]) = 16 := by
  have hR_lc : (-22 * X - 3 : ℤ[X]).leadingCoeff < 0 := by
    have hR_eq : (-22 * X - 3 : ℤ[X]) = C (-22) * X ^ 1 + C (-3) := by
      simp only [map_neg, map_ofNat, pow_one]; ring
    rw [hR_eq, leadingCoeff_C_mul_X_pow_add_of_natDegree_lt (by norm_num) (by compute_degree!)]
    norm_num
  rw [lem22Bound_of_leadingCoeff_neg hR_lc]
  have hmG : polyPosThreshold (X ^ 2 - 4 * X - 2 : ℤ[X]) = 5 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
      simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]
      push_cast
      nlinarith
    · simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]; norm_num
  have hmR : polyPosThreshold (-(-22 * X - 3 : ℤ[X])) = 1 := by
    refine polyPosThreshold_eq_one_of fun t ht ↦ ?_
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    simp only [eval_neg, eval_sub, eval_mul, eval_ofNat, eval_X]
    push_cast
    linarith
  have hm2G :
      polyPosThreshold (2 * (X ^ 2 - 4 * X - 2 : ℤ[X]) + (-22 * X - 3) - 1) = 16 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_neg, eval_ofNat, eval_one]
      push_cast
      nlinarith
    · simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_neg, eval_ofNat, eval_one]
      norm_num
  rw [hmG, hmR, hm2G]
  norm_num

/-- Exact `polyPosThreshold (2G - R)` for `eq.2.16` (`lem.2.3 (i)`): `6` instead of `1`. -/
theorem eq2_16_twoG_sub_R_threshold :
    polyPosThreshold (2 * (X ^ 3 - 4 : ℤ[X]) - (12 * X ^ 2 - 6 * X - 15)) = 6 := by
  refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
    push_cast
    have hu : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
    have hid :
        2 * ((6 + (u : ℤ)) ^ 3 - 4) - (12 * (6 + (u : ℤ)) ^ 2 - 6 * (6 + (u : ℤ)) - 15) =
          2 * (u : ℤ) ^ 3 + 24 * (u : ℤ) ^ 2 + 78 * (u : ℤ) + 43 := by ring
    rw [hid]
    nlinarith [pow_nonneg hu 3, sq_nonneg (u : ℤ)]
  · simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]; norm_num

/-- Case-1 counterexample to `m(2G - R) = 1` in `lem.2.3 (i)` (`main.tex:239`). -/
theorem eq2_16_twoG_sub_R_threshold_ne_one :
    polyPosThreshold (2 * (X ^ 3 - 4 : ℤ[X]) - (12 * X ^ 2 - 6 * X - 15)) ≠ 1 ∧
      (2 * (X ^ 3 - 4 : ℤ[X]) - (12 * X ^ 2 - 6 * X - 15)).eval 2 ≤ 0 := by
  refine ⟨by rw [eq2_16_twoG_sub_R_threshold]; decide, ?_⟩
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]; norm_num

/-- Exact `lem22Bound` for `eq.2.16` (`lem.2.3 (i)`). -/
theorem eq2_16_lem22Bound :
    lem22Bound (X ^ 3 - 4 : ℤ[X]) (12 * X ^ 2 - 6 * X - 15 : ℤ[X]) = 6 := by
  have hR_lc : 0 < (12 * X ^ 2 - 6 * X - 15 : ℤ[X]).leadingCoeff := by
    have hR_eq : (12 * X ^ 2 - 6 * X - 15 : ℤ[X]) = C 12 * X ^ 2 + (-6 * X - 15) := by
      simp only [map_ofNat]; ring
    rw [hR_eq, leadingCoeff_C_mul_X_pow_add_of_natDegree_lt (by norm_num) (by compute_degree!)]
    norm_num
  rw [lem22Bound_of_leadingCoeff_pos hR_lc]
  have hmG : polyPosThreshold (X ^ 3 - 4 : ℤ[X]) = 2 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
      simp only [eval_sub, eval_pow, eval_X, eval_ofNat]
      push_cast
      have hu : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
      nlinarith [pow_nonneg hu 3, sq_nonneg (u : ℤ)]
    · simp only [eval_sub, eval_pow, eval_X, eval_ofNat]; norm_num
  have hmR : polyPosThreshold (12 * X ^ 2 - 6 * X - 15 : ℤ[X]) = 2 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
      push_cast
      nlinarith
    · simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]; norm_num
  rw [hmG, hmR, eq2_16_twoG_sub_R_threshold]
  norm_num

/-- Exact `lem22Bound` for `eq.2.17` (`lem.2.3 (ii)`). -/
theorem eq2_17_lem22Bound :
    lem22Bound (X ^ 3 - 16 * X ^ 2 - 88 * X - 1448 : ℤ[X])
      (-54040 * X ^ 2 - 254858 * X - 2096703 : ℤ[X]) = 27041 := by
  have hR_lc : (-54040 * X ^ 2 - 254858 * X - 2096703 : ℤ[X]).leadingCoeff < 0 := by
    have hR_eq : (-54040 * X ^ 2 - 254858 * X - 2096703 : ℤ[X]) =
        C (-54040) * X ^ 2 + (-254858 * X - 2096703) := by
      simp only [map_neg, map_ofNat]; ring
    rw [hR_eq, leadingCoeff_C_mul_X_pow_add_of_natDegree_lt (by norm_num) (by compute_degree!)]
    norm_num
  rw [lem22Bound_of_leadingCoeff_neg hR_lc]
  have hmG : polyPosThreshold (X ^ 3 - 16 * X ^ 2 - 88 * X - 1448 : ℤ[X]) = 23 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
      simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]
      push_cast
      have hu : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
      have hid : (23 + (u : ℤ)) ^ 3 - 16 * (23 + (u : ℤ)) ^ 2 - 88 * (23 + (u : ℤ)) - 1448 =
          (u : ℤ) ^ 3 + 53 * (u : ℤ) ^ 2 + 763 * (u : ℤ) + 231 := by ring
      rw [hid]
      nlinarith [pow_nonneg hu 3, sq_nonneg (u : ℤ)]
    · simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]; norm_num
  have hmR : polyPosThreshold (-(-54040 * X ^ 2 - 254858 * X - 2096703 : ℤ[X])) = 1 := by
    refine polyPosThreshold_eq_one_of fun t ht ↦ ?_
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    simp only [eval_neg, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
    push_cast
    nlinarith [sq_nonneg (u : ℤ)]
  have hm2G :
      polyPosThreshold (2 * (X ^ 3 - 16 * X ^ 2 - 88 * X - 1448 : ℤ[X]) +
        (-54040 * X ^ 2 - 254858 * X - 2096703) - 1) = 27041 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_neg, eval_ofNat, eval_one]
      push_cast
      have hu : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
      have hid :
          2 * ((27041 + (u : ℤ)) ^ 3 - 16 * (27041 + (u : ℤ)) ^ 2 - 88 * (27041 + (u : ℤ)) -
            1448) + (-54040 * (27041 + (u : ℤ)) ^ 2 - 254858 * (27041 + (u : ℤ)) - 2096703) - 1 =
            2 * (u : ℤ) ^ 3 + 108174 * (u : ℤ) ^ 2 + 1462717148 * (u : ℤ) + 413682816 := by
        ring
      rw [hid]
      nlinarith [pow_nonneg hu 3, sq_nonneg (u : ℤ)]
    · simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_neg, eval_ofNat, eval_one]
      norm_num
  rw [hmG, hmR, hm2G]
  norm_num

/-- Exact `lem22Bound` for `eq.2.18` (`lem.2.3 (iii)`). -/
theorem eq2_18_lem22Bound :
    lem22Bound (X ^ 4 - 16 * X + 40 : ℤ[X])
      (-80 * X ^ 3 - 216 * X ^ 2 + 1270 * X - 1599 : ℤ[X]) = 43 := by
  have hR_lc : (-80 * X ^ 3 - 216 * X ^ 2 + 1270 * X - 1599 : ℤ[X]).leadingCoeff < 0 := by
    have hR_eq : (-80 * X ^ 3 - 216 * X ^ 2 + 1270 * X - 1599 : ℤ[X]) =
        C (-80) * X ^ 3 + (-216 * X ^ 2 + 1270 * X - 1599) := by
      simp only [map_neg, map_ofNat]; ring
    rw [hR_eq, leadingCoeff_C_mul_X_pow_add_of_natDegree_lt (by norm_num) (by compute_degree!)]
    norm_num
  rw [lem22Bound_of_leadingCoeff_neg hR_lc]
  have hmG : polyPosThreshold (X ^ 4 - 16 * X + 40 : ℤ[X]) = 1 := by
    refine polyPosThreshold_eq_one_of fun t ht ↦ ?_
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]
    rcases (show t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | h3
    · norm_num
    · norm_num
    · have ht3 : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast h3
      have hfac : (t : ℤ) ^ 4 - 16 * (t : ℤ) + 40 = (t : ℤ) * ((t : ℤ) ^ 3 - 16) + 40 := by
        ring
      rw [hfac]
      have hcub : 27 ≤ (t : ℤ) ^ 3 := by
        have hsq : 9 ≤ (t : ℤ) ^ 2 := by nlinarith
        nlinarith
      nlinarith
  have hmR : polyPosThreshold (-(-80 * X ^ 3 - 216 * X ^ 2 + 1270 * X - 1599 : ℤ[X])) = 1 := by
    refine polyPosThreshold_eq_one_of fun t ht ↦ ?_
    simp only [eval_neg, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t by omega) with rfl | rfl | rfl | h4
    · norm_num
    · norm_num
    · norm_num
    · have ht4 : (4 : ℤ) ≤ (t : ℤ) := by exact_mod_cast h4
      have hfac : -(-80 * (t : ℤ) ^ 3 - 216 * (t : ℤ) ^ 2 + 1270 * (t : ℤ) - 1599) =
          10 * (t : ℤ) * (8 * (t : ℤ) ^ 2 - 127) + 216 * (t : ℤ) ^ 2 + 1599 := by ring
      rw [hfac]
      have hsq : 16 ≤ (t : ℤ) ^ 2 := by nlinarith
      nlinarith
  have hm2G :
      polyPosThreshold (2 * (X ^ 4 - 16 * X + 40 : ℤ[X]) +
        (-80 * X ^ 3 - 216 * X ^ 2 + 1270 * X - 1599) - 1) = 43 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_neg, eval_ofNat, eval_one]
      push_cast
      have hu : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
      have hid :
          2 * ((43 + (u : ℤ)) ^ 4 - 16 * (43 + (u : ℤ)) + 40) +
            (-80 * (43 + (u : ℤ)) ^ 3 - 216 * (43 + (u : ℤ)) ^ 2 +
              1270 * (43 + (u : ℤ)) - 1599) - 1 =
            2 * (u : ℤ) ^ 4 + 264 * (u : ℤ) ^ 3 + 11652 * (u : ℤ) ^ 2 + 174958 * (u : ℤ) +
              129372 := by
        ring
      rw [hid]
      nlinarith [pow_nonneg hu 4, pow_nonneg hu 3, sq_nonneg (u : ℤ)]
    · simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_neg, eval_ofNat, eval_one]
      norm_num
  rw [hmG, hmR, hm2G]
  norm_num

/-- Exact `polyPosThreshold (2G - R)` for `eq.2.19` (`lem.2.3 (iv)`): `6` instead of `1`. -/
theorem eq2_19_twoG_sub_R_threshold :
    polyPosThreshold (2 * (X ^ 5 - 4 * X : ℤ[X]) - (12 * X ^ 4 - 22 * X ^ 2 + 1)) = 6 := by
  refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
    push_cast
    have hu : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
    have hid :
        2 * ((6 + (u : ℤ)) ^ 5 - 4 * (6 + (u : ℤ))) -
          (12 * (6 + (u : ℤ)) ^ 4 - 22 * (6 + (u : ℤ)) ^ 2 + 1) =
          2 * (u : ℤ) ^ 5 + 48 * (u : ℤ) ^ 4 + 432 * (u : ℤ) ^ 3 + 1750 * (u : ℤ) ^ 2 +
            2848 * (u : ℤ) + 743 := by
      ring
    rw [hid]
    nlinarith [pow_nonneg hu 5, pow_nonneg hu 4, pow_nonneg hu 3, sq_nonneg (u : ℤ)]
  · simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]; norm_num

/-- Case-1 counterexample to `m(2G - R) = 1` in `lem.2.3 (iv)` (`main.tex:245`). -/
theorem eq2_19_twoG_sub_R_threshold_ne_one :
    polyPosThreshold (2 * (X ^ 5 - 4 * X : ℤ[X]) - (12 * X ^ 4 - 22 * X ^ 2 + 1)) ≠ 1 ∧
      (2 * (X ^ 5 - 4 * X : ℤ[X]) - (12 * X ^ 4 - 22 * X ^ 2 + 1)).eval 2 ≤ 0 := by
  refine ⟨by rw [eq2_19_twoG_sub_R_threshold]; decide, ?_⟩
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]; norm_num

/-- Exact `lem22Bound` for `eq.2.19` (`lem.2.3 (iv)`). -/
theorem eq2_19_lem22Bound :
    lem22Bound (X ^ 5 - 4 * X : ℤ[X]) (12 * X ^ 4 - 22 * X ^ 2 + 1 : ℤ[X]) = 6 := by
  have hR_lc : 0 < (12 * X ^ 4 - 22 * X ^ 2 + 1 : ℤ[X]).leadingCoeff := by
    have hR_eq : (12 * X ^ 4 - 22 * X ^ 2 + 1 : ℤ[X]) = C 12 * X ^ 4 + (-22 * X ^ 2 + 1) := by
      simp only [map_ofNat]; ring
    rw [hR_eq, leadingCoeff_C_mul_X_pow_add_of_natDegree_lt (by norm_num) (by compute_degree!)]
    norm_num
  rw [lem22Bound_of_leadingCoeff_pos hR_lc]
  have hmG : polyPosThreshold (X ^ 5 - 4 * X : ℤ[X]) = 2 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]
      have ht2 : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
      have hfac : (t : ℤ) ^ 5 - 4 * (t : ℤ) = (t : ℤ) * ((t : ℤ) ^ 4 - 4) := by ring
      rw [hfac]
      have hsq : 4 ≤ (t : ℤ) ^ 2 := by nlinarith
      have hp4 : 16 ≤ (t : ℤ) ^ 4 := by
        have : (t : ℤ) ^ 4 = ((t : ℤ) ^ 2) ^ 2 := by ring
        nlinarith
      nlinarith
    · simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]; norm_num
  have hmR : polyPosThreshold (12 * X ^ 4 - 22 * X ^ 2 + 1 : ℤ[X]) = 2 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
      have ht2 : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
      have hfac : 12 * (t : ℤ) ^ 4 - 22 * (t : ℤ) ^ 2 + 1 =
          (t : ℤ) ^ 2 * (12 * (t : ℤ) ^ 2 - 22) + 1 := by ring
      rw [hfac]
      have hsq : 4 ≤ (t : ℤ) ^ 2 := by nlinarith
      nlinarith
    · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]; norm_num
  rw [hmG, hmR, eq2_19_twoG_sub_R_threshold]
  norm_num

/-- Exact `polyPosThreshold (2G - R)` for `eq.2.20` (`lem.2.3 (v)`): `39` instead of `1`. -/
theorem eq2_20_twoG_sub_R_threshold :
    polyPosThreshold
      (2 * (X ^ 5 - 16 : ℤ[X]) - (80 * X ^ 4 - 80 * X ^ 3 + 40 * X ^ 2 - 10 * X - 255)) =
        39 := by
  refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
  · simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    have ht39 : (39 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
    have hfac :
        2 * ((t : ℤ) ^ 5 - 16) -
            (80 * (t : ℤ) ^ 4 - 80 * (t : ℤ) ^ 3 + 40 * (t : ℤ) ^ 2 - 10 * (t : ℤ) - 255) =
          2 * (t : ℤ) ^ 3 * (((t : ℤ) - 20) ^ 2 - 361) + 2 * (t : ℤ) ^ 2 * ((t : ℤ) - 20) +
            10 * (t : ℤ) + 223 := by
      ring
    rw [hfac]
    have ht0 : (0 : ℤ) ≤ (t : ℤ) := by linarith
    have hquad : 0 ≤ ((t : ℤ) - 20) ^ 2 - 361 := by nlinarith
    have hp3 : 0 ≤ (t : ℤ) ^ 3 := pow_nonneg ht0 3
    have hp2 : 0 ≤ (t : ℤ) ^ 2 := sq_nonneg (t : ℤ)
    nlinarith
  · simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]; norm_num

/-- Case-1 counterexample to `m(2G - R) = 1` in `lem.2.3 (v)` (`main.tex:247`). -/
theorem eq2_20_twoG_sub_R_threshold_ne_one :
    polyPosThreshold
        (2 * (X ^ 5 - 16 : ℤ[X]) - (80 * X ^ 4 - 80 * X ^ 3 + 40 * X ^ 2 - 10 * X - 255)) ≠
        1 ∧
      (2 * (X ^ 5 - 16 : ℤ[X]) - (80 * X ^ 4 - 80 * X ^ 3 + 40 * X ^ 2 - 10 * X - 255)).eval 2 ≤
        0 := by
  refine ⟨by rw [eq2_20_twoG_sub_R_threshold]; decide, ?_⟩
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]; norm_num

/-- Exact `lem22Bound` for `eq.2.20` (`lem.2.3 (v)`). -/
theorem eq2_20_lem22Bound :
    lem22Bound (X ^ 5 - 16 : ℤ[X])
      (80 * X ^ 4 - 80 * X ^ 3 + 40 * X ^ 2 - 10 * X - 255 : ℤ[X]) = 39 := by
  have hR_lc : 0 < (80 * X ^ 4 - 80 * X ^ 3 + 40 * X ^ 2 - 10 * X - 255 : ℤ[X]).leadingCoeff := by
    have hR_eq : (80 * X ^ 4 - 80 * X ^ 3 + 40 * X ^ 2 - 10 * X - 255 : ℤ[X]) =
        C 80 * X ^ 4 + (-80 * X ^ 3 + 40 * X ^ 2 - 10 * X - 255) := by
      simp only [map_ofNat]; ring
    rw [hR_eq, leadingCoeff_C_mul_X_pow_add_of_natDegree_lt (by norm_num) (by compute_degree!)]
    norm_num
  rw [lem22Bound_of_leadingCoeff_pos hR_lc]
  have hmG : polyPosThreshold (X ^ 5 - 16 : ℤ[X]) = 2 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · simp only [eval_sub, eval_pow, eval_X, eval_ofNat]
      have ht2 : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
      have hsq : 4 ≤ (t : ℤ) ^ 2 := by nlinarith
      have hp4 : 16 ≤ (t : ℤ) ^ 4 := by
        have : (t : ℤ) ^ 4 = ((t : ℤ) ^ 2) ^ 2 := by ring
        nlinarith
      have hp5 : 32 ≤ (t : ℤ) ^ 5 := by
        have : (t : ℤ) ^ 5 = (t : ℤ) * (t : ℤ) ^ 4 := by ring
        nlinarith
      linarith
    · simp only [eval_sub, eval_pow, eval_X, eval_ofNat]; norm_num
  have hmR :
      polyPosThreshold (80 * X ^ 4 - 80 * X ^ 3 + 40 * X ^ 2 - 10 * X - 255 : ℤ[X]) = 2 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
      push_cast
      have hu : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
      have hid :
          80 * (2 + (u : ℤ)) ^ 4 - 80 * (2 + (u : ℤ)) ^ 3 + 40 * (2 + (u : ℤ)) ^ 2 -
              10 * (2 + (u : ℤ)) - 255 =
            80 * (u : ℤ) ^ 4 + 560 * (u : ℤ) ^ 3 + 1480 * (u : ℤ) ^ 2 + 1750 * (u : ℤ) +
              525 := by
        ring
      rw [hid]
      nlinarith [pow_nonneg hu 4, pow_nonneg hu 3, sq_nonneg (u : ℤ)]
    · simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]; norm_num
  rw [hmG, hmR, eq2_20_twoG_sub_R_threshold]
  norm_num

/-- Exact `lem22Bound` for `eq.2.21` (`lem.2.3 (vi)`). -/
theorem eq2_21_lem22Bound :
    lem22Bound (X ^ 7 - 16 * X ^ 3 + 40 * X : ℤ[X])
      (-336 * X ^ 6 + 1320 * X ^ 4 - 1610 * X ^ 2 + 1 : ℤ[X]) = 168 := by
  have hR_lc : (-336 * X ^ 6 + 1320 * X ^ 4 - 1610 * X ^ 2 + 1 : ℤ[X]).leadingCoeff < 0 := by
    have hR_eq : (-336 * X ^ 6 + 1320 * X ^ 4 - 1610 * X ^ 2 + 1 : ℤ[X]) =
        C (-336) * X ^ 6 + (1320 * X ^ 4 - 1610 * X ^ 2 + 1) := by
      simp only [map_neg, map_ofNat]; ring
    rw [hR_eq, leadingCoeff_C_mul_X_pow_add_of_natDegree_lt (by norm_num) (by compute_degree!)]
    norm_num
  rw [lem22Bound_of_leadingCoeff_neg hR_lc]
  have hmG : polyPosThreshold (X ^ 7 - 16 * X ^ 3 + 40 * X : ℤ[X]) = 1 := by
    refine polyPosThreshold_eq_one_of fun t ht ↦ ?_
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]
    rcases eq_or_lt_of_le ht with rfl | h2
    · norm_num
    · have ht2 : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast h2
      have hfac : (t : ℤ) ^ 7 - 16 * (t : ℤ) ^ 3 + 40 * (t : ℤ) =
          (t : ℤ) ^ 3 * ((t : ℤ) ^ 4 - 16) + 40 * (t : ℤ) := by ring
      rw [hfac]
      have hsq : 4 ≤ (t : ℤ) ^ 2 := by nlinarith
      have hp4 : 16 ≤ (t : ℤ) ^ 4 := by
        have : (t : ℤ) ^ 4 = ((t : ℤ) ^ 2) ^ 2 := by ring
        nlinarith
      have hp3 : 0 ≤ (t : ℤ) ^ 3 := pow_nonneg (by linarith) 3
      nlinarith
  have hmR :
      polyPosThreshold (-(-336 * X ^ 6 + 1320 * X ^ 4 - 1610 * X ^ 2 + 1 : ℤ[X])) = 1 := by
    refine polyPosThreshold_eq_one_of fun t ht ↦ ?_
    simp only [eval_neg, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
    rcases eq_or_lt_of_le ht with rfl | h2
    · norm_num
    · have ht2 : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast h2
      have hfac : -(-336 * (t : ℤ) ^ 6 + 1320 * (t : ℤ) ^ 4 - 1610 * (t : ℤ) ^ 2 + 1) =
          336 * (t : ℤ) ^ 4 * ((t : ℤ) ^ 2 - 4) + 24 * (t : ℤ) ^ 4 + 1610 * (t : ℤ) ^ 2 - 1 := by
        ring
      rw [hfac]
      have hsq : 4 ≤ (t : ℤ) ^ 2 := by nlinarith
      have hp4 : 0 ≤ (t : ℤ) ^ 4 := pow_nonneg (by linarith) 4
      nlinarith
  have hm2G :
      polyPosThreshold (2 * (X ^ 7 - 16 * X ^ 3 + 40 * X : ℤ[X]) +
        (-336 * X ^ 6 + 1320 * X ^ 4 - 1610 * X ^ 2 + 1) - 1) = 168 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_neg, eval_ofNat, eval_one]
      have ht168 : (168 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
      have hfac :
          2 * ((t : ℤ) ^ 7 - 16 * (t : ℤ) ^ 3 + 40 * (t : ℤ)) +
              (-336 * (t : ℤ) ^ 6 + 1320 * (t : ℤ) ^ 4 - 1610 * (t : ℤ) ^ 2 + 1) - 1 =
            2 * (t : ℤ) ^ 6 * ((t : ℤ) - 168) +
              (t : ℤ) ^ 2 * (1320 * (t : ℤ) ^ 2 - 32 * (t : ℤ) - 1610) + 80 * (t : ℤ) := by
        ring
      rw [hfac]
      have ht0 : (0 : ℤ) ≤ (t : ℤ) := by linarith
      have hp6 : 0 ≤ (t : ℤ) ^ 6 := pow_nonneg ht0 6
      have hp2 : 0 ≤ (t : ℤ) ^ 2 := sq_nonneg (t : ℤ)
      have hquad : 0 ≤ 1320 * (t : ℤ) ^ 2 - 32 * (t : ℤ) - 1610 := by nlinarith
      nlinarith
    · simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_neg, eval_ofNat, eval_one]
      norm_num
  rw [hmG, hmR, hm2G]
  norm_num

/-- Exact `polyPosThreshold (2G - R)` for `eq.2.22` (`lem.2.3 (vii)`): `40` instead of `1`. -/
theorem eq2_22_twoG_sub_R_threshold :
    polyPosThreshold
      (2 * (X ^ 9 - 16 * X : ℤ[X]) - (80 * X ^ 8 - 80 * X ^ 6 + 40 * X ^ 4 - 266 * X ^ 2 + 1)) =
        40 := by
  refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
  · simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
    have ht40 : (40 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
    have hfac :
        2 * ((t : ℤ) ^ 9 - 16 * (t : ℤ)) -
            (80 * (t : ℤ) ^ 8 - 80 * (t : ℤ) ^ 6 + 40 * (t : ℤ) ^ 4 - 266 * (t : ℤ) ^ 2 + 1) =
          2 * (t : ℤ) ^ 8 * ((t : ℤ) - 40) + 40 * (t : ℤ) ^ 4 * (2 * (t : ℤ) ^ 2 - 1) +
            (266 * (t : ℤ) ^ 2 - 32 * (t : ℤ) - 1) := by
      ring
    rw [hfac]
    have ht0 : (0 : ℤ) ≤ (t : ℤ) := by linarith
    have hp8 : 0 ≤ (t : ℤ) ^ 8 := pow_nonneg ht0 8
    have hp4 : 0 ≤ (t : ℤ) ^ 4 := pow_nonneg ht0 4
    have h2t : 0 ≤ 2 * (t : ℤ) ^ 2 - 1 := by nlinarith
    have hq : 0 < 266 * (t : ℤ) ^ 2 - 32 * (t : ℤ) - 1 := by nlinarith
    nlinarith
  · simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]; norm_num

/-- Case-1 counterexample to `m(2G - R) = 1` in `lem.2.3 (vii)` (`main.tex:251`). -/
theorem eq2_22_twoG_sub_R_threshold_ne_one :
    polyPosThreshold
        (2 * (X ^ 9 - 16 * X : ℤ[X]) -
          (80 * X ^ 8 - 80 * X ^ 6 + 40 * X ^ 4 - 266 * X ^ 2 + 1)) ≠ 1 ∧
      (2 * (X ^ 9 - 16 * X : ℤ[X]) -
          (80 * X ^ 8 - 80 * X ^ 6 + 40 * X ^ 4 - 266 * X ^ 2 + 1)).eval 2 ≤ 0 := by
  refine ⟨by rw [eq2_22_twoG_sub_R_threshold]; decide, ?_⟩
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]; norm_num

/-- Exact `lem22Bound` for `eq.2.22` (`lem.2.3 (vii)`). -/
theorem eq2_22_lem22Bound :
    lem22Bound (X ^ 9 - 16 * X : ℤ[X])
      (80 * X ^ 8 - 80 * X ^ 6 + 40 * X ^ 4 - 266 * X ^ 2 + 1 : ℤ[X]) = 40 := by
  have hR_lc :
      0 < (80 * X ^ 8 - 80 * X ^ 6 + 40 * X ^ 4 - 266 * X ^ 2 + 1 : ℤ[X]).leadingCoeff := by
    have hR_eq : (80 * X ^ 8 - 80 * X ^ 6 + 40 * X ^ 4 - 266 * X ^ 2 + 1 : ℤ[X]) =
        C 80 * X ^ 8 + (-80 * X ^ 6 + 40 * X ^ 4 - 266 * X ^ 2 + 1) := by
      simp only [map_ofNat]; ring
    rw [hR_eq, leadingCoeff_C_mul_X_pow_add_of_natDegree_lt (by norm_num) (by compute_degree!)]
    norm_num
  rw [lem22Bound_of_leadingCoeff_pos hR_lc]
  have hmG : polyPosThreshold (X ^ 9 - 16 * X : ℤ[X]) = 2 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]
      have ht2 : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
      have hfac : (t : ℤ) ^ 9 - 16 * (t : ℤ) = (t : ℤ) * ((t : ℤ) ^ 8 - 16) := by ring
      rw [hfac]
      have hsq : 4 ≤ (t : ℤ) ^ 2 := by nlinarith
      have hp4 : 16 ≤ (t : ℤ) ^ 4 := by
        have : (t : ℤ) ^ 4 = ((t : ℤ) ^ 2) ^ 2 := by ring
        nlinarith
      have hp8 : 16 ≤ (t : ℤ) ^ 8 := by
        have : (t : ℤ) ^ 8 = ((t : ℤ) ^ 4) ^ 2 := by ring
        nlinarith
      nlinarith
    · simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]; norm_num
  have hmR :
      polyPosThreshold (80 * X ^ 8 - 80 * X ^ 6 + 40 * X ^ 4 - 266 * X ^ 2 + 1 : ℤ[X]) = 2 := by
    refine polyPosThreshold_eq_of (by norm_num) (fun t ht ↦ ?_) (Or.inr ?_)
    · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
      rcases eq_or_lt_of_le ht with rfl | h3
      · norm_num
      · have ht3 : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast h3
        have hfac :
            80 * (t : ℤ) ^ 8 - 80 * (t : ℤ) ^ 6 + 40 * (t : ℤ) ^ 4 - 266 * (t : ℤ) ^ 2 + 1 =
              80 * (t : ℤ) ^ 6 * ((t : ℤ) ^ 2 - 1) + (t : ℤ) ^ 2 * (40 * (t : ℤ) ^ 2 - 266) +
                1 := by
          ring
        rw [hfac]
        have hp6 : 0 ≤ (t : ℤ) ^ 6 := pow_nonneg (by linarith) 6
        have hp2 : 0 ≤ (t : ℤ) ^ 2 := sq_nonneg (t : ℤ)
        have h1 : 0 ≤ (t : ℤ) ^ 2 - 1 := by nlinarith
        have h2 : 0 ≤ 40 * (t : ℤ) ^ 2 - 266 := by nlinarith
        nlinarith
    · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]; norm_num
  rw [hmG, hmR, eq2_22_twoG_sub_R_threshold]
  norm_num

end Thresholds

section Equations

/-- Equation `eq.2.15` (`lem.2.3`) has no positive integer solutions. -/
theorem eq2_15_no_sol {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : (X : ℤ) ^ 2 = (Y : ℤ) ^ 4 - 8 * Y ^ 3 + 12 * Y ^ 2 - 6 * Y + 1) : False := by
  let F : ℤ[X] := Polynomial.X ^ 4 - 8 * Polynomial.X ^ 3 + 12 * Polynomial.X ^ 2 -
    6 * Polynomial.X + 1
  let Q : ℤ[X] := 4 * Polynomial.X + 2
  let R : ℤ[X] := -22 * Polynomial.X - 3
  have hlt : Y < 16 := lt_lem22Bound_of_sub (F := F) (Q := Q) (R := R) (n := 2) (by norm_num)
    (by dsimp only [Q]; compute_degree!)
    (by dsimp only [R]; simp) (by dsimp only [R]; compute_degree!)
    (by dsimp only [F, Q, R]; ring)
    (by dsimp only [Q, R]; convert eq2_15_lem22Bound using 2; ring)
    hX hY (by dsimp only [F]; simpa [eval_add, eval_sub, eval_pow, eval_mul, eval_X,
      eval_ofNat, eval_one] using h)
  by_cases hY7 : Y < 7
  · have hXpos : (0 : ℤ) < (X : ℤ) ^ 2 := by positivity
    interval_cases Y <;> norm_num at h <;> linarith
  · exact no_sol_of_sieve (a := 4) (d := 1) (b := 3) (lo := 7) (hi := 16) (fuel := 4)
      (mods := [8, 9, 5, 11, 13]) (by decide) (by norm_num) (by decide) (by omega) hlt
      (X := X) (Y := Y) (by rw [h]; ring)

/-- Equation `eq.2.16` (`lem.2.3`) has no positive integer solutions. -/
theorem eq2_16_no_sol {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : (X : ℤ) ^ 2 = (Y : ℤ) ^ 6 - 8 * Y ^ 3 + 12 * Y ^ 2 - 6 * Y + 1) : False := by
  let F : ℤ[X] := Polynomial.X ^ 6 - 8 * Polynomial.X ^ 3 + 12 * Polynomial.X ^ 2 -
    6 * Polynomial.X + 1
  let Q : ℤ[X] := 4
  let R : ℤ[X] := 12 * Polynomial.X ^ 2 - 6 * Polynomial.X - 15
  have hlt : Y < 6 := lt_lem22Bound_of_sub (F := F) (Q := Q) (R := R) (n := 3) (by norm_num)
    (by dsimp only [Q]; compute_degree!)
    (by dsimp only [R]; simp) (by dsimp only [R]; compute_degree!)
    (by dsimp only [F, Q, R]; ring) eq2_16_lem22Bound hX hY
    (by dsimp only [F]; simpa [eval_add, eval_sub, eval_pow, eval_mul, eval_X,
      eval_ofNat, eval_one] using h)
  by_cases hY2 : Y < 2
  · have : Y = 1 := by omega
    subst this; norm_num at h; linarith [sq_pos_of_pos (Int.natCast_pos.mpr hX)]
  · exact no_sol_of_sieve (a := 6) (d := 1) (b := 3) (lo := 2) (hi := 6) (fuel := 2)
      (mods := [8, 5, 11]) (by decide) (by norm_num) (by decide) (by omega) hlt
      (X := X) (Y := Y) (by rw [h]; ring)

/-- Equation `eq.2.17` (`lem.2.3`) has no positive integer solutions. -/
theorem eq2_17_no_sol {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : (X : ℤ) ^ 2 =
      (Y : ℤ) ^ 6 - 32 * Y ^ 5 + 80 * Y ^ 4 - 80 * Y ^ 3 + 40 * Y ^ 2 - 10 * Y + 1) :
    False := by
  let F : ℤ[X] := Polynomial.X ^ 6 - 32 * Polynomial.X ^ 5 + 80 * Polynomial.X ^ 4 -
    80 * Polynomial.X ^ 3 + 40 * Polynomial.X ^ 2 - 10 * Polynomial.X + 1
  let Q : ℤ[X] := 16 * Polynomial.X ^ 2 + 88 * Polynomial.X + 1448
  let R : ℤ[X] := -54040 * Polynomial.X ^ 2 - 254858 * Polynomial.X - 2096703
  have hlt : Y < 27041 := lt_lem22Bound_of_sub (F := F) (Q := Q) (R := R) (n := 3)
    (by norm_num) (by dsimp only [Q]; compute_degree!)
    (by dsimp only [R]; simp) (by dsimp only [R]; compute_degree!)
    (by dsimp only [F, Q, R]; ring)
    (by dsimp only [Q, R]; convert eq2_17_lem22Bound using 2; ring)
    hX hY (by dsimp only [F]; simpa [eval_add, eval_sub, eval_pow, eval_mul, eval_X,
      eval_ofNat, eval_one] using h)
  by_cases hY30 : Y < 30
  · have hsmall : (List.range 30).all (fun y ↦ y < 1 || decide (f17Val y ≤ 0)) = true := by
      decide
    have hle0 := List.all_eq_true.mp hsmall Y (List.mem_range.mpr hY30)
    have hnot1 : decide (Y < 1) = false := decide_eq_false (by omega)
    rw [hnot1, Bool.false_or, decide_eq_true_eq] at hle0
    have hf : f17Val (Y : ℤ) = (X : ℤ) ^ 2 := by dsimp only [f17Val]; linarith
    have hXpos : (0 : ℤ) < (X : ℤ) ^ 2 := by positivity
    linarith
  · by_cases hY1200 : Y < 1200
    · exact no_sol_of_sieve (a := 6) (d := 1) (b := 5) (lo := 30) (hi := 1200) (fuel := 11)
        (mods := [8, 9, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]) (by decide) (by norm_num)
        (by decide) (by omega) hY1200 (X := X) (Y := Y) (by rw [h]; ring)
    · exact eq2_17_range_no_sol (X := (X : ℤ)) (Y := (Y : ℤ)) (by omega) (by omega)
        (by dsimp only [f17Val]; exact h)

/-- Equation `eq.2.18` (`lem.2.3`) has no positive integer solutions. -/
theorem eq2_18_no_sol {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : (X : ℤ) ^ 2 =
      (Y : ℤ) ^ 8 - 32 * Y ^ 5 + 80 * Y ^ 4 - 80 * Y ^ 3 + 40 * Y ^ 2 - 10 * Y + 1) :
    False := by
  let F : ℤ[X] := Polynomial.X ^ 8 - 32 * Polynomial.X ^ 5 + 80 * Polynomial.X ^ 4 -
    80 * Polynomial.X ^ 3 + 40 * Polynomial.X ^ 2 - 10 * Polynomial.X + 1
  let Q : ℤ[X] := -16 * Polynomial.X + 40
  let R : ℤ[X] := -80 * Polynomial.X ^ 3 - 216 * Polynomial.X ^ 2 + 1270 * Polynomial.X - 1599
  have hlt : Y < 43 := lt_lem22Bound_of_add (F := F) (Q := Q) (R := R) (n := 4) (by norm_num)
    (by dsimp only [Q]; compute_degree!)
    (by dsimp only [R]; simp) (by dsimp only [R]; compute_degree!)
    (by dsimp only [F, Q, R]; ring)
    (by dsimp only [Q, R]; convert eq2_18_lem22Bound using 2; ring)
    hX hY (by dsimp only [F]; simpa [eval_add, eval_sub, eval_pow, eval_mul, eval_X,
      eval_ofNat, eval_one] using h)
  by_cases hY2 : Y < 2
  · have : Y = 1 := by omega
    subst this; norm_num at h; linarith [sq_pos_of_pos (Int.natCast_pos.mpr hX)]
  · exact no_sol_of_sieve (a := 8) (d := 1) (b := 5) (lo := 2) (hi := 43) (fuel := 6)
      (mods := [8, 9, 5, 7, 11, 13, 17, 23]) (by decide) (by norm_num) (by decide)
      (by omega) hlt (X := X) (Y := Y) (by rw [h]; ring)

/-- Equation `eq.2.19` (`lem.2.3`) has no positive integer solutions. -/
theorem eq2_19_no_sol {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : (X : ℤ) ^ 2 = (Y : ℤ) ^ 10 - 8 * Y ^ 6 + 12 * Y ^ 4 - 6 * Y ^ 2 + 1) : False := by
  let F : ℤ[X] := Polynomial.X ^ 10 - 8 * Polynomial.X ^ 6 + 12 * Polynomial.X ^ 4 -
    6 * Polynomial.X ^ 2 + 1
  let Q : ℤ[X] := 4 * Polynomial.X
  let R : ℤ[X] := 12 * Polynomial.X ^ 4 - 22 * Polynomial.X ^ 2 + 1
  have hlt : Y < 6 := lt_lem22Bound_of_sub (F := F) (Q := Q) (R := R) (n := 5) (by norm_num)
    (by dsimp only [Q]; compute_degree!)
    (by dsimp only [R]; simp) (by dsimp only [R]; compute_degree!)
    (by dsimp only [F, Q, R]; ring) eq2_19_lem22Bound hX hY
    (by dsimp only [F]; simpa [eval_add, eval_sub, eval_pow, eval_mul, eval_X,
      eval_ofNat, eval_one] using h)
  by_cases hY2 : Y < 2
  · have : Y = 1 := by omega
    subst this; norm_num at h; linarith [sq_pos_of_pos (Int.natCast_pos.mpr hX)]
  · exact no_sol_of_sieve (a := 10) (d := 2) (b := 3) (lo := 2) (hi := 6) (fuel := 2)
      (mods := [9, 7]) (by decide) (by norm_num) (by decide) (by omega) hlt (X := X) (Y := Y)
      (by rw [h]; ring)

/-- Equation `eq.2.20` (`lem.2.3`) has no positive integer solutions. -/
theorem eq2_20_no_sol {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : (X : ℤ) ^ 2 =
      (Y : ℤ) ^ 10 - 32 * Y ^ 5 + 80 * Y ^ 4 - 80 * Y ^ 3 + 40 * Y ^ 2 - 10 * Y + 1) :
    False := by
  let F : ℤ[X] := Polynomial.X ^ 10 - 32 * Polynomial.X ^ 5 + 80 * Polynomial.X ^ 4 -
    80 * Polynomial.X ^ 3 + 40 * Polynomial.X ^ 2 - 10 * Polynomial.X + 1
  let Q : ℤ[X] := 16
  let R : ℤ[X] := 80 * Polynomial.X ^ 4 - 80 * Polynomial.X ^ 3 + 40 * Polynomial.X ^ 2 -
    10 * Polynomial.X - 255
  have hlt : Y < 39 := lt_lem22Bound_of_sub (F := F) (Q := Q) (R := R) (n := 5) (by norm_num)
    (by dsimp only [Q]; compute_degree!)
    (by dsimp only [R]; simp) (by dsimp only [R]; compute_degree!)
    (by dsimp only [F, Q, R]; ring) eq2_20_lem22Bound hX hY
    (by dsimp only [F]; simpa [eval_add, eval_sub, eval_pow, eval_mul, eval_X,
      eval_ofNat, eval_one] using h)
  by_cases hY2 : Y < 2
  · have : Y = 1 := by omega
    subst this; norm_num at h; linarith [sq_pos_of_pos (Int.natCast_pos.mpr hX)]
  · exact no_sol_of_sieve (a := 10) (d := 1) (b := 5) (lo := 2) (hi := 39) (fuel := 6)
      (mods := [8, 7, 11, 13, 17, 19, 23]) (by decide) (by norm_num) (by decide)
      (by omega) hlt (X := X) (Y := Y) (by rw [h]; ring)

/-- Equation `eq.2.21` (`lem.2.3`) has no positive integer solutions. -/
theorem eq2_21_no_sol {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : (X : ℤ) ^ 2 =
      (Y : ℤ) ^ 14 - 32 * Y ^ 10 + 80 * Y ^ 8 - 80 * Y ^ 6 + 40 * Y ^ 4 - 10 * Y ^ 2 + 1) :
    False := by
  let F : ℤ[X] := Polynomial.X ^ 14 - 32 * Polynomial.X ^ 10 + 80 * Polynomial.X ^ 8 -
    80 * Polynomial.X ^ 6 + 40 * Polynomial.X ^ 4 - 10 * Polynomial.X ^ 2 + 1
  let Q : ℤ[X] := -16 * Polynomial.X ^ 3 + 40 * Polynomial.X
  let R : ℤ[X] := -336 * Polynomial.X ^ 6 + 1320 * Polynomial.X ^ 4 - 1610 * Polynomial.X ^ 2 + 1
  have hlt : Y < 168 := lt_lem22Bound_of_add (F := F) (Q := Q) (R := R) (n := 7) (by norm_num)
    (by dsimp only [Q]; compute_degree!)
    (by dsimp only [R]; simp) (by dsimp only [R]; compute_degree!)
    (by dsimp only [F, Q, R]; ring)
    (by dsimp only [Q, R]; convert eq2_21_lem22Bound using 2; ring)
    hX hY (by dsimp only [F]; simpa [eval_add, eval_sub, eval_pow, eval_mul, eval_X,
      eval_ofNat, eval_one] using h)
  by_cases hY3 : Y < 3
  · have hXpos : (0 : ℤ) < (X : ℤ) ^ 2 := by positivity
    interval_cases Y <;> norm_num at h <;> linarith
  · exact no_sol_of_sieve (a := 14) (d := 2) (b := 5) (lo := 3) (hi := 168) (fuel := 8)
      (mods := [5, 11, 13, 17, 19, 23, 29]) (by decide) (by norm_num) (by decide)
      (by omega) hlt (X := X) (Y := Y) (by rw [h]; ring)

/-- Equation `eq.2.22` (`lem.2.3`) has no positive integer solutions. -/
theorem eq2_22_no_sol {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : (X : ℤ) ^ 2 =
      (Y : ℤ) ^ 18 - 32 * Y ^ 10 + 80 * Y ^ 8 - 80 * Y ^ 6 + 40 * Y ^ 4 - 10 * Y ^ 2 + 1) :
    False := by
  let F : ℤ[X] := Polynomial.X ^ 18 - 32 * Polynomial.X ^ 10 + 80 * Polynomial.X ^ 8 -
    80 * Polynomial.X ^ 6 + 40 * Polynomial.X ^ 4 - 10 * Polynomial.X ^ 2 + 1
  let Q : ℤ[X] := 16 * Polynomial.X
  let R : ℤ[X] := 80 * Polynomial.X ^ 8 - 80 * Polynomial.X ^ 6 + 40 * Polynomial.X ^ 4 -
    266 * Polynomial.X ^ 2 + 1
  have hlt : Y < 40 := lt_lem22Bound_of_sub (F := F) (Q := Q) (R := R) (n := 9) (by norm_num)
    (by dsimp only [Q]; compute_degree!)
    (by dsimp only [R]; simp) (by dsimp only [R]; compute_degree!)
    (by dsimp only [F, Q, R]; ring) eq2_22_lem22Bound hX hY
    (by dsimp only [F]; simpa [eval_add, eval_sub, eval_pow, eval_mul, eval_X,
      eval_ofNat, eval_one] using h)
  by_cases hY2 : Y < 2
  · have : Y = 1 := by omega
    subst this; norm_num at h; linarith [sq_pos_of_pos (Int.natCast_pos.mpr hX)]
  · exact no_sol_of_sieve (a := 18) (d := 2) (b := 5) (lo := 2) (hi := 40) (fuel := 6)
      (mods := [9, 5, 7, 11, 13, 17, 19, 31]) (by decide) (by norm_num) (by decide)
      (by omega) hlt (X := X) (Y := Y) (by rw [h]; ring)

/-- Combined Lemma 2.3 (`lem.2.3`): none of the eight polynomial equations
– has a positive integer solution `(X, Y)`. -/
theorem lemma2_3 :
    (∀ {X Y : ℕ}, 0 < X → 0 < Y →
      (X : ℤ) ^ 2 = (Y : ℤ) ^ 4 - 8 * Y ^ 3 + 12 * Y ^ 2 - 6 * Y + 1 → False) ∧
    (∀ {X Y : ℕ}, 0 < X → 0 < Y →
      (X : ℤ) ^ 2 = (Y : ℤ) ^ 6 - 8 * Y ^ 3 + 12 * Y ^ 2 - 6 * Y + 1 → False) ∧
    (∀ {X Y : ℕ}, 0 < X → 0 < Y →
      (X : ℤ) ^ 2 = (Y : ℤ) ^ 6 - 32 * Y ^ 5 + 80 * Y ^ 4 - 80 * Y ^ 3 +
        40 * Y ^ 2 - 10 * Y + 1 → False) ∧
    (∀ {X Y : ℕ}, 0 < X → 0 < Y →
      (X : ℤ) ^ 2 = (Y : ℤ) ^ 8 - 32 * Y ^ 5 + 80 * Y ^ 4 - 80 * Y ^ 3 +
        40 * Y ^ 2 - 10 * Y + 1 → False) ∧
    (∀ {X Y : ℕ}, 0 < X → 0 < Y →
      (X : ℤ) ^ 2 = (Y : ℤ) ^ 10 - 8 * Y ^ 6 + 12 * Y ^ 4 - 6 * Y ^ 2 + 1 → False) ∧
    (∀ {X Y : ℕ}, 0 < X → 0 < Y →
      (X : ℤ) ^ 2 = (Y : ℤ) ^ 10 - 32 * Y ^ 5 + 80 * Y ^ 4 - 80 * Y ^ 3 +
        40 * Y ^ 2 - 10 * Y + 1 → False) ∧
    (∀ {X Y : ℕ}, 0 < X → 0 < Y →
      (X : ℤ) ^ 2 = (Y : ℤ) ^ 14 - 32 * Y ^ 10 + 80 * Y ^ 8 - 80 * Y ^ 6 +
        40 * Y ^ 4 - 10 * Y ^ 2 + 1 → False) ∧
    (∀ {X Y : ℕ}, 0 < X → 0 < Y →
      (X : ℤ) ^ 2 = (Y : ℤ) ^ 18 - 32 * Y ^ 10 + 80 * Y ^ 8 - 80 * Y ^ 6 +
        40 * Y ^ 4 - 10 * Y ^ 2 + 1 → False) :=
  ⟨@eq2_15_no_sol, @eq2_16_no_sol, @eq2_17_no_sol, @eq2_18_no_sol,
   @eq2_19_no_sol, @eq2_20_no_sol, @eq2_21_no_sol, @eq2_22_no_sol⟩

end Equations

end Papers.arxiv_2301_05431
