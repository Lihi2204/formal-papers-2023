module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aljoscha Meyer, "Better Prefix
   Authentication", arXiv:2308.15058v1, https://arxiv.org/abs/2308.15058v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Order.RelIso.Basic
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2308_15058.LinkingScheme
public import Papers.arxiv_2308_15058.SkipList
public import Papers.arxiv_2308_15058.AntimonotoneIso

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Counterexamples to Literal Compiled-TeX Formulations

This module proves standard-Lean-axiom counterexamples for the literal compiled-TeX discrepancies
repaired in `LinkingScheme`, `SkipList`, and `AntimonotoneIso`:

1. The literal antitone condition `n < m → f(n) ≥ f(m)` (`main.tex:480`) fails for both the
   literal `f_2` and the repaired `f_2^+` (repaired to non-crossing antimonotonicity).
2. The literal `f_2` formula (`main.tex:483-486`) has `f_2(1) = -1`, crosses at `(4, 5)`, and
   induces a digraph not isomorphic to `G_{slls2} \ ℕ` (repaired by `+1` in `f2Repaired`).
3. Omitting spine edges `((b^k, k), (b^(k-1), k-1))` (`main.tex:501-502, 606-608`) breaks
   `G_{slls2} \ ℕ ≅ G_{ls2}^+ \ ℕ` (`main.tex:517`), makes the `(4, 2) → (1, 0)` shortest path
   have length `≥ 5 ≠ 3` (`main.tex:537`), and gives positional certificate size `7 ≠ 6` at `n = 4`
   in `SLLS_3` (`main.tex:628`).
4. The third union term in the literal `E_{slls3}` display (`main.tex:608`) produces targets
   outside `V_{slls3}` (e.g., `(4, 1)` at `n = 3, k = 0`).

## Main definitions

* `f2Literal`, `gls2LiteralDigraph`: literal `f_2` formula (`main.tex:483-486`) and its digraph.
* `SkipVertex.jumpTargetNoSpine?`, `sllsInternalDigraphNoSpine`, `sllsDigraphNoSpine`,
  `sllsOutNoSpine`: skip-list digraph without spine edges (`main.tex:501-502, 606-608`).

## Main results

* `not_antitone_f2Literal`, `not_antitone_f2Repaired`: refutations of `main.tex:480`.
* `f2Literal_one_neg`, `f2Literal_crosses`, `not_relIso_slls2_gls2Literal`: refutations of
  literal `f_2` (`main.tex:483-486, 517`).
* `not_relIso_slls2NoSpine_gls2`, `slls2NoSpine_spine_dist_ge_five`,
  `slls3Literal_target_not_valid`, `slls3NoSpine_certSize_at_four`: refutations of the literal
  edge sets without spine edges (`main.tex:501-502, 517, 537, 606-608, 628`).
-/

public section

namespace Papers.arxiv_2308_15058

private theorem maxpow_eq_zero_of_not_dvd {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (h : ¬ b ∣ n) :
    maxpow b n = 0 :=
  maxpow_eq_of_dvd_of_not_dvd hb hn (by simp) (by simpa using h)

private theorem gLs2_four : gLs2 4 = 1 := by
  rw [gLs2_between (k := 3) (by omega) (by norm_num) (by norm_num)]
  simpa using gLs2_pow_sub_one (k := 1) (by omega)

private theorem gLs2_five : gLs2 5 = 1 := by
  rw [gLs2_between (k := 3) (by omega) (by norm_num) (by norm_num)]
  rw [show 5 - (2 ^ (3 - 1) - 1) = 2 by norm_num]
  rw [gLs2_between (k := 2) (by omega) (by norm_num) (by norm_num)]
  simpa using gLs2_pow_sub_one (k := 1) (by omega)

private theorem clog2_five : Nat.clog 2 5 = 3 := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (by norm_num)
  · by_contra hnot
    have hle : Nat.clog 2 5 ≤ 2 := by omega
    have := le_trans (Nat.le_pow_clog (by omega : 1 < 2) 5) (Nat.pow_le_pow_right (by omega) hle)
    omega

private theorem clog2_six : Nat.clog 2 6 = 3 := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (by norm_num)
  · by_contra hnot
    have hle : Nat.clog 2 6 ≤ 2 := by omega
    have := le_trans (Nat.le_pow_clog (by omega : 1 < 2) 6) (Nat.pow_le_pow_right (by omega) hle)
    omega

/-! ### Literal `f_2` and antitonicity counterexamples (`main.tex:480-486, 517`) -/

/-- Literal `f_2` formula from `main.tex:483-486`, valued in `ℤ` because `f_2(1) = -1` and
`f_2(2) = f_2(3) = 0`. -/
def f2Literal (n : ℕ) : ℤ :=
  let k := Nat.clog 2 (n + 1)
  if n = 2 ^ k - 1 then (n : ℤ) - ((2 : ℤ) ^ (k - 1) + 1)
  else (n : ℤ) - (2 : ℤ) ^ (gLs2 n)

/-- Digraph on `ℕ+` induced by the literal `f_2` formula of `main.tex:483-486` (keeping edges
whose target lies in `ℕ+`). -/
def gls2LiteralDigraph : Digraph ℕ+ where
  Adj u v := 1 < u ∧ (v = u - 1 ∨ (v.val : ℤ) = f2Literal u.val)

/-- Counterexample to the literal antitone condition `n < m → f(n) ≥ f(m)` of `main.tex:480`
for `f2Literal`: `4 < 5`, yet `f2Literal 4 = 2 < 3 = f2Literal 5`. -/
theorem not_antitone_f2Literal :
    ¬ ∀ n m : ℕ, 1 ≤ n → n < m → f2Literal m ≤ f2Literal n := by
  intro h
  have h45 := h 4 5 (by omega) (by omega)
  have h4 : f2Literal 4 = 2 := by unfold f2Literal; simp [clog2_five, gLs2_four]
  have h5 : f2Literal 5 = 3 := by unfold f2Literal; simp [clog2_six, gLs2_five]
  omega

/-- Counterexample to literal antitonicity (`main.tex:480`) for the repaired function `f2Repaired`:
`4 < 5`, yet `f2Repaired 4 = 3 < 4 = f2Repaired 5`. -/
theorem not_antitone_f2Repaired : ¬ ∀ n m : ℕ+, n < m → f2Repaired m ≤ f2Repaired n := by
  intro h
  have h45 := h 4 5 (by decide)
  have hmp1 : maxpow 2 1 = 0 := maxpow_one (b := 2) (by omega)
  have hmp2 : maxpow 2 2 = 1 := by simpa using maxpow_pow (b := 2) (by omega) 1
  have hmp3 : maxpow 2 3 = 0 := maxpow_eq_zero_of_not_dvd (by omega) (by omega) (by omega)
  have hpref2 : prefixInternalCount 2 2 = 3 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, prefixInternalCount_succ,
      show (1 : ℕ) = 0 + 1 by rfl, prefixInternalCount_succ, prefixInternalCount_zero, hmp1, hmp2]
  have hpref3 : prefixInternalCount 2 3 = 4 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, prefixInternalCount_succ, hpref2, hmp3]
  have hr21 : SkipVertex.rankIso 2 (by omega) (SkipVertex.vertebra 2 (by omega) 1) = 3 := by
    apply PNat.eq
    rw [SkipVertex.rankIso_val, vertebra_rankVal 2 (by omega) 1, blockSize_two]; norm_num
  have hr30 : SkipVertex.rankIso 2 (by omega) (SkipVertex.base 2 3) = 4 := by
    apply PNat.eq
    rw [SkipVertex.rankIso_val, SkipVertex.rankVal_eq, SkipVertex.base_pos, SkipVertex.base_level,
      show (3 : ℕ+).val - 1 = 2 by rfl, hpref2]
    rfl
  have hr40 : SkipVertex.rankIso 2 (by omega) (SkipVertex.base 2 4) = 5 := by
    apply PNat.eq
    rw [SkipVertex.rankIso_val, SkipVertex.rankVal_eq, SkipVertex.base_pos, SkipVertex.base_level,
      show (4 : ℕ+).val - 1 = 3 by rfl, hpref3]
    rfl
  have hj30 : (SkipVertex.base 2 3).jumpTarget? (by omega) =
      some (SkipVertex.vertebra 2 (by omega) 1) := by
    rw [SkipVertex.jumpTarget?_of_pow_lt_iff (by omega) (by simp)]
    exact ⟨by simp, by simp [hmp2]⟩
  have hj40 : (SkipVertex.base 2 4).jumpTarget? (by omega) = some (SkipVertex.base 2 3) := by
    rw [SkipVertex.jumpTarget?_of_pow_lt_iff (by omega) (by simp)]
    exact ⟨by simp, by simp [hmp3]⟩
  have hf4 : f2Repaired 4 = 3 := by
    rw [← sllsJumpPNat_two_eq_f2Repaired, ← hr30, ← sllsAntimonotoneGraph_jump,
      sllsAntimonotoneGraph_jump_rankIso 2 (by omega) hj30, hr21]
  have hf5 : f2Repaired 5 = 4 := by
    rw [← sllsJumpPNat_two_eq_f2Repaired, ← hr40, ← sllsAntimonotoneGraph_jump,
      sllsAntimonotoneGraph_jump_rankIso 2 (by omega) hj40, hr30]
  rw [hf4, hf5] at h45
  exact absurd h45 (by decide)

/-- Literal `f_2(1) = -1` lies outside `ℕ+` (`main.tex:484`). -/
theorem f2Literal_one_neg : f2Literal 1 = -1 := by
  have hc : Nat.clog 2 2 = 1 := by simpa using Nat.clog_pow 2 1 (by omega)
  unfold f2Literal
  simp [hc]

/-- Literal `f_2` violates non-crossing antimonotonicity at `(4, 5)`: `f_2(5) = 3 < 4 < 5` yet
`f_2(4) = 2 < 3 = f_2(5)` (`main.tex:483-486`). -/
theorem f2Literal_crosses :
    f2Literal 5 < 4 ∧ (4 : ℤ) < 5 ∧ f2Literal 4 < f2Literal 5 := by
  have h4 : f2Literal 4 = 2 := by unfold f2Literal; simp [clog2_five, gLs2_four]
  have h5 : f2Literal 5 = 3 := by unfold f2Literal; simp [clog2_six, gLs2_five]
  omega

/-- No positive integer `n ≥ 1` satisfies `f2Literal n = 1`. -/
private theorem f2Literal_ne_one (n : ℕ) (hn : 1 ≤ n) : f2Literal n ≠ 1 := by
  unfold f2Literal
  set k := Nat.clog 2 (n + 1)
  have hk1 : 1 ≤ k := Nat.clog_pos (by omega) (by omega)
  dsimp only
  split_ifs with hpow
  · intro heq
    have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have h1 : (n : ℤ) = (2 : ℤ) ^ k - 1 := by
      have hle : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      have hadd : n + 1 = 2 ^ k := by omega
      have haddZ : (n : ℤ) + 1 = (2 : ℤ) ^ k := by exact_mod_cast hadd
      linarith
    have hpow_eq : (2 : ℤ) ^ (k - 1) = 3 := by linarith
    have hpow_nat : 2 ^ (k - 1) = 3 := by exact_mod_cast hpow_eq
    rcases hm : k - 1 with _ | m
    · rw [hm] at hpow_nat
      norm_num at hpow_nat
    · rw [hm] at hpow_nat
      have : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (Nat.succ_ne_zero m)
      rw [hpow_nat] at this
      omega
  · intro heq
    have hgn_pos : 1 ≤ gLs2 n := by
      obtain ⟨v, hv⟩ := (SkipVertex.rankIso 2 (by omega)).surjective ⟨n, hn⟩
      have hnv : n = v.rankVal := by
        have := congrArg (fun x : ℕ+ ↦ x.val) hv
        rw [SkipVertex.rankIso_val] at this
        exact this.symm
      rw [hnv, gLs2_rankVal v]
      omega
    have hn_eq : n = 2 ^ gLs2 n + 1 := by
      have h2 : (n : ℤ) = (2 : ℤ) ^ gLs2 n + 1 := by linarith
      exact_mod_cast h2
    have hr : gLs2 n = 1 ∨ gLs2 n = 2 ∨ 3 ≤ gLs2 n := by omega
    rcases hr with hr1 | hr2 | hr3
    · rw [hr1] at hn_eq
      have : n = 3 := by omega
      subst this
      have hc : Nat.clog 2 4 = 2 := by simpa using Nat.clog_pow 2 2 (by omega)
      exact hpow (by
        change 3 = 2 ^ Nat.clog 2 (3 + 1) - 1
        rw [show 3 + 1 = 4 by rfl, hc]
        norm_num)
    · rw [hr2] at hn_eq
      have : n = 5 := by omega
      subst this
      have := gLs2_five
      omega
    · set r := gLs2 n
      have h2r : 4 ≤ 2 ^ r := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      have hlo : 2 ^ r - 1 < 2 ^ r + 1 := by omega
      have hhi : 2 ^ r + 1 < 2 ^ (r + 1) - 1 := by rw [pow_succ']; omega
      have hgr : gLs2 (2 ^ r + 1) = 1 := by
        rw [gLs2_between (k := r + 1) (by omega) (by simp only [Nat.add_sub_cancel]; exact hlo) hhi]
        have hsub : 2 ^ r + 1 - (2 ^ (r + 1 - 1) - 1) = 2 := by
          simp only [Nat.add_sub_cancel]; omega
        rw [hsub, gLs2_between (k := 2) (by omega) (by norm_num) (by norm_num)]
        simpa using gLs2_pow_sub_one (k := 1) (by omega)
      have hgr' : gLs2 (2 ^ r + 1) = r := by rw [← hn_eq]
      omega

/-- The internal digraph of `SLLS_2` is NOT isomorphic to the literal `gls2LiteralDigraph`
(`main.tex:483-486, 517`): `(1, 0)` has two distinct in-neighbors `(2, 0)` and `(2, 1)`, whereas
the unique out-degree-0 vertex `1` of `gls2LiteralDigraph` has only one in-neighbor `2`. -/
theorem not_relIso_slls2_gls2Literal :
    IsEmpty ((sllsInternalDigraph 2 (by omega)).Adj ≃r gls2LiteralDigraph.Adj) := by
  refine ⟨fun e ↦ ?_⟩
  have he1 : e (SkipVertex.base 2 1) = 1 := by
    by_contra hne
    have hgt : 1 < e (SkipVertex.base 2 1) := lt_of_le_of_ne one_le (Ne.symm hne)
    have hadj : gls2LiteralDigraph.Adj (e (SkipVertex.base 2 1))
        (e (SkipVertex.base 2 1) - 1) := ⟨hgt, Or.inl rfl⟩
    have hpre := (sllsInternalDigraph_adj_iff 2 (by omega)).mp
      (e.map_rel_iff.mp (by simpa using hadj :
        gls2LiteralDigraph.Adj (e (SkipVertex.base 2 1))
          (e (e.symm (e (SkipVertex.base 2 1) - 1)))))
    rcases hpre with hp | hj
    · exact absurd hp (by rw [SkipVertex.predInternal?_eq_none_iff.mpr (by simp)]; simp)
    · exact absurd hj (by rw [(SkipVertex.jumpTarget?_eq_none_iff (by omega) _).mpr rfl]; simp)
  have hadj_20 : (sllsInternalDigraph 2 (by omega)).Adj
      (SkipVertex.base 2 2) (SkipVertex.base 2 1) := by
    rw [sllsInternalDigraph_adj_iff]
    right
    rw [SkipVertex.jumpTarget?_of_pow_lt_iff (by omega) (by simp)]
    exact ⟨by simp, by simp [maxpow_one (b := 2) (by omega)]⟩
  have hadj_21 : (sllsInternalDigraph 2 (by omega)).Adj
      (SkipVertex.vertebra 2 (by omega) 1) (SkipVertex.base 2 1) := by
    rw [sllsInternalDigraph_adj_iff]
    have hv0 : SkipVertex.vertebra 2 (by omega) 0 = SkipVertex.base 2 1 :=
      SkipVertex.ext (by simp) (by simp)
    exact Or.inr (hv0 ▸ SkipVertex.jumpTarget?_vertebra (by omega) 0)
  have h2_uniq : ∀ m : ℕ+, gls2LiteralDigraph.Adj m 1 → m = 2 := by
    rintro m ⟨hm1, hpred | hjump⟩
    · apply PNat.eq
      have h1 := congrArg (fun x : ℕ+ ↦ x.val) hpred
      rw [PNat.sub_coe] at h1
      simp only [hm1, ↓reduceIte, PNat.one_coe] at h1
      have : 1 < m.val := hm1
      rw [PNat.val_ofNat]
      omega
    · exact absurd hjump.symm (f2Literal_ne_one m.val m.pos)
  have h1 := h2_uniq (e (SkipVertex.base 2 2)) (he1 ▸ e.map_rel_iff.mpr hadj_20)
  have h2 := h2_uniq (e (SkipVertex.vertebra 2 (by omega) 1)) (he1 ▸ e.map_rel_iff.mpr hadj_21)
  have hveq : SkipVertex.base 2 2 = SkipVertex.vertebra 2 (by omega) 1 :=
    e.injective (h1.trans h2.symm)
  have hlev := congrArg SkipVertex.level hveq
  simp at hlev

/-! ### Counterexamples for omitting spine edges (`main.tex:501-502, 517, 537, 606-608, 628`) -/

/-- Literal skip-list jump target without spine edges `((b ^ k, k), (b ^ (k - 1), k - 1))`
(`main.tex:501-502, 606-608`). -/
def SkipVertex.jumpTargetNoSpine? {b : ℕ} (hb : 2 ≤ b) (v : SkipVertex b) : Option (SkipVertex b) :=
  if h : b ^ v.level < v.pos then
    some (SkipVertex.top b hb ⟨v.pos - b ^ v.level, Nat.sub_pos_of_lt h⟩)
  else
    none

/-- Internal digraph of `SLLS_b` without spine edges (`main.tex:501-502`). -/
def sllsInternalDigraphNoSpine (b : ℕ) (hb : 2 ≤ b) : Digraph (SkipVertex b) where
  Adj u w := u.predInternal? = some w ∨ u.jumpTargetNoSpine? hb = some w

/-- Full digraph of `SLLS_b` (including sinks) without spine edges (`main.tex:501-502`). -/
def sllsDigraphNoSpine (b : ℕ) (hb : 2 ≤ b) : Digraph (SllsVertex b) where
  Adj
    | Sum.inl u, w => w = u.predTarget ∨ ∃ v', u.jumpTargetNoSpine? hb = some v' ∧ w = Sum.inl v'
    | Sum.inr _, _ => False

/-- Out-neighbor `Finset` of each vertex in `sllsDigraphNoSpine b hb`. -/
def sllsOutNoSpine (b : ℕ) (hb : 2 ≤ b) : SllsVertex b → Finset (SllsVertex b)
  | Sum.inl v =>
    match v.jumpTargetNoSpine? hb with
    | none => {v.predTarget}
    | some v' => {v.predTarget, Sum.inl v'}
  | Sum.inr _ => ∅

/-- `sllsOutNoSpine b hb` enumerates the exact out-neighbors in `sllsDigraphNoSpine b hb`. -/
theorem sllsDigraphNoSpine_adj_iff_mem_out (b : ℕ) (hb : 2 ≤ b) (u w : SllsVertex b) :
    (sllsDigraphNoSpine b hb).Adj u w ↔ w ∈ sllsOutNoSpine b hb u := by
  cases u with
  | inr _ => simp [sllsDigraphNoSpine, sllsOutNoSpine]
  | inl v =>
    simp only [sllsDigraphNoSpine, sllsOutNoSpine]
    cases hj : v.jumpTargetNoSpine? hb with
    | none => simp
    | some v' => simp

/-- Step characterization for `sllsInternalDigraphNoSpine`. -/
private theorem sllsNoSpine_adj_iff {b : ℕ} (hb : 2 ≤ b) (u w : SkipVertex b) :
    (sllsInternalDigraphNoSpine b hb).Adj u w ↔
      (w.pos = u.pos ∧ w.level + 1 = u.level) ∨
      (b ^ u.level < u.pos ∧ w.pos = u.pos - b ^ u.level ∧
        w.level = maxpow b (u.pos - b ^ u.level)) := by
  constructor
  · rintro (hpr | hj)
    · obtain ⟨hl, hpos, hlev⟩ := SkipVertex.predInternal?_eq_some_iff.mp hpr
      exact Or.inl ⟨hpos, by omega⟩
    · unfold SkipVertex.jumpTargetNoSpine? at hj
      split_ifs at hj with hgt
      simp only [Option.some.injEq] at hj
      subst hj
      let m : ℕ+ := ⟨u.pos - b ^ u.level, Nat.sub_pos_of_lt hgt⟩
      exact Or.inr ⟨hgt, SkipVertex.top_pos b hb m, SkipVertex.top_level b hb m⟩
  · rintro (⟨hpos, hlev⟩ | ⟨hgt, hpos, hlev⟩)
    · left
      rw [SkipVertex.predInternal?_eq_some_iff]
      exact ⟨by omega, hpos, by omega⟩
    · right
      unfold SkipVertex.jumpTargetNoSpine?
      simp only [hgt, ↓reduceDIte, Option.some.injEq]
      let m : ℕ+ := ⟨u.pos - b ^ u.level, Nat.sub_pos_of_lt hgt⟩
      exact SkipVertex.ext ((SkipVertex.top_pos b hb m).trans hpos.symm)
        ((SkipVertex.top_level b hb m).trans hlev.symm)

/-- Every internal edge of `sllsInternalDigraphNoSpine b hb` strictly decreases `rankVal`. -/
private theorem sllsNoSpine_adj_rank_lt {b : ℕ} (hb : 2 ≤ b) {u w : SkipVertex b}
    (h : (sllsInternalDigraphNoSpine b hb).Adj u w) : w.rankVal < u.rankVal := by
  rcases h with hp | hj
  · exact SkipVertex.rankVal_strictMono hb (SkipVertex.predInternal?_lt hp)
  · unfold SkipVertex.jumpTargetNoSpine? at hj
    split_ifs at hj with hgt
    have hj' : u.jumpTarget? hb = some w := by
      rw [SkipVertex.jumpTarget?_of_pow_lt_iff hb hgt]
      simp only [Option.some.injEq] at hj
      subst hj
      let m : ℕ+ := ⟨u.pos - b ^ u.level, Nat.sub_pos_of_lt hgt⟩
      exact ⟨SkipVertex.top_pos b hb m, SkipVertex.top_level b hb m⟩
    exact SkipVertex.rankVal_strictMono hb (SkipVertex.jumpTarget?_lt hb hj')

/-- Omitting spine edges breaks `G_{slls2} \ ℕ ≅ G_{ls2}^+ \ ℕ` (`main.tex:501-502, 517`): in
`sllsInternalDigraphNoSpine 2`, the unique out-degree-0 vertex `(1, 0)` has only one in-neighbor
`(2, 0)`, whereas `1` in `gls2AntimonotoneGraph` has two in-neighbors `2` and `3`. -/
theorem not_relIso_slls2NoSpine_gls2 :
    IsEmpty ((sllsInternalDigraphNoSpine 2 (by omega)).Adj ≃r
      gls2AntimonotoneGraph.digraph.Adj) := by
  refine ⟨fun e ↦ ?_⟩
  have he1 : e.symm 1 = SkipVertex.base 2 1 := by
    by_contra hne
    have hadj : ∃ w, (sllsInternalDigraphNoSpine 2 (by omega)).Adj (e.symm 1) w := by
      by_cases hlev : 0 < (e.symm 1).level
      · refine ⟨⟨(e.symm 1).pos, (e.symm 1).level - 1, (e.symm 1).pos_pos,
            dvd_trans (pow_dvd_pow 2 (Nat.sub_le _ _)) (e.symm 1).pow_dvd⟩, Or.inl ?_⟩
        rw [SkipVertex.predInternal?_eq_some_iff]; exact ⟨hlev, rfl, rfl⟩
      · have hl0 : (e.symm 1).level = 0 := by omega
        have hpos : 1 < (e.symm 1).pos := by
          by_contra hnot
          have h1 : (e.symm 1).pos = 1 := le_antisymm (not_lt.mp hnot) (e.symm 1).pos_pos
          exact hne (SkipVertex.ext (by simp [h1]) (by simp [hl0]))
        refine ⟨SkipVertex.top 2 (by omega) ⟨(e.symm 1).pos - 1, by omega⟩, Or.inr ?_⟩
        unfold SkipVertex.jumpTargetNoSpine?
        have hgt : 2 ^ (e.symm 1).level < (e.symm 1).pos := by rw [hl0, pow_zero]; exact hpos
        simp only [hgt, ↓reduceDIte, Option.some.injEq]
        exact SkipVertex.ext (by simp [hl0]) (by simp [hl0])
    rcases hadj with ⟨w, hw⟩
    have hmap := e.map_rel_iff.mpr hw
    rw [e.apply_symm_apply, AntimonotoneGraph.digraph_adj_iff] at hmap
    exact lt_irrefl 1 hmap.1
  have h2_adj : gls2AntimonotoneGraph.digraph.Adj 2 1 :=
    (AntimonotoneGraph.digraph_adj_iff (A := gls2AntimonotoneGraph)).mpr ⟨by decide, Or.inl rfl⟩
  have h3_adj : gls2AntimonotoneGraph.digraph.Adj 3 1 := by
    rw [AntimonotoneGraph.digraph_adj_iff]
    refine ⟨by decide, Or.inr ?_⟩
    have h3 : (SkipVertex.rankIso 2 (by omega)) (SkipVertex.vertebra 2 (by omega) 1) = 3 := by
      apply PNat.eq
      rw [SkipVertex.rankIso_val, vertebra_rankVal 2 (by omega) 1, blockSize_two]
      norm_num
    rw [← h3, gls2AntimonotoneGraph_jump, ← sllsJumpPNat_two_eq_f2Repaired]
    have hj := sllsAntimonotoneGraph_jump_rankIso 2 (by omega)
      (SkipVertex.jumpTarget?_vertebra (by omega) 0)
    rw [sllsAntimonotoneGraph_jump] at hj
    have hv0 : SkipVertex.vertebra 2 (by omega) 0 = SkipVertex.base 2 1 :=
      SkipVertex.ext (by simp) (by simp)
    rw [hv0, SkipVertex.rankIso_base_one] at hj
    exact hj.symm
  have huniq : ∀ u : SkipVertex 2,
      (sllsInternalDigraphNoSpine 2 (by omega)).Adj u (SkipVertex.base 2 1) →
        u = SkipVertex.base 2 2 := by
    intro u hu
    rw [sllsNoSpine_adj_iff] at hu
    rcases hu with ⟨hpos, hlev⟩ | ⟨hgt, hpos, _⟩
    · simp only [SkipVertex.base_pos, SkipVertex.base_level, PNat.val_ofNat] at hpos hlev
      have h2 := u.pow_level_le_pos
      have : 2 ≤ 2 ^ u.level := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ u.level := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · simp only [SkipVertex.base_pos, PNat.val_ofNat] at hpos
      have hlev0 : u.level = 0 := by
        by_contra hne
        have h2 : 2 ∣ 2 ^ u.level := dvd_pow_self 2 hne
        have h2u : 2 ∣ u.pos := dvd_trans h2 u.pow_dvd
        have h2sub : 2 ∣ u.pos - 2 ^ u.level := Nat.dvd_sub h2u h2
        rw [← hpos] at h2sub
        have := Nat.le_of_dvd (by omega) h2sub
        omega
      rw [hlev0, pow_zero] at hpos hgt
      exact SkipVertex.ext (by simp only [SkipVertex.base_pos, PNat.val_ofNat]; omega)
        (by simp [hlev0])
  have h2_eq := huniq (e.symm 2) (he1 ▸ e.symm.map_rel_iff.mpr h2_adj)
  have h3_eq := huniq (e.symm 3) (he1 ▸ e.symm.map_rel_iff.mpr h3_adj)
  have h23 : (2 : ℕ+) = 3 := e.symm.injective (h2_eq.trans h3_eq.symm)
  exact absurd h23 (by decide)

/-- Omitting spine edges makes the shortest path from `(4, 2)` to `(1, 0)` have at least `5`
vertices (not `3` as claimed in `main.tex:537`). -/
theorem slls2NoSpine_spine_dist_ge_five (p : List (SkipVertex 2))
    (hp : (sllsInternalDigraphNoSpine 2 (by omega)).IsDipath
      (SkipVertex.vertebra 2 (by omega) 2) (SkipVertex.base 2 1) p) : 5 ≤ p.length := by
  have hge_from_21 : ∀ u : SkipVertex 2, u.pos = 2 → u.level = 1 →
      ∀ q, (sllsInternalDigraphNoSpine 2 (by omega)).IsDipath u (SkipVertex.base 2 1) q →
        3 ≤ q.length := by
    intro u hup hul q hq
    cases q with
    | nil => exact absurd rfl (isDipath_ne_nil hq)
    | cons a rest =>
      cases rest with
      | nil =>
        have h1 : a = u := Option.some.inj hq.2.1
        have h2 : a = SkipVertex.base 2 1 := Option.some.inj hq.2.2.1
        have := congrArg SkipVertex.pos (h1.symm.trans h2)
        simp at this; omega
      | cons c cs =>
        rw [isDipath_cons_cons_iff] at hq
        rcases hq with ⟨rfl, _, hac, hrest⟩
        have hc := (sllsNoSpine_adj_iff (by omega) u c).mp hac
        have hcpos : c.pos = 2 := by
          rcases hc with ⟨h1, _⟩ | ⟨hgt, _, _⟩
          · omega
          · rw [hul, pow_one] at hgt; omega
        cases cs with
        | nil =>
          have h1 : c = SkipVertex.base 2 1 := Option.some.inj hrest.2.2.1
          have := congrArg SkipVertex.pos h1
          simp at this; omega
        | cons d ds => simp
  have hge_from_40 : ∀ u : SkipVertex 2, u.pos = 4 → u.level = 0 →
      ∀ q, (sllsInternalDigraphNoSpine 2 (by omega)).IsDipath u (SkipVertex.base 2 1) q →
        4 ≤ q.length := by
    intro u hup hul q hq
    cases q with
    | nil => exact absurd rfl (isDipath_ne_nil hq)
    | cons a rest =>
      cases rest with
      | nil =>
        have h1 : a = u := Option.some.inj hq.2.1
        have h2 : a = SkipVertex.base 2 1 := Option.some.inj hq.2.2.1
        have := congrArg SkipVertex.pos (h1.symm.trans h2)
        simp at this; omega
      | cons c cs =>
        rw [isDipath_cons_cons_iff] at hq
        rcases hq with ⟨rfl, _, hac, hrest⟩
        have hc := (sllsNoSpine_adj_iff (by omega) u c).mp hac
        have hcp : c.pos = 3 ∧ c.level = 0 := by
          rcases hc with ⟨_, hl⟩ | ⟨_, hp1, hl1⟩
          · omega
          · rw [hup, hul, pow_zero] at hp1 hl1
            exact ⟨by omega, by
              rw [hl1]; exact maxpow_eq_zero_of_not_dvd (by omega) (by omega) (by omega)⟩
        cases cs with
        | nil =>
          have h1 : c = SkipVertex.base 2 1 := Option.some.inj hrest.2.2.1
          have := congrArg SkipVertex.pos h1
          simp at this; omega
        | cons d ds =>
          rw [isDipath_cons_cons_iff] at hrest
          rcases hrest with ⟨_, _, hcd, hrest2⟩
          have hd := (sllsNoSpine_adj_iff (by omega) c d).mp hcd
          have hdp : d.pos = 2 ∧ d.level = 1 := by
            rcases hd with ⟨_, hl⟩ | ⟨_, hp1, hl1⟩
            · omega
            · rw [hcp.1, hcp.2, pow_zero] at hp1 hl1
              exact ⟨by omega, by
                rw [hl1]; simpa using maxpow_pow (b := 2) (by omega) 1⟩
          have h3 := hge_from_21 d hdp.1 hdp.2 (d :: ds) hrest2
          simp only [List.length_cons] at h3 ⊢; omega
  cases p with
  | nil => exact absurd rfl (isDipath_ne_nil hp)
  | cons a rest =>
    cases rest with
    | nil =>
      have h1 : a = SkipVertex.vertebra 2 (by omega) 2 := Option.some.inj hp.2.1
      have h2 : a = SkipVertex.base 2 1 := Option.some.inj hp.2.2.1
      have := congrArg SkipVertex.pos (h1.symm.trans h2)
      simp at this
    | cons c cs =>
      rw [isDipath_cons_cons_iff] at hp
      rcases hp with ⟨rfl, _, hac, hrest⟩
      have hc := (sllsNoSpine_adj_iff (by omega) _ c).mp hac
      have hcp : c.pos = 4 ∧ c.level = 1 := by
        rcases hc with ⟨hp1, hl1⟩ | ⟨hgt, _, _⟩
        · simp only [SkipVertex.vertebra_pos, SkipVertex.vertebra_level] at hp1 hl1; omega
        · simp only [SkipVertex.vertebra_pos, SkipVertex.vertebra_level] at hgt; omega
      cases cs with
      | nil =>
        have h1 : c = SkipVertex.base 2 1 := Option.some.inj hrest.2.2.1
        have := congrArg SkipVertex.pos h1
        simp at this; omega
      | cons d ds =>
        rw [isDipath_cons_cons_iff] at hrest
        rcases hrest with ⟨_, _, hcd, hrest2⟩
        have hd := (sllsNoSpine_adj_iff (by omega) c d).mp hcd
        rcases hd with ⟨hp1, hl1⟩ | ⟨_, hp1, hl1⟩
        · have h4 := hge_from_40 d (by omega) (by omega) (d :: ds) hrest2
          simp only [List.length_cons] at h4 ⊢; omega
        · rw [hcp.1, hcp.2, pow_one] at hp1 hl1
          have hdl : d.level = 1 := by rw [hl1]; simpa using maxpow_pow (b := 2) (by omega) 1
          have h3 := hge_from_21 d (by omega) hdl (d :: ds) hrest2
          simp only [List.length_cons] at h3 ⊢; omega

/-- Counterexample to the third union term `((n + 2 · 3^k, k), (n + 3^k, maxpow_3(n)))` in the
literal `E_{slls3}` display (`main.tex:608`): at `n = 3, k = 0`, the target `(4, 1)` fails
`3 ^ 1 ∣ 4` and hence does not belong to `V_{slls3}`. -/
theorem slls3Literal_target_not_valid : ¬ 3 ^ maxpow 3 3 ∣ (3 + 3 ^ 0) := by
  have h3 : maxpow 3 3 = 1 := by simpa using maxpow_pow (b := 3) (by omega) 1
  rw [h3]
  norm_num

/-- Counterexample showing that omitting spine edges in `SLLS_3` breaks the `3 ⌈log_3 n⌉`
positional certificate size claim (`main.tex:606-608, 628`): at `n = 4` (`t = 2`,
`3 ⌈log_3 4⌉ = 6`), the union of the shortest paths `(9, 2) → (4, 0)`, `(4, 0) → (3, 1)`, and
`(3, 1) → (1, 0)` in `sllsDigraphNoSpine 3` has out-neighborhood of cardinality `7 ≠ 6`. -/
theorem slls3NoSpine_certSize_at_four :
    let v92 : SkipVertex 3 := SkipVertex.vertebra 3 (by omega) 2
    let v91 : SkipVertex 3 := ⟨9, 1, by omega, by norm_num⟩
    let v61 : SkipVertex 3 := ⟨6, 1, by omega, by norm_num⟩
    let v60 : SkipVertex 3 := SkipVertex.base 3 6
    let v50 : SkipVertex 3 := SkipVertex.base 3 5
    let v40 : SkipVertex 3 := SkipVertex.base 3 4
    let v31 : SkipVertex 3 := SkipVertex.vertebra 3 (by omega) 1
    let v30 : SkipVertex 3 := SkipVertex.base 3 3
    let v20 : SkipVertex 3 := SkipVertex.base 3 2
    let v10 : SkipVertex 3 := SkipVertex.base 3 1
    let p1 : List (SkipVertex 3) := [v92, v91, v61, v60, v50, v40]
    let p2 : List (SkipVertex 3) := [v40, v31]
    let p3 : List (SkipVertex 3) := [v31, v30, v20, v10]
    let pool : Finset (SllsVertex 3) := (p1.toFinset ∪ p2.toFinset ∪ p3.toFinset).image Sum.inl
    IsShortestDipath (sllsInternalDigraphNoSpine 3 (by omega)) v92 v40 p1 ∧
    IsShortestDipath (sllsInternalDigraphNoSpine 3 (by omega)) v40 v31 p2 ∧
    IsShortestDipath (sllsInternalDigraphNoSpine 3 (by omega)) v31 v10 p3 ∧
    (outNeighborhoodFinset (sllsOutNoSpine 3 (by omega)) pool).card = 7 ∧
    (outNeighborhoodFinset (sllsOutNoSpine 3 (by omega)) pool).card ≠ 3 * Nat.clog 3 4 := by
  intro v92 v91 v61 v60 v50 v40 v31 v30 v20 v10 p1 p2 p3 pool
  have hmp1 : maxpow 3 1 = 0 := maxpow_one (b := 3) (by omega)
  have hmp2 : maxpow 3 2 = 0 := maxpow_eq_zero_of_not_dvd (by omega) (by omega) (by omega)
  have hmp3 : maxpow 3 3 = 1 := by simpa using maxpow_pow (b := 3) (by omega) 1
  have hmp4 : maxpow 3 4 = 0 := maxpow_eq_zero_of_not_dvd (by omega) (by omega) (by omega)
  have hmp5 : maxpow 3 5 = 0 := maxpow_eq_zero_of_not_dvd (by omega) (by omega) (by omega)
  have hmp6 : maxpow 3 6 = 1 := maxpow_eq_of_dvd_of_not_dvd (by omega) (by omega)
    (by norm_num) (by norm_num)
  have hadj_92_91 : (sllsInternalDigraphNoSpine 3 (by omega)).Adj v92 v91 :=
    (sllsNoSpine_adj_iff (by omega) v92 v91).mpr (Or.inl ⟨by simp [v92, v91], by simp [v92, v91]⟩)
  have hadj_91_61 : (sllsInternalDigraphNoSpine 3 (by omega)).Adj v91 v61 :=
    (sllsNoSpine_adj_iff (by omega) v91 v61).mpr
      (Or.inr ⟨by norm_num [v91], by norm_num [v91, v61], by simp [v91, v61, hmp6]⟩)
  have hadj_61_60 : (sllsInternalDigraphNoSpine 3 (by omega)).Adj v61 v60 :=
    (sllsNoSpine_adj_iff (by omega) v61 v60).mpr (Or.inl ⟨by simp [v61, v60], by simp [v61, v60]⟩)
  have hadj_60_50 : (sllsInternalDigraphNoSpine 3 (by omega)).Adj v60 v50 :=
    (sllsNoSpine_adj_iff (by omega) v60 v50).mpr
      (Or.inr ⟨by simp [v60], by simp [v60, v50], by simp [v60, v50, hmp5]⟩)
  have hadj_50_40 : (sllsInternalDigraphNoSpine 3 (by omega)).Adj v50 v40 :=
    (sllsNoSpine_adj_iff (by omega) v50 v40).mpr
      (Or.inr ⟨by simp [v50], by simp [v50, v40], by simp [v50, v40, hmp4]⟩)
  have hadj_40_31 : (sllsInternalDigraphNoSpine 3 (by omega)).Adj v40 v31 :=
    (sllsNoSpine_adj_iff (by omega) v40 v31).mpr
      (Or.inr ⟨by simp [v40], by simp [v40, v31], by simp [v40, v31, hmp3]⟩)
  have hadj_31_30 : (sllsInternalDigraphNoSpine 3 (by omega)).Adj v31 v30 :=
    (sllsNoSpine_adj_iff (by omega) v31 v30).mpr (Or.inl ⟨by simp [v31, v30], by simp [v31, v30]⟩)
  have hadj_30_20 : (sllsInternalDigraphNoSpine 3 (by omega)).Adj v30 v20 :=
    (sllsNoSpine_adj_iff (by omega) v30 v20).mpr
      (Or.inr ⟨by simp [v30], by simp [v30, v20], by simp [v30, v20, hmp2]⟩)
  have hadj_20_10 : (sllsInternalDigraphNoSpine 3 (by omega)).Adj v20 v10 :=
    (sllsNoSpine_adj_iff (by omega) v20 v10).mpr
      (Or.inr ⟨by simp [v20], by simp [v20, v10], by simp [v20, v10, hmp1]⟩)
  have hdip1 : (sllsInternalDigraphNoSpine 3 (by omega)).IsDipath v92 v40 p1 :=
    isDipath_of_chain_measure (fun v ↦ v.rankVal) (fun _ _ h ↦ sllsNoSpine_adj_rank_lt (by omega) h)
      rfl rfl (by simp [p1, hadj_92_91, hadj_91_61, hadj_61_60, hadj_60_50, hadj_50_40])
  have hdip2 : (sllsInternalDigraphNoSpine 3 (by omega)).IsDipath v40 v31 p2 :=
    isDipath_of_chain_measure (fun v ↦ v.rankVal) (fun _ _ h ↦ sllsNoSpine_adj_rank_lt (by omega) h)
      rfl rfl (by simp [p2, hadj_40_31])
  have hdip3 : (sllsInternalDigraphNoSpine 3 (by omega)).IsDipath v31 v10 p3 :=
    isDipath_of_chain_measure (fun v ↦ v.rankVal) (fun _ _ h ↦ sllsNoSpine_adj_rank_lt (by omega) h)
      rfl rfl (by simp [p3, hadj_31_30, hadj_30_20, hadj_20_10])
  have hpos_mono : ∀ (u w : SkipVertex 3) q,
      (sllsInternalDigraphNoSpine 3 (by omega)).IsDipath u w q → w.pos ≤ u.pos := by
    intro u w q hq
    induction q generalizing u with
    | nil => exact absurd rfl (isDipath_ne_nil hq)
    | cons a rest ih =>
      cases rest with
      | nil =>
        have h1 : a = u := Option.some.inj hq.2.1
        have h2 : a = w := Option.some.inj hq.2.2.1
        rw [h1.symm.trans h2]
      | cons c cs =>
        rw [isDipath_cons_cons_iff] at hq
        rcases hq with ⟨rfl, _, hac, hrest⟩
        have hle := ih c hrest
        rcases (sllsNoSpine_adj_iff (by omega) u c).mp hac with ⟨hp1, _⟩ | ⟨_, hp1, _⟩
        · omega
        · exact le_trans hle (hp1 ▸ Nat.sub_le _ _)
  have hshort1 : IsShortestDipath (sllsInternalDigraphNoSpine 3 (by omega)) v92 v40 p1 := by
    refine ⟨hdip1, fun q hq ↦ ?_⟩
    change 6 ≤ q.length
    have hge_pos_diff : ∀ (u : SkipVertex 3) q',
        (sllsInternalDigraphNoSpine 3 (by omega)).IsDipath u v40 q' →
          u.pos ≤ 9 → u.level = 0 → u.pos - 4 + 1 ≤ q'.length := by
      intro u q' hq' hle9 hl0
      induction hlen : q'.length using Nat.strong_induction_on generalizing u q' with
      | ind L ih =>
        cases q' with
        | nil => exact absurd rfl (isDipath_ne_nil hq')
        | cons a rest =>
          cases rest with
          | nil =>
            have h1 : a = u := Option.some.inj hq'.2.1
            have h2 : a = v40 := Option.some.inj hq'.2.2.1
            have : u.pos = 4 := by simpa [v40] using congrArg SkipVertex.pos (h1.symm.trans h2)
            simp only [List.length_singleton] at hlen
            omega
          | cons c cs =>
            rw [isDipath_cons_cons_iff] at hq'
            rcases hq' with ⟨rfl, _, hac, hrest⟩
            rcases (sllsNoSpine_adj_iff (by omega) u c).mp hac with ⟨_, hl⟩ | ⟨_, hp1, hl1⟩
            · omega
            · rw [hl0, pow_zero] at hp1 hl1
              have hcpos : c.pos = u.pos - 1 := hp1
              have hge4 : 4 ≤ c.pos := by
                simpa [v40] using hpos_mono c v40 (c :: cs) hrest
              by_cases hcl0 : c.level = 0
              · have hrec := ih (c :: cs).length
                  (by simp only [List.length_cons] at hlen ⊢; omega)
                  c (c :: cs) hrest (by omega) hcl0 rfl
                simp only [List.length_cons] at hlen hrec ⊢; omega
              · have hc6 : c.pos = 6 ∧ c.level = 1 := by
                  have h3 : 3 ∣ c.pos :=
                    dvd_trans (pow_dvd_pow 3 (by omega : 1 ≤ c.level)) c.pow_dvd
                  have h6 : c.pos = 6 := by omega
                  rw [← hcpos, h6, hmp6] at hl1
                  exact ⟨h6, hl1⟩
                cases cs with
                | nil =>
                  have h1 : c = v40 := Option.some.inj hrest.2.2.1
                  have := congrArg SkipVertex.pos h1; simp [v40] at this; omega
                | cons d ds =>
                  rw [isDipath_cons_cons_iff] at hrest
                  rcases hrest with ⟨_, _, hcd, hrest2⟩
                  rcases (sllsNoSpine_adj_iff (by omega) c d).mp hcd with ⟨hdp, hdl⟩ | ⟨_, hdp, _⟩
                  · have hrec := ih (d :: ds).length
                      (by simp only [List.length_cons] at hlen ⊢; omega)
                      d (d :: ds) hrest2 (by omega) (by omega) rfl
                    simp only [List.length_cons] at hlen hrec ⊢; omega
                  · rw [hc6.1, hc6.2, pow_one] at hdp
                    have := hpos_mono d v40 (d :: ds) hrest2
                    simp [v40] at this; omega
    cases q with
    | nil => exact absurd rfl (isDipath_ne_nil hq)
    | cons a rest =>
      cases rest with
      | nil =>
        have h1 : a = v92 := Option.some.inj hq.2.1
        have h2 : a = v40 := Option.some.inj hq.2.2.1
        have := congrArg SkipVertex.pos (h1.symm.trans h2)
        simp [v92, v40] at this
      | cons c cs =>
        rw [isDipath_cons_cons_iff] at hq
        rcases hq with ⟨rfl, _, hac, hrest⟩
        have hc : c.pos = 9 ∧ c.level = 1 := by
          rcases (sllsNoSpine_adj_iff (by omega) v92 c).mp hac with ⟨hp1, hl1⟩ | ⟨hgt, _, _⟩
          · simp [v92] at hp1 hl1; omega
          · simp [v92] at hgt
        cases cs with
        | nil =>
          have h1 : c = v40 := Option.some.inj hrest.2.2.1
          have := congrArg SkipVertex.pos h1; simp [v40] at this; omega
        | cons d ds =>
          rw [isDipath_cons_cons_iff] at hrest
          rcases hrest with ⟨_, _, hcd, hrest2⟩
          rcases (sllsNoSpine_adj_iff (by omega) c d).mp hcd with ⟨hdp, hdl⟩ | ⟨_, hdp, hdl⟩
          · have hge := hge_pos_diff d (d :: ds) hrest2 (by omega) (by omega)
            simp only [List.length_cons] at hge ⊢; omega
          · rw [hc.1, hc.2, pow_one] at hdp hdl
            have hd6 : d.pos = 6 ∧ d.level = 1 :=
              ⟨by omega, by rw [hdl, show 9 - 3 = 6 by norm_num, hmp6]⟩
            cases ds with
            | nil =>
              have h1 : d = v40 := Option.some.inj hrest2.2.2.1
              have := congrArg SkipVertex.pos h1; simp [v40] at this; omega
            | cons e es =>
              rw [isDipath_cons_cons_iff] at hrest2
              rcases hrest2 with ⟨_, _, hde, hrest3⟩
              rcases (sllsNoSpine_adj_iff (by omega) d e).mp hde with ⟨hep, hel⟩ | ⟨_, hep, _⟩
              · have hge := hge_pos_diff e (e :: es) hrest3 (by omega) (by omega)
                simp only [List.length_cons] at hge ⊢; omega
              · rw [hd6.1, hd6.2, pow_one] at hep
                have := hpos_mono e v40 (e :: es) hrest3
                simp [v40] at this; omega
  have hshort2 : IsShortestDipath (sllsInternalDigraphNoSpine 3 (by omega)) v40 v31 p2 := by
    refine ⟨hdip2, fun q hq ↦ ?_⟩
    cases q with
    | nil => exact absurd rfl (isDipath_ne_nil hq)
    | cons a rest =>
      cases rest with
      | nil =>
        have h1 : a = v40 := Option.some.inj hq.2.1
        have h2 : a = v31 := Option.some.inj hq.2.2.1
        have := congrArg SkipVertex.pos (h1.symm.trans h2)
        simp [v40, v31] at this
      | cons _ _ => simp [p2]
  have hshort3 : IsShortestDipath (sllsInternalDigraphNoSpine 3 (by omega)) v31 v10 p3 := by
    refine ⟨hdip3, fun q hq ↦ ?_⟩
    change 4 ≤ q.length
    cases q with
    | nil => exact absurd rfl (isDipath_ne_nil hq)
    | cons a rest =>
      cases rest with
      | nil =>
        have h1 : a = v31 := Option.some.inj hq.2.1
        have h2 : a = v10 := Option.some.inj hq.2.2.1
        have := congrArg SkipVertex.pos (h1.symm.trans h2)
        simp [v31, v10] at this
      | cons c cs =>
        rw [isDipath_cons_cons_iff] at hq
        rcases hq with ⟨rfl, _, hac, hrest⟩
        have hc : c.pos = 3 ∧ c.level = 0 := by
          rcases (sllsNoSpine_adj_iff (by omega) v31 c).mp hac with ⟨hp1, hl1⟩ | ⟨hgt, _, _⟩
          · simp [v31] at hp1 hl1; omega
          · simp [v31] at hgt
        cases cs with
        | nil =>
          have h1 : c = v10 := Option.some.inj hrest.2.2.1
          have := congrArg SkipVertex.pos h1; simp [v10] at this; omega
        | cons d ds =>
          rw [isDipath_cons_cons_iff] at hrest
          rcases hrest with ⟨_, _, hcd, hrest2⟩
          have hd : d.pos = 2 := by
            rcases (sllsNoSpine_adj_iff (by omega) c d).mp hcd with ⟨_, hl1⟩ | ⟨_, hp1, _⟩
            · omega
            · rw [hc.1, hc.2, pow_zero] at hp1; omega
          cases ds with
          | nil =>
            have h1 : d = v10 := Option.some.inj hrest2.2.2.1
            have := congrArg SkipVertex.pos h1; simp [v10] at this; omega
          | cons _ _ => simp
  have hcard : (outNeighborhoodFinset (sllsOutNoSpine 3 (by omega)) pool).card = 7 := by
    let v90 : SkipVertex 3 := SkipVertex.base 3 9
    let target : Finset (SllsVertex 3) :=
      {Sum.inl v90, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6}
    have hpool_eq : pool = {Sum.inl v92, Sum.inl v91, Sum.inl v61, Sum.inl v60, Sum.inl v50,
        Sum.inl v40, Sum.inl v31, Sum.inl v30, Sum.inl v20, Sum.inl v10} := by
      ext x
      simp only [pool, p1, p2, p3, Finset.mem_image, Finset.mem_union, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      aesop
    have hbase_pred : ∀ m : ℕ+, (SkipVertex.base 3 m).predTarget = Sum.inr m := by
      intro m
      rw [SkipVertex.predTarget_of_level_zero (by simp)]
      congr 1
      exact PNat.eq (SkipVertex.base_pos 3 m)
    have hout_eq_none : ∀ u : SkipVertex 3, ¬ 3 ^ u.level < u.pos →
        sllsOutNoSpine 3 (by omega) (Sum.inl u) = {u.predTarget} := by
      intro u hnot; unfold sllsOutNoSpine SkipVertex.jumpTargetNoSpine?; simp [hnot]
    have hout_eq_some : ∀ u w : SkipVertex 3, 3 ^ u.level < u.pos →
        w.pos = u.pos - 3 ^ u.level → w.level = maxpow 3 (u.pos - 3 ^ u.level) →
        sllsOutNoSpine 3 (by omega) (Sum.inl u) = {u.predTarget, Sum.inl w} := by
      intro u w hgt hwp hwl
      have hj : u.jumpTargetNoSpine? (by omega) = some w := by
        unfold SkipVertex.jumpTargetNoSpine?
        simp only [hgt, ↓reduceDIte, Option.some.injEq]
        let m : ℕ+ := ⟨u.pos - 3 ^ u.level, Nat.sub_pos_of_lt hgt⟩
        exact SkipVertex.ext ((SkipVertex.top_pos 3 (by omega) m).trans hwp.symm)
          ((SkipVertex.top_level 3 (by omega) m).trans hwl.symm)
      simp [sllsOutNoSpine, hj]
    have hout_v92 : sllsOutNoSpine 3 (by omega) (Sum.inl v92) = {Sum.inl v91} := by
      rw [hout_eq_none v92 (by simp [v92]),
        SkipVertex.predTarget_of_predInternal (w := v91)
          (SkipVertex.predInternal?_eq_some_iff.mpr ⟨by simp [v92], by simp [v92, v91],
            by simp [v92, v91]⟩)]
    have hout_v91 : sllsOutNoSpine 3 (by omega) (Sum.inl v91) = {Sum.inl v90, Sum.inl v61} := by
      rw [hout_eq_some v91 v61 (by norm_num [v91]) (by norm_num [v91, v61])
            (by simp [v91, v61, hmp6]),
        SkipVertex.predTarget_of_predInternal (w := v90)
          (SkipVertex.predInternal?_eq_some_iff.mpr ⟨by simp [v91], by simp [v91, v90],
            by simp [v91, v90]⟩)]
    have hout_v61 : sllsOutNoSpine 3 (by omega) (Sum.inl v61) = {Sum.inl v60, Sum.inl v31} := by
      rw [hout_eq_some v61 v31 (by norm_num [v61]) (by simp [v61, v31]) (by simp [v61, v31, hmp3]),
        SkipVertex.predTarget_of_predInternal (w := v60)
          (SkipVertex.predInternal?_eq_some_iff.mpr ⟨by simp [v61], by simp [v61, v60],
            by simp [v61, v60]⟩)]
    have hout_v60 : sllsOutNoSpine 3 (by omega) (Sum.inl v60) = {Sum.inr 6, Sum.inl v50} := by
      rw [hout_eq_some v60 v50 (by simp [v60]) (by simp [v60, v50]) (by simp [v60, v50, hmp5]),
        hbase_pred 6]
    have hout_v50 : sllsOutNoSpine 3 (by omega) (Sum.inl v50) = {Sum.inr 5, Sum.inl v40} := by
      rw [hout_eq_some v50 v40 (by simp [v50]) (by simp [v50, v40]) (by simp [v50, v40, hmp4]),
        hbase_pred 5]
    have hout_v40 : sllsOutNoSpine 3 (by omega) (Sum.inl v40) = {Sum.inr 4, Sum.inl v31} := by
      rw [hout_eq_some v40 v31 (by simp [v40]) (by simp [v40, v31]) (by simp [v40, v31, hmp3]),
        hbase_pred 4]
    have hout_v31 : sllsOutNoSpine 3 (by omega) (Sum.inl v31) = {Sum.inl v30} := by
      rw [hout_eq_none v31 (by simp [v31]),
        SkipVertex.predTarget_of_predInternal (w := v30)
          (SkipVertex.predInternal?_eq_some_iff.mpr ⟨by simp [v31], by simp [v31, v30],
            by simp [v31, v30]⟩)]
    have hout_v30 : sllsOutNoSpine 3 (by omega) (Sum.inl v30) = {Sum.inr 3, Sum.inl v20} := by
      rw [hout_eq_some v30 v20 (by simp [v30]) (by simp [v30, v20]) (by simp [v30, v20, hmp2]),
        hbase_pred 3]
    have hout_v20 : sllsOutNoSpine 3 (by omega) (Sum.inl v20) = {Sum.inr 2, Sum.inl v10} := by
      rw [hout_eq_some v20 v10 (by simp [v20]) (by simp [v20, v10]) (by simp [v20, v10, hmp1]),
        hbase_pred 2]
    have hout_v10 : sllsOutNoSpine 3 (by omega) (Sum.inl v10) = {Sum.inr 1} := by
      rw [hout_eq_none v10 (by simp [v10]), hbase_pred 1]
    have hEq : outNeighborhoodFinset (sllsOutNoSpine 3 (by omega)) pool = target := by
      ext x
      rw [mem_outNeighborhoodFinset, hpool_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton, target]
      constructor
      · rintro ⟨hxnot, u, hu, hxu⟩
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hout_v92] at hxu; simp only [Finset.mem_singleton] at hxu
          exact absurd (by simp [hxu]) hxnot
        · rw [hout_v91] at hxu; simp only [Finset.mem_insert, Finset.mem_singleton] at hxu
          rcases hxu with rfl | rfl
          · exact Or.inl rfl
          · exact absurd (by simp) hxnot
        · rw [hout_v61] at hxu; simp only [Finset.mem_insert, Finset.mem_singleton] at hxu
          rcases hxu with rfl | rfl <;> exact absurd (by simp) hxnot
        · rw [hout_v60] at hxu; simp only [Finset.mem_insert, Finset.mem_singleton] at hxu
          rcases hxu with rfl | rfl
          · simp
          · exact absurd (by simp) hxnot
        · rw [hout_v50] at hxu; simp only [Finset.mem_insert, Finset.mem_singleton] at hxu
          rcases hxu with rfl | rfl
          · simp
          · exact absurd (by simp) hxnot
        · rw [hout_v40] at hxu; simp only [Finset.mem_insert, Finset.mem_singleton] at hxu
          rcases hxu with rfl | rfl
          · simp
          · exact absurd (by simp) hxnot
        · rw [hout_v31] at hxu; simp only [Finset.mem_singleton] at hxu
          exact absurd (by simp [hxu]) hxnot
        · rw [hout_v30] at hxu; simp only [Finset.mem_insert, Finset.mem_singleton] at hxu
          rcases hxu with rfl | rfl
          · simp
          · exact absurd (by simp) hxnot
        · rw [hout_v20] at hxu; simp only [Finset.mem_insert, Finset.mem_singleton] at hxu
          rcases hxu with rfl | rfl
          · simp
          · exact absurd (by simp) hxnot
        · rw [hout_v10] at hxu; simp only [Finset.mem_singleton] at hxu
          simp [hxu]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · refine ⟨?_, Sum.inl v91, by simp, by rw [hout_v91]; simp⟩
          rintro (h | h | h | h | h | h | h | h | h | h) <;>
            · have hp := congrArg SkipVertex.pos (Sum.inl.inj h)
              have hl := congrArg SkipVertex.level (Sum.inl.inj h)
              simp [v90, v92, v91, v61, v60, v50, v40, v31, v30, v20, v10] at hp hl
        · exact ⟨by simp, Sum.inl v10, by simp, by rw [hout_v10]; simp⟩
        · exact ⟨by simp, Sum.inl v20, by simp, by rw [hout_v20]; simp⟩
        · exact ⟨by simp, Sum.inl v30, by simp, by rw [hout_v30]; simp⟩
        · exact ⟨by simp, Sum.inl v40, by simp, by rw [hout_v40]; simp⟩
        · exact ⟨by simp, Sum.inl v50, by simp, by rw [hout_v50]; simp⟩
        · exact ⟨by simp, Sum.inl v60, by simp, by rw [hout_v60]; simp⟩
    rw [hEq]
    simp only [target]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  have hclog : Nat.clog 3 4 = 2 := by
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow (by norm_num)
    · by_contra hnot
      have : Nat.clog 3 4 ≤ 1 := by omega
      have := le_trans (Nat.le_pow_clog (by omega : 1 < 3) 4) (Nat.pow_le_pow_right (by omega) this)
      omega
  exact ⟨hshort1, hshort2, hshort3, hcard, by rw [hcard, hclog]; norm_num⟩

/-! ### Counterexamples for core-recursion prose notation (`main.tex:543, 561, 563, 630`) -/

/-- Counterexample witnessing the prose core-midpoint notation slips (`main.tex:543, 561, 563`)
and the top-level generation-`3` split in `SLLS_3` (`main.tex:630`):
1. At `t = 3`, `2 ^ t - t = 5` is not divisible by `2 ^ (t - 2) = 2`, so `(2^t - t, t - 2)` is
   not a valid vertex of `SLLS_2`.
2. At `t = 3`, `2 ^ t - 2 ^ (t - 1) = 4 = 2 ^ (t - 1)` is the previous vertebra position rather
   than the generation-`3` core midpoint `3 * 2 ^ (t - 2) = 6`.
3. At `t = 3` in `SLLS_3`, `3 ^ t - 2 * 3 ^ (t - 1) = 9 = 3 ^ (t - 1)` is already the previous
   vertebra position, giving two top-level blocks `(9, 18]` and `(18, 27]` at level `2`. -/
theorem core_middle_prose_counterexample :
    ¬ (2 ^ (3 - 2) ∣ 2 ^ 3 - 3) ∧
    2 ^ 3 - 2 ^ (3 - 1) = 2 ^ (3 - 1) ∧
    3 ^ 3 - 2 * 3 ^ (3 - 1) = 3 ^ (3 - 1) := by
  norm_num

end Papers.arxiv_2308_15058
