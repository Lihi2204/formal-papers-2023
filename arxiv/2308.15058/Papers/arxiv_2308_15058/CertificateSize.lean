module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aljoscha Meyer, "Better Prefix
   Authentication", arXiv:2308.15058, https://arxiv.org/abs/2308.15058. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2308_15058.CertificatePool
public import TauCeti.Combinatorics.Digraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Exact Positional Certificate Sizes and Core Recursion for `SLLS_b`

This module establishes the closed-form vertex characterization of `sllsCertPoolInternal b hb n`,
proves the exact positional certificate size `b · ⌈log_b n⌉` for every base `b ≥ 2` and `n ≥ 2`
(specializing to `2 · ⌈log_2 n⌉` for `SLLS_2` and `3 · ⌈log_3 n⌉` for `SLLS_3`,
`main.tex:537, 572, 628, 630, 681`, Table 1), and proves the exact induced-subgraph shift
isomorphism of generation core blocks (`main.tex:543-572, 630`).

## Main definitions

* `Papers.arxiv_2308_15058.lowerBound` and `upperBound`: base-`b` block endpoints around `n`.
* `Papers.arxiv_2308_15058.CoreBlock`: core/sub-core vertex block of height `h` above offset `L`.

## Main results

* `mem_descPath_iff` and `mem_ascPath_iff`: exact closed-form descriptions of the descending and
  ascending shortest paths inside generation `t = ⌈log_b n⌉`.
* `mem_sllsCertPoolInternal_iff`: exact closed-form membership characterization of
  `sllsCertPoolInternal b hb n`.
* `sllsPositionalCert_card`: exact positional certificate size `b * Nat.clog b n` for all
  `b ≥ 2` and `n ≥ 2` (`main.tex:537, 572, 628, 630, 681`).
* `sllsPositionalCert_card_one`: positional certificate size `1` for `n = 1` (Table 1).
* `slls2PositionalCert_card` and `slls3PositionalCert_card`: specializations to `SLLS_2` and
  `SLLS_3`.
* `sllsCoreBlock_shift_relIso`: exact `RelIso` between induced subgraphs on shifted core blocks
  using `TauCeti`'s `Digraph.induce` (`main.tex:543, 555, 630`).
-/

public section

namespace Papers.arxiv_2308_15058

/-! ### Base-`b` block endpoints `lowerBound` and `upperBound` -/

/-- Lower block boundary `L_k(n) = ⌊(n - 1) / b ^ k⌋ * b ^ k` (largest multiple of `b ^ k`
strictly below `n`). -/
@[expose] def lowerBound (b : ℕ) (n : ℕ+) (k : ℕ) : ℕ :=
  ((n.val - 1) / b ^ k) * b ^ k

/-- Upper block boundary `U_k(n) = (⌊(n - 1) / b ^ k⌋ + 1) * b ^ k` (smallest multiple of `b ^ k`
at least `n`). -/
@[expose] def upperBound (b : ℕ) (n : ℕ+) (k : ℕ) : ℕ :=
  ((n.val - 1) / b ^ k + 1) * b ^ k

/-- Basic arithmetic properties of `lowerBound` and `upperBound`. -/
theorem lowerBound_lt_and_le_upperBound {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) (k : ℕ) :
    lowerBound b n k < n.val ∧ n.val ≤ upperBound b n k ∧
      upperBound b n k = lowerBound b n k + b ^ k := by
  have hpow : 0 < b ^ k := Nat.pow_pos (by omega)
  have hmod : (n.val - 1) % b ^ k < b ^ k := Nat.mod_lt _ hpow
  have hdiv : ((n.val - 1) / b ^ k) * b ^ k + (n.val - 1) % b ^ k = n.val - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (n.val - 1) (b ^ k)
  have hle : ((n.val - 1) / b ^ k) * b ^ k ≤ n.val - 1 := by
    rw [mul_comm]; exact Nat.mul_div_le (n.val - 1) (b ^ k)
  have hpos : 1 ≤ n.val := n.pos
  have hsum : ((n.val - 1) / b ^ k + 1) * b ^ k = ((n.val - 1) / b ^ k) * b ^ k + b ^ k := by ring
  unfold lowerBound upperBound
  exact ⟨by omega, by omega, hsum⟩

/-- Monotonicity of `lowerBound` and `upperBound` across levels `k ≤ k'`. -/
theorem bounds_nest {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) {k k' : ℕ} (h : k ≤ k') :
    lowerBound b n k' ≤ lowerBound b n k ∧ upperBound b n k ≤ upperBound b n k' := by
  have hdvd : b ^ k ∣ b ^ k' := pow_dvd_pow b h
  obtain ⟨hlo', hhi', _⟩ := lowerBound_lt_and_le_upperBound hb n k'
  constructor
  · have hdiv_le : lowerBound b n k' / b ^ k ≤ (n.val - 1) / b ^ k :=
      Nat.div_le_div_right (by omega)
    have h1 : lowerBound b n k' = (lowerBound b n k' / b ^ k) * b ^ k :=
      (Nat.div_mul_cancel (dvd_trans hdvd (dvd_mul_left _ _))).symm
    rw [h1]
    exact Nat.mul_le_mul_right (b ^ k) hdiv_le
  · have hdvd_u : b ^ k ∣ upperBound b n k' := dvd_trans hdvd (dvd_mul_left _ _)
    have h2 : upperBound b n k' = (upperBound b n k' / b ^ k) * b ^ k :=
      (Nat.div_mul_cancel hdvd_u).symm
    have hlt_div : (n.val - 1) / b ^ k < upperBound b n k' / b ^ k := by
      have h1 : (n.val - 1) < upperBound b n k' := by omega
      by_contra hnot
      have hge : upperBound b n k' / b ^ k ≤ (n.val - 1) / b ^ k := not_lt.mp hnot
      have hmul : upperBound b n k' ≤ ((n.val - 1) / b ^ k) * b ^ k := by
        rw [h2]; exact Nat.mul_le_mul_right (b ^ k) hge
      have hdiv_le : ((n.val - 1) / b ^ k) * b ^ k ≤ n.val - 1 := by
        rw [mul_comm]; exact Nat.mul_div_le (n.val - 1) (b ^ k)
      omega
    rw [h2]
    exact Nat.mul_le_mul_right (b ^ k) hlt_div

/-- Divisibility of `lowerBound` by `b ^ k`. -/
theorem pow_dvd_lowerBound (b : ℕ) (n : ℕ+) (k : ℕ) : b ^ k ∣ lowerBound b n k :=
  dvd_mul_left _ _

/-- Divisibility of `upperBound` by `b ^ k`. -/
theorem pow_dvd_upperBound (b : ℕ) (n : ℕ+) (k : ℕ) : b ^ k ∣ upperBound b n k :=
  dvd_mul_left _ _

/-- No multiple of `b ^ (k + 1)` lies strictly between `lowerBound b n (k + 1)` and
`upperBound b n (k + 1)`. -/
theorem not_pow_succ_dvd_between {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) (k m : ℕ)
    (h1 : lowerBound b n (k + 1) < m) (h2 : m < upperBound b n (k + 1)) :
    ¬ b ^ (k + 1) ∣ m := by
  intro hdvd
  have hsub := Nat.dvd_sub hdvd (pow_dvd_lowerBound b n (k + 1))
  have hge := Nat.le_of_dvd (by omega) hsub
  have hu := (lowerBound_lt_and_le_upperBound hb n (k + 1)).2.2
  omega

/-- If `b ^ k ∣ m` and `lowerBound b n (k + 1) < m < upperBound b n (k + 1)`, then
`maxpow b m = k`. -/
theorem maxpow_eq_of_between {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) {k m : ℕ}
    (hdvd : b ^ k ∣ m) (h1 : lowerBound b n (k + 1) < m) (h2 : m < upperBound b n (k + 1)) :
    maxpow b m = k :=
  maxpow_eq_of_dvd_of_not_dvd hb (by omega) hdvd (not_pow_succ_dvd_between hb n k m h1 h2)

/-- At generation `t = generation b n ≥ 1`, `lowerBound b n t = 0` and
`upperBound b n t = b ^ t`. -/
theorem bounds_at_generation {b : ℕ} (hb : 2 ≤ b) {n : ℕ+} (hn : 1 < n) :
    lowerBound b n (generation b n) = 0 ∧
      upperBound b n (generation b n) = b ^ generation b n := by
  obtain ⟨_, hhi⟩ := generation_bounds hb hn
  have hdiv : (n.val - 1) / b ^ generation b n = 0 :=
    Nat.div_eq_of_lt (by have := n.pos; omega)
  simp [lowerBound, upperBound, hdiv]

/-- At generation `t = generation b n ≥ 1`, `b ^ (t - 1) ≤ lowerBound b n (t - 1)`. -/
theorem pow_pred_le_lowerBound_pred {b : ℕ} (hb : 2 ≤ b) {n : ℕ+} (hn : 1 < n) :
    b ^ (generation b n - 1) ≤ lowerBound b n (generation b n - 1) := by
  obtain ⟨hlo, _⟩ := generation_bounds hb hn
  have hq : 1 ≤ (n.val - 1) / b ^ (generation b n - 1) :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (by omega)
  unfold lowerBound
  calc b ^ (generation b n - 1) = 1 * b ^ (generation b n - 1) := (one_mul _).symm
    _ ≤ ((n.val - 1) / b ^ (generation b n - 1)) * b ^ (generation b n - 1) :=
      Nat.mul_le_mul_right _ hq

/-! ### Exact closed-form characterizations of descending, ascending, and full certificate pools -/

/-- Block of `b` vertices `(L + (j + 1) * b ^ k, k)` for `j ∈ 0 .. b - 1`. -/
private def levelBlock (b : ℕ) (hb : 2 ≤ b) (L k : ℕ) (hL : b ^ k ∣ L) : Finset (SkipVertex b) :=
  (Finset.range b).image (fun j ↦
    ⟨L + (j + 1) * b ^ k, k,
      by have : 0 < b ^ k := Nat.pow_pos (by omega); positivity,
      Nat.dvd_add hL (dvd_mul_left _ _)⟩)

private theorem mem_levelBlock_iff {b : ℕ} (hb : 2 ≤ b) {L k : ℕ} (hL : b ^ k ∣ L)
    (v : SkipVertex b) :
    v ∈ levelBlock b hb L k hL ↔
      v.level = k ∧ L < v.pos ∧ v.pos ≤ L + b ^ (k + 1) := by
  unfold levelBlock
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    have hpow : 0 < b ^ k := Nat.pow_pos (by omega)
    have hmul_pos : 0 < (j + 1) * b ^ k := Nat.mul_pos (Nat.succ_pos j) hpow
    have hmul_le : (j + 1) * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right _ hj
    refine ⟨rfl, by dsimp only; omega, ?_⟩
    rw [pow_succ']
    dsimp only
    omega
  · rintro ⟨hlev, hlo, hhi⟩
    have hpow : 0 < b ^ k := Nat.pow_pos (by omega)
    have hsub : b ^ k ∣ v.pos - L := Nat.dvd_sub (hlev ▸ v.pow_dvd) hL
    set q := (v.pos - L) / b ^ k
    have hq_mul : q * b ^ k = v.pos - L := Nat.div_mul_cancel hsub
    have hq_pos : 1 ≤ q := by
      by_contra hnot
      have hq0 : q = 0 := Nat.lt_one_iff.mp (not_le.mp hnot)
      rw [hq0, zero_mul] at hq_mul
      omega
    have hq_le : q ≤ b := by
      by_contra hnot
      have hgt : b + 1 ≤ q := by omega
      have hmul : (b + 1) * b ^ k ≤ q * b ^ k := Nat.mul_le_mul_right _ hgt
      rw [pow_succ'] at hhi
      have : b * b ^ k + b ^ k ≤ v.pos - L := by
        calc b * b ^ k + b ^ k = (b + 1) * b ^ k := by ring
          _ ≤ q * b ^ k := hmul
          _ = v.pos - L := hq_mul
      omega
    refine ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩
    apply SkipVertex.ext
    · change L + (q - 1 + 1) * b ^ k = v.pos
      have : q - 1 + 1 = q := by omega
      rw [this, hq_mul]
      omega
    · exact hlev.symm

/-- Explicit finite vertex set of the descending path `P((b ^ t, t), (n, 0))` for `n ≥ 2`. -/
private def descFinset (b : ℕ) (hb : 2 ≤ b) (n : ℕ+) : Finset (SkipVertex b) :=
  let t := generation b n
  {SkipVertex.vertebra b hb t} ∪
    (Finset.range t).biUnion (fun k ↦
      (levelBlock b hb (lowerBound b n (k + 1)) k
        (dvd_trans (pow_dvd_pow b (Nat.le_succ k)) (pow_dvd_lowerBound b n (k + 1)))).filter
        (fun v ↦ upperBound b n k ≤ v.pos))

private theorem mem_descFinset_iff {b : ℕ} (hb : 2 ≤ b) {n : ℕ+} (_hn : 1 < n)
    (v : SkipVertex b) :
    v ∈ descFinset b hb n ↔
      v = SkipVertex.vertebra b hb (generation b n) ∨
        (v.level < generation b n ∧
          upperBound b n v.level ≤ v.pos ∧ v.pos ≤ upperBound b n (v.level + 1)) := by
  unfold descFinset
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨k, hk, hvblock, hge⟩)
    · exact Or.inl rfl
    · rw [mem_levelBlock_iff] at hvblock
      rcases hvblock with ⟨rfl, _, hhi⟩
      have hu := (lowerBound_lt_and_le_upperBound hb n (v.level + 1)).2.2
      exact Or.inr ⟨hk, hge, hu.symm ▸ hhi⟩
  · rintro (rfl | ⟨hk, hge, hle⟩)
    · exact Or.inl rfl
    · right
      refine ⟨v.level, hk, ?_, hge⟩
      rw [mem_levelBlock_iff]
      have hu := (lowerBound_lt_and_le_upperBound hb n (v.level + 1)).2.2
      have hlo_lt := (lowerBound_lt_and_le_upperBound hb n (v.level + 1)).1
      have hhi_ge := (lowerBound_lt_and_le_upperBound hb n v.level).2.1
      exact ⟨rfl, by omega, hu ▸ hle⟩

/-- Exact characterization of the descending shortest path `sllsShortestPath (b^t, t) (n, 0)`. -/
theorem mem_descPath_iff {b : ℕ} (hb : 2 ≤ b) {n : ℕ+} (hn : 1 < n) (v : SkipVertex b) :
    v ∈ sllsShortestPath b hb (SkipVertex.vertebra b hb (generation b n)) (SkipVertex.base b n) ↔
      v = SkipVertex.vertebra b hb (generation b n) ∨
        (v.level < generation b n ∧
          upperBound b n v.level ≤ v.pos ∧ v.pos ≤ upperBound b n (v.level + 1)) := by
  have ht_pos : 0 < generation b n := Nat.clog_pos (by omega) hn
  obtain ⟨hlo_t, hhi_t⟩ := generation_bounds hb hn
  obtain ⟨_, hUt⟩ := bounds_at_generation hb hn
  have hbase_le : SkipVertex.base b n ≤ SkipVertex.vertebra b hb (generation b n) := by
    rw [SkipVertex.le_iff]
    simp only [SkipVertex.base_pos, SkipVertex.base_level, SkipVertex.vertebra_pos,
      SkipVertex.vertebra_level]
    rcases eq_or_lt_of_le hhi_t with heq | hlt
    · exact Or.inr ⟨heq, Nat.zero_le _⟩
    · exact Or.inl hlt
  have hS_vt : SkipVertex.vertebra b hb (generation b n) ∈ descFinset b hb n :=
    (mem_descFinset_iff hb hn _).mpr (Or.inl rfl)
  rw [← mem_descFinset_iff hb hn v]
  have hbase_le_all : ∀ z ∈ descFinset b hb n, SkipVertex.base b n ≤ z ∧
      z ≤ SkipVertex.vertebra b hb (generation b n) := by
    intro z hz
    rw [mem_descFinset_iff hb hn] at hz
    rcases hz with rfl | ⟨hk, hge, hle⟩
    · exact ⟨hbase_le, le_refl _⟩
    · have hnz : n.val ≤ z.pos := le_trans (lowerBound_lt_and_le_upperBound hb n z.level).2.1 hge
      have hzt : z.pos ≤ b ^ generation b n := by
        have hnest := (bounds_nest hb n (show z.level + 1 ≤ generation b n by omega)).2
        exact le_trans hle (hUt ▸ hnest)
      refine ⟨?_, ?_⟩
      · rw [SkipVertex.le_iff]
        simp only [SkipVertex.base_pos, SkipVertex.base_level]
        rcases eq_or_lt_of_le hnz with heq | hlt
        · exact Or.inr ⟨heq, Nat.zero_le _⟩
        · exact Or.inl hlt
      · rw [SkipVertex.le_iff]
        simp only [SkipVertex.vertebra_pos, SkipVertex.vertebra_level]
        rcases eq_or_lt_of_le hzt with heq | hlt
        · exact Or.inr ⟨heq, le_of_lt hk⟩
        · exact Or.inl hlt
  have hstep : ∀ u ∈ descFinset b hb n, SkipVertex.base b n < u →
      sllsGreedyStep b hb (SkipVertex.base b n) u ∈ descFinset b hb n ∧
      SkipVertex.base b n ≤ sllsGreedyStep b hb (SkipVertex.base b n) u ∧
      sllsGreedyStep b hb (SkipVertex.base b n) u < u ∧
      ∀ z ∈ descFinset b hb n,
        ¬ (sllsGreedyStep b hb (SkipVertex.base b n) u < z ∧ z < u) := by
    intro u hu hnu
    rw [mem_descFinset_iff hb hn] at hu
    rcases hu with rfl | ⟨hk, hge, hle⟩
    · let p : SkipVertex b :=
        ⟨b ^ generation b n, generation b n - 1, Nat.pow_pos (by omega),
          pow_dvd_pow b (Nat.sub_le _ 1)⟩
      have hj : (SkipVertex.vertebra b hb (generation b n)).jumpTarget? hb =
          some (SkipVertex.vertebra b hb (generation b n - 1)) := by
        have hsucc : generation b n = (generation b n - 1) + 1 := by omega
        conv_lhs => rw [hsucc]
        exact SkipVertex.jumpTarget?_vertebra hb (generation b n - 1)
      have hnotle : ¬ SkipVertex.base b n ≤ SkipVertex.vertebra b hb (generation b n - 1) := by
        rw [SkipVertex.le_iff]
        simp only [SkipVertex.base_pos, SkipVertex.base_level, SkipVertex.vertebra_pos,
          SkipVertex.vertebra_level]
        omega
      have hpi : (SkipVertex.vertebra b hb (generation b n)).predInternal? = some p := by
        rw [SkipVertex.predInternal?_eq_some_iff]
        simp [ht_pos, p]
      have hstep_eq := sllsGreedyStep_of_jump_lt b hb hj hnotle hpi
      rw [hstep_eq]
      have hpS : p ∈ descFinset b hb n := by
        rw [mem_descFinset_iff hb hn]
        right
        have hpt : generation b n - 1 + 1 = generation b n := by omega
        refine ⟨by dsimp only [p]; omega, ?_, ?_⟩
        · change upperBound b n (generation b n - 1) ≤ b ^ generation b n
          exact hUt ▸ (bounds_nest hb n (Nat.sub_le _ 1)).2
        · change b ^ generation b n ≤ upperBound b n (generation b n - 1 + 1)
          rw [hpt, hUt]
      refine ⟨hpS, (hbase_le_all p hpS).1, ?_, ?_⟩
      · rw [SkipVertex.lt_iff]
        exact Or.inr ⟨by simp [p], by simp [p]; omega⟩
      · intro z _ ⟨h1, h2⟩
        rw [SkipVertex.lt_iff] at h1 h2
        simp only [SkipVertex.vertebra_pos, SkipVertex.vertebra_level, p] at h1 h2
        omega
    · rcases eq_or_lt_of_le hge with hU_eq | hU_lt
      · have hkpos : 0 < u.level := by
          by_contra hnot
          have hk0 : u.level = 0 := by omega
          have hu0 : upperBound b n 0 = n.val := by
            unfold upperBound; simp; have := n.pos; omega
          have hup : u.pos = n.val := by rw [← hU_eq, hk0, hu0]
          have hueq : u = SkipVertex.base b n :=
            SkipVertex.ext (by simpa using hup) (by simpa using hk0)
          exact ne_of_gt hnu hueq
        let p : SkipVertex b :=
          ⟨u.pos, u.level - 1, u.pos_pos, dvd_trans (pow_dvd_pow b (Nat.sub_le _ _)) u.pow_dvd⟩
        have hpi : u.predInternal? = some p := by
          rw [SkipVertex.predInternal?_eq_some_iff]
          exact ⟨hkpos, rfl, rfl⟩
        have hstep_eq : sllsGreedyStep b hb (SkipVertex.base b n) u = p := by
          cases hj : u.jumpTarget? hb with
          | none =>
            have h1 := (SkipVertex.jumpTarget?_eq_none_iff hb u).mp hj
            have : u.level = 0 := by rw [h1, SkipVertex.base_level]
            omega
          | some w =>
            have hw_lt : w.pos < n.val := by
              by_cases hgt : b ^ u.level < u.pos
              · have hwpos := ((SkipVertex.jumpTarget?_of_pow_lt_iff hb hgt).mp hj).1
                have hrel := lowerBound_lt_and_le_upperBound hb n u.level
                omega
              · have hu_eq : u.pos = b ^ u.level := le_antisymm (not_lt.mp hgt) u.pow_level_le_pos
                rw [SkipVertex.jumpTarget?_of_pow_eq hb hu_eq hkpos, Option.some.injEq] at hj
                have hwpos : w.pos = b ^ (u.level - 1) := by
                  rw [← hj, SkipVertex.vertebra_pos]
                have hpow_le : b ^ (u.level - 1) ≤ b ^ (generation b n - 1) :=
                  Nat.pow_le_pow_right (by omega) (by omega)
                omega
            have hnotle : ¬ SkipVertex.base b n ≤ w := by
              rw [SkipVertex.le_iff]
              simp only [SkipVertex.base_pos, SkipVertex.base_level]
              omega
            exact sllsGreedyStep_of_jump_lt b hb hj hnotle hpi
        rw [hstep_eq]
        have hpS : p ∈ descFinset b hb n := by
          rw [mem_descFinset_iff hb hn]
          right
          have hsub : u.level - 1 + 1 = u.level := by omega
          refine ⟨by dsimp only [p]; omega, ?_, ?_⟩
          · change upperBound b n (u.level - 1) ≤ u.pos
            rw [← hU_eq]
            exact (bounds_nest hb n (Nat.sub_le _ _)).2
          · change u.pos ≤ upperBound b n (u.level - 1 + 1)
            rw [hsub, ← hU_eq]
        refine ⟨hpS, (hbase_le_all p hpS).1, ?_, ?_⟩
        · rw [SkipVertex.lt_iff]; exact Or.inr ⟨rfl, by simp [p]; omega⟩
        · intro z _ ⟨h1, h2⟩
          rw [SkipVertex.lt_iff] at h1 h2
          simp only [p] at h1 h2
          omega
      · have hdiff_ge : b ^ u.level ≤ u.pos - upperBound b n u.level :=
          Nat.le_of_dvd (by omega) (Nat.dvd_sub u.pow_dvd (pow_dvd_upperBound b n u.level))
        have hsub_ge_U : upperBound b n u.level ≤ u.pos - b ^ u.level := by omega
        have hlo_lt_sub : lowerBound b n (u.level + 1) < u.pos - b ^ u.level := by
          have h1 := (lowerBound_lt_and_le_upperBound hb n (u.level + 1)).1
          have h2 := (lowerBound_lt_and_le_upperBound hb n u.level).2.1
          omega
        have hsub_lt_U1 : u.pos - b ^ u.level < upperBound b n (u.level + 1) := by
          have hpow : 0 < b ^ u.level := Nat.pow_pos (by omega)
          omega
        have hpow_lt_u : b ^ u.level < u.pos := by
          have hge1 : 1 ≤ upperBound b n u.level :=
            le_trans n.pos (lowerBound_lt_and_le_upperBound hb n u.level).2.1
          omega
        have hmp : maxpow b (u.pos - b ^ u.level) = u.level :=
          maxpow_eq_of_between hb n (Nat.dvd_sub u.pow_dvd (dvd_refl _)) hlo_lt_sub hsub_lt_U1
        let w : SkipVertex b :=
          ⟨u.pos - b ^ u.level, u.level, by omega, Nat.dvd_sub u.pow_dvd (dvd_refl _)⟩
        have hj : u.jumpTarget? hb = some w :=
          (SkipVertex.jumpTarget?_of_pow_lt_iff hb hpow_lt_u).mpr ⟨rfl, hmp.symm⟩
        have hnw : SkipVertex.base b n ≤ w := by
          have h1 := (lowerBound_lt_and_le_upperBound hb n u.level).2.1
          rw [SkipVertex.le_iff]
          simp only [SkipVertex.base_pos, SkipVertex.base_level, w]
          rcases eq_or_lt_of_le (le_trans h1 hsub_ge_U) with heq | hlt
          · exact Or.inr ⟨heq, Nat.zero_le _⟩
          · exact Or.inl hlt
        have hstep_eq := sllsGreedyStep_of_jump_ge b hb hj hnw
        rw [hstep_eq]
        have hwS : w ∈ descFinset b hb n := by
          rw [mem_descFinset_iff hb hn]
          exact Or.inr ⟨hk, hsub_ge_U, le_of_lt hsub_lt_U1⟩
        refine ⟨hwS, hnw, SkipVertex.jumpTarget?_lt hb hj, ?_⟩
        intro z hz ⟨h1, h2⟩
        rw [mem_descFinset_iff hb hn] at hz
        rcases hz with rfl | ⟨_, _, hzle⟩
        · exact not_lt_of_ge (hbase_le_all u ((mem_descFinset_iff hb hn _).mpr
            (Or.inr ⟨hk, hge, hle⟩))).2 h2
        · have hpos_ge : w.pos ≤ z.pos := by
            rw [SkipVertex.lt_iff] at h1; omega
          have hpos_le : z.pos ≤ u.pos := by
            rw [SkipVertex.lt_iff] at h2; omega
          rcases lt_trichotomy z.level u.level with hlt | heq | hgt
          · have hnest := (bounds_nest hb n (show z.level + 1 ≤ u.level by omega)).2
            have hz_le_w : z.pos ≤ w.pos := le_trans hzle (le_trans hnest hsub_ge_U)
            rw [SkipVertex.lt_iff] at h1
            simp only [w] at h1 hz_le_w hpos_ge
            omega
          · rw [SkipVertex.lt_iff] at h1 h2
            simp only [w] at h1
            have hzw : u.pos - b ^ u.level < z.pos := by omega
            have hzu : z.pos < u.pos := by omega
            have hdvd : b ^ u.level ∣ u.pos - z.pos := Nat.dvd_sub u.pow_dvd (heq ▸ z.pow_dvd)
            have hge_diff : b ^ u.level ≤ u.pos - z.pos := Nat.le_of_dvd (by omega) hdvd
            omega
          · have hdvd1 : b ^ (u.level + 1) ∣ z.pos :=
              dvd_trans (pow_dvd_pow b (Nat.succ_le_of_lt hgt)) z.pow_dvd
            have hz_lt_U1 : z.pos < upperBound b n (u.level + 1) := by
              rw [SkipVertex.lt_iff] at h2
              omega
            have hz_gt_L1 : lowerBound b n (u.level + 1) < z.pos :=
              lt_of_lt_of_le hlo_lt_sub hpos_ge
            exact not_pow_succ_dvd_between hb n u.level z.pos hz_gt_L1 hz_lt_U1 hdvd1
  have horb := mem_sllsShortestPath_iff_of_immediate_step b hb (SkipVertex.base b n)
    (descFinset b hb n) hstep hS_vt hbase_le v
  rw [horb]
  exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, hbase_le_all v hv⟩⟩

/-- Explicit finite vertex set of the ascending path `P((n, 0), (b ^ (t - 1), t - 1))` for
`n ≥ 2`. -/
private def ascFinset (b : ℕ) (hb : 2 ≤ b) (n : ℕ+) : Finset (SkipVertex b) :=
  let t := generation b n
  {SkipVertex.base b n, SkipVertex.vertebra b hb (t - 1)} ∪
    (Finset.range t).biUnion (fun k ↦
      (levelBlock b hb (lowerBound b n (k + 1)) k
        (dvd_trans (pow_dvd_pow b (Nat.le_succ k)) (pow_dvd_lowerBound b n (k + 1)))).filter
        (fun v ↦ v.pos < upperBound b n k ∧ (k = t - 1 → b ^ (t - 1) < v.pos)))

private theorem mem_ascFinset_iff {b : ℕ} (hb : 2 ≤ b) {n : ℕ+} (_hn : 1 < n) (v : SkipVertex b) :
    v ∈ ascFinset b hb n ↔
      v = SkipVertex.base b n ∨
      v = SkipVertex.vertebra b hb (generation b n - 1) ∨
        (v.level < generation b n ∧
          lowerBound b n (v.level + 1) < v.pos ∧
          v.pos < upperBound b n v.level ∧
          (v.level = generation b n - 1 → b ^ (generation b n - 1) < v.pos)) := by
  unfold ascFinset
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
    Finset.mem_range, Finset.mem_filter]
  constructor
  · rintro ((rfl | rfl) | ⟨k, hk, hvblock, hlt, htop⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rw [mem_levelBlock_iff] at hvblock
      rcases hvblock with ⟨rfl, hlo, _⟩
      exact Or.inr (Or.inr ⟨hk, hlo, hlt, htop⟩)
  · rintro (rfl | rfl | ⟨hk, hlo, hlt, htop⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · right
      refine ⟨v.level, hk, ?_, hlt, htop⟩
      rw [mem_levelBlock_iff]
      have hnest := (bounds_nest hb n (show v.level ≤ v.level + 1 by omega)).2
      have hu := (lowerBound_lt_and_le_upperBound hb n (v.level + 1)).2.2
      exact ⟨rfl, hlo, by omega⟩

/-- Exact characterization of the ascending shortest path
`sllsShortestPath (n, 0) (b^(t-1), t-1)`. -/
theorem mem_ascPath_iff {b : ℕ} (hb : 2 ≤ b) {n : ℕ+} (hn : 1 < n) (v : SkipVertex b) :
    v ∈ sllsShortestPath b hb (SkipVertex.base b n)
        (SkipVertex.vertebra b hb (generation b n - 1)) ↔
      v = SkipVertex.base b n ∨
      v = SkipVertex.vertebra b hb (generation b n - 1) ∨
        (v.level < generation b n ∧
          lowerBound b n (v.level + 1) < v.pos ∧
          v.pos < upperBound b n v.level ∧
          (v.level = generation b n - 1 → b ^ (generation b n - 1) < v.pos)) := by
  have ht_pos : 0 < generation b n := Nat.clog_pos (by omega) hn
  obtain ⟨hlo_t, hhi_t⟩ := generation_bounds hb hn
  have hpred_le_L : b ^ (generation b n - 1) ≤ lowerBound b n (generation b n - 1) :=
    pow_pred_le_lowerBound_pred hb hn
  have hvtm1_lt_base : SkipVertex.vertebra b hb (generation b n - 1) < SkipVertex.base b n :=
    SkipVertex.lt_iff.mpr (Or.inl (by simpa using hlo_t))
  have hS_base : SkipVertex.base b n ∈ ascFinset b hb n :=
    (mem_ascFinset_iff hb hn _).mpr (Or.inl rfl)
  rw [← mem_ascFinset_iff hb hn v]
  have hbounds_all : ∀ z ∈ ascFinset b hb n,
      SkipVertex.vertebra b hb (generation b n - 1) ≤ z ∧ z ≤ SkipVertex.base b n := by
    intro z hz
    rw [mem_ascFinset_iff hb hn] at hz
    rcases hz with rfl | rfl | ⟨hk, hlo, hlt, htop⟩
    · exact ⟨le_of_lt hvtm1_lt_base, le_refl _⟩
    · exact ⟨le_refl _, le_of_lt hvtm1_lt_base⟩
    · have hz_lt_n : z.pos < n.val := by
        have hsub : b ^ z.level ∣ upperBound b n z.level - z.pos :=
          Nat.dvd_sub (pow_dvd_upperBound b n z.level) z.pow_dvd
        have hge : b ^ z.level ≤ upperBound b n z.level - z.pos := Nat.le_of_dvd (by omega) hsub
        have hrel := lowerBound_lt_and_le_upperBound hb n z.level
        omega
      have hz_gt_vtm1 : b ^ (generation b n - 1) < z.pos := by
        by_cases hkeq : z.level = generation b n - 1
        · exact htop hkeq
        · have hk1_le : z.level + 1 ≤ generation b n - 1 := by omega
          have hnest := (bounds_nest hb n hk1_le).1
          exact lt_of_le_of_lt (le_trans hpred_le_L hnest) hlo
      exact ⟨SkipVertex.le_iff.mpr (Or.inl (by simpa using hz_gt_vtm1)),
        SkipVertex.le_iff.mpr (Or.inl (by simpa using hz_lt_n))⟩
  have hstep : ∀ u ∈ ascFinset b hb n, SkipVertex.vertebra b hb (generation b n - 1) < u →
      sllsGreedyStep b hb (SkipVertex.vertebra b hb (generation b n - 1)) u ∈ ascFinset b hb n ∧
      SkipVertex.vertebra b hb (generation b n - 1) ≤
        sllsGreedyStep b hb (SkipVertex.vertebra b hb (generation b n - 1)) u ∧
      sllsGreedyStep b hb (SkipVertex.vertebra b hb (generation b n - 1)) u < u ∧
      ∀ z ∈ ascFinset b hb n,
        ¬ (sllsGreedyStep b hb (SkipVertex.vertebra b hb (generation b n - 1)) u < z ∧ z < u) := by
    intro u hu hvu
    have hu_ne1 : u ≠ SkipVertex.base b 1 := by
      intro heq
      subst heq
      exact not_lt_of_ge (SkipVertex.base_one_le _) hvu
    cases hj : u.jumpTarget? hb with
    | none => exact absurd ((SkipVertex.jumpTarget?_eq_none_iff hb u).mp hj) hu_ne1
    | some w =>
      have hw_ge : SkipVertex.vertebra b hb (generation b n - 1) ≤ w :=
        vertebra_barrier hb (generation b n - 1)
          ((sllsInternalDigraph_adj_iff b hb).mpr (Or.inr hj)) hvu
      have hstep_eq := sllsGreedyStep_of_jump_ge b hb hj hw_ge
      rw [hstep_eq]
      have hu_bounds := hbounds_all u hu
      have hu_pos_le_n : u.pos ≤ n.val := by
        have hle := hu_bounds.2
        rw [SkipVertex.le_iff] at hle
        simp only [SkipVertex.base_pos] at hle
        omega
      have hu_lt_t : u.level < generation b n := by
        rw [mem_ascFinset_iff hb hn] at hu
        rcases hu with rfl | rfl | ⟨hk, _, _, _⟩
        · simpa using ht_pos
        · exact absurd rfl (ne_of_gt hvu)
        · exact hk
      have hu_gt_vtm1 : b ^ (generation b n - 1) < u.pos := by
        rw [SkipVertex.lt_iff] at hvu
        simp only [SkipVertex.vertebra_pos, SkipVertex.vertebra_level] at hvu
        rcases hvu with hlt | ⟨heq, hlev⟩
        · exact hlt
        · have hle := u.level_le_maxpow hb
          rw [← heq, maxpow_pow hb (generation b n - 1)] at hle
          omega
      have hu_gt_pow : b ^ u.level < u.pos :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hu_gt_vtm1
      have hw_pos : w.pos = u.pos - b ^ u.level :=
        ((SkipVertex.jumpTarget?_of_pow_lt_iff hb hu_gt_pow).mp hj).1
      have hw_lev : w.level = maxpow b w.pos := SkipVertex.jumpTarget?_level_eq_maxpow hb hj
      have hu_lo_and_hi : lowerBound b n (u.level + 1) < u.pos ∧
          u.pos ≤ upperBound b n u.level := by
        rw [mem_ascFinset_iff hb hn] at hu
        rcases hu with rfl | rfl | ⟨_, hlo, hlt, _⟩
        · simp only [SkipVertex.base_pos, SkipVertex.base_level, zero_add]
          exact ⟨(lowerBound_lt_and_le_upperBound hb n 1).1,
            (lowerBound_lt_and_le_upperBound hb n 0).2.1⟩
        · exact absurd rfl (ne_of_gt hvu)
        · exact ⟨hlo, le_of_lt hlt⟩
      have hw_ge_L1 : lowerBound b n (u.level + 1) ≤ w.pos := by
        have hdvd := Nat.dvd_sub u.pow_dvd
          (dvd_trans (pow_dvd_pow b (Nat.le_succ u.level)) (pow_dvd_lowerBound b n (u.level + 1)))
        have hge := Nat.le_of_dvd (by omega) hdvd
        omega
      have hw_lt_Uk : w.pos < upperBound b n u.level := by
        have hpow : 0 < b ^ u.level := Nat.pow_pos (by omega)
        omega
      have hw_lt_u : w < u := SkipVertex.jumpTarget?_lt hb hj
      have hw_pos_lt_n : w.pos < n.val := by
        have hpow : 0 < b ^ u.level := Nat.pow_pos (by omega)
        omega
      have hw_mem : w ∈ ascFinset b hb n := by
        rw [mem_ascFinset_iff hb hn]
        by_cases hw_vtm1 : w.pos = b ^ (generation b n - 1)
        · right; left
          apply SkipVertex.ext (by simpa using hw_vtm1)
          rw [hw_lev, hw_vtm1, maxpow_pow hb (generation b n - 1), SkipVertex.vertebra_level]
        · have hw_gt_vtm1 : b ^ (generation b n - 1) < w.pos := by
            have hle := hw_ge
            rw [SkipVertex.le_iff] at hle
            simp only [SkipVertex.vertebra_pos] at hle
            omega
          right; right
          have hw_lt_t : w.level < generation b n := by
            by_contra hnot
            have hge : generation b n ≤ w.level := not_lt.mp hnot
            have : b ^ generation b n ≤ w.pos :=
              le_trans (Nat.pow_le_pow_right (by omega) hge) w.pow_level_le_pos
            omega
          have hw_le_Lw : w.pos ≤ lowerBound b n w.level := by
            have hdiv : w.pos / b ^ w.level ≤ (n.val - 1) / b ^ w.level :=
              Nat.div_le_div_right (by omega)
            have h1 : w.pos = (w.pos / b ^ w.level) * b ^ w.level :=
              (Nat.div_mul_cancel w.pow_dvd).symm
            rw [h1]
            exact Nat.mul_le_mul_right _ hdiv
          have hw_lt_Uw : w.pos < upperBound b n w.level := by
            have hrel := lowerBound_lt_and_le_upperBound hb n w.level
            have hpow : 0 < b ^ w.level := Nat.pow_pos (by omega)
            omega
          have hw_gt_Lw1 : lowerBound b n (w.level + 1) < w.pos := by
            have hndvd : ¬ b ^ (w.level + 1) ∣ w.pos := by
              rw [hw_lev]; exact not_pow_succ_maxpow_dvd hb w.pos_pos
            rcases eq_or_lt_of_le hw_ge_L1 with hEq | hGt
            · have hu1_le_wl : u.level + 1 ≤ w.level := by
                rw [hw_lev]
                exact (pow_dvd_iff_le_maxpow hb w.pos_pos (u.level + 1)).mp
                  (hEq ▸ pow_dvd_lowerBound b n (u.level + 1))
              have hnest := (bounds_nest hb n (show u.level + 1 ≤ w.level + 1 by omega)).1
              have hne : w.pos ≠ lowerBound b n (w.level + 1) := fun heq ↦
                hndvd (heq ▸ pow_dvd_lowerBound b n (w.level + 1))
              omega
            · have hwl_eq : w.level = u.level := by
                rw [hw_lev]
                have hw_lt_U1 : w.pos < upperBound b n (u.level + 1) :=
                  lt_of_lt_of_le hw_lt_Uk
                    (bounds_nest hb n (show u.level ≤ u.level + 1 by omega)).2
                exact maxpow_eq_of_between hb n
                  (hw_pos ▸ Nat.dvd_sub u.pow_dvd (dvd_refl _)) hGt hw_lt_U1
              rw [hwl_eq]; exact hGt
          exact ⟨hw_lt_t, hw_gt_Lw1, hw_lt_Uw, fun _ ↦ hw_gt_vtm1⟩
      refine ⟨hw_mem, hw_ge, hw_lt_u, ?_⟩
      intro z hz ⟨h1, h2⟩
      have hpos_gt : w.pos < z.pos := by
        rw [SkipVertex.lt_iff] at h1
        rcases h1 with h | ⟨heq, hlev⟩
        · exact h
        · have hzle := z.level_le_maxpow hb
          rw [← heq, ← hw_lev] at hzle
          omega
      rw [mem_ascFinset_iff hb hn] at hz
      rcases hz with rfl | rfl | ⟨_, hzlo, _, _⟩
      · exact not_lt_of_ge hu_bounds.2 h2
      · exact not_lt_of_ge hw_ge h1
      · rcases lt_trichotomy z.level u.level with hlt | heq | hgt
        · have hu_lt_U : u.pos < upperBound b n u.level := by
            rw [mem_ascFinset_iff hb hn] at hu
            rcases hu with rfl | rfl | ⟨_, _, hult, _⟩
            · simp only [SkipVertex.base_level] at hlt; omega
            · exact absurd rfl (ne_of_gt hvu)
            · exact hult
          have hu_le_L : u.pos ≤ lowerBound b n u.level := by
            have hdvd := Nat.dvd_sub (pow_dvd_upperBound b n u.level) u.pow_dvd
            have hge := Nat.le_of_dvd (by omega) hdvd
            have hrel := lowerBound_lt_and_le_upperBound hb n u.level
            omega
          have hnest := (bounds_nest hb n (show z.level + 1 ≤ u.level by omega)).1
          have hz_le_u : z.pos ≤ u.pos := by rw [SkipVertex.lt_iff] at h2; omega
          omega
        · have hz_lt_u : z.pos < u.pos := by
            rw [SkipVertex.lt_iff] at h2; omega
          have hdvd : b ^ u.level ∣ u.pos - z.pos := Nat.dvd_sub u.pow_dvd (heq ▸ z.pow_dvd)
          have hge := Nat.le_of_dvd (by omega) hdvd
          omega
        · have hz_lt_u : z.pos < u.pos := by
            rw [SkipVertex.lt_iff] at h2; omega
          have hz_lt_U1 : z.pos < upperBound b n (u.level + 1) :=
            lt_of_lt_of_le hz_lt_u
              (le_trans hu_lo_and_hi.2 (bounds_nest hb n (show u.level ≤ u.level + 1 by omega)).2)
          have hz_gt_L1 : lowerBound b n (u.level + 1) < z.pos := lt_of_le_of_lt hw_ge_L1 hpos_gt
          have hdvd1 : b ^ (u.level + 1) ∣ z.pos :=
            dvd_trans (pow_dvd_pow b (Nat.succ_le_of_lt hgt)) z.pow_dvd
          exact not_pow_succ_dvd_between hb n u.level z.pos hz_gt_L1 hz_lt_U1 hdvd1
  have horb := mem_sllsShortestPath_iff_of_immediate_step b hb
    (SkipVertex.vertebra b hb (generation b n - 1))
    (ascFinset b hb n) hstep hS_base (le_of_lt hvtm1_lt_base) v
  rw [horb]
  exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, hbounds_all v hv⟩⟩

/-- Exact closed-form membership characterization of `sllsCertPoolInternal b hb n` for `n ≥ 2`
(`t = generation b n ≥ 1`). -/
theorem mem_sllsCertPoolInternal_iff {b : ℕ} (hb : 2 ≤ b) {n : ℕ+} (hn : 1 < n)
    (v : SkipVertex b) :
    v ∈ sllsCertPoolInternal b hb n ↔
      (∃ j ≤ generation b n, v = SkipVertex.vertebra b hb j) ∨
      (v.level = generation b n - 1 ∧ b ^ (generation b n - 1) < v.pos ∧
        v.pos ≤ b ^ generation b n) ∨
      (v.level + 1 < generation b n ∧
        lowerBound b n (v.level + 1) < v.pos ∧
        v.pos ≤ upperBound b n (v.level + 1)) := by
  have ht_pos : 0 < generation b n := Nat.clog_pos (by omega) hn
  obtain ⟨hlo_t, hhi_t⟩ := generation_bounds hb hn
  obtain ⟨hLt0, hUt⟩ := bounds_at_generation hb hn
  rw [mem_sllsCertPoolInternal_of_one_lt b hb hn, mem_descPath_iff hb hn, mem_ascPath_iff hb hn,
    spinePath_eq_sllsShortestPath, mem_spinePath_iff]
  constructor
  · rintro (hd | ha | hs)
    · rcases hd with rfl | ⟨hk, hge, hle⟩
      · exact Or.inl ⟨generation b n, le_refl _, rfl⟩
      · by_cases hkeq : v.level = generation b n - 1
        · right; left
          have hsub : v.level + 1 = generation b n := by omega
          have hpos_gt : b ^ (generation b n - 1) < v.pos :=
            lt_of_lt_of_le hlo_t (le_trans (lowerBound_lt_and_le_upperBound hb n v.level).2.1 hge)
          exact ⟨hkeq, hpos_gt, by rw [← hUt, ← hsub]; exact hle⟩
        · right; right
          have hlo := (lowerBound_lt_and_le_upperBound hb n (v.level + 1)).1
          have hhi := (lowerBound_lt_and_le_upperBound hb n v.level).2.1
          exact ⟨by omega, by omega, hle⟩
    · rcases ha with rfl | rfl | ⟨hk, hlo, hlt, htop⟩
      · by_cases ht1 : generation b n = 1
        · right; left
          refine ⟨by simp [ht1], by simpa using hlo_t, by simpa using hhi_t⟩
        · right; right
          have h1 := lowerBound_lt_and_le_upperBound hb n 1
          exact ⟨by simp; omega, by simpa using h1.1, by simpa using h1.2.1⟩
      · exact Or.inl ⟨generation b n - 1, Nat.sub_le _ 1, rfl⟩
      · by_cases hkeq : v.level = generation b n - 1
        · right; left
          have hnest := (bounds_nest hb n (Nat.sub_le (generation b n) 1)).2
          exact ⟨hkeq, htop hkeq, le_trans (le_of_lt hlt) (hUt ▸ (hkeq ▸ hnest))⟩
        · right; right
          have hnest := (bounds_nest hb n (show v.level ≤ v.level + 1 by omega)).2
          exact ⟨by omega, hlo, le_trans (le_of_lt hlt) hnest⟩
    · rcases hs with ⟨j, hj, rfl⟩
      exact Or.inl ⟨j, by omega, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨hlev, hgt, hle⟩ | ⟨hlev, hgt, hle⟩)
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)
    · by_cases hge : upperBound b n (generation b n - 1) ≤ v.pos
      · left; right
        have hsub : v.level + 1 = generation b n := by omega
        exact ⟨by omega, hlev.symm ▸ hge, by rw [hsub, hUt]; exact hle⟩
      · right; left; right; right
        refine ⟨by omega, ?_, hlev.symm ▸ not_le.mp hge, fun _ ↦ hgt⟩
        have hsub : v.level + 1 = generation b n := by omega
        rw [hsub, hLt0]
        exact v.pos_pos
    · by_cases hge : upperBound b n v.level ≤ v.pos
      · exact Or.inl (Or.inr ⟨by omega, hge, hle⟩)
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨by omega, hgt, not_le.mp hge, fun h ↦ by omega⟩)))

/-! ### Exact positional certificate size theorem (`main.tex:537, 572, 628, 630, 681`) -/

/-- Helper: removing one specific `pos` value from a `Finset` where `pos` uniquely determines the
element decreases cardinality by 1. -/
private theorem card_filter_ne_pos {b : ℕ} (A : Finset (SkipVertex b)) (x : SkipVertex b)
    (hx : x ∈ A) (huniq : ∀ y ∈ A, y.pos = x.pos → y = x) :
    (A.filter (fun u ↦ u.pos ≠ x.pos)).card = A.card - 1 := by
  have hfilt : A.filter (fun u ↦ u.pos ≠ x.pos) = A.erase x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hy, hne⟩; exact ⟨fun h ↦ hne (congrArg SkipVertex.pos h), hy⟩
    · rintro ⟨hne, hy⟩; exact ⟨hy, fun h ↦ hne (huniq y hy h)⟩
  rw [hfilt, Finset.card_erase_of_mem hx]

private theorem card_levelBlock {b : ℕ} (hb : 2 ≤ b) (L k : ℕ) (hL : b ^ k ∣ L) :
    (levelBlock b hb L k hL).card = b := by
  unfold levelBlock
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range b
  · intro i j hij
    have hpos : L + (i + 1) * b ^ k = L + (j + 1) * b ^ k := congrArg SkipVertex.pos hij
    have hpow : 0 < b ^ k := Nat.pow_pos (by omega)
    have := Nat.eq_of_mul_eq_mul_right hpow (Nat.add_left_cancel hpos)
    omega

/-- Main positional certificate size theorem for general `SLLS_b` (`main.tex:537, 572, 628, 630,
681`): for every base `b ≥ 2` and every `n ≥ 2`, the positional certificate of `n` has exact size
`b * Nat.clog b n`. -/
theorem sllsPositionalCert_card (b : ℕ) (hb : 2 ≤ b) {n : ℕ+} (hn : 1 < n) :
    (outNeighborhoodFinset (sllsOut b hb) (sllsCertPoolFinset b hb n)).card =
      b * Nat.clog b n.val := by
  rw [sllsPositionalCert_card_eq_exposed b hb n]
  have ht_pos : 0 < generation b n := Nat.clog_pos (by omega) hn
  obtain ⟨hlo_t, hhi_t⟩ := generation_bounds hb hn
  have hpred_le_L : b ^ (generation b n - 1) ≤ lowerBound b n (generation b n - 1) :=
    pow_pred_le_lowerBound_pred hb hn
  have hpred_mem_iff : ∀ u : SkipVertex b,
      u.predTarget ∈ sllsCertPoolFinset b hb n ↔
        ∃ p, u.predInternal? = some p ∧ p ∈ sllsCertPoolInternal b hb n := by
    intro u
    cases hp : u.predInternal? with
    | none =>
      have h0 := SkipVertex.predInternal?_eq_none_iff.mp hp
      rw [SkipVertex.predTarget_of_level_zero h0]
      simp only [reduceCtorEq, false_and, exists_false, iff_false]
      exact inr_not_mem_sllsCertPoolFinset b hb n _
    | some p =>
      rw [SkipVertex.predTarget_of_predInternal hp, inl_mem_sllsCertPoolFinset_iff]
      simp
  let t := generation b n
  have hlo_t' : b ^ (t - 1) < n.val := hlo_t
  have hhi_t' : n.val ≤ b ^ t := hhi_t
  have hpred_le_L' : b ^ (t - 1) ≤ lowerBound b n (t - 1) := hpred_le_L
  let S_spine : Finset (SkipVertex b) := (Finset.range t).image (SkipVertex.vertebra b hb)
  let S_top_all : Finset (SkipVertex b) :=
    (Finset.range (b - 1)).image (fun i ↦
      ⟨(i + 2) * b ^ (t - 1), t - 1,
        by have : 0 < b ^ (t - 1) := Nat.pow_pos (by omega); positivity,
        dvd_mul_left _ _⟩)
  let S_top : Finset (SkipVertex b) :=
    if t = 1 then S_top_all
    else S_top_all.filter (fun u ↦ u.pos ≠ upperBound b n (t - 1))
  let S_low : Finset (SkipVertex b) :=
    (Finset.range (t - 1)).biUnion (fun k ↦
      let blk := levelBlock b hb (lowerBound b n (k + 1)) k
        (dvd_trans (pow_dvd_pow b (Nat.le_succ k)) (pow_dvd_lowerBound b n (k + 1)))
      if k = 0 then blk else blk.filter (fun u ↦ u.pos ≠ upperBound b n k))
  have hmem_top_all : ∀ x : SkipVertex b, x ∈ S_top_all ↔
      x.level = t - 1 ∧ b ^ (t - 1) < x.pos ∧ x.pos ≤ b ^ t := by
    intro x
    simp only [S_top_all, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hpow : 0 < b ^ (t - 1) := Nat.pow_pos (by omega)
      refine ⟨rfl, ?_, ?_⟩
      · change b ^ (t - 1) < (i + 2) * b ^ (t - 1); nlinarith
      · change (i + 2) * b ^ (t - 1) ≤ b ^ t
        have hbt : b ^ t = b * b ^ (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
        rw [hbt]
        exact Nat.mul_le_mul_right _ (by omega)
    · rintro ⟨hlev, hgt, hle⟩
      have hdvd : b ^ (t - 1) ∣ x.pos := hlev ▸ x.pow_dvd
      let q := x.pos / b ^ (t - 1)
      have hqmul : q * b ^ (t - 1) = x.pos := Nat.div_mul_cancel hdvd
      have hpow : 0 < b ^ (t - 1) := Nat.pow_pos (by omega)
      have hq2 : 2 ≤ q := by
        by_contra hnot
        have : q * b ^ (t - 1) ≤ 1 * b ^ (t - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hqb : q ≤ b := by
        have hbt : b ^ t = b * b ^ (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
        rw [hbt] at hle
        by_contra hnot
        have : (b + 1) * b ^ (t - 1) ≤ q * b ^ (t - 1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      refine ⟨q - 2, by omega, ?_⟩
      apply SkipVertex.ext
      · change (q - 2 + 2) * b ^ (t - 1) = x.pos
        have : q - 2 + 2 = q := by omega
        rw [this, hqmul]
      · exact hlev.symm
  have hpred_in_pool : ∀ x : SkipVertex b, 0 < x.level →
      ((∃ p, x.predInternal? = some p ∧ p ∈ sllsCertPoolInternal b hb n) ↔
        (x = SkipVertex.vertebra b hb t ∨
         (x.level < t ∧ x.pos = upperBound b n x.level))) := by
    intro x hxpos
    let p : SkipVertex b :=
      ⟨x.pos, x.level - 1, x.pos_pos, dvd_trans (pow_dvd_pow b (Nat.sub_le _ _)) x.pow_dvd⟩
    have hpi : x.predInternal? = some p := by
      rw [SkipVertex.predInternal?_eq_some_iff]; exact ⟨hxpos, rfl, rfl⟩
    rw [show (∃ q, x.predInternal? = some q ∧ q ∈ sllsCertPoolInternal b hb n) ↔
          p ∈ sllsCertPoolInternal b hb n by simp [hpi]]
    rw [mem_sllsCertPoolInternal_iff hb hn]
    constructor
    · rintro (⟨j, _, hpj⟩ | ⟨hplev, _, hple⟩ | ⟨hplev, hpgt, hple⟩)
      · have hpos : x.pos = b ^ j := by simpa [p] using congrArg SkipVertex.pos hpj
        have hlev : x.level - 1 = j := by simpa [p] using congrArg SkipVertex.level hpj
        have hle := x.level_le_maxpow hb
        rw [hpos, maxpow_pow hb j] at hle
        omega
      · have hxlev : x.level = t := by simp only [p] at hplev; omega
        have hxge : b ^ t ≤ x.pos := hxlev ▸ x.pow_level_le_pos
        have hxpos_eq : x.pos = b ^ t := le_antisymm hple hxge
        exact Or.inl (SkipVertex.ext (by simpa using hxpos_eq) (by simpa using hxlev))
      · have hxlev_lt : x.level < t := by simp only [p] at hplev; omega
        have hsub : p.level + 1 = x.level := by simp only [p]; omega
        rw [hsub] at hpgt hple
        have hpgt' : lowerBound b n x.level < x.pos := hpgt
        have hple' : x.pos ≤ upperBound b n x.level := hple
        have hpos_eq : x.pos = upperBound b n x.level := by
          by_contra hne
          exact not_pow_succ_dvd_between hb n (x.level - 1) x.pos
            (by rw [Nat.sub_add_cancel hxpos]; exact hpgt')
            (by rw [Nat.sub_add_cancel hxpos]; omega)
            (by rw [Nat.sub_add_cancel hxpos]; exact x.pow_dvd)
        exact Or.inr ⟨hxlev_lt, hpos_eq⟩
    · rintro (rfl | ⟨hxlev_lt, hxpos_eq⟩)
      · right; left
        have hpow_lt : b ^ (t - 1) < b ^ t := Nat.pow_lt_pow_right (by omega) (by omega)
        exact ⟨by simp [p, t], by simpa [p, t] using hpow_lt, by simp [p, t]⟩
      · right; right
        have hsub : p.level + 1 = x.level := by simp only [p]; omega
        have h1 := lowerBound_lt_and_le_upperBound hb n x.level
        have hpow : 0 < b ^ x.level := Nat.pow_pos (by omega)
        exact ⟨by omega, by rw [hsub]; change lowerBound b n x.level < x.pos; omega,
          by rw [hsub]; change x.pos ≤ upperBound b n x.level; omega⟩
  have hexposed_eq :
      (sllsCertPoolInternal b hb n).filter (fun u ↦ u.predTarget ∉ sllsCertPoolFinset b hb n) =
        S_spine ∪ S_top ∪ S_low := by
    ext u
    rw [Finset.mem_filter, hpred_mem_iff, mem_sllsCertPoolInternal_iff hb hn]
    simp only [Finset.mem_union, not_exists, not_and]
    constructor
    · rintro ⟨hu_pool, hu_not⟩
      have hnot_pred : ∀ hpos : 0 < u.level,
          ¬ (u = SkipVertex.vertebra b hb t ∨ (u.level < t ∧ u.pos = upperBound b n u.level)) := by
        intro hpos h
        obtain ⟨p, hp, hpmem⟩ := (hpred_in_pool u hpos).mpr h
        exact hu_not p hp hpmem
      rcases hu_pool with ⟨j, hj, rfl⟩ | ⟨hlev, hgt, hle⟩ | ⟨hlev, hgt, hle⟩
      · left; left
        have hjlt : j < t := by
          rcases eq_or_lt_of_le hj with rfl | hlt
          · exact absurd (Or.inl rfl) (hnot_pred (by simpa using ht_pos))
          · exact hlt
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjlt, rfl⟩
      · left; right
        dsimp only [S_top]
        split_ifs with ht1
        · exact (hmem_top_all u).mpr ⟨hlev, hgt, hle⟩
        · rw [Finset.mem_filter]
          refine ⟨(hmem_top_all u).mpr ⟨hlev, hgt, hle⟩, ?_⟩
          intro heq
          exact hnot_pred (by omega) (Or.inr ⟨by omega, hlev ▸ heq⟩)
      · right
        simp only [S_low, Finset.mem_biUnion, Finset.mem_range]
        refine ⟨u.level, by omega, ?_⟩
        have hblk : u ∈ levelBlock b hb (lowerBound b n (u.level + 1)) u.level
            (dvd_trans (pow_dvd_pow b (Nat.le_succ u.level))
              (pow_dvd_lowerBound b n (u.level + 1))) := by
          rw [mem_levelBlock_iff]
          have hu := (lowerBound_lt_and_le_upperBound hb n (u.level + 1)).2.2
          exact ⟨rfl, hgt, hu ▸ hle⟩
        split_ifs with hk0
        · exact hblk
        · rw [Finset.mem_filter]
          refine ⟨hblk, ?_⟩
          intro heq
          exact hnot_pred (by omega) (Or.inr ⟨by omega, heq⟩)
    · rintro ((hsp | htop) | hlow)
      · simp only [S_spine, Finset.mem_image, Finset.mem_range] at hsp
        rcases hsp with ⟨j, hj, rfl⟩
        refine ⟨Or.inl ⟨j, le_of_lt hj, rfl⟩, ?_⟩
        intro p hp hpmem
        by_cases hj0 : j = 0
        · subst hj0
          have h0 : (SkipVertex.vertebra b hb 0).predInternal? = none :=
            SkipVertex.predInternal?_eq_none_iff.mpr (by simp)
          rw [h0] at hp; simp at hp
        · have h := (hpred_in_pool (SkipVertex.vertebra b hb j) (by simp; omega)).mp
            ⟨p, hp, hpmem⟩
          rcases h with heq | ⟨_, heq⟩
          · have : j = t := by simpa using congrArg SkipVertex.level heq
            omega
          · simp only [SkipVertex.vertebra_pos, SkipVertex.vertebra_level] at heq
            have h1 := (lowerBound_lt_and_le_upperBound hb n j).2.1
            have h2 : b ^ j ≤ b ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
      · dsimp only [S_top] at htop
        split_ifs at htop with ht1
        · rw [hmem_top_all] at htop
          refine ⟨Or.inr (Or.inl htop), ?_⟩
          intro p hp _
          have h0 : u.predInternal? = none := SkipVertex.predInternal?_eq_none_iff.mpr (by omega)
          rw [h0] at hp; simp at hp
        · rw [Finset.mem_filter, hmem_top_all] at htop
          refine ⟨Or.inr (Or.inl htop.1), ?_⟩
          intro p hp hpmem
          have h := (hpred_in_pool u (by omega)).mp ⟨p, hp, hpmem⟩
          rcases h with heq | ⟨_, heq⟩
          · have : u.level = t := by simpa using congrArg SkipVertex.level heq
            omega
          · exact htop.2 (htop.1.1 ▸ heq)
      · simp only [S_low, Finset.mem_biUnion, Finset.mem_range] at hlow
        rcases hlow with ⟨k, hk, hu_in⟩
        split_ifs at hu_in with hk0
        · rw [mem_levelBlock_iff] at hu_in
          have hu_eq := (lowerBound_lt_and_le_upperBound hb n (k + 1)).2.2
          refine ⟨Or.inr (Or.inr ⟨by omega, hu_in.1 ▸ hu_in.2.1,
            hu_in.1 ▸ (hu_eq.symm ▸ hu_in.2.2)⟩), ?_⟩
          intro p hp _
          have h0 : u.predInternal? = none := SkipVertex.predInternal?_eq_none_iff.mpr (by omega)
          rw [h0] at hp; simp at hp
        · rw [Finset.mem_filter, mem_levelBlock_iff] at hu_in
          have hu_eq := (lowerBound_lt_and_le_upperBound hb n (k + 1)).2.2
          refine ⟨Or.inr (Or.inr ⟨by omega, hu_in.1.1 ▸ hu_in.1.2.1,
            hu_in.1.1 ▸ (hu_eq.symm ▸ hu_in.1.2.2)⟩), ?_⟩
          intro p hp hpmem
          have h := (hpred_in_pool u (by omega)).mp ⟨p, hp, hpmem⟩
          rcases h with heq | ⟨_, heq⟩
          · have : u.level = t := by simpa using congrArg SkipVertex.level heq
            omega
          · exact hu_in.2 (hu_in.1.1 ▸ heq)
  rw [hexposed_eq]
  have hcard_spine : S_spine.card = t := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range t
    · intro i j hij
      simpa using congrArg SkipVertex.level hij
  have hcard_top_all : S_top_all.card = b - 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range (b - 1)
    · intro i j hij
      have hpos : (i + 2) * b ^ (t - 1) = (j + 2) * b ^ (t - 1) := congrArg SkipVertex.pos hij
      have hpow : 0 < b ^ (t - 1) := Nat.pow_pos (by omega)
      have := Nat.eq_of_mul_eq_mul_right hpow hpos
      omega
  have hcard_top : S_top.card = if t = 1 then b - 1 else b - 2 := by
    dsimp only [S_top]
    split_ifs with ht1
    · exact hcard_top_all
    · let uU : SkipVertex b :=
        ⟨upperBound b n (t - 1), t - 1,
          lt_of_lt_of_le n.pos (lowerBound_lt_and_le_upperBound hb n (t - 1)).2.1,
          pow_dvd_upperBound b n (t - 1)⟩
      have huU_mem : uU ∈ S_top_all := by
        simp only [S_top_all, Finset.mem_image, Finset.mem_range]
        set q := (n.val - 1) / b ^ (t - 1)
        have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr
          (by change 1 * b ^ (t - 1) ≤ n.val - 1; rw [one_mul]; omega)
        have hqb : q < b := by
          have hbt : b ^ t = b ^ (t - 1) * b := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
          apply Nat.div_lt_of_lt_mul
          rw [← hbt]
          have := n.pos
          omega
        refine ⟨q - 1, by omega, ?_⟩
        apply SkipVertex.ext
        · change (q - 1 + 2) * b ^ (t - 1) = (q + 1) * b ^ (t - 1)
          have : q - 1 + 2 = q + 1 := by omega
          rw [this]
        · rfl
      have huniq : ∀ y ∈ S_top_all, y.pos = uU.pos → y = uU := by
        intro y hy hpos
        simp only [S_top_all, Finset.mem_image] at hy
        rcases hy with ⟨_, _, rfl⟩
        exact SkipVertex.ext hpos rfl
      rw [card_filter_ne_pos S_top_all uU huU_mem huniq, hcard_top_all]
      omega
  have hcard_low : S_low.card = if t = 1 then 0 else b + (t - 2) * (b - 1) := by
    dsimp only [S_low]
    rw [Finset.card_biUnion]
    · by_cases ht1 : t = 1
      · simp [ht1]
      · simp only [ht1, ↓reduceIte]
        have hterm : ∀ k ∈ Finset.range (t - 1),
            (if k = 0 then
              levelBlock b hb (lowerBound b n (k + 1)) k
                (dvd_trans (pow_dvd_pow b (Nat.le_succ k)) (pow_dvd_lowerBound b n (k + 1)))
            else
              (levelBlock b hb (lowerBound b n (k + 1)) k
                (dvd_trans (pow_dvd_pow b (Nat.le_succ k))
                  (pow_dvd_lowerBound b n (k + 1)))).filter
                (fun u ↦ u.pos ≠ upperBound b n k)).card =
            if k = 0 then b else b - 1 := by
          intro k _
          split_ifs with hk0
          · exact card_levelBlock hb _ _ _
          · let blk := levelBlock b hb (lowerBound b n (k + 1)) k
              (dvd_trans (pow_dvd_pow b (Nat.le_succ k)) (pow_dvd_lowerBound b n (k + 1)))
            let uU : SkipVertex b :=
              ⟨upperBound b n k, k,
                lt_of_lt_of_le n.pos (lowerBound_lt_and_le_upperBound hb n k).2.1,
                pow_dvd_upperBound b n k⟩
            have huU_mem : uU ∈ blk := by
              rw [mem_levelBlock_iff]
              have h1 := lowerBound_lt_and_le_upperBound hb n (k + 1)
              have h2 := lowerBound_lt_and_le_upperBound hb n k
              have hnest := (bounds_nest hb n (show k ≤ k + 1 by omega)).2
              exact ⟨rfl, by dsimp only [uU]; omega, by dsimp only [uU]; omega⟩
            have huniq : ∀ y ∈ blk, y.pos = uU.pos → y = uU := by
              intro y hy hpos
              rw [mem_levelBlock_iff] at hy
              exact SkipVertex.ext hpos hy.1
            rw [card_filter_ne_pos blk uU huU_mem huniq, card_levelBlock]
        rw [Finset.sum_congr rfl hterm]
        have hrange : Finset.range (t - 1) = insert 0 ((Finset.range (t - 2)).image (· + 1)) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hk
            cases k with
            | zero => exact Or.inl rfl
            | succ k' => exact Or.inr ⟨k', by omega, rfl⟩
          · rintro (rfl | ⟨k', hk', rfl⟩) <;> omega
        rw [hrange, Finset.sum_insert (by simp)]
        simp only [↓reduceIte]
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
        simp [Finset.sum_const, nsmul_eq_mul]
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      dsimp only at hx1 hx2
      have hlev1 : x.level = k₁ := by
        split_ifs at hx1
        · exact ((mem_levelBlock_iff hb _ x).mp hx1).1
        · exact ((mem_levelBlock_iff hb _ x).mp (Finset.mem_filter.mp hx1).1).1
      have hlev2 : x.level = k₂ := by
        split_ifs at hx2
        · exact ((mem_levelBlock_iff hb _ x).mp hx2).1
        · exact ((mem_levelBlock_iff hb _ x).mp (Finset.mem_filter.mp hx2).1).1
      exact hne (hlev1.symm.trans hlev2)
  have hdisj_st : Disjoint S_spine S_top := by
    rw [Finset.disjoint_left]
    intro x hxs hxt
    simp only [S_spine, Finset.mem_image, Finset.mem_range] at hxs
    rcases hxs with ⟨j, _, rfl⟩
    have hxt' : SkipVertex.vertebra b hb j ∈ S_top_all := by
      dsimp only [S_top] at hxt
      split_ifs at hxt
      · exact hxt
      · exact (Finset.mem_filter.mp hxt).1
    simp only [S_top_all, Finset.mem_image] at hxt'
    rcases hxt' with ⟨i, _, hi⟩
    have hlev : t - 1 = j := by simpa using congrArg SkipVertex.level hi
    have hpos : (i + 2) * b ^ (t - 1) = b ^ j := by simpa using congrArg SkipVertex.pos hi
    rw [← hlev] at hpos
    have hpow : 0 < b ^ (t - 1) := Nat.pow_pos (by omega)
    nlinarith
  have hdisj_sl : Disjoint (S_spine ∪ S_top) S_low := by
    rw [Finset.disjoint_left]
    intro x hxst hxl
    simp only [S_low, Finset.mem_biUnion, Finset.mem_range] at hxl
    rcases hxl with ⟨k, hk, hxblk⟩
    have hblk : x.level = k ∧ lowerBound b n (k + 1) < x.pos := by
      split_ifs at hxblk
      · have h := (mem_levelBlock_iff hb _ x).mp hxblk; exact ⟨h.1, h.2.1⟩
      · have h := (mem_levelBlock_iff hb _ x).mp (Finset.mem_filter.mp hxblk).1; exact ⟨h.1, h.2.1⟩
    rw [Finset.mem_union] at hxst
    rcases hxst with hxs | hxt
    · simp only [S_spine, Finset.mem_image, Finset.mem_range] at hxs
      rcases hxs with ⟨j, _, rfl⟩
      have hkj : j = k := by simpa using hblk.1
      have hnest := (bounds_nest hb n (show k + 1 ≤ t - 1 by omega)).1
      have hpow_le : b ^ j ≤ b ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt : lowerBound b n (k + 1) < b ^ j := by simpa using hblk.2
      omega
    · have hxt' : x ∈ S_top_all := by
        dsimp only [S_top] at hxt
        split_ifs at hxt
        · exact hxt
        · exact (Finset.mem_filter.mp hxt).1
      simp only [S_top_all, Finset.mem_image] at hxt'
      rcases hxt' with ⟨_, _, rfl⟩
      have : t - 1 = k := hblk.1
      omega
  rw [Finset.card_union_of_disjoint hdisj_sl, Finset.card_union_of_disjoint hdisj_st,
    hcard_spine, hcard_top, hcard_low]
  split_ifs with ht1
  · have : Nat.clog b n.val = 1 := ht1
    rw [this]; omega
  · have ht2 : 2 ≤ t := by omega
    have hb1 : 1 ≤ b := by omega
    have hmul : (t - 2) * (b - 1) + 2 * b + t = b * t + 2 := by
      zify [hb1, ht2]
      ring
    change t + (b - 2) + (b + (t - 2) * (b - 1)) = b * t
    omega

/-- Positional certificate size for `n = 1` in `SLLS_b` is `1` (Table 1, `main.tex:647`). -/
theorem sllsPositionalCert_card_one (b : ℕ) (hb : 2 ≤ b) :
    (outNeighborhoodFinset (sllsOut b hb) (sllsCertPoolFinset b hb 1)).card = 1 := by
  rw [sllsPositionalCert_card_eq_exposed b hb 1, sllsCertPoolInternal_one b hb]
  have hnot : (SkipVertex.base b 1).predTarget ∉ sllsCertPoolFinset b hb 1 := by
    rw [SkipVertex.predTarget_of_level_zero (by simp)]
    exact inr_not_mem_sllsCertPoolFinset b hb 1 _
  rw [Finset.filter_singleton]
  simp only [hnot, not_false_eq_true, ↓reduceIte, Finset.card_singleton]

/-- Specialization to `SLLS_2` (`main.tex:537, 572`, Table 1): for every `n ≥ 2` (and in
particular every `n > 4`), the positional certificate of `n` has exact size `2 * ⌈log_2 n⌉`. -/
theorem slls2PositionalCert_card {n : ℕ+} (hn : 1 < n) :
    (outNeighborhoodFinset (sllsOut 2 (by omega))
      (sllsCertPoolFinset 2 (by omega) n)).card = 2 * Nat.clog 2 n.val :=
  sllsPositionalCert_card 2 (by omega) hn

/-- Specialization to `SLLS_3` (`main.tex:628, 630`, Table 1): for every `n ≥ 2`, the positional
certificate of `n` has exact size `3 * ⌈log_3 n⌉`. -/
theorem slls3PositionalCert_card {n : ℕ+} (hn : 1 < n) :
    (outNeighborhoodFinset (sllsOut 3 (by omega))
      (sllsCertPoolFinset 3 (by omega) n)).card = 3 * Nat.clog 3 n.val :=
  sllsPositionalCert_card 3 (by omega) hn

/-! ### Recursive block / core isomorphism (`main.tex:543-572, 630`) -/

/-- A core/sub-core block of height `h` starting above positive offset `L` (a multiple of `b ^ h`):
internal vertices `(m, k)` with `L < m ≤ L + b ^ h` and `k < h` (`main.tex:543, 555, 630`). -/
@[expose] def CoreBlock (b L h : ℕ) : Set (SkipVertex b) :=
  {v | L < v.pos ∧ v.pos ≤ L + b ^ h ∧ v.level < h}

/-- Shifting a `CoreBlock b L h` (`L > 0`, `b ^ h ∣ L`) by a multiple `Δ` of `b ^ h` yields an
exact digraph isomorphism (`RelIso`) between the induced subgraphs (`TauCeti`'s `Digraph.induce`)
on `CoreBlock b L h` and `CoreBlock b (L + Δ) h` (`main.tex:543, 555, 630`). -/
def sllsCoreBlock_shift_relIso (b : ℕ) (hb : 2 ≤ b) {L Δ h : ℕ}
    (hLpos : 0 < L) (hL : b ^ h ∣ L) (hΔ : b ^ h ∣ Δ) :
    ((sllsInternalDigraph b hb).induce (CoreBlock b L h)).Adj ≃r
      ((sllsInternalDigraph b hb).induce (CoreBlock b (L + Δ) h)).Adj where
  toFun u :=
    ⟨⟨u.1.pos + Δ, u.1.level, by have := u.1.pos_pos; omega,
        Nat.dvd_add u.1.pow_dvd (dvd_trans (pow_dvd_pow b (le_of_lt u.2.2.2)) hΔ)⟩,
      ⟨by have := u.2.1; change L + Δ < u.1.pos + Δ; omega,
        by have := u.2.2.1; change u.1.pos + Δ ≤ L + Δ + b ^ h; omega, u.2.2.2⟩⟩
  invFun u :=
    ⟨⟨u.1.pos - Δ, u.1.level, by have := u.2.1; omega,
        Nat.dvd_sub u.1.pow_dvd (dvd_trans (pow_dvd_pow b (le_of_lt u.2.2.2)) hΔ)⟩,
      ⟨by have := u.2.1; change L < u.1.pos - Δ; omega,
        by have := u.2.2.1; change u.1.pos - Δ ≤ L + b ^ h; omega, u.2.2.2⟩⟩
  left_inv u := by
    apply Subtype.ext
    apply SkipVertex.ext
    · change u.1.pos + Δ - Δ = u.1.pos; omega
    · rfl
  right_inv u := by
    apply Subtype.ext
    apply SkipVertex.ext
    · change u.1.pos - Δ + Δ = u.1.pos; have := u.2.1; omega
    · rfl
  map_rel_iff' {u w} := by
    simp only [Digraph.induce_adj, sllsInternalDigraph_adj_iff]
    have hu_gt : b ^ u.1.level < u.1.pos := by
      have huL : L < u.1.pos := u.2.1
      have hpow : b ^ u.1.level ∣ L := dvd_trans (pow_dvd_pow b (le_of_lt u.2.2.2)) hL
      have hge := Nat.le_of_dvd (by omega) (Nat.dvd_sub u.1.pow_dvd hpow)
      omega
    have hu'_gt : b ^ u.1.level < u.1.pos + Δ := by omega
    have hu_pos := u.1.pos_pos
    have hw_pos := w.1.pos_pos
    have hpred_iff :
        (⟨u.1.pos + Δ, u.1.level, by omega,
            Nat.dvd_add u.1.pow_dvd
              (dvd_trans (pow_dvd_pow b (le_of_lt u.2.2.2)) hΔ)⟩ : SkipVertex b).predInternal? =
          some ⟨w.1.pos + Δ, w.1.level, by omega,
            Nat.dvd_add w.1.pow_dvd
              (dvd_trans (pow_dvd_pow b (le_of_lt w.2.2.2)) hΔ)⟩ ↔
        u.1.predInternal? = some w.1 := by
      simp only [SkipVertex.predInternal?_eq_some_iff]
      omega
    have hjump_iff :
        (⟨u.1.pos + Δ, u.1.level, by omega,
            Nat.dvd_add u.1.pow_dvd
              (dvd_trans (pow_dvd_pow b (le_of_lt u.2.2.2)) hΔ)⟩ : SkipVertex b).jumpTarget? hb =
          some ⟨w.1.pos + Δ, w.1.level, by omega,
            Nat.dvd_add w.1.pow_dvd
              (dvd_trans (pow_dvd_pow b (le_of_lt w.2.2.2)) hΔ)⟩ ↔
        u.1.jumpTarget? hb = some w.1 := by
      rw [SkipVertex.jumpTarget?_of_pow_lt_iff hb hu'_gt,
        SkipVertex.jumpTarget?_of_pow_lt_iff hb hu_gt]
      have hsub_eq : u.1.pos + Δ - b ^ u.1.level = (u.1.pos - b ^ u.1.level) + Δ := by omega
      have hmp_eq : ∀ x : ℕ, L < x → x < L + b ^ h → maxpow b (x + Δ) = maxpow b x := by
        intro x hxlo hxhi
        have hndvd : ¬ b ^ h ∣ x := by
          intro hdvd
          have hge := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdvd hL)
          omega
        have hmx_lt : maxpow b x < h := by
          by_contra hnot
          exact hndvd (dvd_trans (pow_dvd_pow b (not_lt.mp hnot)) (pow_maxpow_dvd hb (by omega)))
        apply maxpow_eq_of_dvd_of_not_dvd hb (by omega)
        · exact Nat.dvd_add (pow_maxpow_dvd hb (by omega))
            (dvd_trans (pow_dvd_pow b (le_of_lt hmx_lt)) hΔ)
        · intro hdvd
          have hdvd_d : b ^ (maxpow b x + 1) ∣ Δ :=
            dvd_trans (pow_dvd_pow b (Nat.succ_le_of_lt hmx_lt)) hΔ
          exact not_pow_succ_maxpow_dvd hb (by omega) ((Nat.dvd_add_left hdvd_d).mp hdvd)
      constructor <;> rintro ⟨hp, hl⟩
      · have hpos_eq : w.1.pos = u.1.pos - b ^ u.1.level := by dsimp only at hp; omega
        have hw_lt_hi : w.1.pos < L + b ^ h := by
          have : 0 < b ^ u.1.level := Nat.pow_pos (by omega)
          have := u.2.2.1
          omega
        have hmp := hmp_eq w.1.pos w.2.1 hw_lt_hi
        dsimp only at hl
        rw [hsub_eq, ← hpos_eq, hmp] at hl
        exact ⟨hpos_eq, hpos_eq ▸ hl⟩
      · have hw_lt_hi : w.1.pos < L + b ^ h := by
          have : 0 < b ^ u.1.level := Nat.pow_pos (by omega)
          have := u.2.2.1
          omega
        have hmp := hmp_eq w.1.pos w.2.1 hw_lt_hi
        refine ⟨by dsimp only; omega, ?_⟩
        dsimp only
        rw [hsub_eq, ← hp, hmp, hl, ← hp]
    exact or_congr hpred_iff hjump_iff

end Papers.arxiv_2308_15058
