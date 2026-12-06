module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahul Hameed K, Ramakrishnan K O, Biju K,
   "Distance Matrices for Conjugate Skew Gain Graphs", arXiv:2307.05718,
   https://arxiv.org/abs/2307.05718v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2307_05718.BalanceMatrix

/-!
# Odd-Cycle Shortest Paths, Automatic Distance Compatibility, and Canonical Switching

This module establishes the structural graph-theoretic and switching foundations on
`SimpleGraph.cycleGraph (2 * p + 1)` needed for Section 5 of Shahul Hameed K, Ramakrishnan K O,
and Biju K, *Distance Matrices for Conjugate Skew Gain Graphs* (`arXiv:2307.05718v1`):

1. **Path classification and unique shortest paths on odd cycles**:
   - Every simple path in `cycleGraph n` (`3 ≤ n`) steps monotonically by `+1` or by `-1`.
   - Equal-length simple paths between any two vertices in `cycleGraph (2 * p + 1)` coincide
     (`Papers.arxiv_2307_05718.eq_of_isPath_of_length_eq_cycleGraph_odd`), so every conjugate skew
     gain graph on `cycleGraph (2 * p + 1)` is automatically distance compatible
     (`Papers.arxiv_2307_05718.isDistCompat_cycleGraph_odd`).
   - Exact shortest-path distance formula (`Papers.arxiv_2307_05718.dist_cycleGraph_odd`):
     `dist u v = if (v - u).val ≤ p then (v - u).val else (u - v).val`.
2. **Canonical cycle walk, basepoint/orientation classification, and switching**:
   - `Papers.arxiv_2307_05718.cycleFwdWalk`, `Papers.arxiv_2307_05718.oddCycleWalk`:
     the forward path `u → ⋯ → u + L` and the oriented fundamental cycle `0 → 1 → ⋯ → 2p → 0` when
     `1 ≤ p` (and `Walk.nil` when `p = 0`), with cyclic dart-product formula
     `Papers.arxiv_2307_05718.walkGain_oddCycleWalk`.
   - Any cycle in `cycleGraph (2 * p + 1)` has walk gain equal either to
     `walkGain φ (oddCycleWalk p)` or to `star (walkGain φ (oddCycleWalk p))`
     (`Papers.arxiv_2307_05718.IsConjSkewGain.walkGain_eq_or_star_of_isCycle_cycleGraph_odd`).
   - Any unbalanced odd cycle of constant edge modulus `k` satisfies `1 ≤ p`, `0 < k`, and
     `walkGain φ (oddCycleWalk p) ≠ (‖walkGain φ (oddCycleWalk p)‖ : ℂ)`, and switches via
     `Papers.arxiv_2307_05718.oddCycleSwitchPot` to the canonical form with `(2p, 0)` carrying
     `k * e^{iθ}` and all other forward edges carrying `k`, yielding the exact closed-form distance
     matrix `Papers.arxiv_2307_05718.oddCycleSwitchedDistMatrix`.

## Main declarations

* `Papers.arxiv_2307_05718.cycleGraph_adj_iff_eq_add_or_sub`,
  `Papers.arxiv_2307_05718.cycleFwdWalk`,
  `Papers.arxiv_2307_05718.cycleFwdWalk_length`,
  `Papers.arxiv_2307_05718.cycleFwdWalk_getVert`
* `Papers.arxiv_2307_05718.eq_of_isPath_of_length_eq_cycleGraph_odd`,
  `Papers.arxiv_2307_05718.isDistCompat_cycleGraph_odd`,
  `Papers.arxiv_2307_05718.dist_cycleGraph_odd`
* `Papers.arxiv_2307_05718.oddCycleWalk`,
  `Papers.arxiv_2307_05718.oddCycleWalk_length`,
  `Papers.arxiv_2307_05718.oddCycleWalk_isCycle`,
  `Papers.arxiv_2307_05718.walkGain_oddCycleWalk`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.walkGain_eq_or_star_of_isCycle_cycleGraph_odd`,
  `IsConjSkewGain.one_le_and_walkGain_ne_norm_of_not_isConjSkewBalanced_cycleGraph_odd`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.pos_of_forall_norm_eq_cycleGraph_odd`
* `Papers.arxiv_2307_05718.oddCycleSwitchPot`,
  `Papers.arxiv_2307_05718.oddCycleSwitchPot_zero`,
  `Papers.arxiv_2307_05718.oddCycleSwitchedDistMatrix`,
  `Papers.arxiv_2307_05718.oddCycleSwitchedDistMatrix_def`,
  `Papers.arxiv_2307_05718.IsConjSkewGain.csgDistMatrix_conjSkewSwitch_oddCycleSwitchPot`

## Source correspondence

* `arXiv:2307.05718v1`, Section 5 (proof of Theorem 5.2, lines 334--343):
  `isDistCompat_cycleGraph_odd`, `dist_cycleGraph_odd`, `oddCycleWalk`, `oddCycleSwitchPot`,
  `oddCycleSwitchedDistMatrix`,
  `IsConjSkewGain.csgDistMatrix_conjSkewSwitch_oddCycleSwitchPot`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2307_05718

open scoped Fin.NatCast

/-! ### Paths, Uniqueness, and Exact Distances on Odd Cycles -/

section CyclePaths

private lemma isPath_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') : (p.copy hu hv).IsPath ↔ p.IsPath := by
  subst_vars
  rfl

/-- Adjacency in `cycleGraph n` (`3 ≤ n`) holds iff `v = u + 1` or `v = u - 1`. -/
theorem cycleGraph_adj_iff_eq_add_or_sub {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
  have h1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [cycleGraph_adj']
  constructor
  · rintro (h | h)
    · right
      have huv : u - v = 1 := Fin.ext (h.trans h1.symm)
      rw [← huv]
      abel
    · left
      have hvu : v - u = 1 := Fin.ext (h.trans h1.symm)
      rw [← hvu]
      abel
  · rintro (rfl | rfl)
    · right
      have : u + 1 - u = 1 := by abel
      rw [this, h1]
    · left
      have : u - (u - 1) = 1 := by abel
      rw [this, h1]

/-- Canonical forward walk `u → u + 1 → ⋯ → u + L` of length `L` on `cycleGraph n`
(`3 ≤ n`). -/
def cycleFwdWalk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) :
    ∀ L : ℕ, (cycleGraph n).Walk u (u + (L : Fin n))
  | 0 => Walk.copy Walk.nil rfl (by simp)
  | L + 1 =>
    have hadj : (cycleGraph n).Adj (u + (L : Fin n)) (u + ((L + 1 : ℕ) : Fin n)) :=
      (cycleGraph_adj_iff_eq_add_or_sub hn).mpr (Or.inl (by push_cast; abel))
    (cycleFwdWalk hn u L).concat hadj

/-- The forward walk `cycleFwdWalk hn u L` has length `L`. -/
@[simp]
theorem cycleFwdWalk_length {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) (L : ℕ) :
    (cycleFwdWalk hn u L).length = L := by
  induction L with
  | zero => simp [cycleFwdWalk]
  | succ L ih => simp [cycleFwdWalk, ih]

/-- For `i ≤ L`, the `i`-th vertex along `cycleFwdWalk hn u L` is `u + (i : Fin n)`. -/
theorem cycleFwdWalk_getVert {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) {L i : ℕ} (hi : i ≤ L) :
    (cycleFwdWalk hn u L).getVert i = u + (i : Fin n) := by
  induction L generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [cycleFwdWalk]
  | succ L ih =>
    dsimp [cycleFwdWalk]
    rw [Walk.concat_eq_append, Walk.getVert_append, cycleFwdWalk_length]
    split_ifs with hlt
    · exact ih hlt.le
    · by_cases hiL : i = L
      · subst hiL
        simp
      · have hi1 : i = L + 1 := by omega
        subst hi1
        simp [Walk.getVert_cons_succ]

private lemma isPath_cycleFwdWalk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) {L : ℕ}
    (hL : L < n) : (cycleFwdWalk hn u L).IsPath := by
  rw [Walk.isPath_iff_injective_get_support]
  intro i j hij
  have hsupp : (cycleFwdWalk hn u L).support.length = L + 1 := by simp
  have hi_lt : i.val < L + 1 := Nat.lt_of_lt_of_eq i.isLt hsupp
  have hj_lt : j.val < L + 1 := Nat.lt_of_lt_of_eq j.isLt hsupp
  have hi' := Walk.support_getElem_eq_getVert (cycleFwdWalk hn u L) i.isLt
  have hj' := Walk.support_getElem_eq_getVert (cycleFwdWalk hn u L) j.isLt
  have hget : (cycleFwdWalk hn u L).getVert i.val = (cycleFwdWalk hn u L).getVert j.val := by
    simpa [List.get_eq_getElem, hi', hj'] using hij
  rw [cycleFwdWalk_getVert hn u (by omega), cycleFwdWalk_getVert hn u (by omega)] at hget
  have hcast : (i.val : Fin n) = (j.val : Fin n) := add_left_cancel hget
  have hval : i.val % n = j.val % n := by
    have h := congrArg Fin.val hcast
    simpa using h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  exact Fin.ext hval

private lemma isPath_cycleGraph_cases {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u v : Fin n}
    (r : (cycleGraph n).Walk u v) (hr : r.IsPath) :
    (∀ i ≤ r.length, r.getVert i = u + (i : Fin n)) ∨
      (∀ i ≤ r.length, r.getVert i = u - (i : Fin n)) := by
  induction r with
  | nil =>
    left
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simp
  | @cons u w z hadj q ih =>
    rw [Walk.cons_isPath_iff] at hr
    rcases hr with ⟨hq, hu_not⟩
    rcases (cycleGraph_adj_iff_eq_add_or_sub hn).mp hadj with rfl | rfl
    · left
      rcases ih hq with hadd | hsub
      · intro i hi
        cases i with
        | zero => simp
        | succ k =>
          rw [Walk.getVert_cons_succ, hadd k (by simpa using hi)]
          push_cast
          abel
      · cases q with
        | nil =>
          intro i hi
          have hi_le : i ≤ 1 := by simpa using hi
          by_cases hi0 : i = 0
          · subst hi0; simp
          · have hi1 : i = 1 := by omega
            subst hi1; simp
        | @cons _ y _ hadj2 q' =>
          exfalso
          apply hu_not
          have h1 : (Walk.cons hadj2 q').getVert 1 = u := by
            rw [hsub 1 (by simp)]
            simp only [Nat.cast_one]
            abel
          have hmem := Walk.getVert_mem_support (Walk.cons hadj2 q') 1
          rw [h1] at hmem
          exact hmem
    · right
      rcases ih hq with hadd | hsub
      · cases q with
        | nil =>
          intro i hi
          have hi_le : i ≤ 1 := by simpa using hi
          by_cases hi0 : i = 0
          · subst hi0; simp
          · have hi1 : i = 1 := by omega
            subst hi1; simp
        | @cons _ y _ hadj2 q' =>
          exfalso
          apply hu_not
          have h1 : (Walk.cons hadj2 q').getVert 1 = u := by
            rw [hadd 1 (by simp)]
            simp only [Nat.cast_one]
            abel
          have hmem := Walk.getVert_mem_support (Walk.cons hadj2 q') 1
          rw [h1] at hmem
          exact hmem
      · intro i hi
        cases i with
        | zero => simp
        | succ k =>
          rw [Walk.getVert_cons_succ, hsub k (by simpa using hi)]
          push_cast
          abel

private lemma walk_eq_of_getVert_eq_le_length {V : Type*} {G : SimpleGraph V} {u v : V}
    {p q : G.Walk u v} (hlen : p.length = q.length)
    (hget : ∀ i ≤ p.length, p.getVert i = q.getVert i) : p = q := by
  refine Walk.ext_getVert fun i ↦ ?_
  by_cases hi : i ≤ p.length
  · exact hget i hi
  · rw [Walk.getVert_of_length_le p (by omega), Walk.getVert_of_length_le q (by omega)]

private lemma length_eq_zero_of_add_eq_sub_odd {p L : ℕ} {u v : Fin (2 * p + 1)}
    (hL : L < 2 * p + 1) (hadd : v = u + (L : Fin (2 * p + 1)))
    (hsub : v = u - (L : Fin (2 * p + 1))) : L = 0 := by
  by_contra hne
  have h1 : (L : Fin (2 * p + 1)) = v - u := by
    rw [hadd]
    abel
  have h2 : (L : Fin (2 * p + 1)) = u - v := by
    rw [hsub]
    abel
  have hsum : (L : Fin (2 * p + 1)) + (L : Fin (2 * p + 1)) = 0 := by
    nth_rw 1 [h1]
    rw [h2]
    abel
  have hval := congrArg Fin.val hsum
  rw [Fin.val_add, Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt hL, ← two_mul] at hval
  have hdvd2 : (2 * p + 1) ∣ 2 * L := Nat.dvd_of_mod_eq_zero hval
  have hcop : Nat.Coprime (2 * p + 1) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have hdvd : (2 * p + 1) ∣ L := hcop.dvd_of_dvd_mul_left hdvd2
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
  omega

/-- In any odd cycle graph `cycleGraph (2 * p + 1)`, any two simple paths between the same endpoints
with equal length are identical. -/
theorem eq_of_isPath_of_length_eq_cycleGraph_odd {p : ℕ} {u v : Fin (2 * p + 1)}
    {P Q : (cycleGraph (2 * p + 1)).Walk u v} (hP : P.IsPath) (hQ : Q.IsPath)
    (hlen : P.length = Q.length) : P = Q := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hP0 : P.length = 0 := by simpa using hP.length_lt
    exact Walk.eq_of_length_le_one (by omega) (by omega)
  · have hn : 3 ≤ 2 * p + 1 := by omega
    by_cases hL0 : P.length = 0
    · exact Walk.eq_of_length_le_one (by omega) (by omega)
    · have hL_lt : P.length < 2 * p + 1 := by simpa using hP.length_lt
      rcases isPath_cycleGraph_cases hn P hP with hPa | hPs <;>
        rcases isPath_cycleGraph_cases hn Q hQ with hQa | hQs
      · exact walk_eq_of_getVert_eq_le_length hlen fun i hi ↦ by
          rw [hPa i hi, hQa i (hlen ▸ hi)]
      · have hv1 : v = u + (P.length : Fin (2 * p + 1)) := by
          simpa using hPa P.length le_rfl
        have hv2 : v = u - (P.length : Fin (2 * p + 1)) := by
          simpa [hlen] using hQs Q.length le_rfl
        exact absurd (length_eq_zero_of_add_eq_sub_odd hL_lt hv1 hv2) hL0
      · have hv1 : v = u - (P.length : Fin (2 * p + 1)) := by
          simpa using hPs P.length le_rfl
        have hv2 : v = u + (P.length : Fin (2 * p + 1)) := by
          simpa [hlen] using hQa Q.length le_rfl
        exact absurd (length_eq_zero_of_add_eq_sub_odd hL_lt hv2 hv1) hL0
      · exact walk_eq_of_getVert_eq_le_length hlen fun i hi ↦ by
          rw [hPs i hi, hQs i (hlen ▸ hi)]

/-- Every dart function on an odd cycle `cycleGraph (2 * p + 1)` is automatically distance
compatible because every pair of vertices has a unique shortest path. -/
theorem isDistCompat_cycleGraph_odd (p : ℕ) (φ : (cycleGraph (2 * p + 1)).Dart → ℂ) :
    IsDistCompat (cycleGraph (2 * p + 1)) φ := by
  intro u v _
  refine ⟨fun P Q hP hQ ↦ ?_, fun P Q hP hQ ↦ ?_⟩
  · have hPQ : P = Q :=
      eq_of_isPath_of_length_eq_cycleGraph_odd hP.1 hQ.1 (hP.2.trans hQ.2.symm)
    subst hPQ
    exact ⟨0, by simp⟩
  · have hPQ : P = Q :=
      eq_of_isPath_of_length_eq_cycleGraph_odd hP.1 hQ.1 (hP.2.trans hQ.2.symm)
    subst hPQ
    rfl

private lemma dist_cycleGraph_odd_of_le {p : ℕ} (hp : 1 ≤ p) {u v : Fin (2 * p + 1)}
    (hle : (v - u).val ≤ p) :
    (cycleGraph (2 * p + 1)).dist u v = (v - u).val := by
  have hn : 3 ≤ 2 * p + 1 := by omega
  let δ : ℕ := (v - u).val
  have hδ_lt : δ < 2 * p + 1 := (v - u).isLt
  have hv : u + (δ : Fin (2 * p + 1)) = v := by
    have hδ : (δ : Fin (2 * p + 1)) = v - u := Fin.cast_val_eq_self (v - u)
    rw [hδ, add_sub_cancel]
  let W : (cycleGraph (2 * p + 1)).Walk u v :=
    Walk.copy (cycleFwdWalk hn u δ) rfl hv
  have hdist_le : (cycleGraph (2 * p + 1)).dist u v ≤ δ :=
    (dist_le W).trans_eq (by simp [W])
  have hreach : (cycleGraph (2 * p + 1)).Reachable u v := W.reachable
  obtain ⟨R, hR_path, hR_len⟩ := hreach.exists_path_of_dist
  have hR_le : R.length ≤ p := hR_len.trans_le (hdist_le.trans hle)
  refine le_antisymm hdist_le ?_
  rw [← hR_len]
  rcases isPath_cycleGraph_cases hn R hR_path with hRa | hRs
  · have hRend : u + (R.length : Fin (2 * p + 1)) = v := by
      simpa using (hRa R.length le_rfl).symm
    have hcast : (R.length : Fin (2 * p + 1)) = (δ : Fin (2 * p + 1)) :=
      add_left_cancel (hRend.trans hv.symm)
    have hmod : R.length % (2 * p + 1) = δ % (2 * p + 1) := by
      have := congrArg Fin.val hcast
      simpa using this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hδ_lt] at hmod
    omega
  · have hRend : u - (R.length : Fin (2 * p + 1)) = v := by
      simpa using (hRs R.length le_rfl).symm
    have h1 : (R.length : Fin (2 * p + 1)) = u - v := by
      calc
        (R.length : Fin (2 * p + 1)) = u - (u - (R.length : Fin (2 * p + 1))) := by abel
        _ = u - v := by rw [hRend]
    have h2 : (δ : Fin (2 * p + 1)) = v - u := by
      rw [← hv]; abel
    have hsum : ((R.length + δ : ℕ) : Fin (2 * p + 1)) = 0 := by
      push_cast
      rw [h1, h2]
      abel
    have hmod' : (R.length + δ) % (2 * p + 1) = 0 := by
      have h := congrArg Fin.val hsum
      rwa [Fin.val_natCast, Fin.val_zero] at h
    have hdvd : (2 * p + 1) ∣ R.length + δ := Nat.dvd_of_mod_eq_zero hmod'
    by_cases h0 : R.length + δ = 0
    · omega
    · have hle_sum := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
      omega

/-- Exact geodesic distance formula in `cycleGraph (2 * p + 1)` (`1 ≤ p`):
`dist u v = (v - u).val` when `(v - u).val ≤ p`, and `(u - v).val` otherwise. -/
theorem dist_cycleGraph_odd {p : ℕ} (hp : 1 ≤ p) (u v : Fin (2 * p + 1)) :
    (cycleGraph (2 * p + 1)).dist u v =
      if (v - u).val ≤ p then (v - u).val else (u - v).val := by
  split_ifs with hle
  · exact dist_cycleGraph_odd_of_le hp hle
  · have hvu_sum : (v - u).val + (u - v).val = 2 * p + 1 := by
      have hne : u ≠ v := by
        intro huv
        subst huv
        simp at hle
      have hsum : (v - u) + (u - v) = (0 : Fin (2 * p + 1)) := by abel
      have hpos : 0 < (v - u).val := by
        rw [Nat.pos_iff_ne_zero]
        intro hz
        exact hne (sub_eq_zero.mp (Fin.ext (by simpa using hz))).symm
      have hlt1 : (v - u).val < 2 * p + 1 := (v - u).isLt
      have hlt2 : (u - v).val < 2 * p + 1 := (u - v).isLt
      have hmod := congrArg Fin.val hsum
      rw [Fin.val_add, Fin.val_zero] at hmod
      have hdvd : (2 * p + 1) ∣ (v - u).val + (u - v).val := Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd with ⟨m, hm⟩
      have hm1 : m = 1 := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · omega
        · have hm_lt : m < 2 := by nlinarith
          omega
      rw [hm1, mul_one] at hm
      exact hm
    rw [dist_comm]
    exact dist_cycleGraph_odd_of_le hp (by omega)

end CyclePaths

/-! ### Fundamental Cycle, Basepoint/Orientation Classification, and Canonical Switching -/

section OddCycleSwitching

/-- Canonical oriented fundamental cycle `0 → 1 → ⋯ → 2p → 0` on `cycleGraph (2 * p + 1)` when
`1 ≤ p` (and `Walk.nil` when `p = 0`). -/
def oddCycleWalk (p : ℕ) : (cycleGraph (2 * p + 1)).Walk 0 0 :=
  if hp : 1 ≤ p then
    Walk.copy (cycleFwdWalk (by omega : 3 ≤ 2 * p + 1) 0 (2 * p + 1)) rfl (by simp)
  else Walk.nil

/-- For `1 ≤ p`, `oddCycleWalk p` has length `2 * p + 1`. -/
theorem oddCycleWalk_length {p : ℕ} (hp : 1 ≤ p) :
    (oddCycleWalk p).length = 2 * p + 1 := by
  rw [oddCycleWalk]
  simp only [hp, ↓reduceDIte, Walk.length_copy, cycleFwdWalk_length]

private lemma oddCycleWalk_getVert {p : ℕ} (hp : 1 ≤ p) {i : ℕ} (hi : i ≤ 2 * p + 1) :
    (oddCycleWalk p).getVert i = (i : Fin (2 * p + 1)) := by
  rw [oddCycleWalk]
  simp only [hp, ↓reduceDIte, Walk.getVert_copy]
  rw [cycleFwdWalk_getVert (by omega : 3 ≤ 2 * p + 1) 0 hi, zero_add]

private lemma oddCycleWalk_eq_cons {p : ℕ} (hp : 1 ≤ p) :
    let hn : 3 ≤ 2 * p + 1 := by omega
    let h01 : (cycleGraph (2 * p + 1)).Adj 0 1 :=
      (cycleGraph_adj_iff_eq_add_or_sub hn).mpr (Or.inl (by abel))
    let q : (cycleGraph (2 * p + 1)).Walk 1 0 :=
      Walk.copy (cycleFwdWalk hn 1 (2 * p)) rfl (by
        have h : (1 : Fin (2 * p + 1)) + ((2 * p : ℕ) : Fin (2 * p + 1)) =
            ((2 * p + 1 : ℕ) : Fin (2 * p + 1)) := by push_cast; abel
        rw [h, Nat.cast_add_one]
        simp)
    oddCycleWalk p = Walk.cons h01 q := by
  intro hn h01 q
  refine Walk.ext_getVert fun k ↦ ?_
  by_cases hk : k ≤ 2 * p + 1
  · rw [oddCycleWalk_getVert hp hk]
    cases k with
    | zero => simp
    | succ k' =>
      rw [Walk.getVert_cons_succ]
      dsimp [q]
      rw [Walk.getVert_copy, cycleFwdWalk_getVert hn 1 (by omega)]
      push_cast
      abel
  · have hlen1 : (oddCycleWalk p).length ≤ k := (oddCycleWalk_length hp).le.trans (by omega)
    have hlen2 : (Walk.cons h01 q).length ≤ k := by
      have : (Walk.cons h01 q).length = 2 * p + 1 := by simp [q]
      omega
    rw [Walk.getVert_of_length_le _ hlen1, Walk.getVert_of_length_le _ hlen2]

private lemma cycleFwdWalk_edges_mem_support {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n)
    (L : ℕ) {a b : Fin n} (he : s(a, b) ∈ (cycleFwdWalk hn u L).edges) :
    (b = a + 1 ∧ ∃ i < L, a = u + (i : Fin n)) ∨
      (a = b + 1 ∧ ∃ i < L, b = u + (i : Fin n)) := by
  induction L with
  | zero => simp [cycleFwdWalk] at he
  | succ L ih =>
    dsimp [cycleFwdWalk] at he
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · rcases ih he with ⟨rfl, i, hi, rfl⟩ | ⟨rfl, i, hi, rfl⟩
      · exact Or.inl ⟨rfl, i, by omega, rfl⟩
      · exact Or.inr ⟨rfl, i, by omega, rfl⟩
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨by push_cast; abel, L, Nat.lt_succ_self L, rfl⟩
      · exact Or.inr ⟨by push_cast; abel, L, Nat.lt_succ_self L, rfl⟩

/-- For `1 ≤ p`, `oddCycleWalk p` is a simple cycle of `cycleGraph (2 * p + 1)`. -/
theorem oddCycleWalk_isCycle {p : ℕ} (hp : 1 ≤ p) :
    (oddCycleWalk p).IsCycle := by
  rw [oddCycleWalk_eq_cons hp, Walk.cons_isCycle_iff]
  have hn : 3 ≤ 2 * p + 1 := by omega
  refine ⟨(isPath_copy _ _ _).mpr (isPath_cycleFwdWalk hn 1 (by omega)), fun hmem ↦ ?_⟩
  have hmem' : s(0, 1) ∈ (cycleFwdWalk hn 1 (2 * p)).edges := by
    simpa [Walk.edges_copy] using hmem
  rcases cycleFwdWalk_edges_mem_support hn 1 (2 * p) hmem' with
    ⟨_, i, hi, hi0⟩ | ⟨h01, i, hi, hi1⟩
  · have hmod : (1 + i) % (2 * p + 1) = 0 := by
      have h : ((1 + i : ℕ) : Fin (2 * p + 1)) = 0 := by
        push_cast; exact hi0.symm
      have hv := congrArg Fin.val h
      rwa [Fin.val_natCast, Fin.val_zero] at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · have h1v : (1 : Fin (2 * p + 1)).val = 1 := by
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * p + 1)]
    have hmod : (1 + i) % (2 * p + 1) = 1 := by
      have h : ((1 + i : ℕ) : Fin (2 * p + 1)) = 1 := by
        push_cast; exact hi1.symm
      have hv := congrArg Fin.val h
      rwa [Fin.val_natCast, h1v] at hv
    have h0 : i = 0 := by
      rw [Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    subst h0
    have hmod2 := congrArg Fin.val h01
    rw [Fin.val_zero, Fin.val_add, h1v] at hmod2
    rw [Nat.mod_eq_of_lt (by omega)] at hmod2
    omega

/-- Walk gain along the canonical forward walk `cycleFwdWalk hn u L` expressed as a product
over `Finset.range L`. -/
theorem walkGain_cycleFwdWalk_prod {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (φ : (cycleGraph n).Dart → ℂ) (u : Fin n) (L : ℕ) :
    walkGain φ (cycleFwdWalk hn u L) =
      ∏ i ∈ Finset.range L,
        φ ⟨(u + (i : Fin n), u + ((i + 1 : ℕ) : Fin n)),
          (cycleGraph_adj_iff_eq_add_or_sub hn).mpr
            (Or.inl (by push_cast; abel))⟩ := by
  induction L with
  | zero => simp [cycleFwdWalk]
  | succ L ih =>
    dsimp [cycleFwdWalk]
    rw [walkGain_concat, ih, Finset.prod_range_succ]

/-- For `1 ≤ p`, `walkGain φ (oddCycleWalk p)` equals the cyclic dart product
`∏ i : Fin (2 * p + 1), φ ⟨(i, i + 1), ...⟩`. -/
theorem walkGain_oddCycleWalk {p : ℕ} (hp : 1 ≤ p)
    (φ : (cycleGraph (2 * p + 1)).Dart → ℂ) :
    walkGain φ (oddCycleWalk p) =
      ∏ i : Fin (2 * p + 1),
        φ ⟨(i, i + 1),
          (cycleGraph_adj_iff_eq_add_or_sub (by omega : 3 ≤ 2 * p + 1)).mpr (Or.inl rfl)⟩ := by
  have hn : 3 ≤ 2 * p + 1 := by omega
  rw [oddCycleWalk]
  simp only [hp, ↓reduceDIte, walkGain_copy]
  rw [walkGain_cycleFwdWalk_prod hn φ 0 (2 * p + 1), ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  ext <;> simp

private lemma walkGain_cycleFwdWalk_full {p : ℕ} (hp : 1 ≤ p)
    (φ : (cycleGraph (2 * p + 1)).Dart → ℂ) (v : Fin (2 * p + 1)) :
    let hn : 3 ≤ 2 * p + 1 := by omega
    let w : (cycleGraph (2 * p + 1)).Walk v v :=
      Walk.copy (cycleFwdWalk hn v (2 * p + 1)) rfl (by simp)
    walkGain φ w = walkGain φ (oddCycleWalk p) := by
  intro hn w
  have hw : walkGain φ w =
      ∏ i : Fin (2 * p + 1),
        φ ⟨(v + i, v + i + 1),
          (cycleGraph_adj_iff_eq_add_or_sub hn).mpr (Or.inl rfl)⟩ := by
    dsimp [w]
    rw [walkGain_copy, walkGain_cycleFwdWalk_prod hn φ v (2 * p + 1),
      ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    ext <;> simp [add_assoc]
  rw [hw, walkGain_oddCycleWalk hp φ]
  refine Fintype.prod_equiv (Equiv.addLeft v) _ _ fun i ↦ ?_
  congr 1

/-- Every simple cycle `c` on `cycleGraph (2 * p + 1)` (`1 ≤ p`), regardless of starting vertex
and orientation, has walk gain equal either to `walkGain φ (oddCycleWalk p)` or to
`star (walkGain φ (oddCycleWalk p))`. -/
theorem IsConjSkewGain.walkGain_eq_or_star_of_isCycle_cycleGraph_odd {p : ℕ} (hp : 1 ≤ p)
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    {v : Fin (2 * p + 1)} (c : (cycleGraph (2 * p + 1)).Walk v v) (hc : c.IsCycle) :
    walkGain φ c = walkGain φ (oddCycleWalk p) ∨
      walkGain φ c = star (walkGain φ (oddCycleWalk p)) := by
  have hn : 3 ≤ 2 * p + 1 := by omega
  have aux_fwd : ∀ {u x : Fin (2 * p + 1)} (hadj : (cycleGraph (2 * p + 1)).Adj u x)
      (q : (cycleGraph (2 * p + 1)).Walk x u),
      (Walk.cons hadj q).IsCycle →
      (∀ i ≤ q.length, q.getVert i = x + (i : Fin (2 * p + 1))) →
      walkGain φ (Walk.cons hadj q) = walkGain φ (oddCycleWalk p) := by
    intro u x hadj q hd htail'
    have hd_len3 : 3 ≤ (Walk.cons hadj q).length := hd.three_le_length
    have hq_path : q.IsPath := ((Walk.cons_isCycle_iff q hadj).mp hd).1
    have hq_lt : q.length < 2 * p + 1 := by simpa using hq_path.length_lt
    have hq_end : x + (q.length : Fin (2 * p + 1)) = u := by
      simpa using (htail' q.length le_rfl).symm
    have hx : x = u + 1 := by
      rcases (cycleGraph_adj_iff_eq_add_or_sub hn).mp hadj with rfl | rfl
      · rfl
      · exfalso
        have h1 : (q.length : Fin (2 * p + 1)) = 1 := by
          calc
            (q.length : Fin (2 * p + 1)) = (u - 1 + (q.length : Fin (2 * p + 1))) - (u - 1) := by
              abel
            _ = u - (u - 1) := by rw [hq_end]
            _ = 1 := by abel
        have h1v : (1 : Fin (2 * p + 1)).val = 1 := by
          simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * p + 1)]
        have hmod : q.length % (2 * p + 1) = 1 := by
          have hv := congrArg Fin.val h1
          rwa [Fin.val_natCast, h1v] at hv
        rw [Nat.mod_eq_of_lt hq_lt] at hmod
        rw [Walk.length_cons] at hd_len3
        omega
    have hq_len : q.length = 2 * p := by
      have h1 : (q.length : Fin (2 * p + 1)) = u - x := by
        calc
          (q.length : Fin (2 * p + 1)) = (x + (q.length : Fin (2 * p + 1))) - x := by abel
          _ = u - x := by rw [hq_end]
      have h2 : (1 : Fin (2 * p + 1)) = x - u := by rw [hx]; abel
      have hsum : ((q.length + 1 : ℕ) : Fin (2 * p + 1)) = 0 := by
        push_cast
        rw [h1, h2]
        abel
      have hmod : (q.length + 1) % (2 * p + 1) = 0 := by
        have hv := congrArg Fin.val hsum
        rwa [Fin.val_natCast, Fin.val_zero] at hv
      have hdvd : (2 * p + 1) ∣ q.length + 1 := Nat.dvd_of_mod_eq_zero hmod
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    let W : (cycleGraph (2 * p + 1)).Walk u u :=
      Walk.copy (cycleFwdWalk hn u (2 * p + 1)) rfl (by simp)
    have hEq : Walk.cons hadj q = W := by
      refine Walk.ext_getVert fun k ↦ ?_
      by_cases hk : k ≤ 2 * p + 1
      · have hW : W.getVert k = u + (k : Fin (2 * p + 1)) := by
          dsimp [W]
          rw [Walk.getVert_copy, cycleFwdWalk_getVert hn u hk]
        rw [hW]
        cases k with
        | zero => simp
        | succ k' =>
          rw [Walk.getVert_cons_succ, htail' k' (by omega), hx]
          push_cast
          abel
      · have h1 : (Walk.cons hadj q).length ≤ k := by rw [Walk.length_cons, hq_len]; omega
        have h2 : W.length ≤ k := by dsimp [W]; rw [Walk.length_copy, cycleFwdWalk_length]; omega
        rw [Walk.getVert_of_length_le _ h1, Walk.getVert_of_length_le _ h2]
    rw [hEq]
    exact walkGain_cycleFwdWalk_full hp φ u
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ w _ hadj q =>
    have hq_path : q.IsPath := ((Walk.cons_isCycle_iff q hadj).mp hc).1
    rcases isPath_cycleGraph_cases hn q hq_path with hadd | hsub
    · left
      exact aux_fwd hadj q hc hadd
    · right
      have hrev_cyc : (Walk.cons hadj q).reverse.IsCycle := hc.reverse
      cases hcrev : (Walk.cons hadj q).reverse with
      | nil => exact absurd hcrev hrev_cyc.ne_nil
      | @cons _ y _ hadjR qR =>
        have hqR_path : qR.IsPath := ((Walk.cons_isCycle_iff qR hadjR).mp (hcrev ▸ hrev_cyc)).1
        have hrev_len : q.length + 1 = qR.length + 1 := by
          have h := congrArg Walk.length hcrev
          simpa [Walk.length_reverse] using h
        have hqR_len : qR.length = q.length := by omega
        have hnot_sub : ¬ (∀ i ≤ qR.length, qR.getVert i = y - (i : Fin (2 * p + 1))) := by
          intro hqR_sub
          have h3 : 3 ≤ (Walk.cons hadj q).length := hc.three_le_length
          have hq_ge2 : 2 ≤ q.length := by simpa using h3
          obtain ⟨m, hm⟩ : ∃ m, q.length = m + 2 := ⟨q.length - 2, by omega⟩
          have hget1_rev : (Walk.cons hadj q).reverse.getVert 1 = y := by
            rw [hcrev]; simp
          have hget1_orig : (Walk.cons hadj q).reverse.getVert 1 =
              (Walk.cons hadj q).getVert q.length := by
            rw [Walk.getVert_reverse]
            simp [Walk.length_cons]
          have hy_val : y = w - ((m + 1 : ℕ) : Fin (2 * p + 1)) := by
            rw [← hget1_rev, hget1_orig, hm, Walk.getVert_cons_succ, hsub (m + 1) (by omega)]
          have hget2_rev : (Walk.cons hadj q).reverse.getVert 2 = y - 1 := by
            rw [hcrev, Walk.getVert_cons_succ, hqR_sub 1 (by omega), Nat.cast_one]
          have hget2_orig : (Walk.cons hadj q).reverse.getVert 2 =
              (Walk.cons hadj q).getVert (m + 1) := by
            rw [Walk.getVert_reverse]
            simp [Walk.length_cons, hm]
          have hstep : (Walk.cons hadj q).getVert (m + 1) = y + 1 := by
            rw [Walk.getVert_cons_succ, hsub m (by omega), hy_val]
            push_cast
            abel
          have hcontra : y - 1 = y + 1 := by
            rw [← hget2_rev, hget2_orig, hstep]
          have h2 : (2 : Fin (2 * p + 1)) = 0 := by
            have h11 : (1 : Fin (2 * p + 1)) + 1 = 2 := by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * p + 1),
                Nat.mod_eq_of_lt (by omega : 2 < 2 * p + 1)]
            have hy : (y + 1) - (y - 1) = 0 := by rw [hcontra]; abel
            calc
              (2 : Fin (2 * p + 1)) = 1 + 1 := h11.symm
              _ = (y + 1) - (y - 1) := by abel
              _ = 0 := hy
          have hmod : 2 % (2 * p + 1) = 0 := by
            simpa [Fin.ext_iff] using h2
          rw [Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        rcases isPath_cycleGraph_cases hn qR hqR_path with hqR_add | hqR_sub
        · have hrev_gain : walkGain φ (Walk.cons hadj q).reverse = walkGain φ (oddCycleWalk p) := by
            rw [hcrev]
            exact aux_fwd hadjR qR (hcrev ▸ hrev_cyc) hqR_add
          rw [hφ.walkGain_reverse] at hrev_gain
          exact (star_eq_iff_star_eq.mp hrev_gain).symm
        · exact absurd hqR_sub hnot_sub

/-- Canonical switching potential on `cycleGraph (2 * p + 1)` (`1 ≤ p`) sending `0 ↦ 1` and
`u ↦ star (walkGain (conjSkewUnit φ) (0 → ⋯ → u))`. -/
@[expose] noncomputable def oddCycleSwitchPot {p : ℕ} (hp : 1 ≤ p)
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (u : Fin (2 * p + 1)) : Circle :=
  let hn : 3 ≤ 2 * p + 1 := by omega
  let P : (cycleGraph (2 * p + 1)).Walk 0 u :=
    Walk.copy (cycleFwdWalk hn 0 u.val) rfl ((zero_add _).trans (Fin.cast_val_eq_self u))
  show Submonoid.unitSphere ℂ from
    ⟨star (walkGain (conjSkewUnit φ) P), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_star, hφ.norm_walkGain_conjSkewUnit P])⟩

private lemma coe_oddCycleSwitchPot {p : ℕ} (hp : 1 ≤ p)
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (u : Fin (2 * p + 1)) :
    (oddCycleSwitchPot hp hφ u : ℂ) =
      star (walkGain (conjSkewUnit φ)
        (Walk.copy (cycleFwdWalk (by omega : 3 ≤ 2 * p + 1) 0 u.val) rfl
          ((zero_add _).trans (Fin.cast_val_eq_self u)))) :=
  rfl

/-- At the basepoint `0`, `oddCycleSwitchPot` takes value `1`. -/
@[simp]
lemma oddCycleSwitchPot_zero {p : ℕ} (hp : 1 ≤ p)
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ) :
    oddCycleSwitchPot hp hφ 0 = 1 := by
  ext
  rw [coe_oddCycleSwitchPot, walkGain_copy, walkGain_cycleFwdWalk_prod]
  simp

private lemma oddCycleSwitchPot_dart_lt {p : ℕ} (hp : 1 ≤ p)
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    {k : ℝ} (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = k)
    {u : Fin (2 * p + 1)} (hu : u.val < 2 * p) :
    let hn : 3 ≤ 2 * p + 1 := by omega
    let hadj : (cycleGraph (2 * p + 1)).Adj u (u + 1) :=
      (cycleGraph_adj_iff_eq_add_or_sub hn).mpr (Or.inl rfl)
    SimpleGraph.conjSkewSwitch φ (oddCycleSwitchPot hp hφ) ⟨(u, u + 1), hadj⟩ = (k : ℂ) := by
  intro hn hadj
  let d : (cycleGraph (2 * p + 1)).Dart := ⟨(u, u + 1), hadj⟩
  let P₁ : (cycleGraph (2 * p + 1)).Walk 0 u :=
    Walk.copy (cycleFwdWalk hn 0 u.val) rfl ((zero_add _).trans (Fin.cast_val_eq_self u))
  let P₂ : (cycleGraph (2 * p + 1)).Walk 0 (u + 1) :=
    Walk.copy (cycleFwdWalk hn 0 (u + 1).val) rfl
      ((zero_add _).trans (Fin.cast_val_eq_self (u + 1)))
  have hu1 : (u + 1).val = u.val + 1 := by
    rw [Fin.val_add]
    have h1 : (1 : Fin (2 * p + 1)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * p + 1)]
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hP₂_eq : P₂ = P₁.concat hadj := by
    refine Walk.ext_getVert fun i ↦ ?_
    rw [Walk.concat_eq_append]
    by_cases hi : i ≤ u.val + 1
    · dsimp [P₂]
      rw [Walk.getVert_copy, hu1, cycleFwdWalk_getVert hn 0 hi, zero_add, Walk.getVert_append]
      have hlen1 : P₁.length = u.val := by simp [P₁]
      rw [hlen1]
      split_ifs with hlt
      · dsimp [P₁]
        rw [Walk.getVert_copy, cycleFwdWalk_getVert hn 0 hlt.le, zero_add]
      · by_cases hi_u : i = u.val
        · subst hi_u
          simp
        · have hi_eq : i = u.val + 1 := by omega
          subst hi_eq
          simp [Walk.getVert_cons_succ]
    · have hlen2 : P₂.length ≤ i := by
        dsimp [P₂]; rw [Walk.length_copy, cycleFwdWalk_length, hu1]; omega
      have hlen1 : (P₁.append hadj.toWalk).length ≤ i := by
        simp [P₁]; omega
      rw [Walk.getVert_of_length_le _ hlen2, Walk.getVert_of_length_le _ hlen1]
  have hg2 : walkGain (conjSkewUnit φ) P₂ =
      walkGain (conjSkewUnit φ) P₁ * conjSkewUnit φ d := by
    rw [hP₂_eq, walkGain_concat]
  have hnorm_g2 :
      walkGain (conjSkewUnit φ) P₂ * star (walkGain (conjSkewUnit φ) P₂) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hφ.norm_walkGain_conjSkewUnit P₂,
      Complex.ofReal_one, one_pow]
  have hφd : φ d = (k : ℂ) * conjSkewUnit φ d := by
    rw [conjSkewUnit_apply, hk d]
    have hk_ne : (k : ℂ) ≠ 0 := by
      have : k = ‖φ d‖ := (hk d).symm
      rw [this]
      exact Complex.ofReal_ne_zero.mpr (hφ.norm_ne_zero d)
    field_simp [hk_ne]
  rw [conjSkewSwitch_apply, coe_oddCycleSwitchPot, coe_oddCycleSwitchPot, star_star]
  change walkGain (conjSkewUnit φ) P₁ * φ d * star (walkGain (conjSkewUnit φ) P₂) = (k : ℂ)
  rw [hφd]
  calc
    walkGain (conjSkewUnit φ) P₁ * ((k : ℂ) * conjSkewUnit φ d) *
        star (walkGain (conjSkewUnit φ) P₂)
      = (k : ℂ) * ((walkGain (conjSkewUnit φ) P₁ * conjSkewUnit φ d) *
          star (walkGain (conjSkewUnit φ) P₂)) := by ring
    _ = (k : ℂ) * (walkGain (conjSkewUnit φ) P₂ * star (walkGain (conjSkewUnit φ) P₂)) := by
          rw [hg2]
    _ = (k : ℂ) := by rw [hnorm_g2, mul_one]

private lemma oddCycleSwitchPot_dart_last {p : ℕ} (hp : 1 ≤ p)
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    {k : ℝ} (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = k) :
    let hn : 3 ≤ 2 * p + 1 := by omega
    let last : Fin (2 * p + 1) := ⟨2 * p, by omega⟩
    let hadj : (cycleGraph (2 * p + 1)).Adj last 0 :=
      (cycleGraph_adj_iff_eq_add_or_sub hn).mpr (Or.inl (by
        ext; simp [last, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * p + 1)]))
    SimpleGraph.conjSkewSwitch φ (oddCycleSwitchPot hp hφ) ⟨(last, 0), hadj⟩ =
      (k : ℂ) * Complex.exp ((Complex.arg (walkGain φ (oddCycleWalk p)) : ℂ) * Complex.I) := by
  intro hn last hadj
  let d : (cycleGraph (2 * p + 1)).Dart := ⟨(last, 0), hadj⟩
  let P_last : (cycleGraph (2 * p + 1)).Walk 0 last :=
    Walk.copy (cycleFwdWalk hn 0 last.val) rfl ((zero_add _).trans (Fin.cast_val_eq_self last))
  have hwalk_eq : oddCycleWalk p = P_last.concat hadj := by
    refine Walk.ext_getVert fun i ↦ ?_
    rw [Walk.concat_eq_append]
    by_cases hi : i ≤ 2 * p + 1
    · rw [oddCycleWalk_getVert hp hi, Walk.getVert_append]
      have hlen : P_last.length = 2 * p := by simp [P_last, last]
      rw [hlen]
      split_ifs with hlt
      · dsimp [P_last]
        rw [Walk.getVert_copy, cycleFwdWalk_getVert hn 0 hlt.le, zero_add]
      · by_cases hi_last : i = 2 * p
        · subst hi_last
          ext
          simp [last]
        · have hi_eq : i = 2 * p + 1 := by omega
          subst hi_eq
          simp [Walk.getVert_cons_succ]
    · have hlen1 : (oddCycleWalk p).length ≤ i := (oddCycleWalk_length hp).le.trans (by omega)
      have hlen2 : (P_last.append hadj.toWalk).length ≤ i := by
        simp [P_last, last]; omega
      rw [Walk.getVert_of_length_le _ hlen1, Walk.getVert_of_length_le _ hlen2]
  have hcyc_unit :
      walkGain (conjSkewUnit φ) P_last * conjSkewUnit φ d =
        walkGain (conjSkewUnit φ) (oddCycleWalk p) := by
    rw [hwalk_eq, walkGain_concat]
  have hunit_exp :
      walkGain (conjSkewUnit φ) (oddCycleWalk p) =
        Complex.exp ((Complex.arg (walkGain φ (oddCycleWalk p)) : ℂ) * Complex.I) := by
    let z : ℂ := walkGain φ (oddCycleWalk p)
    have hz_norm : (‖z‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hφ.norm_walkGain_pos _).ne'
    change walkGain (conjSkewUnit φ) (oddCycleWalk p) =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I)
    rw [hφ.walkGain_conjSkewUnit]
    change z / (‖z‖ : ℂ) = Complex.exp ((Complex.arg z : ℂ) * Complex.I)
    refine div_eq_of_eq_mul hz_norm ?_
    rw [mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  have hφd : φ d = (k : ℂ) * conjSkewUnit φ d := by
    rw [conjSkewUnit_apply, hk d]
    have hk_ne : (k : ℂ) ≠ 0 := by
      have : k = ‖φ d‖ := (hk d).symm
      rw [this]
      exact Complex.ofReal_ne_zero.mpr (hφ.norm_ne_zero d)
    field_simp [hk_ne]
  rw [conjSkewSwitch_apply, oddCycleSwitchPot_zero, Circle.coe_one, mul_one,
    coe_oddCycleSwitchPot, star_star]
  change walkGain (conjSkewUnit φ) P_last * φ d =
    (k : ℂ) * Complex.exp ((Complex.arg (walkGain φ (oddCycleWalk p)) : ℂ) * Complex.I)
  rw [hφd]
  calc
    walkGain (conjSkewUnit φ) P_last * ((k : ℂ) * conjSkewUnit φ d)
      = (k : ℂ) * (walkGain (conjSkewUnit φ) P_last * conjSkewUnit φ d) := by ring
    _ = (k : ℂ) * walkGain (conjSkewUnit φ) (oddCycleWalk p) := by rw [hcyc_unit]
    _ = (k : ℂ) * Complex.exp ((Complex.arg (walkGain φ (oddCycleWalk p)) : ℂ) * Complex.I) := by
          rw [hunit_exp]

private lemma walkGain_conjSkewSwitch_oddCycleSwitchPot_fwd {p : ℕ} (hp : 1 ≤ p)
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    {k : ℝ} (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = k)
    (u : Fin (2 * p + 1)) {L : ℕ} (hL : L ≤ 2 * p) :
    let hn : 3 ≤ 2 * p + 1 := by omega
    let θ : ℝ := Complex.arg (walkGain φ (oddCycleWalk p))
    walkGain (SimpleGraph.conjSkewSwitch φ (oddCycleSwitchPot hp hφ)) (cycleFwdWalk hn u L) =
      if u.val + L ≤ 2 * p then (k : ℂ) ^ L
      else (k : ℂ) ^ L * Complex.exp ((θ : ℂ) * Complex.I) := by
  intro hn θ
  let φ' := SimpleGraph.conjSkewSwitch φ (oddCycleSwitchPot hp hφ)
  induction L with
  | zero =>
    have hu : u.val ≤ 2 * p := Nat.le_of_lt_succ u.isLt
    simp [cycleFwdWalk, hu]
  | succ L ih =>
    have hL' : L ≤ 2 * p := by omega
    have ih' := ih hL'
    dsimp [cycleFwdWalk]
    rw [walkGain_concat]
    let w : Fin (2 * p + 1) := u + (L : Fin (2 * p + 1))
    have hw_eq : u + ((L + 1 : ℕ) : Fin (2 * p + 1)) = w + 1 := by
      dsimp [w]; push_cast; abel
    have hw_val : w.val = (u.val + L) % (2 * p + 1) := by
      dsimp [w]
      rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : L < 2 * p + 1)]
    have hstep_cast :
        (⟨(u + (L : Fin (2 * p + 1)), u + ((L + 1 : ℕ) : Fin (2 * p + 1))),
          (cycleGraph_adj_iff_eq_add_or_sub hn).mpr
            (Or.inl (by push_cast; abel))⟩ :
            (cycleGraph (2 * p + 1)).Dart) =
          ⟨(w, w + 1), (cycleGraph_adj_iff_eq_add_or_sub hn).mpr (Or.inl rfl)⟩ := by
      ext
      · rfl
      · exact congrArg Fin.val hw_eq
    change walkGain φ' (cycleFwdWalk hn u L) *
        φ' ⟨(u + (L : Fin (2 * p + 1)), u + ((L + 1 : ℕ) : Fin (2 * p + 1))), _⟩ = _
    rw [hstep_cast]
    by_cases h1 : u.val + L < 2 * p
    · have hw_lt : w.val < 2 * p := by
        rw [hw_val, Nat.mod_eq_of_lt (by omega)]
        omega
      have hL_le : u.val + L ≤ 2 * p := by omega
      have hL1_le : u.val + (L + 1) ≤ 2 * p := by omega
      dsimp only [φ']
      rw [ih', ite_eq_left_iff.mpr (fun h ↦ absurd hL_le h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hL1_le h),
        oddCycleSwitchPot_dart_lt hp hφ hk hw_lt, pow_succ]
    · by_cases h2 : u.val + L = 2 * p
      · have hw_last : w = ⟨2 * p, by omega⟩ := by
          ext
          rw [hw_val, h2, Nat.mod_eq_of_lt (by omega)]
        have hstep_last :
            φ' ⟨(w, w + 1), (cycleGraph_adj_iff_eq_add_or_sub hn).mpr (Or.inl rfl)⟩ =
              (k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          have hdart :
              (⟨(w, w + 1), (cycleGraph_adj_iff_eq_add_or_sub hn).mpr (Or.inl rfl)⟩ :
                (cycleGraph (2 * p + 1)).Dart) =
                ⟨(⟨2 * p, by omega⟩, 0),
                  (cycleGraph_adj_iff_eq_add_or_sub hn).mpr (Or.inl (by
                    ext; simp [Fin.val_add]))⟩ := by
            ext
            · exact congrArg Fin.val hw_last
            · simp [hw_last, Fin.val_add]
          rw [hdart]
          exact oddCycleSwitchPot_dart_last hp hφ hk
        have hL_le : u.val + L ≤ 2 * p := by omega
        have hL1_not : ¬ (u.val + (L + 1) ≤ 2 * p) := by omega
        rw [ih', ite_eq_left_iff.mpr (fun h ↦ absurd hL_le h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hL1_not), hstep_last, pow_succ]
        ring
      · have hgt : 2 * p + 1 ≤ u.val + L := by omega
        have hlt_2n : u.val + L < 2 * (2 * p + 1) := by
          have := u.isLt
          omega
        have hw_val' : w.val = u.val + L - (2 * p + 1) := by
          have hmod : (u.val + L) % (2 * p + 1) = (u.val + L - (2 * p + 1)) % (2 * p + 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hgt]
            rw [Nat.add_mod_right]
          rw [hw_val, hmod, Nat.mod_eq_of_lt (by omega)]
        have hw_lt : w.val < 2 * p := by omega
        have hL_not : ¬ (u.val + L ≤ 2 * p) := by omega
        have hL1_not : ¬ (u.val + (L + 1) ≤ 2 * p) := by omega
        dsimp only [φ']
        rw [ih', ite_eq_right_iff.mpr (fun h ↦ absurd h hL_not),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hL1_not),
          oddCycleSwitchPot_dart_lt hp hφ hk hw_lt, pow_succ]
        ring

/-- Any unbalanced conjugate skew gain `φ` on `cycleGraph (2 * p + 1)` forces `1 ≤ p` and
`walkGain φ (oddCycleWalk p) ≠ (‖walkGain φ (oddCycleWalk p)‖ : ℂ)`. -/
theorem IsConjSkewGain.one_le_and_walkGain_ne_norm_of_not_isConjSkewBalanced_cycleGraph_odd
    {p : ℕ} {φ : (cycleGraph (2 * p + 1)).Dart → ℂ}
    (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    (hunbal : ¬ (cycleGraph (2 * p + 1)).IsConjSkewBalanced φ) :
    1 ≤ p ∧ walkGain φ (oddCycleWalk p) ≠ (‖walkGain φ (oddCycleWalk p)‖ : ℂ) := by
  have hp : 1 ≤ p := by
    by_contra hp0
    have hp_zero : p = 0 := by omega
    subst hp_zero
    apply hunbal
    intro u c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    cases c with
    | nil => simp at h3
    | @cons _ w _ hadj _ =>
      exact absurd hadj cycleGraph_one_adj
  refine ⟨hp, fun hnorm ↦ hunbal fun u c hc ↦ ?_⟩
  rcases IsConjSkewGain.walkGain_eq_or_star_of_isCycle_cycleGraph_odd hp hφ c hc with
    hgain | hgain
  · rw [hgain, hnorm, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  · rw [hgain, hnorm]
    simp

/-- If `1 ≤ p`, `φ` is a conjugate skew gain on `cycleGraph (2 * p + 1)`, and every dart of `φ`
has modulus `k`, then `0 < k`. -/
theorem IsConjSkewGain.pos_of_forall_norm_eq_cycleGraph_odd {p : ℕ} (hp : 1 ≤ p)
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    {k : ℝ} (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = k) : 0 < k := by
  have hn : 3 ≤ 2 * p + 1 := by omega
  let d : (cycleGraph (2 * p + 1)).Dart :=
    ⟨(0, 1), (cycleGraph_adj_iff_eq_add_or_sub hn).mpr (Or.inl (by abel))⟩
  rw [← hk d]
  exact hφ.norm_pos d

/-- Canonical switched distance matrix of an odd cycle `cycleGraph (2 * p + 1)` with edge modulus
`k` and fundamental cycle argument `θ`, matching lines 336–343 of `arXiv:2307.05718v1`. -/
@[expose] noncomputable def oddCycleSwitchedDistMatrix (p : ℕ) (k θ : ℝ) :
    Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℂ :=
  fun u v ↦
    if (v - u).val ≤ p then
      ((v - u).val : ℂ) * (k : ℂ) ^ (v - u).val *
        (if u ≤ v then 1 else Complex.exp ((θ : ℂ) * Complex.I))
    else
      ((u - v).val : ℂ) * (k : ℂ) ^ (u - v).val *
        (if v ≤ u then 1 else Complex.exp (-(θ : ℂ) * Complex.I))

/-- Definitional unfolding of `Papers.arxiv_2307_05718.oddCycleSwitchedDistMatrix`. -/
lemma oddCycleSwitchedDistMatrix_def (p : ℕ) (k θ : ℝ) (u v : Fin (2 * p + 1)) :
    oddCycleSwitchedDistMatrix p k θ u v =
      if (v - u).val ≤ p then
        ((v - u).val : ℂ) * (k : ℂ) ^ (v - u).val *
          (if u ≤ v then 1 else Complex.exp ((θ : ℂ) * Complex.I))
      else
        ((u - v).val : ℂ) * (k : ℂ) ^ (u - v).val *
          (if v ≤ u then 1 else Complex.exp (-(θ : ℂ) * Complex.I)) :=
  rfl

private lemma fin_add_val_le_iff {n : ℕ} (u v : Fin n) :
    u.val + (v - u).val ≤ n - 1 ↔ u ≤ v := by
  by_cases huv : u ≤ v
  · rw [Fin.sub_val_of_le huv]
    have huv_val : u.val ≤ v.val := huv
    have hv : v.val ≤ n - 1 := Nat.le_pred_of_lt v.isLt
    have hsub : u.val + (v.val - u.val) = v.val := by omega
    rw [hsub]
    exact ⟨fun _ ↦ huv, fun _ ↦ hv⟩
  · have hlt : v < u := lt_of_not_ge huv
    rw [Fin.coe_sub_iff_lt.mpr hlt]
    have hvu : v.val < u.val := hlt
    have : n ≤ u.val + (n + v.val - u.val) := by omega
    have hn : 1 ≤ n := Nat.one_le_of_lt u.isLt
    omega

/-- Switching an odd-cycle conjugate skew gain of constant edge modulus `k` by `oddCycleSwitchPot`
produces the canonical distance matrix `oddCycleSwitchedDistMatrix p k θ`, where
`θ = Complex.arg (walkGain φ (oddCycleWalk p))`. -/
theorem IsConjSkewGain.csgDistMatrix_conjSkewSwitch_oddCycleSwitchPot {p : ℕ} (hp : 1 ≤ p)
    {φ : (cycleGraph (2 * p + 1)).Dart → ℂ} (hφ : (cycleGraph (2 * p + 1)).IsConjSkewGain φ)
    {k : ℝ} (hk : ∀ d : (cycleGraph (2 * p + 1)).Dart, ‖φ d‖ = k) :
    csgDistMatrix (cycleGraph (2 * p + 1))
        (SimpleGraph.conjSkewSwitch φ (oddCycleSwitchPot hp hφ)) =
      oddCycleSwitchedDistMatrix p k (Complex.arg (walkGain φ (oddCycleWalk p))) := by
  let φ' := SimpleGraph.conjSkewSwitch φ (oddCycleSwitchPot hp hφ)
  have hφ' : (cycleGraph (2 * p + 1)).IsConjSkewGain φ' := hφ.conjSkewSwitch _
  have hcompat' : IsDistCompat (cycleGraph (2 * p + 1)) φ' := isDistCompat_cycleGraph_odd p φ'
  have hH' : (csgDistMatrix (cycleGraph (2 * p + 1)) φ').IsHermitian :=
    IsConjSkewGain.isHermitian_csgDistMatrix hφ' hcompat'
  have h_le : ∀ a b : Fin (2 * p + 1), (b - a).val ≤ p →
      csgDistMatrix (cycleGraph (2 * p + 1)) φ' a b =
        ((b - a).val : ℂ) * (k : ℂ) ^ (b - a).val *
          (if a ≤ b then 1
            else Complex.exp ((Complex.arg (walkGain φ (oddCycleWalk p)) : ℂ) * Complex.I)) := by
    intro a b hab
    have hn : 3 ≤ 2 * p + 1 := by omega
    let L : ℕ := (b - a).val
    have hL : L ≤ 2 * p := by omega
    have hL_lt : L < 2 * p + 1 := by omega
    have hb_eq : a + (L : Fin (2 * p + 1)) = b := by
      dsimp [L]
      rw [Fin.cast_val_eq_self (b - a), add_sub_cancel]
    let P : (cycleGraph (2 * p + 1)).Walk a b := Walk.copy (cycleFwdWalk hn a L) rfl hb_eq
    have hP : IsShortestPath (cycleGraph (2 * p + 1)) P := by
      refine isShortestPath_iff.mpr ⟨(isPath_copy _ _ _).mpr (isPath_cycleFwdWalk hn a hL_lt), ?_⟩
      rw [Walk.length_copy, cycleFwdWalk_length, dist_cycleGraph_odd hp a b,
        ite_eq_left_iff.mpr (fun h ↦ absurd hab h)]
    rw [IsConjSkewGain.csgDistMatrix_apply_of_isShortestPath hφ' hcompat' hP,
      dist_cycleGraph_odd hp a b, ite_eq_left_iff.mpr (fun h ↦ absurd hab h)]
    dsimp [P]
    rw [walkGain_copy, walkGain_conjSkewSwitch_oddCycleSwitchPot_fwd hp hφ hk a hL]
    have hiff : a.val + L ≤ 2 * p ↔ a ≤ b := by
      simpa [L, Nat.add_sub_cancel] using fin_add_val_le_iff a b
    by_cases hle : a ≤ b
    · have hle' : a.val + L ≤ 2 * p := hiff.mpr hle
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
      ring
    · have hle' : ¬ (a.val + L ≤ 2 * p) := fun h ↦ hle (hiff.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
      ring
  ext u v
  rw [oddCycleSwitchedDistMatrix_def]
  by_cases hvu : (v - u).val ≤ p
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvu h)]
    exact h_le u v hvu
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvu)]
    have hne : u ≠ v := by
      intro huv
      subst huv
      simp at hvu
    have huv_sum : (v - u).val + (u - v).val = 2 * p + 1 := by
      have hsum : (v - u) + (u - v) = (0 : Fin (2 * p + 1)) := by abel
      have hpos : 0 < (v - u).val := by
        rw [Nat.pos_iff_ne_zero]
        intro hz
        exact hne (sub_eq_zero.mp (Fin.ext (by simpa using hz))).symm
      have hmod := congrArg Fin.val hsum
      rw [Fin.val_add, Fin.val_zero] at hmod
      have hdvd : (2 * p + 1) ∣ (v - u).val + (u - v).val := Nat.dvd_of_mod_eq_zero hmod
      have hlt1 : (v - u).val < 2 * p + 1 := (v - u).isLt
      have hlt2 : (u - v).val < 2 * p + 1 := (u - v).isLt
      rcases hdvd with ⟨m, hm⟩
      have hm1 : m = 1 := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · omega
        · have hm_lt : m < 2 := by nlinarith
          omega
      rw [hm1, mul_one] at hm
      exact hm
    have huv_le : (u - v).val ≤ p := by omega
    have hstar : csgDistMatrix (cycleGraph (2 * p + 1)) φ' u v =
        star (csgDistMatrix (cycleGraph (2 * p + 1)) φ' v u) := by
      simpa [Matrix.conjTranspose_apply] using (hH'.apply u v).symm
    rw [hstar, h_le v u huv_le]
    split_ifs with hle
    · simp [star_mul, Complex.conj_ofReal]; ring
    · simp [star_mul, Complex.conj_ofReal, ← Complex.exp_conj]; ring

end OddCycleSwitching

end Papers.arxiv_2307_05718
