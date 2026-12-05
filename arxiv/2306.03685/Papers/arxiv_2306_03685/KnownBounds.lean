module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Tuvi Etzion,
   "Permutations that Separate Close Elements, and Rectangle Packings in the Torus",
   arXiv:2306.03685, https://arxiv.org/abs/2306.03685, DOI: https://doi.org/10.37236/12711.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03685.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Known Bounds, Mammoliti–Simpson Theorem 3.7, Blackburn's Theorem, and Theorem 1 (Bullet 1)

This module proves the §1 background theorems and the first bullet of Theorem 1 from
`arXiv:2306.03685` directly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

## Main declarations

- `Papers.arxiv_2306_03685.sigma_le_div`: Mammoliti–Simpson upper bound
  `σ(n, k) ≤ ⌊(n - 1) / k⌋` for `2 ≤ k < n`.
- `Papers.arxiv_2306_03685.exists_isClashFree_of_mul_le`: unified explicit Hamiltonian-cycle
  construction of a `(t, k)`-clash-free permutation whenever `1 ≤ t`, `2 ≤ k`, and
  `(t + 1) * k ≤ n`.
- `Papers.arxiv_2306_03685.exists_isClashFree_of_mul_succ`: exact-divisibility construction
  for `n = (s + 1) * k`.
- `Papers.arxiv_2306_03685.mammolitiSimpson_thm_3_7`: Mammoliti–Simpson Theorem 3.7 showing
  `σ(n, k) = ⌊(n - 1) / k⌋` whenever `k ∣ n`, `s ∣ n`, `gcd(n, k) = 1`, or `gcd(n, s) = 1`.
- `Papers.arxiv_2306_03685.exists_isClashFree_pred`,
  `Papers.arxiv_2306_03685.sigma_mem_pair`: Blackburn's theorem resolving the Mammoliti–Simpson
  conjecture `σ(n, k) ∈ {⌊(n - 1) / k⌋ - 1, ⌊(n - 1) / k⌋}`.
- `Papers.arxiv_2306_03685.sigma_eq_div_of_ge_or_eq`: Theorem 1, bullet 1
  (`r ≥ s` or `k = r` implies `σ(n, k) = ⌊(n - 1) / k⌋`).
- `Papers.arxiv_2306_03685.counterexample_proof_ineq_main_167`: counterexample to the reversed
  proof inequality `⌊(n - 1) / s⌋ ≤ k + 1` in the `r > s` case of Theorem 1, bullet 1.

## Source correspondence

- `main.tex` (`sec:introduction`, lines 74–79, 142–146, 155,
  165–170).
-/

public section

namespace Papers.arxiv_2306_03685

/-! ### Part 1: Mammoliti–Simpson Upper Bound -/

/-- Mammoliti–Simpson upper bound: for `2 ≤ k < n`, `sigma n k ≤ (n - 1) / k`. -/
theorem sigma_le_div {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) : sigma n k ≤ (n - 1) / k := by
  have : NeZero n := ⟨by omega⟩
  rw [sigma_le_iff hk hkn]
  intro s ⟨π, hπ⟩
  have hsn : s < n := by
    by_contra hge
    exact not_isClashFree_of_two_le hk hkn (Nat.le_of_not_lt hge) π hπ
  have hdisj : Pairwise fun i j : ZMod n ↦ Disjoint (rectCells n s k π i) (rectCells n s k π j) :=
    (isClashFree_iff_pairwiseDisjoint_rectCells π).mp hπ
  have hsetDisj : (↑(Finset.univ : Finset (ZMod n)) : Set (ZMod n)).PairwiseDisjoint
      (fun i ↦ rectCells n s k π i) := fun i _ j _ hij ↦ hdisj hij
  have hcard_union : (Finset.univ.biUnion fun i : ZMod n ↦ rectCells n s k π i).card =
      n * (s * k) := by
    rw [Finset.card_biUnion hsetDisj]
    simp only [card_rectCells (le_of_lt hsn) (le_of_lt hkn), Finset.sum_const,
      Finset.card_univ, ZMod.card, smul_eq_mul]
  have hcard_le : n * (s * k) ≤ n * n := by
    calc n * (s * k) = (Finset.univ.biUnion fun i : ZMod n ↦ rectCells n s k π i).card :=
          hcard_union.symm
      _ ≤ (Finset.univ : Finset (ZMod n × ZMod n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = n * n := by simp [Fintype.card_prod, ZMod.card]
  have hsk_le : s * k ≤ n := Nat.le_of_mul_le_mul_left hcard_le (by omega)
  suffices hsk_lt : s * k < n by
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  by_contra hnotlt
  have hsk_eq : s * k = n := by omega
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have : s = 0 := by omega
    subst this; omega
  have huniv : Finset.univ.biUnion (fun i : ZMod n ↦ rectCells n s k π i) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [hcard_union, hsk_eq, Fintype.card_prod, ZMod.card]
  have hcover : ∀ c : ZMod n × ZMod n, ∃ i : ZMod n, c ∈ rectCells n s k π i := by
    intro c
    have hc : c ∈ Finset.univ.biUnion (fun i : ZMod n ↦ rectCells n s k π i) := by
      rw [huniv]; exact Finset.mem_univ c
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using hc
  have htop_zero : ∀ (a : ZMod n) (i : ZMod n),
      (a, π 0 + ((k - 1 : ℕ) : ZMod n)) ∈ rectCells n s k π 0 →
      (a, π 0 + (k : ZMod n)) ∈ rectCells n s k π i →
      i ≠ 0 ∧ π i = π 0 + (k : ZMod n) ∧ ∃ x < s, a = i + (x : ZMod n) := by
    intro a i hbelow habove
    rcases mem_rectCells_iff.mp habove with ⟨x, hx, y, hy, heq⟩
    have ha : a = i + (x : ZMod n) := congrArg Prod.fst heq
    have hb : π 0 + (k : ZMod n) = π i + (y : ZMod n) := congrArg Prod.snd heq
    have hi0 : i ≠ 0 := by
      rintro rfl
      have hky : (k : ZMod n) = (y : ZMod n) := add_left_cancel hb
      have hval := congrArg ZMod.val hky
      rw [ZMod.val_natCast_of_lt hkn, ZMod.val_natCast_of_lt (lt_trans hy hkn)] at hval
      omega
    have hy0 : y = 0 := by
      by_contra hynz
      have hy1 : 1 ≤ y := by omega
      have hmem_i : (a, π 0 + ((k - 1 : ℕ) : ZMod n)) ∈ rectCells n s k π i := by
        refine mem_rectCells_iff.mpr ⟨x, hx, y - 1, by omega, Prod.ext ha ?_⟩
        have h1 : ((k - 1 : ℕ) : ZMod n) = (k : ZMod n) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have h2 : ((y - 1 : ℕ) : ZMod n) = (y : ZMod n) - 1 := by
          rw [Nat.cast_sub hy1, Nat.cast_one]
        rw [h1, h2, ← add_sub_assoc, hb, add_sub_assoc]
      exact Finset.disjoint_left.mp (hdisj hi0.symm) hbelow hmem_i
    subst hy0
    simp only [Nat.cast_zero, add_zero] at hb
    exact ⟨hi0, hb.symm, x, hx, ha⟩
  obtain ⟨i, hi_mem⟩ := hcover (0, π 0 + (k : ZMod n))
  have hbelow0 : ((0 : ZMod n), π 0 + ((k - 1 : ℕ) : ZMod n)) ∈ rectCells n s k π 0 :=
    mem_rectCells_iff.mpr ⟨0, by omega, k - 1, by omega, by simp⟩
  obtain ⟨hi0, hpi, x, hx, h0x⟩ := htop_zero 0 i hbelow0 hi_mem
  have hx_pos : 1 ≤ x := by
    by_contra hx0
    have : x = 0 := by omega
    subst this
    simp only [Nat.cast_zero, add_zero] at h0x
    exact hi0 h0x.symm
  obtain ⟨j, hj_mem⟩ := hcover (((s - x : ℕ) : ZMod n), π 0 + (k : ZMod n))
  have hbelow1 : (((s - x : ℕ) : ZMod n), π 0 + ((k - 1 : ℕ) : ZMod n)) ∈
      rectCells n s k π 0 :=
    mem_rectCells_iff.mpr ⟨s - x, by omega, k - 1, by omega, by simp⟩
  obtain ⟨_, hpj, x', hx', hsx⟩ := htop_zero ((s - x : ℕ) : ZMod n) j hbelow1 hj_mem
  have hij : j = i := π.injective (hpj.trans hpi.symm)
  rw [hij] at hsx
  have hcast_eq : (s : ZMod n) = (x' : ZMod n) := by
    have hsub : ((s - x : ℕ) : ZMod n) = (s : ZMod n) - (x : ZMod n) :=
      Nat.cast_sub (le_of_lt hx)
    have hi_eq : i = -(x : ZMod n) := eq_neg_of_add_eq_zero_left h0x.symm
    rw [hsub, hi_eq] at hsx
    calc (s : ZMod n) = (s : ZMod n) - (x : ZMod n) + (x : ZMod n) := by ring
      _ = (-(x : ZMod n) + (x' : ZMod n)) + (x : ZMod n) := by rw [hsx]
      _ = (x' : ZMod n) := by ring
  have hval := congrArg ZMod.val hcast_eq
  rw [ZMod.val_natCast_of_lt hsn, ZMod.val_natCast_of_lt (lt_trans hx' hsn)] at hval
  omega

/-! ### Part 2: Unified Explicit Construction (`(t + 1) * k ≤ n`) -/

private theorem walk_tot {L g : ℕ} (hL : 2 ≤ L) (hg : 1 ≤ g) :
    (g - 1) * (L - 1) + L + (g - 1) = g * L := by
  have h1 : (g - 1) * (L - 1) + (g - 1) = (g - 1) * L := by
    calc (g - 1) * (L - 1) + (g - 1) = (g - 1) * (L - 1 + 1) := by ring
      _ = (g - 1) * L := by rw [Nat.sub_add_cancel (by omega)]
  have h2 : (g - 1) * L + L = g * L := by
    calc (g - 1) * L + L = (g - 1 + 1) * L := by ring
      _ = g * L := by rw [Nat.sub_add_cancel hg]
  omega

/-- Explicit Hamiltonian-cycle map `Fin (g * L) → Fin L × Fin g` (on underlying `ℕ` values)
used to build `(k, n / k - 1)`-clash-free permutations on `ZMod n` where `g = gcd(n, n / k)` and
`L = n / g`. -/
private def walkPair (L g : ℕ) (i : ℕ) : ℕ × ℕ :=
  if i < (g - 1) * (L - 1) then
    (((g - 1 - i / (L - 1)) % L + i % (L - 1) + 1) % L, i / (L - 1))
  else if i < (g - 1) * (L - 1) + L then
    ((i - (g - 1) * (L - 1) + 1) % L, g - 1)
  else
    ((i - ((g - 1) * (L - 1) + L) + 1) % L, g - 2 - (i - ((g - 1) * (L - 1) + L)))

/-- Explicit inverse of `walkPair L g` on `[0, L) × [0, g)`. -/
private def walkInv (L g : ℕ) (r c : ℕ) : ℕ :=
  if c = g - 1 then
    (g - 1) * (L - 1) + (if r = 0 then L - 1 else r - 1)
  else if r = (g - 1 - c) % L then
    (g - 1) * (L - 1) + L + (g - 2 - c)
  else
    c * (L - 1) + (if (g - 1 - c) % L < r then r - (g - 1 - c) % L - 1
      else r + L - (g - 1 - c) % L - 1)

/-- Step size `Δ(i) ∈ {q - 1, q, q + 1}` between consecutive elements of the Hamiltonian cycle. -/
private def stepSize (n L g q : ℕ) (i : ℕ) : ℕ :=
  if i < (g - 1) * (L - 1) ∧ i % (L - 1) = L - 2 then q + 1
  else if (g - 1) * (L - 1) + L - 1 ≤ i ∧ i < n - 1 then q - 1
  else q

private theorem walkPair_reg1 {L g i : ℕ} (h1 : i < (g - 1) * (L - 1)) :
    walkPair L g i = (((g - 1 - i / (L - 1)) % L + i % (L - 1) + 1) % L, i / (L - 1)) := by
  unfold walkPair; rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]

private theorem walkPair_reg2 {L g i : ℕ} (h1 : ¬ i < (g - 1) * (L - 1))
    (h2 : i < (g - 1) * (L - 1) + L) :
    walkPair L g i = ((i - (g - 1) * (L - 1) + 1) % L, g - 1) := by
  unfold walkPair
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]

private theorem walkPair_reg3 {L g i : ℕ} (h1 : ¬ i < (g - 1) * (L - 1))
    (h2 : ¬ i < (g - 1) * (L - 1) + L) :
    walkPair L g i =
      ((i - ((g - 1) * (L - 1) + L) + 1) % L, g - 2 - (i - ((g - 1) * (L - 1) + L))) := by
  unfold walkPair
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]

private theorem walkInv_top {L g r c : ℕ} (h1 : c = g - 1) :
    walkInv L g r c = (g - 1) * (L - 1) + (if r = 0 then L - 1 else r - 1) := by
  unfold walkInv; rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]

private theorem walkInv_diag {L g r c : ℕ} (h1 : c ≠ g - 1) (h2 : r = (g - 1 - c) % L) :
    walkInv L g r c = (g - 1) * (L - 1) + L + (g - 2 - c) := by
  unfold walkInv
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]

private theorem walkInv_reg1 {L g r c : ℕ} (h1 : c ≠ g - 1) (h2 : r ≠ (g - 1 - c) % L) :
    walkInv L g r c = c * (L - 1) + (if (g - 1 - c) % L < r then r - (g - 1 - c) % L - 1
      else r + L - (g - 1 - c) % L - 1) := by
  unfold walkInv
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]

private theorem walkPair_lt {L g i : ℕ} (hL : 2 ≤ L) (hg : 1 ≤ g) :
    (walkPair L g i).1 < L ∧ (walkPair L g i).2 < g := by
  have htot := walk_tot hL hg
  by_cases h1 : i < (g - 1) * (L - 1)
  · rw [walkPair_reg1 h1]
    have hdiv : i / (L - 1) < g - 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
    exact ⟨Nat.mod_lt _ (by omega), by omega⟩
  · by_cases h2 : i < (g - 1) * (L - 1) + L
    · rw [walkPair_reg2 h1 h2]
      exact ⟨Nat.mod_lt _ (by omega), by omega⟩
    · rw [walkPair_reg3 h1 h2]
      exact ⟨Nat.mod_lt _ (by omega), by omega⟩

private theorem walkInv_lt {L g r c : ℕ} (hL : 2 ≤ L) (hg : 1 ≤ g) (hr : r < L) (hc : c < g) :
    walkInv L g r c < g * L := by
  have htot := walk_tot hL hg
  by_cases h1 : c = g - 1
  · rw [walkInv_top h1]
    split_ifs <;> omega
  · by_cases h2 : r = (g - 1 - c) % L
    · rw [walkInv_diag h1 h2]; omega
    · rw [walkInv_reg1 h1 h2]
      have ha : (g - 1 - c) % L < L := Nat.mod_lt _ (by omega)
      have hlt : (if (g - 1 - c) % L < r then r - (g - 1 - c) % L - 1
          else r + L - (g - 1 - c) % L - 1) < L - 1 := by
        split_ifs <;> omega
      have hmul : (c + 1) * (L - 1) ≤ (g - 1) * (L - 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith

private theorem walkInv_walkPair {L g i : ℕ} (hL : 2 ≤ L) (hg : 1 ≤ g) (hi : i < g * L) :
    walkInv L g (walkPair L g i).1 (walkPair L g i).2 = i := by
  have htot := walk_tot hL hg
  by_cases h1 : i < (g - 1) * (L - 1)
  · rw [walkPair_reg1 h1]
    set c := i / (L - 1)
    set t := i % (L - 1)
    set a := (g - 1 - c) % L
    have hc : c < g - 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
    have ht : t < L - 1 := Nat.mod_lt _ (by omega)
    have ha : a < L := Nat.mod_lt _ (by omega)
    have hne_c : c ≠ g - 1 := by omega
    have hne_r : (a + t + 1) % L ≠ a := by
      by_cases hlt : a + t + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hmod : (a + t + 1) % L = a + t + 1 - L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
    rw [walkInv_reg1 hne_c hne_r]
    have ht_eq : (if a < (a + t + 1) % L then (a + t + 1) % L - a - 1
        else (a + t + 1) % L + L - a - 1) = t := by
      by_cases hlt : a + t + 1 < L
      · rw [Nat.mod_eq_of_lt hlt, ite_eq_left_iff.mpr (by omega)]; omega
      · have hmod : (a + t + 1) % L = a + t + 1 - L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod, ite_eq_right_iff.mpr (by omega)]; omega
    rw [ht_eq]
    have hdm : (L - 1) * c + t = i := Nat.div_add_mod i (L - 1)
    nlinarith
  · by_cases h2 : i < (g - 1) * (L - 1) + L
    · rw [walkPair_reg2 h1 h2, walkInv_top rfl]
      set u := i - (g - 1) * (L - 1)
      have hu : u < L := by omega
      by_cases hu1 : u + 1 < L
      · rw [Nat.mod_eq_of_lt hu1, ite_eq_right_iff.mpr (by omega)]; omega
      · have hmod : (u + 1) % L = 0 := by rw [show u + 1 = L by omega, Nat.mod_self]
        rw [hmod, ite_eq_left_iff.mpr (by omega)]; omega
    · rw [walkPair_reg3 h1 h2]
      set v := i - ((g - 1) * (L - 1) + L)
      have hv : v < g - 1 := by omega
      have hne_c : g - 2 - v ≠ g - 1 := by omega
      have ha_eq : (v + 1) % L = (g - 1 - (g - 2 - v)) % L := by congr 1; omega
      rw [walkInv_diag hne_c ha_eq]; omega

private theorem walkPair_walkInv {L g r c : ℕ} (hL : 2 ≤ L) (hg : 1 ≤ g)
    (hr : r < L) (hc : c < g) :
    walkPair L g (walkInv L g r c) = (r, c) := by
  by_cases h1 : c = g - 1
  · rw [walkInv_top h1]
    set u := if r = 0 then L - 1 else r - 1
    have hu : u < L := by
      change (if r = 0 then L - 1 else r - 1) < L
      split_ifs <;> omega
    rw [walkPair_reg2 (by omega) (by omega)]
    refine Prod.ext ?_ h1.symm
    rw [show (g - 1) * (L - 1) + u - (g - 1) * (L - 1) = u by omega]
    by_cases hr0 : r = 0
    · subst hr0
      have hu_eq : u = L - 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hu_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · have hu_eq : u = r - 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hr0
      rw [hu_eq, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hr]
  · by_cases h2 : r = (g - 1 - c) % L
    · rw [walkInv_diag h1 h2, walkPair_reg3 (by omega) (by omega)]
      have hsub : (g - 1) * (L - 1) + L + (g - 2 - c) - ((g - 1) * (L - 1) + L) = g - 2 - c := by
        omega
      rw [hsub]
      refine Prod.ext ?_ (by omega)
      dsimp only; rw [h2]; congr 1; omega
    · rw [walkInv_reg1 h1 h2]
      set a := (g - 1 - c) % L
      have ha : a < L := Nat.mod_lt _ (by omega)
      set t := if a < r then r - a - 1 else r + L - a - 1
      have ht : t < L - 1 := by
        change (if a < r then r - a - 1 else r + L - a - 1) < L - 1
        split_ifs <;> omega
      have hlt1 : c * (L - 1) + t < (g - 1) * (L - 1) := by
        have hmul : (c + 1) * (L - 1) ≤ (g - 1) * (L - 1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      rw [walkPair_reg1 hlt1]
      have hdiv : (c * (L - 1) + t) / (L - 1) = c := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
      have hmod : (c * (L - 1) + t) % (L - 1) = t := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      rw [hdiv, hmod]
      refine Prod.ext ?_ rfl
      change (a + t + 1) % L = r
      by_cases har : a < r
      · have ht_eq : t = r - a - 1 := ite_eq_left_iff.mpr fun h ↦ absurd har h
        rw [ht_eq, show a + (r - a - 1) + 1 = r by omega, Nat.mod_eq_of_lt hr]
      · have ht_eq : t = r + L - a - 1 := ite_eq_right_iff.mpr fun h ↦ absurd h har
        rw [ht_eq, show a + (r + L - a - 1) + 1 = r + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- Bijection `ZMod n ≃ Fin L × Fin g` induced by `walkPair L g` when `n = g * L`. -/
private def walkEquiv (n L g : ℕ) (hL : 2 ≤ L) (hg : 1 ≤ g) (hn : n = g * L) :
    ZMod n ≃ Fin L × Fin g :=
  have : NeZero n := ⟨by nlinarith⟩
  { toFun := fun i ↦
      let p := walkPair L g i.val
      have hp := walkPair_lt hL hg (i := i.val)
      (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
    invFun := fun p ↦ (walkInv L g p.1.1 p.2.1 : ZMod n)
    left_inv := fun i ↦ by
      dsimp only
      rw [walkInv_walkPair hL hg (lt_of_lt_of_eq i.val_lt hn), ZMod.natCast_zmod_val]
    right_inv := fun ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ ↦ by
      have hlt : walkInv L g r c < n := hn ▸ walkInv_lt hL hg hr hc
      have hpw := walkPair_walkInv hL hg hr hc
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · dsimp only
        rw [ZMod.val_natCast_of_lt hlt]
        exact congrArg Prod.fst hpw
      · dsimp only
        rw [ZMod.val_natCast_of_lt hlt]
        exact congrArg Prod.snd hpw }

/-- Bijection `Fin (n / gcd(n, q)) × Fin (gcd(n, q)) ≃ ZMod n` given by `(r, c) ↦ c + r * q`. -/
private noncomputable def gridEquiv (n q : ℕ) (hn : 0 < n) :
    Fin (n / Nat.gcd n q) × Fin (Nat.gcd n q) ≃ ZMod n :=
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let g := Nat.gcd n q
  let L := n / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n q
  have hgq : g ∣ q := Nat.gcd_dvd_right n q
  have hngL : n = g * L := (Nat.mul_div_cancel' hgn).symm
  have hcop : Nat.Coprime L (q / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hinj : Function.Injective fun p : Fin L × Fin g ↦ ((p.2.1 + p.1.1 * q : ℕ) : ZMod n) := by
    rintro ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩⟩ h
    dsimp only at h
    have hmod_n : (c₁ + r₁ * q) % n = (c₂ + r₂ * q) % n := by
      have hv := congrArg ZMod.val h
      simpa only [ZMod.val_natCast] using hv
    have hmod_g : (c₁ + r₁ * q) % g = (c₂ + r₂ * q) % g := by
      have h1 := congrArg (· % g) hmod_n
      simpa only [Nat.mod_mod_of_dvd _ hgn] using h1
    have hq0 : q % g = 0 := Nat.mod_eq_zero_of_dvd hgq
    have hc_eq : c₁ = c₂ := by
      have h1 : (c₁ + r₁ * q) % g = c₁ := by
        rw [Nat.add_mod, Nat.mul_mod, hq0, mul_zero, Nat.zero_mod, add_zero,
          Nat.mod_mod, Nat.mod_eq_of_lt hc₁]
      have h2 : (c₂ + r₂ * q) % g = c₂ := by
        rw [Nat.add_mod, Nat.mul_mod, hq0, mul_zero, Nat.zero_mod, add_zero,
          Nat.mod_mod, Nat.mod_eq_of_lt hc₂]
      omega
    subst hc_eq
    have hr_mod : ((r₁ * q : ℕ) : ZMod n) = ((r₂ * q : ℕ) : ZMod n) := by
      push_cast at h ⊢
      exact add_left_cancel h
    clear h hmod_n hmod_g
    have hr_eq : r₁ = r₂ := by
      wlog hle : r₂ ≤ r₁ generalizing r₁ r₂
      · exact (this r₂ hr₂ r₁ hr₁ hr_mod.symm (le_of_not_ge hle)).symm
      have hdvd_n : n ∣ (r₁ - r₂) * q := by
        have hsub : (((r₁ - r₂) * q : ℕ) : ZMod n) = 0 := by
          rw [Nat.cast_mul, Nat.cast_sub hle, sub_mul]
          push_cast at hr_mod
          exact sub_eq_zero.mpr hr_mod
        exact (ZMod.natCast_eq_zero_iff _ _).mp hsub
      have hdvd_L : L ∣ (r₁ - r₂) * (q / g) := by
        have hmul : g * L ∣ g * ((r₁ - r₂) * (q / g)) := by
          rw [← hngL]
          have : g * ((r₁ - r₂) * (q / g)) = (r₁ - r₂) * (g * (q / g)) := by ring
          rw [this, Nat.mul_div_cancel' hgq]
          exact hdvd_n
        exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul
      have hdvd_r : L ∣ r₁ - r₂ := hcop.dvd_of_dvd_mul_right hdvd_L
      have : r₁ - r₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r (by omega)
      omega
    exact Prod.ext (Fin.ext hr_eq) rfl
  have hbij : Function.Bijective fun p : Fin L × Fin g ↦ ((p.2.1 + p.1.1 * q : ℕ) : ZMod n) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by simp [Fintype.card_prod, ZMod.card, L, g, Nat.div_mul_cancel hgn]⟩
  Equiv.ofBijective _ hbij

/-- Step-relation lemma for `walkPair L g` on `0 ≤ i < g * L`. -/
private theorem walkPair_succ_step {L g i : ℕ} (hL : 2 ≤ L) (hg : 1 ≤ g) (hi : i < g * L) :
    let p₁ := walkPair L g i
    let p₂ := walkPair L g ((i + 1) % (g * L))
    p₂.1 = (p₁.1 + 1) % L ∧
      (if i < (g - 1) * (L - 1) ∧ i % (L - 1) = L - 2 then p₂.2 = p₁.2 + 1
       else if (g - 1) * (L - 1) + L - 1 ≤ i ∧ i < g * L - 1 then p₁.2 = p₂.2 + 1
       else p₂.2 = p₁.2) := by
  have htot := walk_tot hL hg
  by_cases h1 : i < (g - 1) * (L - 1)
  · have hi1 : (i + 1) % (g * L) = i + 1 := Nat.mod_eq_of_lt (by omega)
    set c := i / (L - 1)
    set t := i % (L - 1)
    have hc : c < g - 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
    have ht : t < L - 1 := Nat.mod_lt _ (by omega)
    have hdm : (L - 1) * c + t = i := Nat.div_add_mod i (L - 1)
    by_cases ht_last : t = L - 2
    · have hcond : i < (g - 1) * (L - 1) ∧ i % (L - 1) = L - 2 := ⟨h1, ht_last⟩
      have hi1_eq : i + 1 = (c + 1) * (L - 1) := by
        calc i + 1 = (L - 1) * c + (L - 2) + 1 := by omega
          _ = (L - 1) * c + (L - 1) := by omega
          _ = (c + 1) * (L - 1) := by ring
      by_cases hc_last : c + 1 < g - 1
      · have h1' : i + 1 < (g - 1) * (L - 1) := by
          rw [hi1_eq]; exact Nat.mul_lt_mul_of_pos_right hc_last (by omega)
        dsimp only
        rw [hi1, ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
          walkPair_reg1 h1, walkPair_reg1 h1']
        have hdiv' : (i + 1) / (L - 1) = c + 1 := by
          rw [hi1_eq, Nat.mul_div_cancel _ (by omega)]
        have hmod' : (i + 1) % (L - 1) = 0 := by
          rw [hi1_eq, Nat.mul_mod_left]
        rw [hdiv', hmod']
        refine ⟨?_, rfl⟩
        change ((g - 1 - (c + 1)) % L + 0 + 1) % L =
          (((g - 1 - c) % L + t + 1) % L + 1) % L
        rw [ht_last, Nat.mod_add_mod, add_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show g - 1 - (c + 1) + 1 = g - 1 - c by omega,
          show (g - 1 - c) % L + (L - 2) + 1 + 1 = (g - 1 - c) % L + L by omega,
          Nat.add_mod_right, Nat.mod_mod]
      · have hg2 : 2 ≤ g := by
          by_contra hltg
          have : g - 1 = 0 := by omega
          rw [this, zero_mul] at h1
          exact Nat.not_lt_zero _ h1
        have hc_eq : c = g - 2 := by omega
        have hi1_eq' : i + 1 = (g - 1) * (L - 1) := by
          rw [hi1_eq, show c + 1 = g - 1 by omega]
        dsimp only
        rw [hi1, ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
          walkPair_reg1 h1, hi1_eq', walkPair_reg2 (by omega) (by omega)]
        rw [Nat.sub_self, zero_add]
        refine ⟨?_, by omega⟩
        change 1 % L = (((g - 1 - c) % L + t + 1) % L + 1) % L
        rw [hc_eq, ht_last, Nat.mod_add_mod, show g - 1 - (g - 2) = 1 by omega,
          show 1 % L + (L - 2) + 1 + 1 = 1 % L + L by omega, Nat.add_mod_right, Nat.mod_mod]
    · have h1' : i + 1 < (g - 1) * (L - 1) := by
        have hmul : (c + 1) * (L - 1) ≤ (g - 1) * (L - 1) := Nat.mul_le_mul_right _ (by omega)
        have hmul' : (L - 1) * c + (L - 1) = (c + 1) * (L - 1) := by ring
        omega
      have hdiv' : (i + 1) / (L - 1) = c := by
        rw [show i + 1 = (L - 1) * c + (t + 1) by omega,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hmod' : (i + 1) % (L - 1) = t + 1 := by
        rw [show i + 1 = (L - 1) * c + (t + 1) by omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      dsimp only
      rw [hi1, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        walkPair_reg1 h1, walkPair_reg1 h1', hdiv', hmod']
      refine ⟨?_, rfl⟩
      dsimp only
      rw [Nat.mod_add_mod]
      congr 1
  · by_cases h2 : i < (g - 1) * (L - 1) + L
    · set u := i - (g - 1) * (L - 1)
      have hu : u < L := by omega
      by_cases hu_last : u < L - 1
      · have hi1 : (i + 1) % (g * L) = i + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only
        rw [hi1, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          walkPair_reg2 h1 h2, walkPair_reg2 (by omega) (by omega)]
        refine ⟨?_, rfl⟩
        dsimp only
        rw [Nat.mod_add_mod]
        congr 1; omega
      · by_cases hg1 : g = 1
        · subst hg1
          have hi1 : (i + 1) % (1 * L) = 0 := by
            rw [show i + 1 = L by omega, one_mul, Nat.mod_self]
          dsimp only
          rw [hi1, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            walkPair_reg2 h1 h2, walkPair_reg2 (by omega) (by omega)]
          refine ⟨?_, rfl⟩
          dsimp only
          rw [Nat.mod_add_mod, show i - (1 - 1) * (L - 1) + 1 = L by omega,
            Nat.add_mod_left]
          simp
        · have hi1 : (i + 1) % (g * L) = i + 1 := Nat.mod_eq_of_lt (by omega)
          have hcond2 : (g - 1) * (L - 1) + L - 1 ≤ i ∧ i < g * L - 1 := by omega
          dsimp only
          rw [hi1, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ absurd hcond2 h,
            walkPair_reg2 h1 h2, walkPair_reg3 (by omega) (by omega)]
          have hv0 : i + 1 - ((g - 1) * (L - 1) + L) = 0 := by omega
          rw [hv0]
          refine ⟨?_, by omega⟩
          dsimp only
          rw [Nat.mod_add_mod, show i - (g - 1) * (L - 1) + 1 = L by omega,
            zero_add, Nat.add_mod_left]
    · set v := i - ((g - 1) * (L - 1) + L)
      have hv : v < g - 1 := by omega
      have hg2 : 2 ≤ g := by omega
      by_cases hv_last : i < g * L - 1
      · have hi1 : (i + 1) % (g * L) = i + 1 := Nat.mod_eq_of_lt (by omega)
        have hcond2 : (g - 1) * (L - 1) + L - 1 ≤ i ∧ i < g * L - 1 := by omega
        dsimp only
        rw [hi1, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ absurd hcond2 h,
          walkPair_reg3 h1 h2, walkPair_reg3 (by omega) (by omega)]
        have hv' : i + 1 - ((g - 1) * (L - 1) + L) = v + 1 := by omega
        rw [hv']
        refine ⟨?_, by omega⟩
        dsimp only
        rw [Nat.mod_add_mod]
      · have hi_eq : i = g * L - 1 := by omega
        have hi1 : (i + 1) % (g * L) = 0 := by
          rw [hi_eq, Nat.sub_add_cancel (by nlinarith), Nat.mod_self]
        have h0_lt : 0 < (g - 1) * (L - 1) := Nat.mul_pos (by omega) (by omega)
        dsimp only
        rw [hi1, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          walkPair_reg3 h1 h2, walkPair_reg1 h0_lt]
        rw [Nat.zero_div, Nat.zero_mod, Nat.sub_zero, add_zero]
        refine ⟨?_, by omega⟩
        dsimp only
        have hv_eq : i - ((g - 1) * (L - 1) + L) = g - 2 := by omega
        rw [hv_eq, Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1; omega

/-- Unified `(k, n / k - 1)`-clash-free permutation on `ZMod n` for all `2 ≤ k` and `2 * k ≤ n`. -/
private noncomputable def unifiedPerm (n k : ℕ) (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    Equiv.Perm (ZMod n) :=
  let q := n / k
  let g := Nat.gcd n q
  let L := n / g
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hgn : g ∣ n := Nat.gcd_dvd_left n q
  have hngL : n = g * L := (Nat.mul_div_cancel' hgn).symm
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left q (by omega)
  have hL : 2 ≤ L := by
    have hgq : g ≤ q := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n q)
    have hqk : q * k ≤ n := Nat.div_mul_le_self n k
    have hgk : g * k ≤ g * L := by
      calc g * k ≤ q * k := Nat.mul_le_mul_right k hgq
        _ ≤ n := hqk
        _ = g * L := hngL
    have hkL : k ≤ L := Nat.le_of_mul_le_mul_left hgk (by omega)
    omega
  (walkEquiv n L g hL hg1 hngL).trans (gridEquiv n q (by omega))

private theorem unifiedPerm_succ {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (i : ZMod n) :
    unifiedPerm n k hk hkn (i + 1) - unifiedPerm n k hk hkn i =
      (stepSize n (n / Nat.gcd n (n / k)) (Nat.gcd n (n / k)) (n / k) i.val : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  set q := n / k
  set g := Nat.gcd n q
  set L := n / g
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hgn : g ∣ n := Nat.gcd_dvd_left n q
  have hgq : g ∣ q := Nat.gcd_dvd_right n q
  have hngL : n = g * L := (Nat.mul_div_cancel' hgn).symm
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left q (by omega)
  have hL : 2 ≤ L := by
    have hgq_le : g ≤ q := Nat.le_of_dvd (by omega) hgq
    have hqk : q * k ≤ n := Nat.div_mul_le_self n k
    have hgk : g * k ≤ g * L := by
      calc g * k ≤ q * k := Nat.mul_le_mul_right k hgq_le
        _ ≤ n := hqk
        _ = g * L := hngL
    have hkL : k ≤ L := Nat.le_of_mul_le_mul_left hgk (by omega)
    omega
  have hLq_zero : ((L * q : ℕ) : ZMod n) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    obtain ⟨m, hm⟩ := hgq
    refine ⟨m, ?_⟩
    calc L * q = L * (g * m) := by rw [hm]
      _ = g * L * m := by ring
      _ = n * m := by rw [← hngL]
  have hmod_mul_q : ∀ r : ℕ, (((r + 1) % L * q : ℕ) : ZMod n) = ((r * q + q : ℕ) : ZMod n) := by
    intro r
    have hdm : L * ((r + 1) / L) + (r + 1) % L = r + 1 := Nat.div_add_mod (r + 1) L
    have hmul : (L * q) * ((r + 1) / L) + (r + 1) % L * q = r * q + q := by
      calc (L * q) * ((r + 1) / L) + (r + 1) % L * q
          = (L * ((r + 1) / L) + (r + 1) % L) * q := by ring
        _ = (r + 1) * q := by rw [hdm]
        _ = r * q + q := by ring
    have hcast := congrArg (fun x : ℕ ↦ (x : ZMod n)) hmul
    push_cast at hcast ⊢
    rw [show (L : ZMod n) * (q : ZMod n) = ((L * q : ℕ) : ZMod n) by push_cast; rfl,
      hLq_zero, zero_mul, zero_add] at hcast
    exact hcast
  have hval_succ : (i + 1).val = (i.val + 1) % (g * L) := by
    rw [← hngL, ZMod.val_add, ZMod.val_one]
  have happly : ∀ x : ZMod n,
      unifiedPerm n k hk hkn x =
        (((walkPair L g x.val).2 + (walkPair L g x.val).1 * q : ℕ) : ZMod n) := fun _ ↦ rfl
  rw [happly (i + 1), happly i, hval_succ]
  have hstep := walkPair_succ_step hL hg1 (lt_of_lt_of_eq i.val_lt hngL)
  dsimp only at hstep
  obtain ⟨hr_eq, hc_step⟩ := hstep
  rw [hr_eq, ← hngL]
  push_cast
  have hrm := hmod_mul_q (walkPair L g i.val).1
  push_cast at hrm
  rw [hrm]
  unfold stepSize
  rw [← hngL] at hc_step
  split_ifs with hA hB
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hA h] at hc_step
    rw [hc_step]; push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA,
      ite_eq_left_iff.mpr fun h ↦ absurd hB h] at hc_step
    rw [hc_step, Nat.cast_sub (by omega)]; push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA,
      ite_eq_right_iff.mpr fun h ↦ absurd h hB] at hc_step
    rw [hc_step]; ring

/-- Unified construction: for `2 ≤ k` and `2 * k ≤ n`, `unifiedPerm n k hk hkn` is
`(k, n / k - 1)`-clash-free. -/
private theorem isClashFree_unifiedPerm {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    IsClashFree n k (n / k - 1) (unifiedPerm n k hk hkn) := by
  have : NeZero n := ⟨by omega⟩
  set q := n / k
  set g := Nat.gcd n q
  set L := n / g
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hgn : g ∣ n := Nat.gcd_dvd_left n q
  have hgq : g ∣ q := Nat.gcd_dvd_right n q
  have hngL : n = g * L := (Nat.mul_div_cancel' hgn).symm
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left q (by omega)
  have hqk : q * k ≤ n := Nat.div_mul_le_self n k
  have hkL : k ≤ L := by
    have hgq_le : g ≤ q := Nat.le_of_dvd (by omega) hgq
    have hgk : g * k ≤ g * L := by
      calc g * k ≤ q * k := Nat.mul_le_mul_right k hgq_le
        _ ≤ n := hqk
        _ = g * L := hngL
    exact Nat.le_of_mul_le_mul_left hgk (by omega)
  have htelescope : ∀ (i : ZMod n) (d : ℕ),
      unifiedPerm n k hk hkn (i + (d : ZMod n)) - unifiedPerm n k hk hkn i =
        ((∑ j ∈ Finset.range d, stepSize n L g q (i + (j : ZMod n)).val : ℕ) : ZMod n) := by
    intro i d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, Nat.cast_add (∑ _ ∈ _, _), ← ih, Nat.cast_succ, ← add_assoc]
      have hs := unifiedPerm_succ hk hkn (i + (d : ZMod n))
      rw [← hs]; ring
  have hstep_ge : ∀ m : ℕ, q - 1 ≤ stepSize n L g q m := by
    intro m; unfold stepSize; split_ifs <;> omega
  have hstep_le : ∀ m : ℕ, stepSize n L g q m ≤ q + 1 := by
    intro m; unfold stepSize; split_ifs <;> omega
  have hat_most_one : ∀ (i : ZMod n) (d : ℕ), d < k →
      ∀ j₁ < d, ∀ j₂ < d,
        (stepSize n L g q (i + (j₁ : ZMod n)).val = q + 1) →
        (stepSize n L g q (i + (j₂ : ZMod n)).val = q + 1) → j₁ = j₂ := by
    intro i d hd j₁ hj₁ j₂ hj₂ h1 h2
    wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
    · exact (this j₂ hj₂ j₁ hj₁ h2 h1 (le_of_not_ge hle)).symm
    by_contra hne
    have hA1 : (i + (j₁ : ZMod n)).val < (g - 1) * (L - 1) ∧
        (i + (j₁ : ZMod n)).val % (L - 1) = L - 2 := by
      unfold stepSize at h1; split_ifs at h1 with hA <;> [exact hA; omega; omega]
    have hA2 : (i + (j₂ : ZMod n)).val < (g - 1) * (L - 1) ∧
        (i + (j₂ : ZMod n)).val % (L - 1) = L - 2 := by
      unfold stepSize at h2; split_ifs at h2 with hA <;> [exact hA; omega; omega]
    set a₁ := (i + (j₁ : ZMod n)).val
    set a₂ := (i + (j₂ : ZMod n)).val
    have hg2 : 2 ≤ g := by
      by_contra hltg
      have : g - 1 = 0 := by omega
      rw [this, zero_mul] at hA1
      exact Nat.not_lt_zero _ hA1.1
    have hdiff_eq : i + (j₂ : ZMod n) = (i + (j₁ : ZMod n)) + ((j₂ - j₁ : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hle]; ring
    have ha2_eq : a₂ = (a₁ + (j₂ - j₁)) % n := by
      change (i + (j₂ : ZMod n)).val = _
      rw [hdiff_eq, ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
    have hdelta_lt : j₂ - j₁ < L - 1 := by omega
    by_cases hwrap : a₁ + (j₂ - j₁) < n
    · rw [Nat.mod_eq_of_lt hwrap] at ha2_eq
      have hmod_eq : (a₁ + (j₂ - j₁)) % (L - 1) = a₁ % (L - 1) := by
        rw [← ha2_eq, hA2.2, hA1.2]
      have h1' : (a₁ % (L - 1) + (j₂ - j₁) % (L - 1)) % (L - 1) = a₁ % (L - 1) := by
        rw [← Nat.add_mod]; exact hmod_eq
      rw [Nat.mod_eq_of_lt hdelta_lt, hA1.2] at h1'
      have hsub : (L - 2 + (j₂ - j₁)) % (L - 1) = (L - 2 + (j₂ - j₁)) - (L - 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · have htot := walk_tot (by omega : 2 ≤ L) hg1
      have ha1_lt_n : a₁ < n := (i + (j₁ : ZMod n)).val_lt
      have ha2_wrap : a₂ + n = a₁ + (j₂ - j₁) := by
        have hmod : (a₁ + (j₂ - j₁)) % n = a₁ + (j₂ - j₁) - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have ha2_ge : L - 2 ≤ a₂ := by have := Nat.mod_le a₂ (L - 1); omega
      omega
  have hforward : ∀ (i : ZMod n) (d : ℕ), 1 ≤ d → d < k →
      q - 1 ≤ ZMod.leeWeight (unifiedPerm n k hk hkn (i + (d : ZMod n)) -
        unifiedPerm n k hk hkn i) := by
    intro i d hd1 hdk
    rw [htelescope i d]
    set S := ∑ j ∈ Finset.range d, stepSize n L g q (i + (j : ZMod n)).val
    have hS_ge : q - 1 ≤ S := by
      have h1 : d * (q - 1) ≤ S := by
        calc d * (q - 1) = ∑ _j ∈ Finset.range d, (q - 1) := by simp
          _ ≤ S := Finset.sum_le_sum fun j _ ↦ hstep_ge _
      exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) h1
    have hS_le_dq1 : S ≤ d * q + 1 := by
      by_cases hex : ∃ j₀ ∈ Finset.range d,
          stepSize n L g q (i + (j₀ : ZMod n)).val = q + 1
      · obtain ⟨j₀, hj₀, hval₀⟩ := hex
        have hother : ∀ j ∈ (Finset.range d).erase j₀,
            stepSize n L g q (i + (j : ZMod n)).val ≤ q := by
          intro j hj
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have hjd : j < d := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
          have hj₀d : j₀ < d := Finset.mem_range.mp hj₀
          have hle1 := hstep_le (i + (j : ZMod n)).val
          have hne1 : stepSize n L g q (i + (j : ZMod n)).val ≠ q + 1 :=
            fun heq ↦ hne (hat_most_one i d hdk j hjd j₀ hj₀d heq hval₀)
          omega
        calc S = stepSize n L g q (i + (j₀ : ZMod n)).val +
              ∑ j ∈ (Finset.range d).erase j₀,
                stepSize n L g q (i + (j : ZMod n)).val :=
              (Finset.add_sum_erase _ _ hj₀).symm
          _ ≤ (q + 1) + ∑ _j ∈ (Finset.range d).erase j₀, q := by
              rw [hval₀]; exact Nat.add_le_add_left (Finset.sum_le_sum hother) _
          _ = (q + 1) + (d - 1) * q := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hj₀, Finset.card_range, smul_eq_mul]
          _ = d * q + 1 := by
              have : d * q = (d - 1) * q + q := by
                calc d * q = (d - 1 + 1) * q := by rw [Nat.sub_add_cancel hd1]
                  _ = (d - 1) * q + q := by ring
              omega
      · push Not at hex
        have hall : ∀ j ∈ Finset.range d, stepSize n L g q (i + (j : ZMod n)).val ≤ q := by
          intro j hj
          have hle1 := hstep_le (i + (j : ZMod n)).val
          have hne1 := hex j hj
          omega
        calc S ≤ ∑ _j ∈ Finset.range d, q := Finset.sum_le_sum hall
          _ = d * q := by simp
          _ ≤ d * q + 1 := Nat.le_succ _
    have hS_le : S ≤ n - (q - 1) := by
      have h1 : d * q ≤ (k - 1) * q := Nat.mul_le_mul_right q (by omega)
      have h2 : (k - 1) * q + q = q * k := by
        calc (k - 1) * q + q = (k - 1 + 1) * q := by ring
          _ = k * q := by rw [Nat.sub_add_cancel (by omega)]
          _ = q * k := by ring
      omega
    rw [ZMod.leeWeight_def, ZMod.val_natCast_of_lt (by omega : S < n)]
    exact le_min hS_ge (by omega)
  intro i j hij hlt
  rcases (leeWeight_sub_lt_iff i j).mp hlt with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · have hx1 : 1 ≤ x := by
      by_contra hx0; have : x = 0 := by omega
      subst this; exact hij (by simp)
    exact hforward j x hx1 hx
  · have hx1 : 1 ≤ x := by
      by_contra hx0; have : x = 0 := by omega
      subst this; exact hij (by simp)
    rw [leeWeight_sub_comm]
    exact hforward i x hx1 hx

/-- Unified existence theorem: whenever `1 ≤ t`, `2 ≤ k`, and `(t + 1) * k ≤ n`, there exists an
`(t, k)`-clash-free permutation of `ZMod n`. -/
theorem exists_isClashFree_of_mul_le {n t k : ℕ} (ht : 1 ≤ t) (hk : 2 ≤ k)
    (hle : (t + 1) * k ≤ n) : ∃ π : Equiv.Perm (ZMod n), IsClashFree n t k π := by
  have h2kn : 2 * k ≤ n := by nlinarith
  have ht_le : t ≤ n / k - 1 := by
    have : t + 1 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr hle
    omega
  exact ⟨(unifiedPerm n k hk h2kn).symm,
    ((isClashFree_unifiedPerm hk h2kn).mono le_rfl ht_le).symm⟩

/-- Exact-divisibility construction (`k ∣ n`, i.e., `n = (s + 1) * k`): for `1 ≤ s` and `2 ≤ k`,
there exists an `(s, k)`-clash-free permutation of `ZMod ((s + 1) * k)`. -/
theorem exists_isClashFree_of_mul_succ {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k) :
    ∃ π : Equiv.Perm (ZMod ((s + 1) * k)), IsClashFree ((s + 1) * k) s k π :=
  exists_isClashFree_of_mul_le hs hk le_rfl

/-! ### Part 3: Mammoliti–Simpson Theorem 3.7 -/

/-- Coprime-right construction: when `2 ≤ k < n` and `Nat.Coprime n k`, multiplication by `k` is
`((n - 1) / k, k)`-clash-free. -/
theorem exists_isClashFree_of_coprime_right {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    (hcop : Nat.Coprime n k) :
    ∃ π : Equiv.Perm (ZMod n), IsClashFree n ((n - 1) / k) k π := by
  have : NeZero n := ⟨by omega⟩
  set s := (n - 1) / k
  refine ⟨MulAction.toPerm (ZMod.unitOfCoprime k hcop.symm), ?_⟩
  intro i j hij hlt
  have hcast : ∀ a : ZMod n,
      MulAction.toPerm (ZMod.unitOfCoprime k hcop.symm) a = (k : ZMod n) * a := fun _ ↦ rfl
  simp only [hcast, ← mul_sub]
  have hsk : s * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
  have hbound : ∀ x : ℕ, 1 ≤ x → x < s → k ≤ ZMod.leeWeight ((k : ZMod n) * (x : ZMod n)) := by
    intro x hx1 hxs
    have hkx_ge : k ≤ k * x := Nat.le_mul_of_pos_right k (by omega)
    have hkx_le : k * x ≤ n - k := by
      have h2 : k * x ≤ k * (s - 1) := Nat.mul_le_mul_left k (by omega)
      have h3 : k * (s - 1) + k = s * k := by
        calc k * (s - 1) + k = k * (s - 1 + 1) := by ring
          _ = k * s := by rw [Nat.sub_add_cancel (by omega)]
          _ = s * k := by ring
      omega
    rw [← Nat.cast_mul, ZMod.leeWeight_def, ZMod.val_natCast_of_lt (by omega : k * x < n)]
    exact le_min hkx_ge (by omega)
  rcases (leeWeight_sub_lt_iff i j).mp hlt with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · have hx1 : 1 ≤ x := by
      by_contra hx0; have : x = 0 := by omega
      subst this; exact hij (by simp)
    rw [add_sub_cancel_left]
    exact hbound x hx1 hx
  · have hx1 : 1 ≤ x := by
      by_contra hx0; have : x = 0 := by omega
      subst this; exact hij (by simp)
    rw [← ZMod.leeWeight_neg, ← mul_neg, neg_sub, add_sub_cancel_left]
    exact hbound x hx1 hx

/-- Coprime-left construction: when `2 ≤ k < n` and `Nat.Coprime n ((n - 1) / k)`, the inverse of
multiplication by `(n - 1) / k` is `((n - 1) / k, k)`-clash-free. -/
theorem exists_isClashFree_of_coprime_left {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    (hcop : Nat.Coprime n ((n - 1) / k)) :
    ∃ π : Equiv.Perm (ZMod n), IsClashFree n ((n - 1) / k) k π := by
  have : NeZero n := ⟨by omega⟩
  set s := (n - 1) / k
  have hs1 : 1 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hsk : s * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
  let ψ : Equiv.Perm (ZMod n) := MulAction.toPerm (ZMod.unitOfCoprime s hcop.symm)
  refine ⟨ψ.symm, IsClashFree.symm ?_⟩
  intro i j hij hlt
  have hcast : ∀ a : ZMod n, ψ a = (s : ZMod n) * a := fun _ ↦ rfl
  simp only [hcast, ← mul_sub]
  have hbound : ∀ y : ℕ, 1 ≤ y → y < k → s ≤ ZMod.leeWeight ((s : ZMod n) * (y : ZMod n)) := by
    intro y hy1 hyk
    have hsy_ge : s ≤ s * y := Nat.le_mul_of_pos_right s (by omega)
    have hsy_le : s * y ≤ n - s := by
      have h2 : s * y ≤ s * (k - 1) := Nat.mul_le_mul_left s (by omega)
      have h3 : s * (k - 1) + s = s * k := by
        calc s * (k - 1) + s = s * (k - 1 + 1) := by ring
          _ = s * k := by rw [Nat.sub_add_cancel (by omega)]
      omega
    rw [← Nat.cast_mul, ZMod.leeWeight_def, ZMod.val_natCast_of_lt (by omega : s * y < n)]
    exact le_min hsy_ge (by omega)
  rcases (leeWeight_sub_lt_iff i j).mp hlt with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · have hy1 : 1 ≤ y := by
      by_contra hy0; have : y = 0 := by omega
      subst this; exact hij (by simp)
    rw [add_sub_cancel_left]
    exact hbound y hy1 hy
  · have hy1 : 1 ≤ y := by
      by_contra hy0; have : y = 0 := by omega
      subst this; exact hij (by simp)
    rw [← ZMod.leeWeight_neg, ← mul_neg, neg_sub, add_sub_cancel_left]
    exact hbound y hy1 hy

/-- Divisibility-right construction: when `2 ≤ k < n` and `k ∣ n`, an `((n - 1) / k, k)`-clash-free
permutation of `ZMod n` exists. -/
theorem exists_isClashFree_of_dvd_right {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) (hdvd : k ∣ n) :
    ∃ π : Equiv.Perm (ZMod n), IsClashFree n ((n - 1) / k) k π := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have : m ≤ 1 := by omega
    nlinarith
  have hkm : 1 ≤ k * m := by nlinarith
  have hdiv : (k * m - 1) / k = m - 1 := by
    have hsum : (m - 1) * k + k = k * m := by
      calc (m - 1) * k + k = (m - 1 + 1) * k := by ring
        _ = m * k := by rw [Nat.sub_add_cancel (by omega)]
        _ = k * m := by ring
    have h1 : (m - 1) * k ≤ k * m - 1 := by omega
    have h2 : k * m - 1 < (m - 1 + 1) * k := by
      rw [Nat.sub_add_cancel (by omega), mul_comm m k]
      omega
    exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr h2))
      ((Nat.le_div_iff_mul_le (by omega)).mpr h1)
  rw [hdiv]
  refine exists_isClashFree_of_mul_le (by omega) hk ?_
  rw [Nat.sub_add_cancel (by omega), mul_comm]

/-- Divisibility-left construction: when `2 ≤ k < n` and `((n - 1) / k) ∣ n`, an
`((n - 1) / k, k)`-clash-free permutation of `ZMod n` exists. -/
theorem exists_isClashFree_of_dvd_left {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    (hdvd : ((n - 1) / k) ∣ n) :
    ∃ π : Equiv.Perm (ZMod n), IsClashFree n ((n - 1) / k) k π := by
  have : NeZero n := ⟨by omega⟩
  set s := (n - 1) / k
  have hs1 : 1 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  by_cases hs_eq : s = 1
  · rw [hs_eq]
    exact ⟨Equiv.refl (ZMod n), isClashFree_one_left _⟩
  · have hs2 : 2 ≤ s := by omega
    obtain ⟨q, hq⟩ := hdvd
    have hsk : s * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
    have hsk_lt : s * k < s * q := by omega
    have hkq : k + 1 ≤ q := by nlinarith
    have hle : (k + 1) * s ≤ n := by nlinarith
    obtain ⟨ψ, hψ⟩ := exists_isClashFree_of_mul_le (by omega) hs2 hle
    exact ⟨ψ.symm, hψ.symm⟩

/-- Mammoliti–Simpson divisibility and coprimality criterion: for `2 ≤ k < n`, if `k ∣ n`,
`s ∣ n`, `gcd(n, k) = 1`, or `gcd(n, s) = 1` (where `s = (n - 1) / k`), then
`sigma n k = (n - 1) / k`. -/
theorem mammolitiSimpson_thm_3_7 {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    (h : k ∣ n ∨ ((n - 1) / k) ∣ n ∨ Nat.gcd n k = 1 ∨ Nat.gcd n ((n - 1) / k) = 1) :
    sigma n k = (n - 1) / k := by
  refine le_antisymm (sigma_le_div hk hkn) ?_
  have hex : ∃ π : Equiv.Perm (ZMod n), IsClashFree n ((n - 1) / k) k π := by
    rcases h with hdvd_k | hdvd_s | hcop_k | hcop_s
    · exact exists_isClashFree_of_dvd_right hk hkn hdvd_k
    · exact exists_isClashFree_of_dvd_left hk hkn hdvd_s
    · exact exists_isClashFree_of_coprime_right hk hkn hcop_k
    · exact exists_isClashFree_of_coprime_left hk hkn hcop_s
  obtain ⟨π, hπ⟩ := hex
  exact le_sigma_of_isClashFree hk hkn hπ

/-! ### Part 4: Blackburn (2023) Theorem / Mammoliti–Simpson Conjecture -/

/-- Blackburn's theorem: for all `2 ≤ k < n`, an `((n - 1) / k - 1, k)`-clash-free permutation of
`ZMod n` exists. -/
theorem exists_isClashFree_pred {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    ∃ π : Equiv.Perm (ZMod n), IsClashFree n ((n - 1) / k - 1) k π := by
  set s := (n - 1) / k
  have hn1 : 1 ≤ n := lt_trans (by omega) hkn
  by_cases hs : s ≤ 1
  · have : s - 1 = 0 := by omega
    rw [this]
    exact ⟨Equiv.refl (ZMod n), isClashFree_zero_left _⟩
  · have hsk : s * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
    have hle : (s - 1 + 1) * k ≤ n := by
      rw [Nat.sub_add_cancel (by omega)]; omega
    exact exists_isClashFree_of_mul_le (by omega) hk hle

/-- Mammoliti–Simpson conjecture (proved by Blackburn): for all `2 ≤ k < n`,
`sigma n k ∈ {(n - 1) / k - 1, (n - 1) / k}`. -/
theorem sigma_mem_pair {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    sigma n k = (n - 1) / k - 1 ∨ sigma n k = (n - 1) / k := by
  have hup := sigma_le_div hk hkn
  obtain ⟨π, hπ⟩ := exists_isClashFree_pred hk hkn
  have hlo := le_sigma_of_isClashFree hk hkn hπ
  omega

/-! ### Part 5: Theorem 1 (Bullet 1) and Erratum 2 -/

/-- Boundary optimality (`s ≤ r` or `k = r`): for `2 ≤ k < n`, writing `s = (n - 1) / k` and
`r = n - s * k`, if `s ≤ r` or `k = r` then `sigma n k = (n - 1) / k`. -/
theorem sigma_eq_div_of_ge_or_eq {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    (h : (n - 1) / k ≤ n - (n - 1) / k * k ∨ k = n - (n - 1) / k * k) :
    sigma n k = (n - 1) / k := by
  have : NeZero n := ⟨by omega⟩
  set s := (n - 1) / k
  set r := n - s * k
  have hs1 : 1 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hsk : s * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
  have hnr : n = s * k + r := by omega
  refine le_antisymm (sigma_le_div hk hkn) ?_
  rcases h with hsr | hkr
  · by_cases hs_eq : s = 1
    · rw [hs_eq]
      exact le_sigma_of_isClashFree hk hkn (isClashFree_one_left (Equiv.refl (ZMod n)))
    · have hs2 : 2 ≤ s := by omega
      have hle : (k + 1) * s ≤ n := by nlinarith
      obtain ⟨ψ, hψ⟩ := exists_isClashFree_of_mul_le (by omega) hs2 hle
      exact le_sigma_of_isClashFree hk hkn hψ.symm
  · have hle : (s + 1) * k ≤ n := by nlinarith
    obtain ⟨π, hπ⟩ := exists_isClashFree_of_mul_le hs1 hk hle
    exact le_sigma_of_isClashFree hk hkn hπ

/-- Counterexample to the reversed inequality `⌊(n - 1) / s⌋ ≤ k + 1` in the `r > s` boundary
case (`n = 26, k = 9, s = 2, r = 8`): in fact `k + 1 ≤ ⌊(n - 1) / s⌋`, which is the direction
actually needed to apply Blackburn's theorem with `k` and `s` swapped. -/
theorem counterexample_proof_ineq_main_167 :
    let n := 26
    let k := 9
    let s := (n - 1) / k
    let r := n - s * k
    2 ≤ k ∧ k < n ∧ s < r ∧ r < k ∧ ¬ ((n - 1) / s ≤ k + 1) ∧ k + 1 ≤ (n - 1) / s := by
  decide

end Papers.arxiv_2306_03685
