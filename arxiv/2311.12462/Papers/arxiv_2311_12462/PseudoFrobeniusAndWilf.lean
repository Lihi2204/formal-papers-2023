module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranjal Srivastava, Dhara Thakkar, "The
   Frobenius Problem for the Proth Numbers", arXiv:2311.12462, https://arxiv.org/abs/2311.12462v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12462.FrobeniusAndGenus

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Pseudo-Frobenius Numbers, Semigroup Type, and Wilf's Conjecture for `P_{2^r + 1}(n)`

This module formalizes Sections 5 and 6 of Srivastava and Thakkar's paper *"The Frobenius Problem
for the Proth Numbers"* (`arXiv:2311.12462`), under standard Lean axioms.

It proves the Apéry-difference remark (`w' - w ∈ S` iff `w' - w ∈ Ap(S, d)` for `w ≤ w'` in
`Ap(S, d)`), establishes the candidate reduction for `Maximals_{≤_S} Ap(P_{2^r+1}(n), s_0)`,
determines the exact `≤_S`-maximal elements of `Ap(P_{2^r+1}(n), s_0)`, derives the explicit
pseudo-Frobenius set `PF(P_{2^r+1}(n))` and type `t(P_{2^r+1}(n)) = r + n - 1` for `3 ≤ n` and
`1 ≤ r`, and proves that `P_{2^r+1}(n)` satisfies Wilf's inequality `IsWilfNumerical` (with strict
inequality `F(S) + 1 < e(S) * ν(S)`), together with concrete invariants on `P_5(3)` and `P_3(3)`.

## Main declarations

- `Papers.arxiv_2311_12462.pfElemP`, `Papers.arxiv_2311_12462.pfElemQ`,
  `Papers.arxiv_2311_12462.pfElemTop`: the candidate maximal Apéry families `p_i`, `q_j`, and
  `2 * s_1 + s_n + s_{n+r}`.
- `Papers.arxiv_2311_12462.mem_aperySet_sub_iff`,
  `Papers.arxiv_2311_12462.semigroupMaximals_aperySet_eq_sdiff`: Apéry-difference closure and
  maximal-element criterion.
- `Papers.arxiv_2311_12462.semigroupMaximals_aperySet_prothSemigroup_eq_candidates`: candidate
  reduction for `Maximals_{≤_S} Ap(P_{2^r+1}(n), s_0)`.
- `Papers.arxiv_2311_12462.semigroupMaximals_aperySet_prothSemigroup_eq`: exact
  characterization of `Maximals_{≤_S} Ap(P_{2^r+1}(n), s_0)` for `3 ≤ n` and `1 ≤ r`.
- `Papers.arxiv_2311_12462.pseudoFrobeniusSet_prothSemigroup_eq`,
  `Papers.arxiv_2311_12462.numericalType_prothSemigroup`: explicit `PF(P_{2^r+1}(n))` and
  `t(P_{2^r+1}(n)) = r + n - 1`.
- `Papers.arxiv_2311_12462.sporadicSet_eq_le_numericalFrobenius`,
  `Papers.arxiv_2311_12462.isWilfNumerical_prothSemigroup`,
  `Papers.arxiv_2311_12462.prothSemigroup_wilf_lt`: Wilf's inequality and strict bound for
  `P_{2^r+1}(n)`.
- `Papers.arxiv_2311_12462.not_pfElemP_mem_semigroupMaximals_n2_r1`,
  `Papers.arxiv_2311_12462.witness_invariants_five_three`,
  `Papers.arxiv_2311_12462.witness_invariants_three_three`: sharpness check at `n = 2` and full
  concrete invariants on `P_5(3)` and `P_3(3)`.

## Source correspondence

Specification file: `TheFrobeniusProblemForTheProthNumbers.tex`.

- Section 5:
  - `\label{PF}`: `AddSubmonoid.pseudoFrobeniusSet_eq_image_semigroupMaximals_aperySet`,
    `pseudoFrobeniusSet_prothSemigroup_eq_image_semigroupMaximals`.
  - `\label{not in Apery}`: `mem_aperySet_sub_iff`, `semigroupMaximals_aperySet_eq_sdiff`.
  - `\label{relation-maximal}`: `pfElemP`, `pfElemQ`, `pfElemTop`,
    `semigroupMaximals_aperySet_prothSemigroup_eq_candidates`.
  - `\label{PF-maximals}`: `semigroupMaximals_aperySet_prothSemigroup_eq`.
  - `\label{type}`: `pseudoFrobeniusSet_prothSemigroup_eq`, `numericalType_prothSemigroup`.
- Section 6 (`\section{Wilf's Conjecture}`):
  - Open Wilf conjecture: `AddSubmonoid.WilfConjecture`,
    `isWilfNumerical_iff_le_numericalFrobenius`.
  - `\label{CONJ}`: `AddSubmonoid.numericalFrobenius_le_mul_sporadicCount`,
    `sporadicSet_eq_le_numericalFrobenius`.
  - Unlabelled Wilf theorem for `P_{2^r+1}(n)`: `isWilfNumerical_prothSemigroup`,
    `prothSemigroup_wilf_lt`.

## Formalization Notes

None for the statements of Sections 5–6 under `3 ≤ n` and `1 ≤ r` (the proof of
`\label{PF-maximals}` contains minor notational slips `s_{r+i}`/`s_i` and `s_{n+1}`/`s_{n+r}` and
omits verifying that larger congruence multiples in `P_{2^r+1}(n)` exceed cross-family differences;
see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2311_12462

section AperyDifferencesAndMaximals

/-- First family of maximal Apéry candidates `p_i = 2 * s_i + ∑_{t=i+1}^{n+r-1} s_t` in
`P_{2^r+1}(n)`. -/
@[expose] def pfElemP (n r i : ℕ) : ℕ :=
  2 * prothGen (2 ^ r + 1) n i +
    ∑ t ∈ Finset.Ico (i + 1) (n + r), prothGen (2 ^ r + 1) n t

/-- Definitional unfolding of `pfElemP`. -/
theorem pfElemP_def (n r i : ℕ) :
    pfElemP n r i =
      2 * prothGen (2 ^ r + 1) n i +
        ∑ t ∈ Finset.Ico (i + 1) (n + r), prothGen (2 ^ r + 1) n t := rfl

/-- Second family of maximal Apéry candidates `q_j = 2 * s_j + ∑_{t=j+1}^{n-1} s_t + s_{n+r}`
in `P_{2^r+1}(n)`. -/
@[expose] def pfElemQ (n r j : ℕ) : ℕ :=
  2 * prothGen (2 ^ r + 1) n j +
    (∑ t ∈ Finset.Ico (j + 1) n, prothGen (2 ^ r + 1) n t) +
    prothGen (2 ^ r + 1) n (n + r)

/-- Definitional unfolding of `pfElemQ`. -/
theorem pfElemQ_def (n r j : ℕ) :
    pfElemQ n r j =
      2 * prothGen (2 ^ r + 1) n j +
        (∑ t ∈ Finset.Ico (j + 1) n, prothGen (2 ^ r + 1) n t) +
        prothGen (2 ^ r + 1) n (n + r) := rfl

/-- Top maximal Apéry candidate `2 * s_1 + s_n + s_{n+r}` in `P_{2^r+1}(n)`. -/
@[expose] def pfElemTop (n r : ℕ) : ℕ :=
  2 * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n (n + r)

/-- Definitional unfolding of `pfElemTop`. -/
theorem pfElemTop_def (n r : ℕ) :
    pfElemTop n r =
      2 * prothGen (2 ^ r + 1) n 1 + prothGen (2 ^ r + 1) n n +
        prothGen (2 ^ r + 1) n (n + r) := rfl

/-- Characterization of `PF(P_k(n))` as `{ω - s_0 | ω ∈ Maximals_{≤_S} Ap(P_k(n), s_0)}`. -/
theorem pseudoFrobeniusSet_prothSemigroup_eq_image_semigroupMaximals (k n : ℕ) :
    (prothSemigroup k n).pseudoFrobeniusSet =
      (fun ω : ℕ ↦ (ω : ℤ) - prothGen k n 0) ''
        (prothSemigroup k n).semigroupMaximals
          ((prothSemigroup k n).aperySet (prothGen k n 0)) :=
  AddSubmonoid.pseudoFrobeniusSet_eq_image_semigroupMaximals_aperySet
    (prothGen_mem_prothSemigroup k n 0) (prothGen_pos k n 0)

/-- For `w ∈ S` and `w' ∈ Ap(S, d)` with `w ≤ w'`, `w' - w ∈ S` if and only if
`w' - w ∈ Ap(S, d)`. -/
theorem mem_aperySet_sub_iff {S : AddSubmonoid ℕ} {d w w' : ℕ} (hw : w ∈ S)
    (hw' : w' ∈ S.aperySet d) (hle : w ≤ w') :
    w' - w ∈ S ↔ w' - w ∈ S.aperySet d := by
  constructor
  · intro hsub
    refine AddSubmonoid.mem_aperySet_iff.mpr ⟨hsub, fun s' hs' heq ↦ ?_⟩
    refine (AddSubmonoid.mem_aperySet_iff.mp hw').2 (w + s') (S.add_mem hw hs') ?_
    omega
  · exact fun h ↦ h.1

/-- Maximal elements of `Ap(S, d)` under `≤_S` are those `w ∈ Ap(S, d)` for which no strictly
larger `w' ∈ Ap(S, d)` satisfies `w' - w ∈ Ap(S, d) \ {0}`. -/
theorem semigroupMaximals_aperySet_eq_sdiff (S : AddSubmonoid ℕ) (d : ℕ) :
    S.semigroupMaximals (S.aperySet d) =
      {w ∈ S.aperySet d |
        ∀ w' ∈ S.aperySet d, w < w' → w' - w ∉ S.aperySet d \ {0}} := by
  ext w
  rw [AddSubmonoid.mem_semigroupMaximals_iff_lt_notMem]
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not]
  refine and_congr_right fun hw_ap ↦ forall₂_congr fun w' hw'_ap ↦ forall_congr' fun hlt ↦ ?_
  constructor
  · intro hnot hsub
    exact absurd hsub.1 hnot
  · intro h hmem
    have hsub_ap := (mem_aperySet_sub_iff hw_ap.1 hw'_ap hlt.le).mp hmem
    have hne : w' - w ≠ 0 := by omega
    exact absurd (h hsub_ap) hne

end AperyDifferencesAndMaximals

section CandidateReduction

private lemma semigroupMaximals_eq_of_subset_dominated {S : AddSubmonoid ℕ} {A C : Set ℕ}
    (hCA : C ⊆ A) (hdom : ∀ x ∈ A, ∃ y ∈ C, S.SemigroupLE (x : ℤ) (y : ℤ)) :
    S.semigroupMaximals A = S.semigroupMaximals C := by
  ext w
  simp only [AddSubmonoid.mem_semigroupMaximals_iff]
  constructor
  · rintro ⟨hwA, hmaxA⟩
    obtain ⟨y, hyC, hwy⟩ := hdom w hwA
    have hyw : y = w := hmaxA y (hCA hyC) hwy
    exact ⟨hyw ▸ hyC, fun z hzC hwz ↦ hmaxA z (hCA hzC) hwz⟩
  · rintro ⟨hwC, hmaxC⟩
    refine ⟨hCA hwC, fun x hxA hwx ↦ ?_⟩
    obtain ⟨y, hyC, hxy⟩ := hdom x hxA
    have hyw : y = w := hmaxC y hyC (hwx.trans hxy)
    have hxw : S.SemigroupLE (x : ℤ) (w : ℤ) := hyw ▸ hxy
    exact (Int.ofNat.inj (hwx.antisymm hxw)).symm

private lemma semigroupLE_of_tuple_le {n r : ℕ} {a b : Fin (n + r) → ℕ}
    (hle : ∀ i, a i ≤ b i) :
    (prothSemigroup (2 ^ r + 1) n).SemigroupLE
      (aperyTupleSum (2 ^ r + 1) n (n + r) a : ℤ)
      (aperyTupleSum (2 ^ r + 1) n (n + r) b : ℤ) := by
  let diff : Fin (n + r) → ℕ := fun i ↦ b i - a i
  have hmem : aperyTupleSum (2 ^ r + 1) n (n + r) diff ∈ prothSemigroup (2 ^ r + 1) n :=
    (prothSemigroup (2 ^ r + 1) n).sum_mem fun i _ ↦ by
      simpa [smul_eq_mul] using
        (prothSemigroup (2 ^ r + 1) n).nsmul_mem
          (prothGen_mem_prothSemigroup (2 ^ r + 1) n (i.1 + 1)) (diff i)
  have heq : aperyTupleSum (2 ^ r + 1) n (n + r) diff +
      aperyTupleSum (2 ^ r + 1) n (n + r) a = aperyTupleSum (2 ^ r + 1) n (n + r) b := by
    simp only [aperyTupleSum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_mul, Nat.sub_add_cancel (hle i)]
  exact ⟨aperyTupleSum (2 ^ r + 1) n (n + r) diff, hmem, by omega⟩

private lemma aperyTupleSum_ne_two_mul_top {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {a : Fin (n + r) → ℕ} (ha : a ∈ aperyTupleSet (n + r))
    (ha_top : a ⟨n + r - 1, by omega⟩ ≤ 1) :
    aperyTupleSum (2 ^ r + 1) n (n + r) a ≠ 2 * prothGen (2 ^ r + 1) n (n + r) := by
  intro heq
  let idx : Fin (n + r) := ⟨n + r - 1, by omega⟩
  let twoT : Fin (n + r) → ℕ := Pi.single idx 2
  have htwoT_mem : twoT ∈ aperyTupleSet (n + r) := by
    refine ⟨fun t ↦ ?_, fun t u htu hu2 ↦ ?_⟩
    · dsimp only [twoT]
      by_cases heqt : t = idx
      · simp [heqt]
      · simp [Pi.single_eq_of_ne heqt]
    · dsimp only [twoT] at hu2 ⊢
      by_cases hequ : u = idx
      · simp [Pi.single_eq_of_ne (hequ ▸ htu.ne)]
      · simp [Pi.single_eq_of_ne hequ] at hu2
  have htwoT_sum : aperyTupleSum (2 ^ r + 1) n (n + r) twoT =
      2 * prothGen (2 ^ r + 1) n (n + r) := by
    rw [aperyTupleSum_def, Finset.sum_eq_single idx]
    · simp [twoT, idx, Nat.sub_add_cancel (by omega : 1 ≤ n + r)]
    · intro t _ ht
      simp [twoT, idx, Pi.single_eq_of_ne ht]
    · intro hnot; exact (hnot (Finset.mem_univ idx)).elim
  have htupl := injOn_aperyTupleSum_proth n r ha htwoT_mem (heq.trans htwoT_sum.symm)
  have hpt : a ⟨n + r - 1, by omega⟩ = 2 := by
    have h := congrFun htupl idx
    change a idx = twoT idx at h
    dsimp only [twoT] at h
    rw [Pi.single_eq_same] at h
    exact h
  omega

private def pfTupleP (n r i : ℕ) : Fin (n + r) → ℕ :=
  fun t ↦
    if t.1 + 1 = i then 2
    else if i < t.1 + 1 ∧ t.1 + 1 < n + r then 1
    else 0

private lemma pfTupleP_mem (n r i : ℕ) :
    pfTupleP n r i ∈ aperyTupleSet (n + r) := by
  refine ⟨fun t ↦ ?_, fun t u htu hu2 ↦ ?_⟩
  · dsimp only [pfTupleP]; split_ifs <;> omega
  · dsimp only [pfTupleP] at hu2 ⊢
    split_ifs at hu2 with hu_eq hu_rng
    · have hlt : t.1 < u.1 := Fin.lt_def.mp htu
      split_ifs <;> omega
    · omega

private lemma aperyTupleSum_pfTupleP {n r i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + r - 1) :
    aperyTupleSum (2 ^ r + 1) n (n + r) (pfTupleP n r i) = pfElemP n r i := by
  classical
  let k := 2 ^ r + 1
  have hk_sum : aperyTupleSum k n (n + r) (pfTupleP n r i) =
      ∑ t : Fin (n + r),
        ((if t.1 + 1 = i then 2 * prothGen k n (t.1 + 1) else 0) +
          (if i < t.1 + 1 ∧ t.1 + 1 < n + r then prothGen k n (t.1 + 1) else 0)) := by
    rw [aperyTupleSum_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [pfTupleP]
    split_ifs with h1 h2 <;> omega
  rw [hk_sum, Finset.sum_add_distrib]
  let i₀ : Fin (n + r) := ⟨i - 1, by omega⟩
  have hfirst : (∑ t : Fin (n + r), if t.1 + 1 = i then 2 * prothGen k n (t.1 + 1) else 0) =
      2 * prothGen k n i := by
    rw [Finset.sum_eq_single i₀]
    · have heq : i₀.1 + 1 = i := Nat.sub_add_cancel hi1
      simp [heq]
    · intro t _ ht
      have hne : t.1 + 1 ≠ i := fun h ↦ ht (Fin.ext (by simp [i₀]; omega))
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
  have hsecond :
      (∑ t : Fin (n + r), if i < t.1 + 1 ∧ t.1 + 1 < n + r then prothGen k n (t.1 + 1) else 0) =
        ∑ m ∈ Finset.Ico (i + 1) (n + r), prothGen k n m := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun t : Fin (n + r) ↦ t.1 + 1) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_Ico]
      exact ht.2
    · intro t₁ _ t₂ _ heq
      dsimp only at heq
      exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Ico] at hm
      refine ⟨⟨m - 1, by omega⟩, ?_, Nat.sub_add_cancel (by omega)⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro t _; rfl
  rw [hfirst, hsecond, pfElemP_def]

private def pfTupleQ (n r j : ℕ) : Fin (n + r) → ℕ :=
  fun t ↦
    if t.1 + 1 = j then 2
    else if j < t.1 + 1 ∧ t.1 + 1 < n then 1
    else if t.1 + 1 = n + r then 1
    else 0

private lemma pfTupleQ_mem (n r j : ℕ) :
    pfTupleQ n r j ∈ aperyTupleSet (n + r) := by
  refine ⟨fun t ↦ ?_, fun t u htu hu2 ↦ ?_⟩
  · dsimp only [pfTupleQ]; split_ifs <;> omega
  · dsimp only [pfTupleQ] at hu2 ⊢
    split_ifs at hu2 with hu_eq hu_rng hu_top
    · have hlt : t.1 < u.1 := Fin.lt_def.mp htu
      split_ifs <;> omega
    all_goals omega

private lemma aperyTupleSum_pfTupleQ {n r j : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hj1 : 1 ≤ j)
    (hj2 : j ≤ n - 1) :
    aperyTupleSum (2 ^ r + 1) n (n + r) (pfTupleQ n r j) = pfElemQ n r j := by
  classical
  let k := 2 ^ r + 1
  have hsplit : aperyTupleSum k n (n + r) (pfTupleQ n r j) =
      ∑ t : Fin (n + r),
        ((if t.1 + 1 = j then 2 * prothGen k n (t.1 + 1) else 0) +
          (if j < t.1 + 1 ∧ t.1 + 1 < n then prothGen k n (t.1 + 1) else 0) +
          (if t.1 + 1 = n + r then prothGen k n (t.1 + 1) else 0)) := by
    rw [aperyTupleSum_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [pfTupleQ]
    split_ifs with h1 h2 h3 <;> omega
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  let j₀ : Fin (n + r) := ⟨j - 1, by omega⟩
  let tTop : Fin (n + r) := ⟨n + r - 1, by omega⟩
  have hfirst : (∑ t : Fin (n + r), if t.1 + 1 = j then 2 * prothGen k n (t.1 + 1) else 0) =
      2 * prothGen k n j := by
    rw [Finset.sum_eq_single j₀]
    · simp [j₀, Nat.sub_add_cancel hj1]
    · intro t _ ht
      have hne : t.1 + 1 ≠ j := fun h ↦ ht (Fin.ext (by simp [j₀]; omega))
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
  have hsecond :
      (∑ t : Fin (n + r), if j < t.1 + 1 ∧ t.1 + 1 < n then prothGen k n (t.1 + 1) else 0) =
        ∑ m ∈ Finset.Ico (j + 1) n, prothGen k n m := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun t : Fin (n + r) ↦ t.1 + 1) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_Ico]
      exact ht.2
    · intro t₁ _ t₂ _ heq
      dsimp only at heq
      exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Ico] at hm
      refine ⟨⟨m - 1, by omega⟩, ?_, Nat.sub_add_cancel (by omega)⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro t _; rfl
  have hthird :
      (∑ t : Fin (n + r), if t.1 + 1 = n + r then prothGen k n (t.1 + 1) else 0) =
        prothGen k n (n + r) := by
    rw [Finset.sum_eq_single tTop]
    · simp [tTop, Nat.sub_add_cancel (by omega : 1 ≤ n + r)]
    · intro t _ ht
      have hne : t.1 + 1 ≠ n + r := fun h ↦ ht (Fin.ext (by simp [tTop]; omega))
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ tTop)).elim
  rw [hfirst, hsecond, hthird, pfElemQ_def]

private lemma pfElemP_mem_aperySet {n r i : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hi1 : 1 ≤ i)
    (hi2 : i ≤ n + r - 1) :
    pfElemP n r i ∈ (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0) := by
  rw [mem_aperySet_prothSemigroup_iff hn hr]
  refine ⟨⟨pfTupleP n r i, pfTupleP_mem n r i, (aperyTupleSum_pfTupleP hi1 hi2).symm⟩, ?_⟩
  intro hforb
  rw [aperyForbidden_def, Set.mem_sdiff] at hforb
  rw [← aperyTupleSum_pfTupleP hi1 hi2] at hforb
  rcases hforb.1 with htwo | hunion
  · rw [Set.mem_singleton_iff] at htwo
    refine aperyTupleSum_ne_two_mul_top (by omega) hr (pfTupleP_mem n r i) ?_ htwo
    dsimp only [pfTupleP]
    split_ifs <;> omega
  · simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop] at hunion
    obtain ⟨l, hlr, hl_mem⟩ := hunion
    rw [mem_aperyLayerE_iff] at hl_mem
    obtain ⟨b, hb_mem, hb_top, _, _, hb_eq⟩ := hl_mem
    have htupl := injOn_aperyTupleSum_proth n r (pfTupleP_mem n r i) hb_mem hb_eq
    have hpt := congrFun htupl ⟨n + r - 1, by omega⟩
    have h1 := hb_top (by omega)
    dsimp only [pfTupleP] at hpt
    split_ifs at hpt with ha1 ha2 <;> omega

private lemma pfElemQ_mem_aperySet {n r j : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hj1 : 1 ≤ j)
    (hj2 : j ≤ n - 1) :
    pfElemQ n r j ∈ (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0) := by
  rw [mem_aperySet_prothSemigroup_iff hn hr]
  refine ⟨⟨pfTupleQ n r j, pfTupleQ_mem n r j, (aperyTupleSum_pfTupleQ hn hr hj1 hj2).symm⟩, ?_⟩
  intro hforb
  rw [aperyForbidden_def, Set.mem_sdiff] at hforb
  rw [← aperyTupleSum_pfTupleQ hn hr hj1 hj2] at hforb
  rcases hforb.1 with htwo | hunion
  · rw [Set.mem_singleton_iff] at htwo
    refine aperyTupleSum_ne_two_mul_top (by omega) hr (pfTupleQ_mem n r j) ?_ htwo
    dsimp only [pfTupleQ]
    split_ifs <;> omega
  · simp only [Set.mem_iUnion, Set.mem_Iio, exists_prop] at hunion
    obtain ⟨l, hlr, hl_mem⟩ := hunion
    rw [mem_aperyLayerE_iff] at hl_mem
    obtain ⟨b, hb_mem, _, _, hb_mid, hb_eq⟩ := hl_mem
    have htupl := injOn_aperyTupleSum_proth n r (pfTupleQ_mem n r j) hb_mem hb_eq
    have hpt := congrFun htupl ⟨n + l - 1, by omega⟩
    have h12 := hb_mid (by omega)
    dsimp only [pfTupleQ] at hpt
    split_ifs at hpt with ha1 ha2 ha3 <;> omega

private lemma pfElemTop_mem_aperySet {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    pfElemTop n r ∈ (prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0) := by
  refine exclAperySet_subset_aperySet hn hr ?_
  rw [mem_exclAperySet_iff]
  exact Or.inr (Or.inl (pfElemTop_def n r))

private lemma exists_pfTupleQ_ge_of_zero_mid {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    {a : Fin (n + r) → ℕ} (ha : a ∈ aperyTupleSet (n + r))
    (ha_top : a ⟨n + r - 1, by omega⟩ = 1)
    (ha_mid : ∀ t : Fin (n + r), n - 1 ≤ t.1 → t.1 < n + r - 1 → a t = 0) :
    ∃ j ∈ Set.Icc 1 (n - 1), ∀ t : Fin (n + r), a t ≤ pfTupleQ n r j t := by
  by_cases htwo : ∃ t : Fin (n + r), t.1 < n - 1 ∧ a t = 2
  · obtain ⟨t₀, ht0_lt, ht0_eq⟩ := htwo
    refine ⟨t₀.1 + 1, ⟨by omega, by omega⟩, fun t ↦ ?_⟩
    dsimp only [pfTupleQ]
    split_ifs with h1 h2 h3
    · have := ha.1 t; omega
    · rcases Nat.lt_trichotomy t.1 t₀.1 with hlt | heq | hgt
      · have h0 := ha.2 t t₀ (Fin.lt_def.mpr hlt) ht0_eq
        omega
      · exact absurd heq (by omega)
      · have := ha.1 t
        by_contra! hgt_a
        have ha2 : a t = 2 := by omega
        have h0 := ha.2 t₀ t (Fin.lt_def.mpr hgt) ha2
        omega
    · have : t = ⟨n + r - 1, by omega⟩ := Fin.ext (show t.1 = n + r - 1 by omega)
      rw [this, ha_top]
    · rcases Nat.lt_trichotomy t.1 t₀.1 with hlt | heq | hgt
      · have h0 := ha.2 t t₀ (Fin.lt_def.mpr hlt) ht0_eq
        omega
      · exact absurd heq (by omega)
      · rcases Nat.lt_trichotomy t.1 (n - 1) with hlt' | heq' | hgt'
        · omega
        · have := ha_mid t (by omega) (by omega)
          omega
        · by_cases htop' : t.1 = n + r - 1
          · omega
          · have := ha_mid t (by omega) (by omega)
            omega
  · push Not at htwo
    refine ⟨1, ⟨le_rfl, by omega⟩, fun t ↦ ?_⟩
    dsimp only [pfTupleQ]
    split_ifs with h1 h2 h3
    · have := ha.1 t; omega
    · have := ha.1 t
      have := htwo t (by omega)
      omega
    · have : t = ⟨n + r - 1, by omega⟩ := Fin.ext (show t.1 = n + r - 1 by omega)
      rw [this, ha_top]
    · have := ha_mid t (by omega) (by omega)
      omega

private lemma exists_pfTupleP_ge_of_top_zero {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    {a : Fin (n + r) → ℕ} (ha : a ∈ aperyTupleSet (n + r))
    (ha_top : a ⟨n + r - 1, by omega⟩ = 0) :
    ∃ i ∈ Set.Icc 1 (n + r - 1), ∀ t : Fin (n + r), a t ≤ pfTupleP n r i t := by
  by_cases htwo : ∃ t : Fin (n + r), t.1 < n + r - 1 ∧ a t = 2
  · obtain ⟨t₀, ht0_lt, ht0_eq⟩ := htwo
    refine ⟨t₀.1 + 1, ⟨by omega, by omega⟩, fun t ↦ ?_⟩
    dsimp only [pfTupleP]
    split_ifs with h1 h2
    · have := ha.1 t; omega
    · have := ha.1 t
      by_contra! hgt
      have h2t : a t = 2 := by omega
      have h0 := ha.2 t₀ t (Fin.lt_def.mpr (by omega)) h2t
      omega
    · rcases Nat.lt_trichotomy t.1 t₀.1 with hlt | heq | hgt
      · have h0 := ha.2 t t₀ (Fin.lt_def.mpr hlt) ht0_eq
        omega
      · exact absurd heq (by omega)
      · have : t = ⟨n + r - 1, by omega⟩ := Fin.ext (show t.1 = n + r - 1 by omega)
        rw [this, ha_top]
  · push Not at htwo
    refine ⟨1, ⟨le_rfl, by omega⟩, fun t ↦ ?_⟩
    dsimp only [pfTupleP]
    split_ifs with h1 h2
    · have := ha.1 t; omega
    · have := ha.1 t
      have := htwo t (by omega)
      omega
    · have : t = ⟨n + r - 1, by omega⟩ := Fin.ext (show t.1 = n + r - 1 by omega)
      rw [this, ha_top]

/-- Candidate reduction for `Maximals_{≤_S} Ap(P_{2^r+1}(n), s_0)`: every maximal element lies in
the reduction of `pfElemP n r '' Icc 1 (n + r - 1) ∪ pfElemQ n r '' Icc 1 (n - 2) ∪
{2 * s_{n - 1} + s_{n + r}, 2 * s_1 + s_n + s_{n + r}}` (valid for all `2 ≤ n`, `1 ≤ r`). -/
theorem semigroupMaximals_aperySet_prothSemigroup_eq_candidates {n r : ℕ} (hn : 2 ≤ n)
    (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).semigroupMaximals
        ((prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0)) =
      (prothSemigroup (2 ^ r + 1) n).semigroupMaximals
        ((pfElemP n r '' Set.Icc 1 (n + r - 1)) ∪
          (pfElemQ n r '' Set.Icc 1 (n - 2)) ∪
          {2 * prothGen (2 ^ r + 1) n (n - 1) + prothGen (2 ^ r + 1) n (n + r),
            pfElemTop n r}) := by
  let S := prothSemigroup (2 ^ r + 1) n
  let s0 := prothGen (2 ^ r + 1) n 0
  let C : Set ℕ :=
    (pfElemP n r '' Set.Icc 1 (n + r - 1)) ∪
      (pfElemQ n r '' Set.Icc 1 (n - 2)) ∪
      {2 * prothGen (2 ^ r + 1) n (n - 1) + prothGen (2 ^ r + 1) n (n + r), pfElemTop n r}
  have hQ_top : pfElemQ n r (n - 1) =
      2 * prothGen (2 ^ r + 1) n (n - 1) + prothGen (2 ^ r + 1) n (n + r) := by
    rw [pfElemQ_def, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
  have hC_eq : C = (pfElemP n r '' Set.Icc 1 (n + r - 1)) ∪
      (pfElemQ n r '' Set.Icc 1 (n - 1)) ∪ {pfElemTop n r} := by
    ext x
    simp only [C, Set.mem_union, Set.mem_image, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | (rfl | rfl))
      · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
      · exact Or.inl (Or.inr ⟨j, ⟨hj.1, by omega⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨n - 1, ⟨by omega, le_rfl⟩, hQ_top⟩)
      · exact Or.inr rfl
    · rintro ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | rfl)
      · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
      · rcases lt_or_eq_of_le hj.2 with hlt | rfl
        · exact Or.inl (Or.inr ⟨j, ⟨hj.1, by omega⟩, rfl⟩)
        · exact Or.inr (Or.inl hQ_top)
      · exact Or.inr (Or.inr rfl)
  change S.semigroupMaximals (S.aperySet s0) = S.semigroupMaximals C
  refine semigroupMaximals_eq_of_subset_dominated ?_ ?_
  · rw [hC_eq]
    rintro x ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | rfl)
    · exact pfElemP_mem_aperySet hn hr hi.1 hi.2
    · exact pfElemQ_mem_aperySet hn hr hj.1 hj.2
    · exact pfElemTop_mem_aperySet hn hr
  · intro w hw_ap
    obtain ⟨⟨a, ha_mem, rfl⟩, hw_not⟩ := (mem_aperySet_prothSemigroup_iff hn hr).mp hw_ap
    have ha_top_le : a ⟨n + r - 1, by omega⟩ ≤ 2 := ha_mem.1 _
    interval_cases htop : a ⟨n + r - 1, by omega⟩
    · obtain ⟨i, hi, hle⟩ := exists_pfTupleP_ge_of_top_zero hn hr ha_mem htop
      refine ⟨pfElemP n r i, ?_, ?_⟩
      · rw [hC_eq]
        exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
      · simpa [aperyTupleSum_pfTupleP hi.1 hi.2] using semigroupLE_of_tuple_le hle
    · by_cases hmid : ∃ t : Fin (n + r), n - 1 ≤ t.1 ∧ t.1 < n + r - 1 ∧ a t ≠ 0
      · let S_mid : Finset (Fin (n + r)) :=
          Finset.univ.filter fun t ↦ n - 1 ≤ t.1 ∧ t.1 < n + r - 1 ∧ a t ≠ 0
        have hS_ne : S_mid.Nonempty := by
          obtain ⟨t, ht1, ht2, ht3⟩ := hmid
          exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1, ht2, ht3⟩⟩
        let t_max := S_mid.max' hS_ne
        have ht_mem := Finset.mem_filter.mp (Finset.max'_mem S_mid hS_ne)
        have ht_ge : n - 1 ≤ t_max.1 := ht_mem.2.1
        have ht_lt : t_max.1 < n + r - 1 := ht_mem.2.2.1
        have ht_ne : a t_max ≠ 0 := ht_mem.2.2.2
        let l := t_max.1 + 1 - n
        have hl_lt : l < r := by omega
        have hl_eq : n + l - 1 = t_max.1 := by omega
        have hlayer : aperyTupleSum (2 ^ r + 1) n (n + r) a ∈ aperyLayerE n r l := by
          refine ⟨a, ha_mem, fun _ ↦ htop, fun t ht1 ht2 ↦ ?_, fun _ ↦ ?_, rfl⟩
          · by_contra hne
            have htS : t ∈ S_mid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ht2, hne⟩
            have hle := Finset.le_max' S_mid t htS
            have : t.1 ≤ t_max.1 := Fin.le_def.mp hle
            omega
          · have h2 := ha_mem.1 t_max
            have hidx : (⟨n + l - 1, by omega⟩ : Fin (n + r)) = t_max := Fin.ext hl_eq
            rw [hidx]
            omega
        have hexcl : aperyTupleSum (2 ^ r + 1) n (n + r) a ∈ exclAperySet n r := by
          by_contra hnot_excl
          have hforb : aperyTupleSum (2 ^ r + 1) n (n + r) a ∈ aperyForbidden n r := by
            rw [aperyForbidden_def, Set.mem_sdiff]
            exact ⟨Or.inr (Set.mem_biUnion (Set.mem_Iio.mpr hl_lt) hlayer), hnot_excl⟩
          exact hw_not hforb
        refine ⟨pfElemTop n r, ?_, ?_⟩
        · rw [hC_eq]; exact Or.inr rfl
        · rw [mem_exclAperySet_iff] at hexcl
          rw [pfElemTop_def]
          rcases hexcl with heq | heq | heq
          · refine ⟨prothGen (2 ^ r + 1) n 1, prothGen_mem_prothSemigroup _ n 1, ?_⟩
            omega
          · exact ⟨0, (prothSemigroup (2 ^ r + 1) n).zero_mem, by omega⟩
          · refine ⟨2 * prothGen (2 ^ r + 1) n 1, ?_, by omega⟩
            simpa [smul_eq_mul] using
              (prothSemigroup (2 ^ r + 1) n).nsmul_mem (prothGen_mem_prothSemigroup _ n 1) 2
      · push Not at hmid
        obtain ⟨j, hj, hle⟩ := exists_pfTupleQ_ge_of_zero_mid hn hr ha_mem htop hmid
        refine ⟨pfElemQ n r j, ?_, ?_⟩
        · rw [hC_eq]
          exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
        · simpa [aperyTupleSum_pfTupleQ hn hr hj.1 hj.2] using semigroupLE_of_tuple_le hle
    · have hzero_all : ∀ t : Fin (n + r), t.1 < n + r - 1 → a t = 0 := fun t ht ↦
        ha_mem.2 t ⟨n + r - 1, by omega⟩ (Fin.lt_def.mpr ht) htop
      let idx : Fin (n + r) := ⟨n + r - 1, by omega⟩
      let twoT : Fin (n + r) → ℕ := Pi.single idx 2
      have ha_eq_twoT : a = twoT := by
        ext t
        by_cases heq : t = idx
        · subst heq; simp only [twoT, Pi.single_eq_same]; exact htop
        · have hlt : t.1 < n + r - 1 := by
            have := t.2
            have hne : t.1 ≠ n + r - 1 := fun h ↦ heq (Fin.ext h)
            omega
          simp [twoT, hzero_all t hlt, Pi.single_eq_of_ne heq]
      have hsum_two : aperyTupleSum (2 ^ r + 1) n (n + r) a =
          2 * prothGen (2 ^ r + 1) n (n + r) := by
        rw [ha_eq_twoT, aperyTupleSum_def, Finset.sum_eq_single idx]
        · simp [twoT, idx, Nat.sub_add_cancel (by omega : 1 ≤ n + r)]
        · intro t _ ht
          simp [twoT, idx, Pi.single_eq_of_ne ht]
        · intro hnot; exact (hnot (Finset.mem_univ idx)).elim
      have hforb : aperyTupleSum (2 ^ r + 1) n (n + r) a ∈ aperyForbidden n r := by
        rw [aperyForbidden_def, Set.mem_sdiff, hsum_two]
        refine ⟨Or.inl (Set.mem_singleton _), fun hexcl ↦ ?_⟩
        obtain ⟨b, hb_mem, hb_top, _, _, hb_eq⟩ := exclAperySet_subset_aperyLayerE_zero hn hr hexcl
        exact aperyTupleSum_ne_two_mul_top (by omega) hr hb_mem (by rw [hb_top (by omega)])
          hb_eq.symm
      exact (hw_not hforb).elim

end CandidateReduction

section PseudoFrobeniusAndType

private lemma sum_Ico_two_pow {a b : ℕ} (hab : a < b) :
    2 * 2 ^ a + ∑ t ∈ Finset.Ico (a + 1) b, 2 ^ t = 2 ^ b := by
  induction b, Nat.succ_le_of_lt hab using Nat.le_induction with
  | base => simp [pow_succ']
  | succ m hm ih =>
    rw [Nat.succ_eq_add_one] at hm
    rw [Finset.sum_Ico_succ_top hm, pow_succ']
    omega

private lemma pfElemP_eq {n r i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + r - 1) :
    pfElemP n r i = (2 ^ r + 1) * 2 ^ (2 * n + r) + (n + r - i + 1) := by
  rw [pfElemP_def]
  have hi_lt : i < n + r := by omega
  have hterm : ∀ t ∈ Finset.Ico (i + 1) (n + r),
      prothGen (2 ^ r + 1) n t = (2 ^ r + 1) * 2 ^ n * 2 ^ t + 1 := fun t _ ↦
    prothGen_eq_mul_pow_add_one (2 ^ r + 1) n t
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    smul_eq_mul, mul_one, ← Finset.mul_sum, prothGen_eq_mul_pow_add_one]
  have hpow := sum_Ico_two_pow hi_lt
  have h2n : 2 ^ (2 * n + r) = 2 ^ n * 2 ^ (n + r) := by
    rw [← pow_add, show n + (n + r) = 2 * n + r by ring]
  rw [h2n, ← hpow]
  have hle1 : i + 1 ≤ n + r := by omega
  have hle2 : i ≤ n + r := by omega
  zify [hle1, hle2]
  ring

private lemma pfElemQ_eq {n r j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) :
    pfElemQ n r j = (2 ^ r + 1) ^ 2 * 2 ^ (2 * n) + (n - j + 2) := by
  rw [pfElemQ_def]
  have hj_lt : j < n := by omega
  have hterm : ∀ t ∈ Finset.Ico (j + 1) n,
      prothGen (2 ^ r + 1) n t = (2 ^ r + 1) * 2 ^ n * 2 ^ t + 1 := fun t _ ↦
    prothGen_eq_mul_pow_add_one (2 ^ r + 1) n t
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    smul_eq_mul, mul_one, ← Finset.mul_sum, prothGen_eq_mul_pow_add_one,
    prothGen_eq_mul_pow_add_one]
  have hpow := sum_Ico_two_pow hj_lt
  have h2n : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [← pow_add, show n + n = 2 * n by ring]
  have h2nr : 2 ^ (n + r) = 2 ^ n * 2 ^ r := pow_add 2 n r
  rw [h2n, h2nr, ← hpow]
  have hle1 : j + 1 ≤ n := by omega
  have hle2 : j ≤ n := by omega
  zify [hle1, hle2]
  ring

private lemma pfElemTop_eq (n r : ℕ) :
    pfElemTop n r =
      (2 ^ r + 1) ^ 2 * 2 ^ (2 * n) + 4 * (2 ^ r + 1) * 2 ^ n + 4 := by
  rw [pfElemTop_def, prothGen_eq_mul_pow_add_one, prothGen_eq_mul_pow_add_one,
    prothGen_eq_mul_pow_add_one]
  have h2n : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [← pow_add, show n + n = 2 * n by ring]
  have h2nr : 2 ^ (n + r) = 2 ^ n * 2 ^ r := pow_add 2 n r
  rw [h2n, h2nr, pow_one]
  ring

private lemma pfElemP_add_prothGen_eq_pfElemQ {n r j : ℕ} (hr : 1 ≤ r) (hj1 : 1 ≤ j)
    (hj2 : j ≤ n - 1) :
    pfElemP n r (j + r) + prothGen (2 ^ r + 1) n n = pfElemQ n r j := by
  rw [pfElemP_eq (by omega) (by omega), pfElemQ_eq hj1 hj2, prothGen_eq_mul_pow_add_one]
  have h2nr : 2 ^ (2 * n + r) = 2 ^ (2 * n) * 2 ^ r := pow_add 2 (2 * n) r
  have h2n : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [← pow_add, show n + n = 2 * n by ring]
  rw [h2nr, h2n]
  have hj_le1 : j + r ≤ n + r := by omega
  have hj_le2 : j ≤ n := by omega
  zify [hj_le1, hj_le2]
  ring

private lemma pfElemQ_last_add_prothGen_eq_pfElemTop {n r : ℕ} (hn : 2 ≤ n) :
    pfElemQ n r (n - 1) + prothGen (2 ^ r + 1) n 2 = pfElemTop n r := by
  rw [pfElemQ_eq (by omega) le_rfl, pfElemTop_eq, prothGen_eq_mul_pow_add_one]
  rw [show n - (n - 1) = 1 by omega]
  ring

private lemma coeff_decomp_prothSemigroup {k n x : ℕ} (hx : x ∈ prothSemigroup k n) :
    ∃ A B : ℕ, x = k * 2 ^ n * B + A ∧ (x ≠ 0 → 1 ≤ A) ∧ A * prothGen k n 0 ≤ x := by
  rw [prothSemigroup_def] at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    refine ⟨1, 2 ^ i, prothGen_eq_mul_pow_add_one k n i, fun _ ↦ le_rfl, ?_⟩
    rw [one_mul, prothGen_zero, prothGen_eq_mul_pow_add_one]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i)) 1
  | zero => exact ⟨0, 0, by simp, fun h ↦ (h rfl).elim, by simp⟩
  | add y z hy hz ihy ihz =>
    obtain ⟨Ay, By, hy_eq, hy_pos, hy_le⟩ := ihy
    obtain ⟨Az, Bz, hz_eq, hz_pos, hz_le⟩ := ihz
    refine ⟨Ay + Az, By + Bz, ?_, ?_, ?_⟩
    · rw [hy_eq, hz_eq]; ring
    · intro hyz
      rcases eq_or_ne y 0 with rfl | hy0
      · have hz0 : z ≠ 0 := by simpa using hyz
        have := hz_pos hz0; omega
      · have := hy_pos hy0; omega
    · rw [add_mul]; omega

private lemma notMem_prothSemigroup_of_mul_sub_lt {k n X D M : ℕ} (hX_pos : 0 < X)
    (hXD : X + D = k * 2 ^ n * M) (hX_lt : X < (k * 2 ^ n - D) * prothGen k n 0) :
    X ∉ prothSemigroup k n := by
  intro hmem
  obtain ⟨A, B, hX_eq, hA_pos, hA_le⟩ := coeff_decomp_prothSemigroup hmem
  have hA1 : 1 ≤ A := hA_pos hX_pos.ne'
  have hdvd : k * 2 ^ n ∣ A + D := by
    have heq : k * 2 ^ n * B + (A + D) = k * 2 ^ n * M := by omega
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ B)).mpr (heq ▸ dvd_mul_right _ M)
  have hle_AD : k * 2 ^ n ≤ A + D := Nat.le_of_dvd (by omega) hdvd
  have hle_A : k * 2 ^ n - D ≤ A := by omega
  have hmul : (k * 2 ^ n - D) * prothGen k n 0 ≤ A * prothGen k n 0 :=
    Nat.mul_le_mul_right _ hle_A
  omega

private lemma add_lt_two_pow_mul {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    n + r < 2 ^ r * 2 ^ n := by
  have h2r : r < 2 ^ r := Nat.lt_two_pow_self
  have h2r_ge : 2 ≤ 2 ^ r := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have h2n : n < 2 ^ n := Nat.lt_two_pow_self
  have h2n_ge : 8 ≤ 2 ^ n := by
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  nlinarith

private lemma pfElemP_strictAnti {n r i₁ i₂ : ℕ} (hi1_pos : 1 ≤ i₁) (hi1 : i₁ < i₂)
    (hi2 : i₂ ≤ n + r - 1) :
    pfElemP n r i₂ < pfElemP n r i₁ := by
  rw [pfElemP_eq hi1_pos (by omega), pfElemP_eq (by omega) hi2]
  omega

private lemma pfElemP_lt_pfElemQ {n r i j : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) (hi1 : 1 ≤ i)
    (hir : i ≤ r) (hj1 : 1 ≤ j) (hjn : j ≤ n - 2) :
    pfElemP n r i < pfElemQ n r j := by
  rw [pfElemP_eq hi1 (by omega), pfElemQ_eq hj1 (by omega)]
  have h2nr : 2 ^ (2 * n + r) = 2 ^ (2 * n) * 2 ^ r := pow_add 2 (2 * n) r
  have h2n : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [← pow_add, show n + n = 2 * n by ring]
  have hprod : n + r < (2 ^ r + 1) * 2 ^ (2 * n) := by
    have hlt := add_lt_two_pow_mul hn hr
    have h2n_le : 2 ^ n ≤ 2 ^ (2 * n) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have h1 : 2 ^ r * 2 ^ n ≤ (2 ^ r + 1) * 2 ^ (2 * n) :=
      Nat.mul_le_mul (Nat.le_succ _) h2n_le
    omega
  rw [h2nr]
  have hsq : (2 ^ r + 1) ^ 2 * 2 ^ (2 * n) =
      (2 ^ r + 1) * (2 ^ (2 * n) * 2 ^ r) + (2 ^ r + 1) * 2 ^ (2 * n) := by ring
  omega

private lemma pfElemQ_strictAnti {n r j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (hj12 : j₁ < j₂)
    (hj2 : j₂ ≤ n - 1) :
    pfElemQ n r j₂ < pfElemQ n r j₁ := by
  rw [pfElemQ_eq hj1 (by omega), pfElemQ_eq (by omega) hj2]
  omega

private lemma pfElemQ_lt_pfElemTop {n r j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) :
    pfElemQ n r j < pfElemTop n r := by
  rw [pfElemQ_eq hj1 hj2, pfElemTop_eq]
  have hn_lt : n < 2 ^ n := Nat.lt_two_pow_self
  have h2n_le : 2 ^ n ≤ 4 * (2 ^ r + 1) * 2 ^ n :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

private lemma not_semigroupLE_pfElemP_pfElemP {n r i₁ i₂ : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hi1 : 1 ≤ i₁) (hi1_le : i₁ ≤ r) (hi2_pos : 1 ≤ i₂) (hi2 : i₂ ≤ r) (hne : i₁ ≠ i₂) :
    ¬ (prothSemigroup (2 ^ r + 1) n).SemigroupLE (pfElemP n r i₁ : ℤ) (pfElemP n r i₂ : ℤ) := by
  rintro ⟨s, hs, hs_eq⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · have hlt_or : pfElemP n r i₁ < pfElemP n r i₂ ∨ pfElemP n r i₂ < pfElemP n r i₁ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr (pfElemP_strictAnti hi1 hlt (by omega))
      · exact Or.inl (pfElemP_strictAnti hi2_pos hgt (by omega))
    rcases hlt_or with h | h <;> omega
  · have hs0_le := prothGen_zero_le_of_mem (by positivity : 0 < 2 ^ r + 1) hs hs0
    have hs0_gt : r < prothGen (2 ^ r + 1) n 0 := by
      rw [prothGen_zero]
      have h1 : r < 2 ^ r := Nat.lt_two_pow_self
      have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      nlinarith
    have h1 := pfElemP_eq (r := r) hi1 (by omega : i₁ ≤ n + r - 1)
    have h2 := pfElemP_eq (n := n) (r := r) hi2_pos (by omega : i₂ ≤ n + r - 1)
    omega

private lemma not_semigroupLE_pfElemQ_pfElemQ {n r j₁ j₂ : ℕ} (hn : 3 ≤ n)
    (hj1 : 1 ≤ j₁) (hj1_le : j₁ ≤ n - 2) (hj2_pos : 1 ≤ j₂) (hj2 : j₂ ≤ n - 2)
    (hne : j₁ ≠ j₂) :
    ¬ (prothSemigroup (2 ^ r + 1) n).SemigroupLE (pfElemQ n r j₁ : ℤ) (pfElemQ n r j₂ : ℤ) := by
  rintro ⟨s, hs, hs_eq⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pfElemQ_strictAnti (r := r) hj1 hlt (by omega : j₂ ≤ n - 1); omega
    · have := pfElemQ_strictAnti (n := n) (r := r) hj2_pos hgt (by omega : j₁ ≤ n - 1); omega
  · have hs0_le := prothGen_zero_le_of_mem (by positivity : 0 < 2 ^ r + 1) hs hs0
    have hs0_gt : n < prothGen (2 ^ r + 1) n 0 := by
      rw [prothGen_zero]
      have h1 : n < 2 ^ n := Nat.lt_two_pow_self
      have h2 : 1 ≤ 2 ^ r + 1 := Nat.succ_pos _
      nlinarith
    have h1 := pfElemQ_eq (r := r) hj1 (by omega : j₁ ≤ n - 1)
    have h2 := pfElemQ_eq (r := r) hj2_pos (by omega : j₂ ≤ n - 1)
    omega

private lemma not_semigroupLE_pfElemP_pfElemQ {n r i j : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r)
    (hi1 : 1 ≤ i) (hir : i ≤ r) (hj1 : 1 ≤ j) (hjn : j ≤ n - 2) :
    ¬ (prothSemigroup (2 ^ r + 1) n).SemigroupLE (pfElemP n r i : ℤ) (pfElemQ n r j : ℤ) := by
  rintro ⟨s, hs, hs_eq⟩
  let k := 2 ^ r + 1
  have hp := pfElemP_eq (n := n) (r := r) hi1 (by omega)
  have hq := pfElemQ_eq (n := n) (r := r) hj1 (by omega)
  have hlt := pfElemP_lt_pfElemQ hn hr hi1 hir hj1 hjn
  have hs_eq_nat : s = pfElemQ n r j - pfElemP n r i := by omega
  let D := r + j - i - 1
  have h2nr : 2 ^ (2 * n + r) = 2 ^ (2 * n) * 2 ^ r := pow_add 2 (2 * n) r
  have h2n : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [← pow_add, show n + n = 2 * n by ring]
  have hD_lt : D < 2 ^ r * 2 ^ n := by
    have hmul := add_lt_two_pow_mul hn hr
    dsimp only [D]
    omega
  have hXD : s + D = k * 2 ^ n * 2 ^ n := by
    zify
    have h1 : (s : ℤ) = (pfElemQ n r j : ℤ) - pfElemP n r i := by omega
    have h2 : (D : ℤ) = r + j - i - 1 := by dsimp only [D]; omega
    rw [h1, h2, hp, hq]
    have hle1 : i ≤ n + r := by omega
    have hle2 : j ≤ n := by omega
    zify [hle1, hle2]
    have hk_z : (k : ℤ) = (2 : ℤ) ^ r + 1 := by dsimp only [k]; push_cast; rfl
    have h2nr_z : (2 : ℤ) ^ (2 * n + r) = 2 ^ (2 * n) * 2 ^ r := by exact_mod_cast h2nr
    rw [hk_z, h2nr_z]
    ring
  have hX_lt : s < (k * 2 ^ n - D) * prothGen k n 0 := by
    have hk_sub : 2 ^ n < k * 2 ^ n - D := by
      dsimp only [k]
      rw [add_mul, one_mul]
      omega
    have h1 : k * 2 ^ n * 2 ^ n < k * 2 ^ n * (k * 2 ^ n - D) :=
      Nat.mul_lt_mul_of_pos_left hk_sub (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos n))
    have h2 : (k * 2 ^ n - D) * (k * 2 ^ n) ≤ (k * 2 ^ n - D) * prothGen k n 0 := by
      rw [prothGen_zero]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    calc
      s ≤ s + D := Nat.le_add_right _ _
      _ = k * 2 ^ n * 2 ^ n := hXD
      _ < k * 2 ^ n * (k * 2 ^ n - D) := h1
      _ = (k * 2 ^ n - D) * (k * 2 ^ n) := mul_comm _ _
      _ ≤ (k * 2 ^ n - D) * prothGen k n 0 := h2
  exact notMem_prothSemigroup_of_mul_sub_lt (by omega) hXD hX_lt (hs_eq_nat ▸ hs)

private lemma not_semigroupLE_pfElemP_pfElemTop {n r i : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r)
    (hi1 : 1 ≤ i) (hir : i ≤ r) :
    ¬ (prothSemigroup (2 ^ r + 1) n).SemigroupLE (pfElemP n r i : ℤ) (pfElemTop n r : ℤ) := by
  rintro ⟨s, hs, hs_eq⟩
  let k := 2 ^ r + 1
  have hp := pfElemP_eq (n := n) (r := r) hi1 (by omega)
  have htop := pfElemTop_eq n r
  have h2nr : 2 ^ (2 * n + r) = 2 ^ (2 * n) * 2 ^ r := pow_add 2 (2 * n) r
  let D := n + r - i - 3
  have hD_lt : D + 4 < 2 ^ r * 2 ^ n := by
    have hmul := add_lt_two_pow_mul hn hr
    dsimp only [D]
    omega
  have hXD : s + D = k * 2 ^ n * (2 ^ n + 4) := by
    zify
    have h1 : (s : ℤ) = (pfElemTop n r : ℤ) - pfElemP n r i := by omega
    have h2 : (D : ℤ) = n + r - i - 3 := by dsimp only [D]; omega
    rw [h1, h2, hp, htop]
    have hle1 : i ≤ n + r := by omega
    zify [hle1]
    have hk_z : (k : ℤ) = (2 : ℤ) ^ r + 1 := by dsimp only [k]; push_cast; rfl
    have h2nr_z : (2 : ℤ) ^ (2 * n + r) = 2 ^ (2 * n) * 2 ^ r := by exact_mod_cast h2nr
    rw [hk_z, h2nr_z]
    ring
  have hs_pos : 0 < s := by
    have h1 : 2 ^ r * 2 ^ n ≤ k * 2 ^ n := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h2 : k * 2 ^ n ≤ k * 2 ^ n * (2 ^ n + 4) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hX_lt : s < (k * 2 ^ n - D) * prothGen k n 0 := by
    have hk_sub : 2 ^ n + 4 < k * 2 ^ n - D := by
      dsimp only [k]
      rw [add_mul, one_mul]
      omega
    have h1 : k * 2 ^ n * (2 ^ n + 4) < k * 2 ^ n * (k * 2 ^ n - D) :=
      Nat.mul_lt_mul_of_pos_left hk_sub (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos n))
    have h2 : (k * 2 ^ n - D) * (k * 2 ^ n) ≤ (k * 2 ^ n - D) * prothGen k n 0 := by
      rw [prothGen_zero]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    calc
      s ≤ s + D := Nat.le_add_right _ _
      _ = k * 2 ^ n * (2 ^ n + 4) := hXD
      _ < k * 2 ^ n * (k * 2 ^ n - D) := h1
      _ = (k * 2 ^ n - D) * (k * 2 ^ n) := mul_comm _ _
      _ ≤ (k * 2 ^ n - D) * prothGen k n 0 := h2
  exact notMem_prothSemigroup_of_mul_sub_lt hs_pos hXD hX_lt hs

private lemma not_semigroupLE_pfElemQ_pfElemTop {n r j : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r)
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2) :
    ¬ (prothSemigroup (2 ^ r + 1) n).SemigroupLE (pfElemQ n r j : ℤ) (pfElemTop n r : ℤ) := by
  rintro ⟨s, hs, hs_eq⟩
  let k := 2 ^ r + 1
  have hq := pfElemQ_eq (n := n) (r := r) hj1 (by omega)
  have htop := pfElemTop_eq n r
  have hlt : pfElemQ n r j < pfElemTop n r := pfElemQ_lt_pfElemTop hj1 (by omega)
  have hs_pos : 0 < s := by omega
  let D := n - j - 2
  have hk_ge : 3 ≤ k := by
    have h1 : 2 ≤ 2 ^ r := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    dsimp only [k]; omega
  have hD_lt : D + 4 < k * 2 ^ n := by
    have hn_lt : n < 2 ^ n := Nat.lt_two_pow_self
    have h1 : 3 * 2 ^ n ≤ k * 2 ^ n := Nat.mul_le_mul_right _ hk_ge
    dsimp only [D]; omega
  have hXD : s + D = k * 2 ^ n * 4 := by
    zify
    have h1 : (s : ℤ) = (pfElemTop n r : ℤ) - pfElemQ n r j := by omega
    have h2 : (D : ℤ) = n - j - 2 := by dsimp only [D]; omega
    rw [h1, h2, hq, htop]
    have hle1 : j ≤ n := by omega
    zify [hle1]
    have hk_z : (k : ℤ) = (2 : ℤ) ^ r + 1 := by dsimp only [k]; push_cast; rfl
    rw [hk_z]
    ring
  have hX_lt : s < (k * 2 ^ n - D) * prothGen k n 0 := by
    have h1 : k * 2 ^ n * 4 < k * 2 ^ n * (k * 2 ^ n - D) :=
      Nat.mul_lt_mul_of_pos_left (by omega : 4 < k * 2 ^ n - D)
        (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos n))
    have h2 : (k * 2 ^ n - D) * (k * 2 ^ n) ≤ (k * 2 ^ n - D) * prothGen k n 0 := by
      rw [prothGen_zero]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    calc
      s ≤ s + D := Nat.le_add_right _ _
      _ = k * 2 ^ n * 4 := hXD
      _ < k * 2 ^ n * (k * 2 ^ n - D) := h1
      _ = (k * 2 ^ n - D) * (k * 2 ^ n) := mul_comm _ _
      _ ≤ (k * 2 ^ n - D) * prothGen k n 0 := h2
  exact notMem_prothSemigroup_of_mul_sub_lt hs_pos hXD hX_lt hs

private lemma not_semigroupLE_of_gt {S : AddSubmonoid ℕ} {x y : ℕ} (hlt : x < y) :
    ¬ S.SemigroupLE (y : ℤ) (x : ℤ) := by
  rintro ⟨s, _, hs⟩
  omega

/-- Exact characterization of `Maximals_{≤_S} Ap(P_{2^r+1}(n), s_0)` for all `3 ≤ n` (`n > 2`) and
`1 ≤ r`. -/
theorem semigroupMaximals_aperySet_prothSemigroup_eq {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).semigroupMaximals
        ((prothSemigroup (2 ^ r + 1) n).aperySet (prothGen (2 ^ r + 1) n 0)) =
      (pfElemP n r '' Set.Icc 1 r) ∪
        (pfElemQ n r '' Set.Icc 1 (n - 2)) ∪
        {pfElemTop n r} := by
  let S := prothSemigroup (2 ^ r + 1) n
  let C : Set ℕ :=
    (pfElemP n r '' Set.Icc 1 (n + r - 1)) ∪
      (pfElemQ n r '' Set.Icc 1 (n - 2)) ∪
      {2 * prothGen (2 ^ r + 1) n (n - 1) + prothGen (2 ^ r + 1) n (n + r), pfElemTop n r}
  let L : Set ℕ :=
    (pfElemP n r '' Set.Icc 1 r) ∪ (pfElemQ n r '' Set.Icc 1 (n - 2)) ∪ {pfElemTop n r}
  have hQ_top : pfElemQ n r (n - 1) =
      2 * prothGen (2 ^ r + 1) n (n - 1) + prothGen (2 ^ r + 1) n (n + r) := by
    rw [pfElemQ_def, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
  have hCL : S.semigroupMaximals C = S.semigroupMaximals L := by
    refine semigroupMaximals_eq_of_subset_dominated ?_ ?_
    · rintro x ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | rfl)
      · have := hi.2
        exact Or.inl (Or.inl ⟨i, ⟨hi.1, by omega⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inr rfl)
    · rintro x ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | (rfl | rfl))
      · rcases le_or_gt i r with hir | hri
        · exact ⟨pfElemP n r i, Or.inl (Or.inl ⟨i, ⟨hi.1, hir⟩, rfl⟩),
            AddSubmonoid.SemigroupLE.refl S _⟩
        · have := hi.2
          have hj1 : 1 ≤ i - r := by omega
          have hj2 : i - r ≤ n - 1 := by omega
          have heq := pfElemP_add_prothGen_eq_pfElemQ hr hj1 hj2
          rw [show i - r + r = i by omega] at heq
          rcases lt_or_eq_of_le hj2 with hlt | heq_n1
          · refine ⟨pfElemQ n r (i - r), Or.inl (Or.inr ⟨i - r, ⟨hj1, by omega⟩, rfl⟩), ?_⟩
            exact ⟨prothGen (2 ^ r + 1) n n, prothGen_mem_prothSemigroup _ n n, by omega⟩
          · refine ⟨pfElemTop n r, Or.inr rfl, ?_⟩
            have hqtop := pfElemQ_last_add_prothGen_eq_pfElemTop (r := r) (by omega : 2 ≤ n)
            rw [← heq_n1] at hqtop
            refine ⟨prothGen (2 ^ r + 1) n n + prothGen (2 ^ r + 1) n 2, ?_, by omega⟩
            exact S.add_mem (prothGen_mem_prothSemigroup _ n n) (prothGen_mem_prothSemigroup _ n 2)
      · exact ⟨pfElemQ n r j, Or.inl (Or.inr ⟨j, hj, rfl⟩), AddSubmonoid.SemigroupLE.refl S _⟩
      · refine ⟨pfElemTop n r, Or.inr rfl, ?_⟩
        have hqtop := pfElemQ_last_add_prothGen_eq_pfElemTop (r := r) (by omega : 2 ≤ n)
        rw [hQ_top] at hqtop
        exact ⟨prothGen (2 ^ r + 1) n 2, prothGen_mem_prothSemigroup _ n 2, by omega⟩
      · exact ⟨pfElemTop n r, Or.inr rfl, AddSubmonoid.SemigroupLE.refl S _⟩
  have hL_max : S.semigroupMaximals L = L := by
    ext x
    rw [AddSubmonoid.mem_semigroupMaximals_iff]
    refine ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, fun y hy hxy ↦ ?_⟩⟩
    by_contra hne
    rcases hx with (⟨i₁, hi₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩) | rfl
    · rcases hy with (⟨i₂, hi₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩) | rfl
      · exact not_semigroupLE_pfElemP_pfElemP (by omega) hr hi₁.1 hi₁.2 hi₂.1 hi₂.2
          (fun h ↦ hne (congrArg (pfElemP n r) h.symm)) hxy
      · exact not_semigroupLE_pfElemP_pfElemQ hn hr hi₁.1 hi₁.2 hj₂.1 hj₂.2 hxy
      · exact not_semigroupLE_pfElemP_pfElemTop hn hr hi₁.1 hi₁.2 hxy
    · rcases hy with (⟨i₂, hi₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩) | rfl
      · exact not_semigroupLE_of_gt (pfElemP_lt_pfElemQ hn hr hi₂.1 hi₂.2 hj₁.1 hj₁.2) hxy
      · exact not_semigroupLE_pfElemQ_pfElemQ hn hj₁.1 hj₁.2 hj₂.1 hj₂.2
          (fun h ↦ hne (congrArg (pfElemQ n r) h.symm)) hxy
      · exact not_semigroupLE_pfElemQ_pfElemTop hn hr hj₁.1 hj₁.2 hxy
    · rcases hy with (⟨i₂, hi₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩) | rfl
      · have h1 := pfElemP_lt_pfElemQ hn hr hi₂.1 hi₂.2 (by decide : 1 ≤ 1) (by omega : 1 ≤ n - 2)
        have h2 := pfElemQ_lt_pfElemTop (n := n) (r := r) (by decide : 1 ≤ 1) (by omega : 1 ≤ n - 1)
        exact not_semigroupLE_of_gt (lt_trans h1 h2) hxy
      · have := hj₂.2
        exact not_semigroupLE_of_gt
          (pfElemQ_lt_pfElemTop (n := n) (r := r) hj₂.1 (by omega : j₂ ≤ n - 1)) hxy
      · exact hne rfl
  rw [semigroupMaximals_aperySet_prothSemigroup_eq_candidates (by omega) hr]
  exact hCL.trans hL_max

/-- Explicit description of the pseudo-Frobenius set `PF(P_{2^r+1}(n))` for all `3 ≤ n` and
`1 ≤ r`. -/
theorem pseudoFrobeniusSet_prothSemigroup_eq {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).pseudoFrobeniusSet =
      ((fun i : ℕ ↦ (pfElemP n r i : ℤ) - prothGen (2 ^ r + 1) n 0) '' Set.Icc 1 r) ∪
        ((fun j : ℕ ↦ (pfElemQ n r j : ℤ) - prothGen (2 ^ r + 1) n 0) '' Set.Icc 1 (n - 2)) ∪
        {(pfElemTop n r : ℤ) - prothGen (2 ^ r + 1) n 0} := by
  rw [pseudoFrobeniusSet_prothSemigroup_eq_image_semigroupMaximals,
    semigroupMaximals_aperySet_prothSemigroup_eq hn hr]
  ext x
  simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | rfl, rfl⟩
    · exact Or.inl (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
    · exact Or.inr rfl
  · rintro ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | rfl)
    · exact ⟨pfElemP n r i, Or.inl (Or.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact ⟨pfElemQ n r j, Or.inl (Or.inr ⟨j, hj, rfl⟩), rfl⟩
    · exact ⟨pfElemTop n r, Or.inr rfl, rfl⟩

/-- Exact formula for the type `t(P_{2^r+1}(n)) = r + n - 1` whenever `3 ≤ n` and `1 ≤ r`. -/
theorem numericalType_prothSemigroup {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).numericalType = r + n - 1 := by
  rw [AddSubmonoid.numericalType_def, pseudoFrobeniusSet_prothSemigroup_eq_image_semigroupMaximals,
    semigroupMaximals_aperySet_prothSemigroup_eq hn hr]
  have hinj_shift : Function.Injective (fun ω : ℕ ↦ (ω : ℤ) - prothGen (2 ^ r + 1) n 0) :=
    fun a b h ↦ by dsimp only at h; omega
  rw [Set.ncard_image_of_injective _ hinj_shift]
  let L1 := pfElemP n r '' Set.Icc 1 r
  let L2 := pfElemQ n r '' Set.Icc 1 (n - 2)
  have hfin1 : L1.Finite := (Set.finite_Icc 1 r).image _
  have hfin2 : L2.Finite := (Set.finite_Icc 1 (n - 2)).image _
  have hdisj12 : Disjoint L1 L2 := by
    rw [Set.disjoint_left]
    rintro x ⟨i, hi, rfl⟩ ⟨j, hj, heq⟩
    have hlt := pfElemP_lt_pfElemQ hn hr hi.1 hi.2 hj.1 hj.2
    omega
  have hdisj12_top : Disjoint (L1 ∪ L2) {pfElemTop n r} := by
    rw [Set.disjoint_left]
    rintro x (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) htop
    · rw [Set.mem_singleton_iff] at htop
      have h1 := pfElemP_lt_pfElemQ hn hr hi.1 hi.2 (by decide : 1 ≤ 1) (by omega : 1 ≤ n - 2)
      have h2 := pfElemQ_lt_pfElemTop (n := n) (r := r) (by decide : 1 ≤ 1) (by omega : 1 ≤ n - 1)
      omega
    · rw [Set.mem_singleton_iff] at htop
      have := hj.2
      have h2 := pfElemQ_lt_pfElemTop (n := n) (r := r) hj.1 (by omega : j ≤ n - 1)
      omega
  have hinjP : Set.InjOn (pfElemP n r) (Set.Icc 1 r) := by
    intro i₁ hi₁ i₂ hi₂ heq
    by_contra hne
    have := hi₁.2
    have := hi₂.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pfElemP_strictAnti (n := n) (r := r) hi₁.1 hlt (by omega); omega
    · have := pfElemP_strictAnti (n := n) (r := r) hi₂.1 hgt (by omega); omega
  have hinjQ : Set.InjOn (pfElemQ n r) (Set.Icc 1 (n - 2)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    have := hj₁.2
    have := hj₂.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pfElemQ_strictAnti (n := n) (r := r) hj₁.1 hlt (by omega); omega
    · have := pfElemQ_strictAnti (n := n) (r := r) hj₂.1 hgt (by omega); omega
  have hcard_Icc : ∀ a b : ℕ, (Set.Icc a b).ncard = b + 1 - a := fun a b ↦ by
    rw [← Finset.coe_Icc a b, Set.ncard_coe_finset, Nat.card_Icc]
  have hcard1 : L1.ncard = r := by
    dsimp only [L1]
    rw [hinjP.ncard_image, hcard_Icc]
    omega
  have hcard2 : L2.ncard = n - 2 := by
    dsimp only [L2]
    rw [hinjQ.ncard_image, hcard_Icc]
    omega
  rw [Set.ncard_union_eq hdisj12_top (hfin1.union hfin2) (Set.finite_singleton _),
    Set.ncard_union_eq hdisj12 hfin1 hfin2, hcard1, hcard2, Set.ncard_singleton]
  omega

end PseudoFrobeniusAndType

section WilfConjectureSection

/-- For any numerical semigroup `S`, the paper's counting set `{s ∈ S | (s : ℤ) ≤ F(S)}`
coincides with `S.sporadicSet`. -/
theorem sporadicSet_eq_le_numericalFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    {s ∈ (S : Set ℕ) | (s : ℤ) ≤ S.numericalFrobenius} = S.sporadicSet := by
  ext s
  rw [Set.mem_ofPred_eq, AddSubmonoid.mem_sporadicSet_iff_lt_numericalFrobenius hS]
  refine and_congr_right fun hsS ↦ ?_
  by_cases htop : S = ⊤
  · subst htop
    simp; omega
  · have hnf_nonneg := AddSubmonoid.numericalFrobenius_nonneg hS htop
    constructor
    · intro hle
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hto : s = S.numericalFrobenius.toNat := by omega
      exact AddSubmonoid.numericalFrobenius_toNat_notMem hS htop (hto ▸ hsS)
    · exact le_of_lt

/-- Equivalence between `S.IsWilfNumerical` and Wilf's inequality written with
`ν(S) = |{s ∈ S | s ≤ F(S)}|`. -/
theorem isWilfNumerical_iff_le_numericalFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.IsWilfNumerical ↔
      S.numericalFrobenius + 1 ≤
        (S.embeddingDimension : ℤ) *
          ({s ∈ (S : Set ℕ) | (s : ℤ) ≤ S.numericalFrobenius}).ncard := by
  rw [AddSubmonoid.isWilfNumerical_iff, sporadicSet_eq_le_numericalFrobenius hS,
    ← AddSubmonoid.sporadicCount_def]
  refine ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨hS, by omega⟩⟩

/-- **Wilf's inequality for `P_{2^r+1}(n)`**: every Proth numerical semigroup `P_{2^r+1}(n)`
(`3 ≤ n`, `1 ≤ r`) satisfies `AddSubmonoid.IsWilfNumerical`. -/
theorem isWilfNumerical_prothSemigroup {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).IsWilfNumerical := by
  have hS := isNumericalSemigroup_prothSemigroup (2 ^ r + 1) n
  have ht := numericalType_prothSemigroup hn hr
  have h2r : 2 ≤ 2 ^ r := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hk_hi : 2 ^ r + 1 < 2 ^ (r + 1) := by
    rw [pow_succ']
    omega
  have he := embeddingDimension_prothSemigroup (by omega : 0 < n) (by omega : 2 ^ r < 2 ^ r + 1)
    hk_hi
  exact AddSubmonoid.IsWilfNumerical.of_numericalType_add_one_le_embeddingDimension hS (by omega)

/-- Strict Wilf inequality `F(P_{2^r+1}(n)) + 1 < e(P_{2^r+1}(n)) * ν(P_{2^r+1}(n))` for all
`3 ≤ n` and `1 ≤ r`. -/
theorem prothSemigroup_wilf_lt {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    (prothSemigroup (2 ^ r + 1) n).numericalFrobenius + 1 <
      ((prothSemigroup (2 ^ r + 1) n).embeddingDimension : ℤ) *
        ({s ∈ (prothSemigroup (2 ^ r + 1) n : Set ℕ) |
          (s : ℤ) ≤ (prothSemigroup (2 ^ r + 1) n).numericalFrobenius}).ncard := by
  let S := prothSemigroup (2 ^ r + 1) n
  have hS := isNumericalSemigroup_prothSemigroup (2 ^ r + 1) n
  have hk : 0 < 2 ^ r + 1 := Nat.succ_pos _
  have hne := prothSemigroup_ne_top (n := n) hk
  have hc_pos : 0 < S.numericalConductor := AddSubmonoid.numericalConductor_pos hS hne
  have h0_sp : 0 ∈ S.sporadicSet :=
    AddSubmonoid.mem_sporadicSet_iff.mpr ⟨S.zero_mem, hc_pos⟩
  have hsp_pos : 0 < S.sporadicCount := by
    rw [AddSubmonoid.sporadicCount_def]
    exact (Set.ncard_pos (AddSubmonoid.finite_sporadicSet S)).mpr ⟨0, h0_sp⟩
  have hfgh : S.numericalFrobenius ≤ ((S.numericalType : ℤ) + 1) * (S.sporadicCount : ℤ) - 1 :=
    AddSubmonoid.numericalFrobenius_le_mul_sporadicCount hS
  have ht : S.numericalType = r + n - 1 := numericalType_prothSemigroup hn hr
  have h2r : 2 ≤ 2 ^ r := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hk_hi : 2 ^ r + 1 < 2 ^ (r + 1) := by
    rw [pow_succ']
    omega
  have he : S.embeddingDimension = n + r + 1 :=
    embeddingDimension_prothSemigroup (by omega : 0 < n) (by omega : 2 ^ r < 2 ^ r + 1) hk_hi
  have hlt_mul : (S.numericalType : ℤ) + 1 < S.embeddingDimension := by omega
  have hmul : ((S.numericalType : ℤ) + 1) * (S.sporadicCount : ℤ) <
      (S.embeddingDimension : ℤ) * (S.sporadicCount : ℤ) :=
    mul_lt_mul_of_pos_right hlt_mul (by exact_mod_cast hsp_pos)
  rw [sporadicSet_eq_le_numericalFrobenius hS, ← AddSubmonoid.sporadicCount_def]
  change S.numericalFrobenius + 1 < (S.embeddingDimension : ℤ) * S.sporadicCount
  omega

end WilfConjectureSection

section ConcreteWitnessesAndSharpness

/-- Sharpness check for `3 ≤ n`: at `n = 2, r = 1` (`P_3(2)`), `p_1 = 99` is not maximal in
`Ap(P_3(2), 13)` because `pfElemTop 2 1 - pfElemP 2 1 1 = 97 = s_3 ∈ P_3(2)`. -/
theorem not_pfElemP_mem_semigroupMaximals_n2_r1 :
    IsProthNumber (prothNumber 3 2) ∧
      pfElemTop 2 1 - pfElemP 2 1 1 = prothGen 3 2 3 ∧
      pfElemP 2 1 1 ∉
        (prothSemigroup 3 2).semigroupMaximals
          ((prothSemigroup 3 2).aperySet (prothGen 3 2 0)) := by
  have hproth : IsProthNumber (prothNumber 3 2) :=
    isProthNumber_prothNumber (by decide) (by decide) ⟨1, by ring⟩ (by decide)
  have hdiff : pfElemTop 2 1 - pfElemP 2 1 1 = prothGen 3 2 3 := by
    rw [pfElemTop_def, pfElemP_eq (by decide) (by decide), prothGen_def]
    norm_num [prothGen_def]
  refine ⟨hproth, hdiff, fun hmax ↦ ?_⟩
  rw [AddSubmonoid.mem_semigroupMaximals_iff] at hmax
  have htop_ap := pfElemTop_mem_aperySet (n := 2) (r := 1) le_rfl le_rfl
  have hle : (prothSemigroup 3 2).SemigroupLE (pfElemP 2 1 1 : ℤ) (pfElemTop 2 1 : ℤ) := by
    refine ⟨prothGen 3 2 3, prothGen_mem_prothSemigroup 3 2 3, ?_⟩
    rw [← hdiff]
    have hp_le : pfElemP 2 1 1 ≤ pfElemTop 2 1 := by
      rw [pfElemTop_def, pfElemP_eq (by decide) (by decide)]
      norm_num [prothGen_def]
    omega
  have heq := hmax.2 (pfElemTop 2 1) htop_ap hle
  rw [pfElemTop_def, pfElemP_eq (by decide) (by decide)] at heq
  norm_num [prothGen_def] at heq

/-- Complete concrete invariant check on `P_5(3)` (`k = 5, n = 3, r = 2`):
`F(P_5(3)) = 1723`, `g(P_5(3)) ≥ 862`, `PF(P_5(3)) = {1243, 1244, 1563, 1723}`, `t(P_5(3)) = 4`,
and `P_5(3)` is Wilf. -/
theorem witness_invariants_five_three :
    IsProthNumber (prothNumber 5 3) ∧
      (prothSemigroup 5 3).numericalFrobenius = 1723 ∧
      862 ≤ (prothSemigroup 5 3).numericalGenus ∧
      (prothSemigroup 5 3).pseudoFrobeniusSet = {1243, 1244, 1563, 1723} ∧
      (prothSemigroup 5 3).numericalType = 4 ∧
      (prothSemigroup 5 3).IsWilfNumerical := by
  have hproth : IsProthNumber (prothNumber 5 3) :=
    isProthNumber_prothNumber (by decide) (by decide) ⟨2, by ring⟩ (by decide)
  have hF : (prothSemigroup 5 3).numericalFrobenius = 1723 := by
    have h := numericalFrobenius_prothSemigroup (n := 3) (r := 2) (by decide) (by decide)
    norm_num [prothGen_def] at h
    exact h
  have hg : 862 ≤ (prothSemigroup 5 3).numericalGenus := by
    have h := numericalGenus_prothSemigroup_lower_bound (n := 3) (r := 2) (by decide) (by decide)
    norm_num at h
    exact h
  have hPF : (prothSemigroup 5 3).pseudoFrobeniusSet = {1243, 1244, 1563, 1723} := by
    have h := pseudoFrobeniusSet_prothSemigroup_eq (n := 3) (r := 2) (by decide) (by decide)
    have hp1 : (pfElemP 3 2 1 : ℤ) - prothGen 5 3 0 = 1244 := by
      rw [pfElemP_eq (by decide) (by decide)]
      norm_num [prothGen_def]
    have hp2 : (pfElemP 3 2 2 : ℤ) - prothGen 5 3 0 = 1243 := by
      rw [pfElemP_eq (by decide) (by decide)]
      norm_num [prothGen_def]
    have hq1 : (pfElemQ 3 2 1 : ℤ) - prothGen 5 3 0 = 1563 := by
      rw [pfElemQ_eq (by decide) (by decide)]
      norm_num [prothGen_def]
    have htop : (pfElemTop 3 2 : ℤ) - prothGen 5 3 0 = 1723 := by
      rw [pfElemTop_eq]
      norm_num [prothGen_def]
    have h' : (prothSemigroup 5 3).pseudoFrobeniusSet =
        ((fun i : ℕ ↦ (pfElemP 3 2 i : ℤ) - prothGen 5 3 0) '' Set.Icc 1 2) ∪
          ((fun j : ℕ ↦ (pfElemQ 3 2 j : ℤ) - prothGen 5 3 0) '' Set.Icc 1 (3 - 2)) ∪
          {(pfElemTop 3 2 : ℤ) - prothGen 5 3 0} := by
      simpa using h
    rw [h']
    ext x
    simp only [Set.mem_union, Set.mem_image, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | rfl)
      · rcases hi with ⟨hi1, hi2⟩
        interval_cases i
        · exact Or.inr (Or.inl hp1)
        · exact Or.inl hp2
      · have hj1 : j = 1 := by omega
        subst hj1
        exact Or.inr (Or.inr (Or.inl hq1))
      · exact Or.inr (Or.inr (Or.inr htop))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl ⟨2, by decide, hp2⟩)
      · exact Or.inl (Or.inl ⟨1, by decide, hp1⟩)
      · exact Or.inl (Or.inr ⟨1, by decide, hq1⟩)
      · exact Or.inr htop
  have ht : (prothSemigroup 5 3).numericalType = 4 := by
    simpa using numericalType_prothSemigroup (n := 3) (r := 2) (by decide) (by decide)
  have hW : (prothSemigroup 5 3).IsWilfNumerical :=
    isWilfNumerical_prothSemigroup (n := 3) (r := 2) (by decide) (by decide)
  exact ⟨hproth, hF, hg, hPF, ht, hW⟩

/-- Complete concrete invariant check on `P_3(3)` (`k = 3, n = 3, r = 1`):
`F(P_3(3)) = 651`, `g(P_3(3)) ≥ 326`, `PF(P_3(3)) = {363, 555, 651}`, `t(P_3(3)) = 3`,
and `P_3(3)` is Wilf. -/
theorem witness_invariants_three_three :
    IsProthNumber (prothNumber 3 3) ∧
      (prothSemigroup 3 3).numericalFrobenius = 651 ∧
      326 ≤ (prothSemigroup 3 3).numericalGenus ∧
      (prothSemigroup 3 3).pseudoFrobeniusSet = {363, 555, 651} ∧
      (prothSemigroup 3 3).numericalType = 3 ∧
      (prothSemigroup 3 3).IsWilfNumerical := by
  have hproth : IsProthNumber (prothNumber 3 3) :=
    isProthNumber_prothNumber (by decide) (by decide) ⟨1, by ring⟩ (by decide)
  have hF : (prothSemigroup 3 3).numericalFrobenius = 651 := by
    have h := numericalFrobenius_prothSemigroup (n := 3) (r := 1) (by decide) (by decide)
    norm_num [prothGen_def] at h
    exact h
  have hg : 326 ≤ (prothSemigroup 3 3).numericalGenus := by
    have h := numericalGenus_prothSemigroup_lower_bound (n := 3) (r := 1) (by decide) (by decide)
    norm_num at h
    exact h
  have hPF : (prothSemigroup 3 3).pseudoFrobeniusSet = {363, 555, 651} := by
    have h := pseudoFrobeniusSet_prothSemigroup_eq (n := 3) (r := 1) (by decide) (by decide)
    have hp1 : (pfElemP 3 1 1 : ℤ) - prothGen 3 3 0 = 363 := by
      rw [pfElemP_eq (by decide) (by decide)]
      norm_num [prothGen_def]
    have hq1 : (pfElemQ 3 1 1 : ℤ) - prothGen 3 3 0 = 555 := by
      rw [pfElemQ_eq (by decide) (by decide)]
      norm_num [prothGen_def]
    have htop : (pfElemTop 3 1 : ℤ) - prothGen 3 3 0 = 651 := by
      rw [pfElemTop_eq]
      norm_num [prothGen_def]
    have h' : (prothSemigroup 3 3).pseudoFrobeniusSet =
        ((fun i : ℕ ↦ (pfElemP 3 1 i : ℤ) - prothGen 3 3 0) '' Set.Icc 1 1) ∪
          ((fun j : ℕ ↦ (pfElemQ 3 1 j : ℤ) - prothGen 3 3 0) '' Set.Icc 1 (3 - 2)) ∪
          {(pfElemTop 3 1 : ℤ) - prothGen 3 3 0} := by
      simpa using h
    rw [h']
    ext x
    simp only [Set.mem_union, Set.mem_image, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | rfl)
      · have hi1 : i = 1 := by omega
        subst hi1
        exact Or.inl hp1
      · have hj1 : j = 1 := by omega
        subst hj1
        exact Or.inr (Or.inl hq1)
      · exact Or.inr (Or.inr htop)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inl ⟨1, by decide, hp1⟩)
      · exact Or.inl (Or.inr ⟨1, by decide, hq1⟩)
      · exact Or.inr htop
  have ht : (prothSemigroup 3 3).numericalType = 3 := by
    simpa using numericalType_prothSemigroup (n := 3) (r := 1) (by decide) (by decide)
  have hW : (prothSemigroup 3 3).IsWilfNumerical :=
    isWilfNumerical_prothSemigroup (n := 3) (r := 1) (by decide) (by decide)
  exact ⟨hproth, hF, hg, hPF, ht, hW⟩

end ConcreteWitnessesAndSharpness

end Papers.arxiv_2311_12462
