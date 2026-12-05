module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Proof of a conjecture of
   Krawchuk and Rampersad", arXiv:2301.11473v1, https://arxiv.org/abs/2301.11473v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_11473.Defs
public import PaperLib.Combinatorics.Words.CyclicComplexity
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Final Remarks: Cyclic Complexity of the Characteristic Word of Powers of Two

This module formalizes Section 5 of Shallit's paper, constructing the characteristic word `pWord`
of the powers of `2` (`p = 11010001...`) and proving the two complexity statements used to contrast
cyclic complexity with synchronized subword complexity:

* `pWord`: `pWord k = 1` if `k + 1 ∈ powTwoSet`, else `0`;
* `pWord_prefix_eight`: `InfiniteWord.infSlice pWord 0 8 = [1, 1, 0, 1, 0, 0, 0, 1]`;
* `cyclicComplexity_pWord_two_pow`: `InfiniteWord.cyclicComplexity pWord (2 ^ n) = n + 2` for all
  `n : ℕ`;
* `cyclicComplexity_pWord_le`: `InfiniteWord.cyclicComplexity pWord n ≤ 2 * Nat.log 2 n + 7` for
  all `n ≥ 1`;
* `cyclicComplexity_pWord_isBigO`:
  `(fun n : ℕ ↦ (InfiniteWord.cyclicComplexity pWord n : ℝ)) =O[Filter.atTop] fun n ↦ Real.log n`.

## Main declarations

* `Papers.«arxiv-2301.11473».pWord`, `pWord_def`, `pWord_apply`, `pWord_prefix_eight`
* `Papers.«arxiv-2301.11473».cyclicComplexity_pWord_two_pow`
* `Papers.«arxiv-2301.11473».cyclicComplexity_pWord_le`
* `Papers.«arxiv-2301.11473».cyclicComplexity_pWord_isBigO`

## Source correspondence

Corresponds to Section 5 (`kraw4.tex:735-762`, specifically `kraw4.tex:752-758`) of
`kraw4.tex` (`arXiv:2301.11473`).
-/

public section

namespace Papers.arxiv_2301_11473

/-! ### The characteristic word `pWord` of the powers of `2` -/

/-- The characteristic word `p = 11010001... : ℕ → Fin 2` of the powers of `2`, taking value `1`
at `k` if and only if `k + 1 ∈ powTwoSet`. -/
noncomputable def pWord (k : ℕ) : Fin 2 :=
  @ite _ (k + 1 ∈ powTwoSet) (Classical.propDecidable _) 1 0

/-- Defining equation for `pWord`. -/
theorem pWord_def (k : ℕ) :
    pWord k = @ite _ (k + 1 ∈ powTwoSet) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Coordinate evaluation for `pWord`. -/
@[simp]
theorem pWord_apply (k : ℕ) :
    pWord k = @ite _ (k + 1 ∈ powTwoSet) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Characterization of `pWord k = 1`. -/
theorem pWord_eq_one_iff {k : ℕ} : pWord k = 1 ↔ k + 1 ∈ powTwoSet := by
  rw [pWord_def]
  split_ifs with h <;> simp [h]

/-- Characterization of `pWord k = 0`. -/
theorem pWord_eq_zero_iff {k : ℕ} : pWord k = 0 ↔ k + 1 ∉ powTwoSet := by
  rw [pWord_def]
  split_ifs with h <;> simp [h]

private lemma mem_powTwoSet_cases {m : ℕ} (hm : m ∈ powTwoSet) :
    m = 1 ∨ m = 2 ∨ m = 4 ∨ 8 ≤ m := by
  rw [mem_powTwoSet_iff] at hm
  obtain ⟨i, rfl⟩ := hm
  rcases i with _ | _ | _ | i
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 3 ≤ i + 3)

private lemma not_mem_powTwoSet_of_small {m : ℕ} (h1 : m ≠ 1) (h2 : m ≠ 2) (h4 : m ≠ 4)
    (h8 : m < 8) : m ∉ powTwoSet := fun hm ↦ by
  rcases mem_powTwoSet_cases hm with rfl | rfl | rfl | hle <;> omega

/-- The length-`8` prefix of `pWord` is `[1, 1, 0, 1, 0, 0, 0, 1]`. -/
theorem pWord_prefix_eight :
    InfiniteWord.infSlice pWord 0 8 = [1, 1, 0, 1, 0, 0, 0, 1] := by
  have hpow : ∀ i : ℕ, 2 ^ i ∈ powTwoSet := fun i ↦ mem_powTwoSet_iff.mpr ⟨i, rfl⟩
  have h0 : pWord 0 = 1 := pWord_eq_one_iff.mpr (hpow 0)
  have h1 : pWord 1 = 1 := pWord_eq_one_iff.mpr (hpow 1)
  have h2 : pWord 2 = 0 :=
    pWord_eq_zero_iff.mpr (not_mem_powTwoSet_of_small (by omega) (by omega) (by omega) (by omega))
  have h3 : pWord 3 = 1 := pWord_eq_one_iff.mpr (hpow 2)
  have h4 : pWord 4 = 0 :=
    pWord_eq_zero_iff.mpr (not_mem_powTwoSet_of_small (by omega) (by omega) (by omega) (by omega))
  have h5 : pWord 5 = 0 :=
    pWord_eq_zero_iff.mpr (not_mem_powTwoSet_of_small (by omega) (by omega) (by omega) (by omega))
  have h6 : pWord 6 = 0 :=
    pWord_eq_zero_iff.mpr (not_mem_powTwoSet_of_small (by omega) (by omega) (by omega) (by omega))
  have h7 : pWord 7 = 1 := pWord_eq_one_iff.mpr (hpow 3)
  simp only [InfiniteWord.infSlice_def, List.ofFn_succ, List.ofFn_zero]
  exact congrArg₂ List.cons h0 <| congrArg₂ List.cons h1 <| congrArg₂ List.cons h2 <|
    congrArg₂ List.cons h3 <| congrArg₂ List.cons h4 <| congrArg₂ List.cons h5 <|
    congrArg₂ List.cons h6 <| congrArg₂ List.cons h7 rfl

/-! ### Auxiliary lemmas on powers of `2` and binary necklace weights -/

private lemma fin2_eq_one_of_ne_zero {x : Fin 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma fin2_eq_zero_of_ne_one {x : Fin 2} (hx : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd rfl hx

private lemma pWord_eq_one_iff_exists_pow {k : ℕ} : pWord k = 1 ↔ ∃ m : ℕ, k = 2 ^ m - 1 := by
  rw [pWord_eq_one_iff, mem_powTwoSet_iff]
  refine exists_congr fun m ↦ ?_
  have hm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

private lemma pWord_eq_zero_of_no_pow {a b k : ℕ}
    (h : ∀ m : ℕ, ¬(a ≤ 2 ^ m - 1 ∧ 2 ^ m - 1 < b)) (ha : a ≤ k) (hb : k < b) :
    pWord k = 0 := by
  by_contra hne
  obtain ⟨m, rfl⟩ := pWord_eq_one_iff_exists_pow.mp (fin2_eq_one_of_ne_zero hne)
  exact h m ⟨ha, hb⟩

private lemma two_pow_sub_one_lt_iff {a b : ℕ} : 2 ^ a - 1 < 2 ^ b - 1 ↔ a < b := by
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  constructor
  · intro h
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega)
  · intro h
    have hlt := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mpr h
    omega

private lemma two_pow_sub_one_eq_iff {a b : ℕ} : 2 ^ a - 1 = 2 ^ b - 1 ↔ a = b := by
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  constructor
  · intro h
    have h2 : 2 ^ a = 2 ^ b := by omega
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) h2
  · rintro rfl; rfl

private lemma pWord_zero_between_two_pow {n k : ℕ} (h1 : 2 ^ n ≤ k) (h2 : k < 2 ^ (n + 1) - 1) :
    pWord k = 0 := by
  refine pWord_eq_zero_of_no_pow (fun m ⟨hm1, hm2⟩ ↦ ?_) h1 h2
  have hn1 : 2 ^ n - 1 < 2 ^ m - 1 := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  rw [two_pow_sub_one_lt_iff] at hn1 hm2
  omega

private lemma two_pow_gap_gt {M a b : ℕ} (hM : M ≤ 2 ^ a - 1) (hab : a < b) :
    M < (2 ^ b - 1) - (2 ^ a - 1) := by
  have h1a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have ha : M + 1 ≤ 2 ^ a := by omega
  have hb : 2 * 2 ^ a ≤ 2 ^ b := by
    calc
      2 * 2 ^ a = 2 ^ (a + 1) := by rw [pow_succ', Nat.mul_comm]
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
  omega

private def necklaceWeight {N : ℕ} : Necklace (Fin 2) N → ℕ :=
  Quotient.lift (fun v ↦ (List.ofFn v).count 1) fun u v huv ↦ by
    have hrot : List.ofFn u ~r List.ofFn v :=
      (Necklace.mk_eq_mk_iff_isRotated_ofFn u v).mp (Quotient.sound huv)
    exact hrot.perm.count_eq 1

private lemma count_one_ofFn {N : ℕ} (v : Fin N → Fin 2) :
    (List.ofFn v).count 1 = (Finset.univ.filter (fun j : Fin N ↦ v j = 1)).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.univ_succ]
    by_cases hv : v 0 = 1
    · simp only [Finset.filter_cons, hv, ↓reduceIte, Finset.card_cons, Finset.filter_map,
        Finset.card_map, Nat.add_comm]
      rfl
    · have hbeq : (v 0 == 1) = false := beq_false_of_ne hv
      simp only [Finset.filter_cons, hv, ↓reduceIte, Finset.filter_map, Finset.card_map, hbeq]
      rfl

private lemma eq_zero_of_count_one_eq_zero {N : ℕ} {u : Fin N → Fin 2}
    (h : (List.ofFn u).count 1 = 0) : u = fun _ ↦ 0 := by
  funext j
  by_contra hj
  have hj1 : u j = 1 := fin2_eq_one_of_ne_zero hj
  have hmem : (1 : Fin 2) ∈ List.ofFn u := List.mem_ofFn.mpr ⟨j, hj1⟩
  have hpos : 0 < (List.ofFn u).count 1 := List.count_pos_iff.mpr hmem
  omega

private lemma eq_zero_of_count_one_le_one {N : ℕ} {u : Fin N → Fin 2}
    (h : (List.ofFn u).count 1 ≤ 1) {k₀ j : Fin N} (hk₀ : u k₀ = 1) (hj : j ≠ k₀) :
    u j = 0 := by
  by_contra hne
  have hj1 : u j = 1 := fin2_eq_one_of_ne_zero hne
  have hsub : {k₀, j} ⊆ Finset.univ.filter (fun i : Fin N ↦ u i = 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hk₀, hj1]
  have hcard : 2 ≤ (Finset.univ.filter (fun i : Fin N ↦ u i = 1)).card := by
    calc
      2 = ({k₀, j} : Finset (Fin N)).card := (Finset.card_pair hj.symm).symm
      _ ≤ (Finset.univ.filter (fun i : Fin N ↦ u i = 1)).card := Finset.card_le_card hsub
  rw [← count_one_ofFn u] at hcard
  omega

private lemma rotate_ofFn_eq_of_count_one_eq_one {N : ℕ} (t : Fin N) {u : Fin N → Fin 2}
    (h : (List.ofFn u).count 1 = 1) :
    Necklace.mk u = Necklace.mk (fun j : Fin N ↦ if j.1 = t.1 then 1 else 0) := by
  have hpos : 0 < (List.ofFn u).count 1 := by omega
  obtain ⟨k₀, hk₀⟩ := List.mem_ofFn.mp (List.count_pos_iff.mp hpos)
  refine (Necklace.mk_eq_mk_iff_exists_rotate_ofFn _ _).mpr ⟨k₀.1 + (N - t.1), ?_⟩
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  have hj : j < N := by simpa using hj₂
  rw [List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn]
  simp only [List.length_ofFn]
  have hmod : (j + (k₀.1 + (N - t.1))) % N = k₀.1 ↔ j = t.1 := by
    have hkN : k₀.1 < N := k₀.2
    have htN : t.1 < N := t.2
    set s := j + (k₀.1 + (N - t.1))
    rcases lt_or_ge s N with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]
      omega
    · rcases lt_or_ge (s - N) N with h2 | h2
      · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]
        omega
      · have h3 : s - N - N < N := by omega
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt h3]
        omega
  split_ifs with heq
  · have hm : (⟨(j + (k₀.1 + (N - t.1))) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = k₀ := by
      ext; exact hmod.mpr heq
    rw [hm, hk₀]
  · have hm : (⟨(j + (k₀.1 + (N - t.1))) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) ≠ k₀ := by
      intro hcon
      exact heq (hmod.mp (congrArg Fin.val hcon))
    exact eq_zero_of_count_one_le_one h.le hk₀ hm

private lemma count_one_ge_le_one {n M i : ℕ} (hnM : n ≤ M) (hi : M ≤ i) :
    (InfiniteWord.infSlice pWord i n).count 1 ≤ 1 := by
  rw [← InfiniteWord.ofFn_tupleSlice, count_one_ofFn]
  by_contra hgt
  have hgt' : 1 < (Finset.univ.filter (fun j : Fin n ↦
      InfiniteWord.tupleSlice pWord i n j = 1)).card := by omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, InfiniteWord.tupleSlice_apply] at hj₁ hj₂
  obtain ⟨a, ha⟩ := pWord_eq_one_iff_exists_pow.mp hj₁
  obtain ⟨b, hb⟩ := pWord_eq_one_iff_exists_pow.mp hj₂
  have hne_ab : a ≠ b := by
    rintro rfl
    apply hne
    ext; omega
  rcases lt_or_gt_of_ne hne_ab with hab | hba
  · have hgap := two_pow_gap_gt (M := M) (by omega) hab
    omega
  · have hgap := two_pow_gap_gt (M := M) (by omega) hba
    omega

/-! ### Exact cyclic complexity at powers of `2`: `c_p(2 ^ n) = n + 2` -/

private noncomputable def canonTuple (n w : ℕ) : Fin (2 ^ n) → Fin 2 :=
  fun j ↦ @ite _ (∃ m : ℕ, n + 1 - w ≤ m ∧ m ≤ n ∧ j.1 = 2 ^ m - 1) (Classical.propDecidable _) 1 0

private lemma canonTuple_eq_one_iff {n w : ℕ} {j : Fin (2 ^ n)} :
    canonTuple n w j = 1 ↔ ∃ m : ℕ, n + 1 - w ≤ m ∧ m ≤ n ∧ j.1 = 2 ^ m - 1 := by
  dsimp [canonTuple]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

private lemma canonTuple_eq_zero_iff {n w : ℕ} {j : Fin (2 ^ n)} :
    canonTuple n w j = 0 ↔ ¬∃ m : ℕ, n + 1 - w ≤ m ∧ m ≤ n ∧ j.1 = 2 ^ m - 1 := by
  rw [← canonTuple_eq_one_iff]
  constructor
  · intro h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  · intro hne
    by_contra h0
    exact hne (fin2_eq_one_of_ne_zero h0)

private lemma canonTuple_zero (n : ℕ) : canonTuple n 0 = fun _ ↦ 0 := by
  funext j
  rw [canonTuple_eq_zero_iff]
  rintro ⟨m, hm1, hm2, _⟩
  omega

private lemma canonTuple_one (n : ℕ) :
    canonTuple n 1 = fun j : Fin (2 ^ n) ↦ if j.1 = 2 ^ n - 1 then 1 else 0 := by
  funext j
  by_cases hj : j.1 = 2 ^ n - 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    exact canonTuple_eq_one_iff.mpr ⟨n, by omega, le_rfl, hj⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    rw [canonTuple_eq_zero_iff]
    rintro ⟨m, hm1, hm2, hjm⟩
    have : m = n := by omega
    subst this
    exact hj hjm

private lemma necklaceWeight_canonTuple {n w : ℕ} (hw : w ≤ n + 1) :
    necklaceWeight (Necklace.mk (canonTuple n w)) = w := by
  change (List.ofFn (canonTuple n w)).count 1 = w
  rw [count_one_ofFn]
  have hbij : (Finset.Ico (n + 1 - w) (n + 1)).card =
      (Finset.univ.filter (fun j : Fin (2 ^ n) ↦ canonTuple n w j = 1)).card := by
    refine Finset.card_bij
      (fun m hm ↦ ⟨2 ^ m - 1, by
        rw [Finset.mem_Ico] at hm
        have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega⟩)
      (fun m hm ↦ by
        rw [Finset.mem_Ico] at hm
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, canonTuple_eq_one_iff.mpr ⟨m, hm.1, by omega, rfl⟩⟩)
      (fun m₁ _ m₂ _ h ↦ two_pow_sub_one_eq_iff.mp (congrArg Fin.val h))
      (fun j hj ↦ by
        rw [Finset.mem_filter] at hj
        obtain ⟨m, hm1, hm2, hjm⟩ := canonTuple_eq_one_iff.mp hj.2
        exact ⟨m, Finset.mem_Ico.mpr ⟨hm1, by omega⟩, by ext; exact hjm.symm⟩)
  rw [← hbij, Nat.card_Ico]
  omega

private lemma filter_range_mono_eq_Ico {P : ℕ → Prop} [DecidablePred P] (n : ℕ)
    (hmono : ∀ ⦃a b : ℕ⦄, a ≤ b → P a → P b) :
    let S := (Finset.range (n + 1)).filter P
    S = Finset.Ico (n + 1 - S.card) (n + 1) := by
  intro S
  by_cases hne : S.Nonempty
  · let m₀ := S.min' hne
    have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hne
    have hm₀_P : P m₀ := (Finset.mem_filter.mp hm₀_mem).2
    have hm₀_lt : m₀ < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm₀_mem).1
    have hEq : S = Finset.Ico m₀ (n + 1) := by
      ext m
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · intro hm
        exact ⟨Finset.min'_le S m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.1, hm.2⟩), hm.1⟩
      · rintro ⟨hm1, hm2⟩
        exact ⟨hm2, hmono hm1 hm₀_P⟩
    have hcard : S.card = n + 1 - m₀ := by rw [hEq, Nat.card_Ico]
    rw [hcard, hEq]
    congr 1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

private lemma necklace_lt_two_pow_eq_canonTuple {n i : ℕ} (hi : i < 2 ^ n) :
    let w := ((Finset.range (n + 1)).filter (fun m ↦ i ≤ 2 ^ m - 1)).card
    Necklace.mk (InfiniteWord.tupleSlice pWord i (2 ^ n)) = Necklace.mk (canonTuple n w) := by
  intro w
  let S := (Finset.range (n + 1)).filter (fun m ↦ i ≤ 2 ^ m - 1)
  have hS_eq : S = Finset.Ico (n + 1 - w) (n + 1) :=
    filter_range_mono_eq_Ico n fun a b hab ha ↦ by
      have hp : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      omega
  refine (Necklace.mk_eq_mk_iff_exists_rotate_ofFn _ _).mpr ⟨2 ^ n - i, ?_⟩
  rw [InfiniteWord.ofFn_tupleSlice]
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  have hj : j < 2 ^ n := by simpa using hj₂
  rw [List.getElem_rotate, InfiniteWord.getElem_infSlice, List.getElem_ofFn,
    InfiniteWord.length_infSlice]
  rcases lt_or_ge j i with hji | hij
  · have hsum_lt : j + (2 ^ n - i) < 2 ^ n := by omega
    rw [Nat.mod_eq_of_lt hsum_lt]
    have hadd : i + (j + (2 ^ n - i)) = 2 ^ n + j := by omega
    have hlt_pow : 2 ^ n + j < 2 ^ (n + 1) - 1 := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ', Nat.mul_comm]
      omega
    rw [hadd, pWord_zero_between_two_pow (by omega) hlt_pow]
    symm
    rw [canonTuple_eq_zero_iff]
    rintro ⟨m, hm1, hm2, hjm⟩
    have hmS : m ∈ S := by
      rw [hS_eq, Finset.mem_Ico]
      exact ⟨hm1, by omega⟩
    have him := (Finset.mem_filter.mp hmS).2
    dsimp only at hjm
    omega
  · have hsum_ge : 2 ^ n ≤ j + (2 ^ n - i) := by omega
    have hsub_lt : j + (2 ^ n - i) - 2 ^ n < 2 ^ n := by omega
    rw [Nat.mod_eq_sub_mod hsum_ge, Nat.mod_eq_of_lt hsub_lt]
    have hadd : i + (j + (2 ^ n - i) - 2 ^ n) = j := by omega
    rw [hadd]
    have hiff : pWord j = 1 ↔ ∃ m : ℕ, n + 1 - w ≤ m ∧ m ≤ n ∧ j = 2 ^ m - 1 := by
      constructor
      · intro hp
        obtain ⟨m, hm⟩ := pWord_eq_one_iff_exists_pow.mp hp
        have hm_le : m ≤ n := by
          have : 2 ^ m - 1 < 2 ^ (n + 1) - 1 := by
            have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ', Nat.mul_comm]
            omega
          have hlt : m < n + 1 := two_pow_sub_one_lt_iff.mp this
          omega
        have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        rw [hS_eq, Finset.mem_Ico] at hmS
        exact ⟨m, hmS.1, hm_le, hm⟩
      · rintro ⟨m, _, _, rfl⟩
        exact pWord_eq_one_iff_exists_pow.mpr ⟨m, rfl⟩
    by_cases hp : pWord j = 1
    · rw [hp]
      exact (canonTuple_eq_one_iff.mpr (hiff.mp hp)).symm
    · have hp0 : pWord j = 0 := fin2_eq_zero_of_ne_one hp
      rw [hp0]
      symm
      rw [canonTuple_eq_zero_iff]
      intro hcon
      exact hp (hiff.mpr hcon)

/-- Exact cyclic complexity of `pWord` at `2 ^ n`: `c_p(2 ^ n) = n + 2` for every `n : ℕ`. -/
theorem cyclicComplexity_pWord_two_pow (n : ℕ) :
    InfiniteWord.cyclicComplexity pWord (2 ^ n) = n + 2 := by
  have him : InfiniteWord.cyclicFactorLanguage pWord (2 ^ n) =
      (fun w ↦ Necklace.mk (canonTuple n w)) '' ↑(Finset.range (n + 2)) := by
    ext q
    simp only [InfiniteWord.mem_cyclicFactorLanguage_iff, Set.mem_image, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      rcases lt_or_ge i (2 ^ n) with hi | hi
      · let S := (Finset.range (n + 1)).filter (fun m ↦ i ≤ 2 ^ m - 1)
        have hle : S.card ≤ n + 1 :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
        exact ⟨S.card, by omega, (necklace_lt_two_pow_eq_canonTuple hi).symm⟩
      · have hcnt := count_one_ge_le_one (le_refl (2 ^ n)) hi
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcnt with h0 | h1
        · rw [← InfiniteWord.ofFn_tupleSlice] at h0
          refine ⟨0, by omega, ?_⟩
          rw [canonTuple_zero, eq_zero_of_count_one_eq_zero h0]
        · rw [← InfiniteWord.ofFn_tupleSlice] at h1
          refine ⟨1, by omega, ?_⟩
          have ht : (2 ^ n - 1) < 2 ^ n := by
            have := Nat.two_pow_pos n
            omega
          rw [canonTuple_one, rotate_ofFn_eq_of_count_one_eq_one ⟨2 ^ n - 1, ht⟩ h1]
    · rintro ⟨w, hw, rfl⟩
      rcases Nat.eq_zero_or_pos w with rfl | hwpos
      · refine ⟨2 ^ (n + 1), ?_⟩
        rw [canonTuple_zero]
        congr 1
        funext j
        simp only [InfiniteWord.tupleSlice_apply]
        have hlt : 2 ^ (n + 1) + j.1 < 2 ^ (n + 2) - 1 := by
          have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ', Nat.mul_comm]
          have h2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ', Nat.mul_comm]
          omega
        exact pWord_zero_between_two_pow (by omega) hlt
      · rcases eq_or_lt_of_le (by omega : w ≤ n + 1) with rfl | hwn
        · refine ⟨0, ?_⟩
          have heq := necklace_lt_two_pow_eq_canonTuple (n := n) (i := 0) (Nat.two_pow_pos n)
          have hcard : ((Finset.range (n + 1)).filter (fun m ↦ 0 ≤ 2 ^ m - 1)).card = n + 1 := by
            have hf : (Finset.range (n + 1)).filter (fun m ↦ 0 ≤ 2 ^ m - 1) =
                Finset.range (n + 1) := by
              ext m; simp
            rw [hf, Finset.card_range]
          simpa [hcard] using heq
        · let k := n - w
          have hk_lt : k < n := by omega
          have hi : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by omega) hk_lt
          refine ⟨2 ^ k, ?_⟩
          have heq := necklace_lt_two_pow_eq_canonTuple hi
          have hfilt : (Finset.range (n + 1)).filter (fun m ↦ 2 ^ k ≤ 2 ^ m - 1) =
              Finset.Ico (k + 1) (n + 1) := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            constructor
            · rintro ⟨hm1, hm2⟩
              have hlt : k < m := by
                have h1 : 2 ^ k - 1 < 2 ^ m - 1 := by
                  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
                  omega
                exact two_pow_sub_one_lt_iff.mp h1
              exact ⟨by omega, hm1⟩
            · rintro ⟨hm1, hm2⟩
              have hle : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
              have hsucc : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ', Nat.mul_comm]
              have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              exact ⟨hm2, by omega⟩
          have hcard : ((Finset.range (n + 1)).filter (fun m ↦ 2 ^ k ≤ 2 ^ m - 1)).card = w := by
            rw [hfilt, Nat.card_Ico]; omega
          simpa [hcard] using heq
  have hinj : Set.InjOn (fun w ↦ Necklace.mk (canonTuple n w)) ↑(Finset.range (n + 2)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hw₁ hw₂
    have hw := congrArg necklaceWeight heq
    rw [necklaceWeight_canonTuple (by omega), necklaceWeight_canonTuple (by omega)] at hw
    exact hw
  rw [InfiniteWord.cyclicComplexity_def, him, ← Finset.coe_image, Set.ncard_coe_finset,
    Finset.card_image_of_injOn hinj, Finset.card_range]

/-! ### Logarithmic upper bound `c_p(n) = O(log n)` -/

private lemma necklace_eq_of_no_pow_between {n i i' : ℕ} (hle : i ≤ i')
    (hL : ∀ m : ℕ, ¬(i ≤ 2 ^ m - 1 ∧ 2 ^ m - 1 < i'))
    (hR : ∀ m : ℕ, ¬(i + n ≤ 2 ^ m - 1 ∧ 2 ^ m - 1 < i' + n)) :
    Necklace.mk (InfiniteWord.tupleSlice pWord i n) =
      Necklace.mk (InfiniteWord.tupleSlice pWord i' n) := by
  rcases le_or_gt (i' - i) n with hdiff | hdiff
  · let d := i' - i
    let r := n - d
    have hdr : d + r = n := by omega
    have hid : i + d = i' := by omega
    have hir : i' + r = i + n := by omega
    let x := InfiniteWord.infSlice pWord i d
    let y := InfiniteWord.infSlice pWord i' r
    have hL_eq : InfiniteWord.infSlice pWord i n = x ++ y := by
      conv_lhs => rw [← hdr, InfiniteWord.infSlice_add, hid]
    have hR_eq : InfiniteWord.infSlice pWord i' n = y ++ x := by
      have hx : InfiniteWord.infSlice pWord (i' + r) d = x := by
        rw [hir]
        refine List.ext_getElem (by simp [x]) fun j hj₁ hj₂ ↦ ?_
        have hj : j < d := by simpa [x] using hj₂
        rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
        have hz1 : pWord (i + n + j) = 0 := pWord_eq_zero_of_no_pow hR (by omega) (by omega)
        have hz2 : pWord (i + j) = 0 := pWord_eq_zero_of_no_pow hL (by omega) (by omega)
        rw [hz1, hz2]
      conv_lhs => rw [← hdr, Nat.add_comm d r, InfiniteWord.infSlice_add, hx]
    have hnk : InfiniteWord.necklaceOfList (InfiniteWord.infSlice pWord i n)
        (InfiniteWord.length_infSlice pWord i n) =
        InfiniteWord.necklaceOfList (InfiniteWord.infSlice pWord i' n)
          (InfiniteWord.length_infSlice pWord i' n) :=
      (InfiniteWord.necklaceOfList_eq_iff_exists_append _ _).mpr ⟨x, y, hL_eq, hR_eq⟩
    simpa [InfiniteWord.necklaceOfList_infSlice] using hnk
  · congr 1
    funext j
    simp only [InfiniteWord.tupleSlice_apply]
    have hz1 : pWord (i + j.1) = 0 := pWord_eq_zero_of_no_pow hL (by omega) (by omega)
    have hz2 : pWord (i' + j.1) = 0 := pWord_eq_zero_of_no_pow hR (by omega) (by omega)
    rw [hz1, hz2]

private lemma card_image_le_of_fiber_const {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    [Nonempty γ] (A : Finset α) (f : α → β) (g : α → γ)
    (hconst : ∀ x ∈ A, ∀ y ∈ A, f x = f y → g x = g y) :
    (A.image g).card ≤ (A.image f).card := by
  classical
  let Φ : β → γ := fun b ↦
    if h : ∃ x ∈ A, f x = b then g h.choose else Classical.arbitrary γ
  have hsub : A.image g ⊆ (A.image f).image Φ := by
    intro c hc
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hc
    refine Finset.mem_image.mpr ⟨f x, Finset.mem_image_of_mem f hxA, ?_⟩
    have hex : ∃ y ∈ A, f y = f x := ⟨x, hxA, rfl⟩
    simp only [Φ, hex, ↓reduceDIte]
    exact hconst hex.choose hex.choose_spec.1 x hxA hex.choose_spec.2
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma nat_pow_succ_log_gt (n : ℕ) : n < 2 ^ (Nat.log 2 n + 1) :=
  Nat.lt_pow_succ_log_self (by omega : 1 < 2) n

private lemma two_pow_sub_one_lt_implies_lt_log_add_two {n i : ℕ}
    (hi : i < 2 ^ (Nat.log 2 n + 1)) {m : ℕ} (hm : 2 ^ m - 1 < i + n) :
    m < Nat.log 2 n + 2 := by
  have hM : n < 2 ^ (Nat.log 2 n + 1) := nat_pow_succ_log_gt n
  have hlt_pow : 2 ^ m - 1 < 2 ^ (Nat.log 2 n + 2) - 1 := by
    have hpow : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by
      rw [pow_succ', Nat.mul_comm]
    omega
  exact two_pow_sub_one_lt_iff.mp hlt_pow

/-- Explicit logarithmic upper bound on the cyclic complexity of `pWord`:
`c_p(n) ≤ 2 * Nat.log 2 n + 7` for all `n ≥ 1`. -/
theorem cyclicComplexity_pWord_le (n : ℕ) (hn : 1 ≤ n) :
    InfiniteWord.cyclicComplexity pWord n ≤ 2 * Nat.log 2 n + 7 := by
  classical
  let L := Nat.log 2 n
  let M := 2 ^ (L + 1)
  have hnM : n < M := nat_pow_succ_log_gt n
  let leftCount : ℕ → ℕ := fun i ↦
    ((Finset.range (L + 2)).filter (fun m ↦ 2 ^ m - 1 < i)).card
  let rightCount : ℕ → ℕ := fun i ↦
    ((Finset.range (L + 2)).filter (fun m ↦ 2 ^ m - 1 < i + n)).card
  let score : ℕ → ℕ := fun i ↦ leftCount i + rightCount i
  let g : ℕ → Necklace (Fin 2) n := fun i ↦ Necklace.mk (InfiniteWord.tupleSlice pWord i n)
  let q₀ : Necklace (Fin 2) n := Necklace.mk (fun _ ↦ 0)
  let q₁ : Necklace (Fin 2) n := Necklace.mk (fun j ↦ if j.1 = 0 then 1 else 0)
  have hconst : ∀ i ∈ Finset.range M, ∀ i' ∈ Finset.range M,
      score i = score i' → g i = g i' := by
    suffices hle_case : ∀ i ∈ Finset.range M, ∀ i' ∈ Finset.range M,
        i ≤ i' → score i = score i' → g i = g i' by
      intro i hi i' hi' hsc
      rcases le_total i i' with hle | hle
      · exact hle_case i hi i' hi' hle hsc
      · exact (hle_case i' hi' i hi hle hsc.symm).symm
    intro i _ i' hi' hii' hsc
    rw [Finset.mem_range] at hi'
    have hLmono : leftCount i ≤ leftCount i' := by
      refine Finset.card_le_card fun m hm ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      exact ⟨hm.1, lt_of_lt_of_le hm.2 hii'⟩
    have hRmono : rightCount i ≤ rightCount i' := by
      refine Finset.card_le_card fun m hm ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      exact ⟨hm.1, by omega⟩
    have hLeq : leftCount i = leftCount i' := by dsimp [score] at hsc; omega
    have hReq : rightCount i = rightCount i' := by dsimp [score] at hsc; omega
    have hLf : (Finset.range (L + 2)).filter (fun m ↦ 2 ^ m - 1 < i) =
        (Finset.range (L + 2)).filter (fun m ↦ 2 ^ m - 1 < i') :=
      Finset.eq_of_subset_of_card_le
        (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
          exact ⟨hm.1, lt_of_lt_of_le hm.2 hii'⟩)
        hLeq.ge
    have hRf : (Finset.range (L + 2)).filter (fun m ↦ 2 ^ m - 1 < i + n) =
        (Finset.range (L + 2)).filter (fun m ↦ 2 ^ m - 1 < i' + n) :=
      Finset.eq_of_subset_of_card_le
        (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
          exact ⟨hm.1, by omega⟩)
        hReq.ge
    refine necklace_eq_of_no_pow_between hii' (fun m ⟨hm1, hm2⟩ ↦ ?_) (fun m ⟨hm1, hm2⟩ ↦ ?_)
    · have hm_lt : m < L + 2 :=
        two_pow_sub_one_lt_implies_lt_log_add_two hi' (by omega)
      have hm_mem : m ∈ (Finset.range (L + 2)).filter (fun m ↦ 2 ^ m - 1 < i') :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm2⟩
      rw [← hLf, Finset.mem_filter] at hm_mem
      omega
    · have hm_lt : m < L + 2 :=
        two_pow_sub_one_lt_implies_lt_log_add_two hi' hm2
      have hm_mem : m ∈ (Finset.range (L + 2)).filter (fun m ↦ 2 ^ m - 1 < i' + n) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm2⟩
      rw [← hRf, Finset.mem_filter] at hm_mem
      omega
  let U : Finset (Necklace (Fin 2) n) := (Finset.range M).image g ∪ {q₀, q₁}
  have hsub : InfiniteWord.cyclicFactorLanguage pWord n ⊆ (U : Set (Necklace (Fin 2) n)) := by
    intro q hq
    rw [InfiniteWord.mem_cyclicFactorLanguage_iff] at hq
    obtain ⟨i, rfl⟩ := hq
    rw [Finset.mem_coe, Finset.mem_union]
    rcases lt_or_ge i M with hiM | hiM
    · left
      exact Finset.mem_image_of_mem g (Finset.mem_range.mpr hiM)
    · right
      have hcnt := count_one_ge_le_one hnM.le hiM
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcnt with h0 | h1
      · rw [← InfiniteWord.ofFn_tupleSlice] at h0
        simp [q₀, eq_zero_of_count_one_eq_zero h0]
      · rw [← InfiniteWord.ofFn_tupleSlice] at h1
        simp [q₁, rotate_ofFn_eq_of_count_one_eq_one ⟨0, hn⟩ h1]
  have hsc_sub : (Finset.range M).image score ⊆ Finset.range (2 * L + 5) := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    have hl : leftCount i ≤ L + 2 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hr : rightCount i ≤ L + 2 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    rw [Finset.mem_range]
    dsimp [score]
    omega
  have : Nonempty (Necklace (Fin 2) n) := ⟨q₀⟩
  calc
    InfiniteWord.cyclicComplexity pWord n
        = (InfiniteWord.cyclicFactorLanguage pWord n).ncard := InfiniteWord.cyclicComplexity_def _ _
    _ ≤ (U : Set (Necklace (Fin 2) n)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet U)
    _ = U.card := Set.ncard_coe_finset U
    _ ≤ ((Finset.range M).image g).card + ({q₀, q₁} : Finset (Necklace (Fin 2) n)).card :=
        Finset.card_union_le _ _
    _ ≤ ((Finset.range M).image score).card + 2 :=
        Nat.add_le_add (card_image_le_of_fiber_const _ score g hconst) Finset.card_le_two
    _ ≤ (Finset.range (2 * L + 5)).card + 2 :=
        Nat.add_le_add_right (Finset.card_le_card hsc_sub) 2
    _ = 2 * Nat.log 2 n + 7 := by rw [Finset.card_range]

/-- Asymptotic logarithmic bound: `c_p(n) = O(log n)`. -/
theorem cyclicComplexity_pWord_isBigO :
    (fun n : ℕ ↦ (InfiniteWord.cyclicComplexity pWord n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Asymptotics.IsBigO.of_bound (9 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hc_le : (InfiniteWord.cyclicComplexity pWord n : ℝ) ≤
      2 * (Nat.log 2 n : ℝ) + 7 := by
    exact_mod_cast cyclicComplexity_pWord_le n (by omega)
  have hpow_le : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow_le
  have hlog_n : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hnat_log_le : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog_pow
  have hone_le : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (one_le_div hlog2).mpr hlog_n
  have hbound : (InfiniteWord.cyclicComplexity pWord n : ℝ) ≤
      (9 / Real.log 2) * Real.log (n : ℝ) := by
    calc
      (InfiniteWord.cyclicComplexity pWord n : ℝ)
          ≤ 2 * (Nat.log 2 n : ℝ) + 7 := hc_le
      _ ≤ 2 * (Real.log (n : ℝ) / Real.log 2) + 7 * (Real.log (n : ℝ) / Real.log 2) := by
          linarith
      _ = (9 / Real.log 2) * Real.log (n : ℝ) := by ring
  have hc_nonneg : 0 ≤ (InfiniteWord.cyclicComplexity pWord n : ℝ) := Nat.cast_nonneg _
  have hl_nonneg : 0 ≤ Real.log (n : ℝ) := le_trans hlog2.le hlog_n
  rw [Real.norm_of_nonneg hc_nonneg, Real.norm_of_nonneg hl_nonneg]
  exact hbound

end Papers.arxiv_2301_11473
