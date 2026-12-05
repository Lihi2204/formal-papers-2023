module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: NallappaBhavithran G, Selvakumar R, "Kernel
   Code for DNA Digital Data Storage", arXiv:2304.04470 (v1), https://arxiv.org/abs/2304.04470.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2304_04470.Defs

/-!
# Construction and Decoding of Kernel-Based DNA Codes

Formalizes Section 5 of NallappaBhavithran and Selvakumar (`arXiv:2304.04470v1`), constructing
length-`n` DNA codes over `Σ_DNA = {A, T, G, C}` from binary information blocks of length `l`
(with `l + 1 ≤ n`) via concatenated binary kernel codes, proving left-invertibility of the
decoder, and establishing the code cardinality `2 ^ l`.

## Main declarations

- **Algorithm 1 (`alg:Kernel_sub`)**: `binarySumHom`, `kernelCodeSubset`, `mem_kernelCodeSubset`,
  `mem_kernelCodeSubset_iff`, `kernelCodeSubset_card`, `binarySumHom_ker_three`,
  `kernelCodeSubset_three`.
- **Algorithm 2 (`alg:Kernel_map`)**: `kernelMap`, `kernelMap_zero`, `kernelMap_pad`,
  `kernelMap_msg`, `kernelMap_msg_add`, `kernelMap_last`, `kernelMap_sum`,
  `kernelMap_mem_kernelCodeSubset`, `kernelMap_injective`, `kernelMap_unique_of_succ`,
  `example5_1`.
- **Outer Concatenation (Eq. 3)**: `redundancyBit`, `outerConcatMap`, `outerConcatMap_apply_lt`,
  `outerConcatMap_apply_ge`, `outerConcatMap_injective`, `encodedBinaryWord`,
  `encodedBinaryWord_injective`, `example5_2`.
- **Algorithm 3 (`alg:binarytobp`)**: `bitsToNucleotide`, `binaryToDNA`,
  `binaryToDNA_injective`, `dnaEncode`, `generatedDNACode`, `example5_3`.
- **Algorithm 4 (`alg:decode`)**: `nucleotideToBit`, `nucleotideToBit_bitsToNucleotide`,
  `dnaDecode`, `dnaDecode_dnaEncode`, `dnaEncode_injective`, `generatedDNACode_card`,
  `example_decode`.

## Source correspondence

- `bhavithran_DNA_Paper.tex`:
  - Section 5, Algorithm 1 (lines 168–188): `binarySumHom`, `kernelCodeSubset`,
    `mem_kernelCodeSubset_iff`, `kernelCodeSubset_card`, `binarySumHom_ker_three`,
    `kernelCodeSubset_three`.
  - Section 5, Algorithm 2 & Example 5.1 (lines 189–212): `kernelMap`,
    `kernelMap_mem_kernelCodeSubset`, `kernelMap_injective`, `kernelMap_unique_of_succ`,
    `example5_1`.
  - Section 5, Eq. (3) & Example 5.2 (lines 213–224): `redundancyBit`, `outerConcatMap`,
    `outerConcatMap_injective`, `encodedBinaryWord`, `example5_2`.
  - Section 5, Algorithm 3 & Example 5.3 (lines 225–244): `bitsToNucleotide`, `binaryToDNA`,
    `binaryToDNA_injective`, `dnaEncode`, `generatedDNACode`, `example5_3`.
  - Section 5, Algorithm 4 & decoding example (lines 250–265): `nucleotideToBit`, `dnaDecode`,
    `dnaDecode_dnaEncode`, `dnaEncode_injective`, `generatedDNACode_card`, `example_decode`.

## Equation (3) midpoint convention

In Eq. (3) (line 218), for even `n` and `i = n / 2` (1-indexed), the formula specifies
`h_{n/2}(g) = g_1 + g_{n/2 + 1} + g_{n+1}`. For `g` starting with `g_1 = 1` (0-indexed `g 0 = 1`),
this differs by `1` in `ZMod 2` from `g_{n/2 + 1} + g_{n+1}`, which is what Example 5.2 (line 223,
`01110`), Example 5.3 (line 243, `11101010`), and Figure 1 compute. `redundancyBit` formalizes
Eq. (3) literally; `example5_2` and `example5_3_dnaEncode` record the exact outputs under Eq. (3),
while `example5_2_source_discrepancy` and `example5_3` record the printed strings.
-/

public section

namespace Papers.arxiv_2304_04470

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

/-! ### Algorithm 1: Binary Kernel Code Subset -/

/-- The coordinate-sum homomorphism `μ : (ZMod 2)^{n + 1} →+ ZMod 2`, `g ↦ ∑ i, g i`
(Section 5, Algorithm 1). -/
def binarySumHom (n : ℕ) : (Fin (n + 1) → ZMod 2) →+ ZMod 2 where
  toFun g := ∑ i, g i
  map_zero' := by simp
  map_add' _ _ := Finset.sum_add_distrib

theorem binarySumHom_def (n : ℕ) :
    binarySumHom n =
      { toFun := fun g => ∑ i, g i
        map_zero' := by simp
        map_add' := fun _ _ => Finset.sum_add_distrib } := by
  unfold binarySumHom; rfl

@[simp] theorem binarySumHom_apply (n : ℕ) (g : Fin (n + 1) → ZMod 2) :
    binarySumHom n g = ∑ i, g i := by
  unfold binarySumHom; rfl

/-- The inner binary kernel code subset `S = {g ∈ ker(binarySumHom n) | g 0 = 1}` of codewords
of length `n + 1` beginning with `1` and having even Hamming weight (Section 5, Algorithm 1). -/
def kernelCodeSubset (n : ℕ) : Finset (Fin (n + 1) → ZMod 2) :=
  Finset.univ.filter fun g => g 0 = 1 ∧ ∑ i, g i = 0

theorem kernelCodeSubset_def (n : ℕ) :
    kernelCodeSubset n = Finset.univ.filter fun g => g 0 = 1 ∧ ∑ i, g i = 0 := by
  unfold kernelCodeSubset; rfl

@[simp] theorem mem_kernelCodeSubset {n : ℕ} {g : Fin (n + 1) → ZMod 2} :
    g ∈ kernelCodeSubset n ↔ g 0 = 1 ∧ ∑ i, g i = 0 := by
  simp [kernelCodeSubset_def]

theorem mem_kernelCodeSubset_iff {n : ℕ} {g : Fin (n + 1) → ZMod 2} :
    g ∈ kernelCodeSubset n ↔ g ∈ (binarySumHom n).ker ∧ g 0 = 1 := by
  rw [mem_kernelCodeSubset, AddMonoidHom.mem_ker, binarySumHom_apply]
  exact and_comm

/-- Section 5 example (lines 186–188): for `n = 3`, `ker(μ)` consists of the 8 even-weight
binary words of length 4. -/
theorem binarySumHom_ker_three (g : Fin 4 → ZMod 2) :
    g ∈ (binarySumHom 3).ker ↔
      g ∈ ({![0, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1],
            ![1, 1, 1, 1], ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1]} :
          Finset (Fin 4 → ZMod 2)) := by
  revert g
  decide

/-- Section 5 example (lines 186–188): for `n = 3`, the required subset `S` consists of the
4 even-weight words starting with `1`. -/
theorem kernelCodeSubset_three :
    kernelCodeSubset 3 = {![1, 0, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0], ![1, 1, 1, 1]} := by
  decide

theorem kernelCodeSubset_three_card : (kernelCodeSubset 3).card = 4 := by
  decide

/-! ### Algorithm 2: Encoding Information Words into the Kernel Code Subset -/

/-- The inner encoder `Map : (ZMod 2)^l → (ZMod 2)^{n + 1}` for `l + 1 ≤ n` (Section 5,
Algorithm 2): prepends `1`, left-pads with `n - l - 1` zeros when `l + 1 < n`, places `a` in
positions `n - l, ..., n - 1`, and appends the parity bit `1 + ∑ j, a j` at index `n`. -/
def kernelMap {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  fun i =>
    if h0 : i.1 = 0 then 1
    else if hpad : i.1 < n - l then 0
    else if hmsg : i.1 < n then a ⟨i.1 - (n - l), by omega⟩
    else 1 + ∑ j : Fin l, a j

theorem kernelMap_def {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) :
    kernelMap hl a =
      fun i =>
        if h0 : i.1 = 0 then 1
        else if hpad : i.1 < n - l then 0
        else if hmsg : i.1 < n then a ⟨i.1 - (n - l), by omega⟩
        else 1 + ∑ j : Fin l, a j := by
  unfold kernelMap
  rfl

@[simp] theorem kernelMap_zero {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) :
    kernelMap hl a 0 = 1 := by
  simp [kernelMap_def]

@[simp] theorem kernelMap_pad {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2)
    (i : Fin (n + 1)) (hi1 : 1 ≤ i.1) (hi2 : i.1 < n - l) :
    kernelMap hl a i = 0 := by
  rw [kernelMap_def]
  dsimp only
  split_ifs with h0
  · omega
  · rfl

@[simp] theorem kernelMap_msg {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2)
    (i : Fin (n + 1)) (hi1 : n - l ≤ i.1) (hi2 : i.1 < n) :
    kernelMap hl a i = a ⟨i.1 - (n - l), by omega⟩ := by
  rw [kernelMap_def]
  dsimp only
  split_ifs with h0 hpad
  · omega
  · omega
  · rfl

@[simp] theorem kernelMap_msg_add {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) (j : Fin l) :
    kernelMap hl a ⟨n - l + j.1, by have := j.2; omega⟩ = a j := by
  have hj := j.2
  rw [kernelMap_msg hl a _ (by dsimp; omega) (by dsimp; omega)]
  congr 1
  ext
  dsimp
  omega

@[simp] theorem kernelMap_last {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) :
    kernelMap hl a ⟨n, Nat.lt_succ_self n⟩ = 1 + ∑ j : Fin l, a j := by
  rw [kernelMap_def]
  dsimp only
  split_ifs with h0 hpad hmsg
  · have := hl; omega
  · have := hl; omega
  · omega
  · rfl

/-- Every codeword produced by `kernelMap` has coordinate sum `0` in `ZMod 2`. -/
theorem kernelMap_sum {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) :
    ∑ i : Fin (n + 1), kernelMap hl a i = 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : kernelMap hl a (Fin.last n) = 1 + ∑ j : Fin l, a j := kernelMap_last hl a
  rw [hlast]
  let z0 : Fin n := ⟨0, by omega⟩
  have h0 : z0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ z0
  rw [← Finset.add_sum_erase Finset.univ _ h0]
  have hzero : kernelMap hl a z0.castSucc = 1 := kernelMap_zero hl a
  rw [hzero]
  have hmid : ∑ j : Fin l, a j =
      ∑ i ∈ Finset.univ.erase z0, kernelMap hl a i.castSucc := by
    refine Finset.sum_of_injOn (fun j : Fin l => (⟨n - l + j.1, by have := j.2; omega⟩ : Fin n))
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j _ => Finset.mem_erase.mpr
        ⟨ne_of_apply_ne Fin.val (by dsimp [z0]; omega), Finset.mem_univ _⟩)
      (fun i hi hnot => ?_)
      (fun j _ => (kernelMap_msg_add hl a j).symm)
    have hi0 : i.1 ≠ 0 := by
      have hne : i ≠ z0 := (Finset.mem_erase.mp hi).1
      intro hval
      exact hne (Fin.ext hval)
    have hi_lt := i.2
    have hge : ¬ n - l ≤ i.1 := by
      intro hge
      exact hnot ⟨⟨i.1 - (n - l), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    exact kernelMap_pad hl a i.castSucc (by dsimp; omega) (by dsimp; omega)
  rw [← hmid, add_add_add_comm, zmod2_add_self, zmod2_add_self, add_zero]

/-- Every codeword produced by `kernelMap` belongs to `kernelCodeSubset n`. -/
theorem kernelMap_mem_kernelCodeSubset {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) :
    kernelMap hl a ∈ kernelCodeSubset n :=
  mem_kernelCodeSubset.mpr ⟨kernelMap_zero hl a, kernelMap_sum hl a⟩

/-- `kernelMap` is injective on information sequences of length `l`. -/
theorem kernelMap_injective {l n : ℕ} (hl : l + 1 ≤ n) :
    Function.Injective (kernelMap hl) := by
  intro a₁ a₂ h
  ext j
  have hj := congrFun h ⟨n - l + j.1, by have := j.2; omega⟩
  simpa only [kernelMap_msg_add] using hj

/-- When `l = n - 1`, any element `g ∈ kernelCodeSubset n` is uniquely determined by its
coordinates `g 1, ..., g (n - 1)`. -/
theorem kernelMap_unique_of_succ {n : ℕ} (a : Fin (n - 1) → ZMod 2) (hn : 1 ≤ n)
    {g : Fin (n + 1) → ZMod 2} (hg : g ∈ kernelCodeSubset n)
    (hmsg : ∀ j : Fin (n - 1), g ⟨j.1 + 1, by have := j.2; omega⟩ = a j) :
    g = kernelMap (l := n - 1) (n := n) (by omega) a := by
  rcases mem_kernelCodeSubset.mp hg with ⟨hg0, hgsum⟩
  ext i
  have hi_lt := i.2
  by_cases hi0 : i.1 = 0
  · have : i = 0 := Fin.ext hi0
    rw [this, hg0, kernelMap_zero]
  · by_cases hin : i.1 < n
    · have hgi : g i = a ⟨i.1 - 1, by omega⟩ := by
        have hi_eq : i = ⟨(⟨i.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        conv_lhs => rw [hi_eq]
        exact hmsg ⟨i.1 - 1, by omega⟩
      rw [hgi,
        kernelMap_msg (l := n - 1) (n := n) (by omega) a i (by omega) (by omega)]
      congr 1
      ext
      dsimp
      omega
    · have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq, kernelMap_last]
      rw [Fin.sum_univ_castSucc] at hgsum
      let z0 : Fin n := ⟨0, by omega⟩
      have h0 : z0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ z0
      rw [← Finset.add_sum_erase Finset.univ _ h0,
        show g z0.castSucc = 1 from hg0] at hgsum
      have hmid : ∑ j : Fin (n - 1), a j =
          ∑ k ∈ Finset.univ.erase z0, g k.castSucc := by
        refine Finset.sum_of_injOn
          (fun j : Fin (n - 1) => (⟨j.1 + 1, by have := j.2; omega⟩ : Fin n))
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j _ => Finset.mem_erase.mpr
            ⟨ne_of_apply_ne Fin.val (by dsimp [z0]; omega), Finset.mem_univ _⟩)
          (fun k hk hnot => ?_)
          (fun j _ => (hmsg j).symm)
        have hk0 : k.1 ≠ 0 := by
          have hne : k ≠ z0 := (Finset.mem_erase.mp hk).1
          intro hval
          exact hne (Fin.ext hval)
        have hk_lt := k.2
        exfalso
        exact hnot ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      rw [← hmid] at hgsum
      have hlast_eq : g (Fin.last n) = g ⟨n, Nat.lt_succ_self n⟩ := rfl
      rw [hlast_eq] at hgsum
      have hadd := congrArg ((1 + ∑ j : Fin (n - 1), a j) + ·) hgsum
      rw [← add_assoc, zmod2_add_self, zero_add, add_zero] at hadd
      exact hadd

/-- For `1 ≤ n`, the inner kernel subset `kernelCodeSubset n` has cardinality `2 ^ (n - 1)`
(Section 5, Algorithm 1). -/
theorem kernelCodeSubset_card {n : ℕ} (hn : 1 ≤ n) :
    (kernelCodeSubset n).card = 2 ^ (n - 1) := by
  have hcard : (Finset.univ : Finset (Fin (n - 1) → ZMod 2)).card = (kernelCodeSubset n).card := by
    refine Finset.card_bij
      (fun (a : Fin (n - 1) → ZMod 2) _ => kernelMap (l := n - 1) (n := n) (by omega) a)
      ?_ ?_ ?_
    · intro a _
      exact kernelMap_mem_kernelCodeSubset (l := n - 1) (n := n) (by omega) a
    · intro a₁ _ a₂ _ h
      exact kernelMap_injective (l := n - 1) (n := n) (by omega) h
    · intro g hg
      refine ⟨fun j => g ⟨j.1 + 1, by have := j.2; omega⟩, Finset.mem_univ _, ?_⟩
      exact (kernelMap_unique_of_succ
        (fun j => g ⟨j.1 + 1, by have := j.2; omega⟩) hn hg (fun _ => rfl)).symm
  rw [← hcard, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Example 5.1 (line 211): for `n = 8` and `a = 1100101`, `kernelMap` produces `111001011`. -/
theorem example5_1 :
    kernelMap (by omega : 7 + 1 ≤ 8) ![1, 1, 0, 0, 1, 0, 1] =
      ![1, 1, 1, 0, 0, 1, 0, 1, 1] := by
  ext i
  fin_cases i <;> decide

/-! ### Equation (3): Outer Concatenation Map -/

/-- The `i`-th outer redundancy bit `h_{i + 1}(g)` for `i : Fin (n - 1)` defined in Section 5,
Eq. (3) (lines 215–220). -/
def redundancyBit (n : ℕ) (g : Fin (n + 1) → ZMod 2) (i : Fin (n - 1)) : ZMod 2 :=
  let r := i.1 + 1
  if r ≤ (n - 1) / 2 then g ⟨r, by omega⟩
  else if Even n ∧ r = n / 2 then g 0 + g ⟨r, by omega⟩ + g ⟨n, Nat.lt_succ_self n⟩
  else g 0 + g ⟨r, by omega⟩

theorem redundancyBit_def (n : ℕ) (g : Fin (n + 1) → ZMod 2) (i : Fin (n - 1)) :
    redundancyBit n g i =
      let r := i.1 + 1
      if r ≤ (n - 1) / 2 then g ⟨r, by omega⟩
      else if Even n ∧ r = n / 2 then g 0 + g ⟨r, by omega⟩ + g ⟨n, Nat.lt_succ_self n⟩
      else g 0 + g ⟨r, by omega⟩ := by
  unfold redundancyBit
  rfl

theorem redundancyBit_zero (n : ℕ) (i : Fin (n - 1)) :
    redundancyBit n 0 i = 0 := by
  rw [redundancyBit_def]
  dsimp only
  split_ifs <;> simp

theorem redundancyBit_add (n : ℕ) (g₁ g₂ : Fin (n + 1) → ZMod 2) (i : Fin (n - 1)) :
    redundancyBit n (g₁ + g₂) i = redundancyBit n g₁ i + redundancyBit n g₂ i := by
  rw [redundancyBit_def, redundancyBit_def, redundancyBit_def]
  dsimp only
  split_ifs <;> simp <;> abel

/-- The outer concatenation homomorphism `μ' : (ZMod 2)^{n + 1} →+ (ZMod 2)^{2n}` appending the
`n - 1` redundancy bits of Eq. (3) to `g` (Section 5, lines 213–221). -/
def outerConcatMap (n : ℕ) : (Fin (n + 1) → ZMod 2) →+ (Fin (2 * n) → ZMod 2) where
  toFun g i :=
    if hi : i.1 < n + 1 then g ⟨i.1, hi⟩
    else redundancyBit n g ⟨i.1 - (n + 1), by omega⟩
  map_zero' := by
    ext i
    simp only [Pi.zero_apply]
    split_ifs with hi
    · rfl
    · exact redundancyBit_zero n _
  map_add' g₁ g₂ := by
    ext i
    simp only [Pi.add_apply]
    split_ifs with hi
    · rfl
    · exact redundancyBit_add n g₁ g₂ _

theorem outerConcatMap_def (n : ℕ) (g : Fin (n + 1) → ZMod 2) (i : Fin (2 * n)) :
    outerConcatMap n g i =
      if hi : i.1 < n + 1 then g ⟨i.1, hi⟩
      else redundancyBit n g ⟨i.1 - (n + 1), by omega⟩ := by
  unfold outerConcatMap
  rfl

@[simp] theorem outerConcatMap_apply_lt (n : ℕ) (g : Fin (n + 1) → ZMod 2)
    (i : Fin (2 * n)) (hi : i.1 < n + 1) :
    outerConcatMap n g i = g ⟨i.1, hi⟩ := by
  rw [outerConcatMap_def]
  split_ifs
  rfl

@[simp] theorem outerConcatMap_apply_ge (n : ℕ) (g : Fin (n + 1) → ZMod 2)
    (i : Fin (2 * n)) (hi : n + 1 ≤ i.1) :
    outerConcatMap n g i = redundancyBit n g ⟨i.1 - (n + 1), by omega⟩ := by
  rw [outerConcatMap_def]
  split_ifs with h
  · omega
  · rfl

/-- For `1 ≤ n`, `outerConcatMap n` is injective because the first `n + 1` output coordinates
recover the input word `g`. -/
theorem outerConcatMap_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (outerConcatMap n) := by
  intro g₁ g₂ h
  ext j
  have hj := congrFun h ⟨j.1, by omega⟩
  rw [outerConcatMap_apply_lt n g₁ _ (by dsimp; omega),
    outerConcatMap_apply_lt n g₂ _ (by dsimp; omega)] at hj
  exact hj

/-- The concatenated binary codeword `E_a = μ'(Map(a)) ∈ (ZMod 2)^{2n}` associated to an
information word `a : Fin l → ZMod 2` (Section 5, lines 213–223). -/
def encodedBinaryWord {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) : Fin (2 * n) → ZMod 2 :=
  outerConcatMap n (kernelMap hl a)

theorem encodedBinaryWord_def {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) :
    encodedBinaryWord hl a = outerConcatMap n (kernelMap hl a) := by
  unfold encodedBinaryWord; rfl

@[simp] theorem encodedBinaryWord_apply_lt {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2)
    (i : Fin (2 * n)) (hi : i.1 < n + 1) :
    encodedBinaryWord hl a i = kernelMap hl a ⟨i.1, hi⟩ := by
  rw [encodedBinaryWord_def]
  exact outerConcatMap_apply_lt n _ i hi

@[simp] theorem encodedBinaryWord_apply_ge {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2)
    (i : Fin (2 * n)) (hi : n + 1 ≤ i.1) :
    encodedBinaryWord hl a i = redundancyBit n (kernelMap hl a) ⟨i.1 - (n + 1), by omega⟩ := by
  rw [encodedBinaryWord_def]
  exact outerConcatMap_apply_ge n _ i hi

theorem encodedBinaryWord_injective {l n : ℕ} (hl : l + 1 ≤ n) :
    Function.Injective (encodedBinaryWord hl) :=
  (outerConcatMap_injective (by omega)).comp (kernelMap_injective hl)

/-- Example 5.2 (line 223): under Eq. (3) with `n = 6` and `g = 1011010`, the concatenated
binary word is `101101001010`. -/
theorem example5_2 :
    outerConcatMap 6 ![1, 0, 1, 1, 0, 1, 0] = ![1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0] := by
  ext i; fin_cases i <;> decide

/-- In Example 5.2 (line 223), the printed string `101101001110` differs at index `9` (`i = 3`
in 1-based Eq. (3)) because `g_1 + g_4 + g_7 = 1 + 1 + 0 = 0 ≠ 1`. -/
theorem example5_2_source_discrepancy :
    outerConcatMap 6 ![1, 0, 1, 1, 0, 1, 0] ≠ ![1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0] := by
  decide

/-! ### Algorithm 3: Mapping Binary Concatenated Codewords to DNA Strands -/

/-- The 2-bit to nucleotide mapping `00 ↦ C`, `01 ↦ A`, `10 ↦ T`, `11 ↦ G`
(Section 5, Algorithm 3, line 234). -/
def bitsToNucleotide (b₁ b₂ : ZMod 2) : Nucleotide :=
  match b₁.val, b₂.val with
  | 0, 0 => .C
  | 0, _ => .A
  | _, 0 => .T
  | _, _ => .G

@[simp] theorem bitsToNucleotide_zero_zero : bitsToNucleotide 0 0 = .C := by
  unfold bitsToNucleotide; rfl

@[simp] theorem bitsToNucleotide_zero_one : bitsToNucleotide 0 1 = .A := by
  unfold bitsToNucleotide; rfl

@[simp] theorem bitsToNucleotide_one_zero : bitsToNucleotide 1 0 = .T := by
  unfold bitsToNucleotide; rfl

@[simp] theorem bitsToNucleotide_one_one : bitsToNucleotide 1 1 = .G := by
  unfold bitsToNucleotide; rfl

@[simp] theorem bitsToNucleotide_inj {b₁ b₂ c₁ c₂ : ZMod 2} :
    bitsToNucleotide b₁ b₂ = bitsToNucleotide c₁ c₂ ↔ b₁ = c₁ ∧ b₂ = c₂ := by
  revert b₁ b₂ c₁ c₂; decide

/-- Conversion of a binary word `e ∈ (ZMod 2)^{2n}` to a length-`n` DNA codeword by pairing
`e[i]` with `e[n + i]` for `0 ≤ i < n` (Section 5, Algorithm 3). -/
def binaryToDNA {n : ℕ} (e : Fin (2 * n) → ZMod 2) : DNACodeword n :=
  fun i => bitsToNucleotide (e ⟨i.1, by omega⟩) (e ⟨n + i.1, by omega⟩)

theorem binaryToDNA_def {n : ℕ} (e : Fin (2 * n) → ZMod 2) :
    binaryToDNA e = fun i => bitsToNucleotide (e ⟨i.1, by omega⟩) (e ⟨n + i.1, by omega⟩) := by
  unfold binaryToDNA; rfl

@[simp] theorem binaryToDNA_apply {n : ℕ} (e : Fin (2 * n) → ZMod 2) (i : Fin n) :
    binaryToDNA e i = bitsToNucleotide (e ⟨i.1, by omega⟩) (e ⟨n + i.1, by omega⟩) := by
  unfold binaryToDNA; rfl

theorem binaryToDNA_injective (n : ℕ) : Function.Injective (@binaryToDNA n) := by
  intro e₁ e₂ h
  ext k
  by_cases hk : k.1 < n
  · have hi := congrFun h ⟨k.1, hk⟩
    simp only [binaryToDNA_apply, bitsToNucleotide_inj] at hi
    exact hi.1
  · have hi := congrFun h ⟨k.1 - n, by omega⟩
    simp only [binaryToDNA_apply, bitsToNucleotide_inj] at hi
    have heq : (⟨n + (k.1 - n), by omega⟩ : Fin (2 * n)) = k := Fin.ext (by dsimp; omega)
    simpa only [heq] using hi.2

/-- Full DNA encoder mapping an information block `a : Fin l → ZMod 2` (`l + 1 ≤ n`) to a
length-`n` DNA codeword (Section 5, Algorithms 1–3). -/
def dnaEncode {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) : DNACodeword n :=
  binaryToDNA (encodedBinaryWord hl a)

theorem dnaEncode_def {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) :
    dnaEncode hl a = binaryToDNA (encodedBinaryWord hl a) := by
  unfold dnaEncode; rfl

@[simp] theorem dnaEncode_apply {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) (i : Fin n) :
    dnaEncode hl a i =
      bitsToNucleotide
        (encodedBinaryWord hl a ⟨i.1, by omega⟩)
        (encodedBinaryWord hl a ⟨n + i.1, by omega⟩) := by
  rw [dnaEncode_def, binaryToDNA_apply]

/-- The finite DNA code of length `n` generated from all binary information words of length `l`
(Section 5, line 161). -/
def generatedDNACode {l n : ℕ} (hl : l + 1 ≤ n) : Finset (DNACodeword n) :=
  Finset.univ.image (dnaEncode hl)

theorem generatedDNACode_def {l n : ℕ} (hl : l + 1 ≤ n) :
    generatedDNACode hl = Finset.univ.image (dnaEncode hl) := by
  unfold generatedDNACode; rfl

@[simp] theorem mem_generatedDNACode {l n : ℕ} (hl : l + 1 ≤ n) {y : DNACodeword n} :
    y ∈ generatedDNACode hl ↔ ∃ a : Fin l → ZMod 2, dnaEncode hl a = y := by
  simp [generatedDNACode_def]

/-- Example 5.3 (line 243): `binaryToDNA` maps `1110010111101010` to `GGGCATAT`. -/
theorem example5_3 :
    binaryToDNA ![1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0] =
      ![.G, .G, .G, .C, .A, .T, .A, .T] := by
  decide

/-- Under literal Eq. (3) for `n = 8` and `a = 1100101`, `dnaEncode` yields `GGGCCTAT`. -/
theorem example5_3_dnaEncode :
    dnaEncode (by omega : 7 + 1 ≤ 8) ![1, 1, 0, 0, 1, 0, 1] =
      ![.G, .G, .G, .C, .C, .T, .A, .T] := by
  ext i; fin_cases i <;> decide

/-! ### Algorithm 4: Decoding DNA Codewords to Information Sequences -/

/-- The base-to-bit decoding map `C, A ↦ 0` and `T, G ↦ 1`, projecting onto the first bit of each
2-bit pair (Section 5, Algorithm 4, line 256). -/
def nucleotideToBit : Nucleotide → ZMod 2
  | .C | .A => 0
  | .T | .G => 1

@[simp] theorem nucleotideToBit_C : nucleotideToBit .C = 0 := by unfold nucleotideToBit; rfl
@[simp] theorem nucleotideToBit_A : nucleotideToBit .A = 0 := by unfold nucleotideToBit; rfl
@[simp] theorem nucleotideToBit_T : nucleotideToBit .T = 1 := by unfold nucleotideToBit; rfl
@[simp] theorem nucleotideToBit_G : nucleotideToBit .G = 1 := by unfold nucleotideToBit; rfl

@[simp] theorem nucleotideToBit_bitsToNucleotide (b₁ b₂ : ZMod 2) :
    nucleotideToBit (bitsToNucleotide b₁ b₂) = b₁ := by
  revert b₁ b₂; decide

/-- The decoder mapping a length-`n` DNA codeword back to a length-`l` binary information word
by reading positions `n - l, ..., n - 1` (omitting the leading base at index `0` and any
left-padding bases when `l + 1 < n`) via `nucleotideToBit` (Section 5, Algorithm 4). -/
def dnaDecode {l n : ℕ} (hl : l + 1 ≤ n) (y : DNACodeword n) : Fin l → ZMod 2 :=
  fun j => nucleotideToBit (y ⟨n - l + j.1, by omega⟩)

theorem dnaDecode_def {l n : ℕ} (hl : l + 1 ≤ n) (y : DNACodeword n) :
    dnaDecode hl y = fun j => nucleotideToBit (y ⟨n - l + j.1, by omega⟩) := by
  unfold dnaDecode; rfl

@[simp] theorem dnaDecode_apply {l n : ℕ} (hl : l + 1 ≤ n) (y : DNACodeword n) (j : Fin l) :
    dnaDecode hl y j = nucleotideToBit (y ⟨n - l + j.1, by omega⟩) := by
  unfold dnaDecode; rfl

/-- Correctness of Algorithm 4: `dnaDecode` is a left inverse to `dnaEncode` for every
information word `a : Fin l → ZMod 2` (`l + 1 ≤ n`). -/
theorem dnaDecode_dnaEncode {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) :
    dnaDecode hl (dnaEncode hl a) = a := by
  ext j
  have hj := j.2
  simp only [dnaDecode_apply, dnaEncode_apply, nucleotideToBit_bitsToNucleotide]
  rw [encodedBinaryWord_apply_lt hl a _ (by dsimp; omega)]
  exact kernelMap_msg_add hl a j

/-- `dnaEncode` is injective on `Fin l → ZMod 2` for all `l + 1 ≤ n`. -/
theorem dnaEncode_injective {l n : ℕ} (hl : l + 1 ≤ n) :
    Function.Injective (dnaEncode hl) := by
  intro a₁ a₂ h
  have hd := congrArg (dnaDecode hl) h
  simpa only [dnaDecode_dnaEncode] using hd

/-- The generated DNA code of length `n` from length-`l` information words (`l + 1 ≤ n`) has
cardinality `2 ^ l`. -/
theorem generatedDNACode_card {l n : ℕ} (hl : l + 1 ≤ n) :
    (generatedDNACode hl).card = 2 ^ l := by
  rw [generatedDNACode_def, Finset.card_image_of_injective _ (dnaEncode_injective hl),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Section 5 decoding example (line 265): for `n = 8` and `l = 7`, decoding `GGGCATAT`
recovers `1100101`. -/
theorem example_decode :
    dnaDecode (by omega : 7 + 1 ≤ 8) ![.G, .G, .G, .C, .A, .T, .A, .T] =
      ![1, 1, 0, 0, 1, 0, 1] := by
  decide

end Papers.arxiv_2304_04470
