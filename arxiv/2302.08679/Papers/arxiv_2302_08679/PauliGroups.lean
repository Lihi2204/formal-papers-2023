module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, James K. Freericks, "Efficient
   application of the factorized form of the unitary coupled-cluster ansatz for the variational
   quantum eigensolver algorithm by using linear combination of unitaries", arXiv:2302.08679,
   https://arxiv.org/abs/2302.08679, DOI: https://doi.org/10.3390/sym15071429. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08679.PauliExpansion

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-`n` Pauli Subgroups `G₁, G₂` and `(2n - 1)`-Step Generation (Section 3.3)

This module formalizes Section 3.3 of Luogen Xu and James K. Freericks,
*Efficient application of the factorized form of the unitary coupled-cluster ansatz for the
variational quantum eigensolver algorithm by using linear combination of unitaries*
(`arXiv:2302.08679`, `main.tex`, lines 363–460, 474–477).

## Main definitions

* `Papers.arxiv_2302_08679.xyMaskToPauli`, `izMaskToPauli`: maps Boolean masks on `Fin n` to
  `{X, Y}^n` and `{I, Z}^n` Pauli strings.
* `Papers.arxiv_2302_08679.pauliGroupG1`, `pauliGroupG2`: the two rank-`n` `{X, Y}^n` Pauli
  subgroups of odd and even `Y`-parity (`main.tex:364, 400, 477`).
* `Papers.arxiv_2302_08679.adjacentZDiff`: the `(2n - 1)`-step adjacent-pair XOR map
  `b ↦ (b_{k-1} ^^ b_k)` generating all `2^(2n-1)` even-weight `Z`-masks (`main.tex:452`).
* `Papers.arxiv_2302_08679.doubleG`, `doubleGPrime`, `tripleG`: explicit rank-2 and rank-3 group
  elements matching Eqs. (33)–(48) and Tables 8–11 (`main.tex:365–449`).

## Main results

* `Papers.arxiv_2302_08679.pauliGroupG1_card`, `pauliGroupG2_card`: both `G₁(n)` and `G₂(n)`
  have exact cardinality `2^(n - 1)` for every `n ≥ 1` (`main.tex:477`).
* `Papers.arxiv_2302_08679.pauliGroup_commute_same`, `pauliGroup_anticommute_cross`: elements in
  the same group pairwise commute, and elements from opposite groups pairwise anticommute
  (`main.tex:371, 477`).
* `Papers.arxiv_2302_08679.adjacentZDiff_bijective`: the `2n - 1` adjacent-pair `Z`-steps form a
  bijection from `(Fin (2 * n - 1) → Bool)` onto even-weight `Z`-masks on `Fin (2 * n)`, and
  `adjacentZDiff_occ_parity` / `adjacentZDiff_vir_parity` prove the occupied and virtual `Z`-weight
  parities both equal the single bridge bit `b (n - 1)` (`main.tex:452`).
* `Papers.arxiv_2302_08679.pauliStringMat_iz_mul_xy_head0`: exact Pauli product identity
  `P_IZ(adjacentZDiff b) * P_XY(e₀) = (-1)^((|y|-1)/2) • P_XY(y)` where `y` flips bit `0` of
  `adjacentZDiff b`.
* `Papers.arxiv_2302_08679.doubleGroup_projective_relations`,
  `doubleGroupPrime_eq28_eq30_literal_ne`, `doubleGroupPrime_repaired_relations`: exact rank-2
  identities for Eqs. (33)–(36), disproof of the swapped `G'₂₁`/`G'₂₂` labels in literal
  Eqs. (34) & (36), and sharp repair.
* `Papers.arxiv_2302_08679.tripleGroup_eq11_eq12_literal_false`,
  `tripleGroup_repaired_relations`: disproof of the involution-violating right-hand sides in
  literal Eq. (42) (`main.tex:407`) and Eq. (44) (`main.tex:409`), and
  verification of all 12 repaired rank-3 relations on explicit 3-qubit Pauli strings.
-/

public section

namespace Papers.arxiv_2302_08679

open Matrix
open PaperLib.QuantumInformation (piKronecker piKronecker_apply piKronecker_mul)

/-! ### 1. General rank-`n` Pauli subgroups `G₁(n)` and `G₂(n)` -/

/-- Convert a Boolean `Y`-mask `b : Fin n → Bool` into a Pauli string in `{X, Y}^n`. -/
def xyMaskToPauli {n : ℕ} (b : Fin n → Bool) : Fin n → PauliLetter :=
  fun k ↦ if b k then .Y else .X

/-- Convert a Boolean `Z`-mask `b : Fin n → Bool` into a Pauli string in `{I, Z}^n`. -/
def izMaskToPauli {n : ℕ} (b : Fin n → Bool) : Fin n → PauliLetter :=
  fun k ↦ if b k then .Z else .I

/-- Odd-`Y`-weight `{X, Y}^n` subgroup `G₁(n)` (`main.tex:364, 400, 477`). -/
def pauliGroupG1 (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun b : Fin n → Bool ↦ Odd (boolWeight b)

/-- Even-`Y`-weight `{X, Y}^n` subgroup `G₂(n)` (`main.tex:364, 400, 477`). -/
def pauliGroupG2 (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun b : Fin n → Bool ↦ Even (boolWeight b)

private theorem boolWeight_update_not {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    Odd (boolWeight (Function.update b i (!b i))) ↔ Even (boolWeight b) := by
  have hsplit (f : Fin m → Bool) :
      boolWeight f = (if f i = true then 1 else 0) +
        (Finset.univ.erase i |>.filter fun j ↦ f j = true).card := by
    rw [boolWeight_eq, Finset.card_filter, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Finset.card_filter]
  have herase : ((Finset.univ.erase i).filter fun j ↦ Function.update b i (!b i) j = true) =
      (Finset.univ.erase i).filter fun j ↦ b j = true := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hne, hu⟩, h⟩
      rw [Function.update_of_ne hne] at h; exact ⟨⟨hne, hu⟩, h⟩
    · rintro ⟨⟨hne, hu⟩, h⟩
      rw [Function.update_of_ne hne]; exact ⟨⟨hne, hu⟩, h⟩
  rw [hsplit (Function.update b i (!b i)), hsplit b, Function.update_self, herase]
  cases b i
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, zero_add]
    rw [add_comm, Nat.odd_add_one, Nat.not_odd_iff_even]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [add_comm 1, Nat.even_add_one, Nat.not_even_iff_odd]

/-- **Cardinality of `G₁(n)` and `G₂(n)`** (`main.tex:477`): for every `n ≥ 1`, both `G₁(n)` and
`G₂(n)` contain exactly `2^(n - 1)` Pauli strings. -/
theorem pauliGroupG1_card {n : ℕ} (hn : 1 ≤ n) : (pauliGroupG1 n).card = 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hbij : (pauliGroupG1 n).card = (pauliGroupG2 n).card := by
    refine Finset.card_bij (fun b _ => Function.update b i₀ (!b i₀)) ?_ ?_ ?_
    · intro b hb
      simp only [pauliGroupG1, pauliGroupG2, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hiff := boolWeight_update_not (Function.update b i₀ (!b i₀)) i₀
      have hinv : Function.update (Function.update b i₀ (!b i₀)) i₀
          (!(Function.update b i₀ (!b i₀) i₀)) = b := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj]
      rw [hinv] at hiff
      exact hiff.mp hb
    · intro b₁ _ b₂ _ heq
      funext j
      by_cases hj : j = i₀
      · subst hj
        have h := congrFun heq i₀
        simp only [Function.update_self] at h
        cases hb1 : b₁ i₀ <;> cases hb2 : b₂ i₀ <;> simp_all
      · have h := congrFun heq j
        rwa [Function.update_of_ne hj, Function.update_of_ne hj] at h
    · intro b hb
      simp only [pauliGroupG1, pauliGroupG2, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      refine ⟨Function.update b i₀ (!b i₀), (boolWeight_update_not b i₀).mpr hb, ?_⟩
      funext j
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj]
  have hsum : (pauliGroupG1 n).card + (pauliGroupG2 n).card = 2 ^ n := by
    have hpart : (pauliGroupG1 n).card + (Finset.univ.filter fun b : Fin n → Bool ↦
        ¬Odd (boolWeight b)).card = Fintype.card (Fin n → Bool) :=
      Finset.card_filter_add_card_filter_not (fun b : Fin n → Bool ↦ Odd (boolWeight b))
    have hnot : (Finset.univ.filter fun b : Fin n → Bool ↦ ¬Odd (boolWeight b)) =
        pauliGroupG2 n := by
      ext b; simp [pauliGroupG2, Nat.not_odd_iff_even]
    rw [hnot, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hpart
    exact hpart
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  omega

/-- **Cardinality of `G₂(n)`** (`main.tex:477`): `|G₂(n)| = 2^(n - 1)` for every `n ≥ 1`. -/
theorem pauliGroupG2_card {n : ℕ} (hn : 1 ≤ n) : (pauliGroupG2 n).card = 2 ^ (n - 1) := by
  have h1 := pauliGroupG1_card hn
  have hpart : (pauliGroupG1 n).card + (Finset.univ.filter fun b : Fin n → Bool ↦
      ¬Odd (boolWeight b)).card = Fintype.card (Fin n → Bool) :=
    Finset.card_filter_add_card_filter_not (fun b : Fin n → Bool ↦ Odd (boolWeight b))
  have hnot : (Finset.univ.filter fun b : Fin n → Bool ↦ ¬Odd (boolWeight b)) =
      pauliGroupG2 n := by
    ext b; simp [pauliGroupG2, Nat.not_odd_iff_even]
  rw [hnot, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, h1] at hpart
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  omega

private theorem xy_mul_comm_sign {n : ℕ} (a b : Fin n → Bool) :
    pauliStringMat (xyMaskToPauli a) * pauliStringMat (xyMaskToPauli b) =
      ((-1 : ℂ) ^ (Finset.univ.filter fun k : Fin n ↦ a k ≠ b k).card) •
        (pauliStringMat (xyMaskToPauli b) * pauliStringMat (xyMaskToPauli a)) := by
  simp only [pauliStringMat_eq_piKronecker, piKronecker_mul]
  ext y x
  simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul]
  have hsite (k : Fin n) :
      (pauliLetterMat (xyMaskToPauli a k) * pauliLetterMat (xyMaskToPauli b k)) (y k) (x k) =
        (if a k ≠ b k then (-1 : ℂ) else 1) *
        (pauliLetterMat (xyMaskToPauli b k) * pauliLetterMat (xyMaskToPauli a k)) (y k) (x k) := by
    cases ha : a k <;> cases hb : b k
    · simp [xyMaskToPauli, ha, hb]
    · simp only [xyMaskToPauli, ha, hb, Bool.false_eq_true, ↓reduceIte, pauliLetterMat_X,
        pauliLetterMat_Y, ne_eq, not_false_eq_true, pauliX_mul_pauliY_eq, pauliY_mul_pauliX_eq,
        Matrix.smul_apply, smul_eq_mul]
      ring
    · simp only [xyMaskToPauli, ha, hb, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        pauliLetterMat_X, pauliLetterMat_Y, ne_eq, not_false_eq_true, pauliX_mul_pauliY_eq,
        pauliY_mul_pauliX_eq, Matrix.smul_apply, smul_eq_mul]
      ring
    · simp [xyMaskToPauli, ha, hb]
  rw [Finset.prod_congr rfl fun k _ => hsite k, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter, Finset.prod_const]

private theorem xor_card_parity {n : ℕ} (a b : Fin n → Bool) :
    Even (Finset.univ.filter fun k : Fin n ↦ a k ≠ b k).card ↔
      (Odd (boolWeight a) ↔ Odd (boolWeight b)) := by
  have hcard : (Finset.univ.filter fun k : Fin n ↦ a k ≠ b k).card +
      2 * (Finset.univ.filter fun k : Fin n ↦ a k = true ∧ b k = true).card =
      boolWeight a + boolWeight b := by
    rw [boolWeight_eq, boolWeight_eq]
    simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases a k <;> cases b k <;> simp
  have hpar : Even ((Finset.univ.filter fun k : Fin n ↦ a k ≠ b k).card) ↔
      Even (boolWeight a + boolWeight b) := by
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m + (Finset.univ.filter fun k : Fin n ↦ a k = true ∧ b k = true).card, ?_⟩
      omega
    · rintro ⟨m, hm⟩
      refine ⟨m - (Finset.univ.filter fun k : Fin n ↦ a k = true ∧ b k = true).card, ?_⟩
      omega
  rw [hpar, Nat.even_add]
  simp only [← Nat.not_odd_iff_even]
  tauto

/-- **Intra-group commutativity of `G₁(n)` and `G₂(n)`** (`main.tex:371, 477`): any two elements in
the same parity subgroup commute. -/
theorem pauliGroup_commute_same {n : ℕ} {a b : Fin n → Bool}
    (hsame : (a ∈ pauliGroupG1 n ∧ b ∈ pauliGroupG1 n) ∨
      (a ∈ pauliGroupG2 n ∧ b ∈ pauliGroupG2 n)) :
    pauliStringMat (xyMaskToPauli a) * pauliStringMat (xyMaskToPauli b) =
      pauliStringMat (xyMaskToPauli b) * pauliStringMat (xyMaskToPauli a) := by
  rw [xy_mul_comm_sign]
  have hev : Even (Finset.univ.filter fun k : Fin n ↦ a k ≠ b k).card := by
    rw [xor_card_parity]
    rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [pauliGroupG1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact ⟨fun _ => hb, fun _ => ha⟩
    · simp only [pauliGroupG2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hna := Nat.not_odd_iff_even.mpr ha
      have hnb := Nat.not_odd_iff_even.mpr hb
      exact ⟨fun h => absurd h hna, fun h => absurd h hnb⟩
  rw [hev.neg_one_pow, one_smul]

/-- **Inter-group anticommutativity between `G₁(n)` and `G₂(n)`** (`main.tex:371, 477`): every
element of `G₁(n)` anticommutes with every element of `G₂(n)`. -/
theorem pauliGroup_anticommute_cross {n : ℕ} {a b : Fin n → Bool}
    (ha : a ∈ pauliGroupG1 n) (hb : b ∈ pauliGroupG2 n) :
    pauliStringMat (xyMaskToPauli a) * pauliStringMat (xyMaskToPauli b) =
      -(pauliStringMat (xyMaskToPauli b) * pauliStringMat (xyMaskToPauli a)) := by
  rw [xy_mul_comm_sign]
  have hodd : Odd (Finset.univ.filter fun k : Fin n ↦ a k ≠ b k).card := by
    rw [← Nat.not_even_iff_odd, xor_card_parity]
    simp only [pauliGroupG1, pauliGroupG2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    intro hiff
    exact (Nat.not_odd_iff_even.mpr hb) (hiff.mp ha)
  rw [hodd.neg_one_pow, neg_one_smul]

/-! ### 2. General `(2n - 1)`-step adjacent-pair `Z`-generation (`main.tex:452`) -/

/-- The `(2n - 1)`-step adjacent-pair XOR map sending transition bits `b : Fin (2 * n - 1) → Bool`
to the accumulated `Z`-exponent mask `c_k = b_{k-1} ^^ b_k` on `Fin (2 * n)` (with boundary bits
`b_{-1} = b_{2n-1} = false`). -/
def adjacentZDiff {n : ℕ} (b : Fin (2 * n - 1) → Bool) : Fin (2 * n) → Bool :=
  fun k ↦
    (if h1 : 0 < k.val then b ⟨k.val - 1, by omega⟩ else false) ^^
    (if h2 : k.val < 2 * n - 1 then b ⟨k.val, h2⟩ else false)

/-- Pointwise XOR evaluation of `adjacentZDiff`. -/
theorem adjacentZDiff_apply {n : ℕ} (b : Fin (2 * n - 1) → Bool) (k : Fin (2 * n)) :
    adjacentZDiff b k =
      ((if h1 : 0 < k.val then b ⟨k.val - 1, by omega⟩ else false) ^^
       (if h2 : k.val < 2 * n - 1 then b ⟨k.val, h2⟩ else false)) := by rfl

/-- `adjacentZDiff` maps the all-false transition vector to the all-false `Z`-mask. -/
theorem adjacentZDiff_zero {n : ℕ} :
    adjacentZDiff (n := n) (fun _ ↦ false) = fun _ ↦ false := by
  funext k; simp [adjacentZDiff]

/-- Prefix-XOR inverse of `adjacentZDiff`: recovers `b_m = XOR_{k ≤ m} c_k` for `m < 2n - 1`. -/
def prefixXor {n : ℕ} (c : Fin (2 * n) → Bool) : Fin (2 * n - 1) → Bool :=
  fun m ↦ decide (Odd (Finset.univ.filter fun k : Fin (2 * n) ↦ k.val ≤ m.val ∧ c k = true).card)

private theorem prefix_parity_adjacentZDiff {n : ℕ} (b : Fin (2 * n - 1) → Bool) :
    ∀ (t : ℕ) (ht : t ≤ 2 * n),
      Odd (Finset.univ.filter fun k : Fin (2 * n) ↦
        k.val < t ∧ adjacentZDiff b k = true).card ↔
        (if h : 0 < t ∧ t < 2 * n then b ⟨t - 1, by omega⟩ = true else False) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have hsplit : (Finset.univ.filter fun k : Fin (2 * n) ↦
        k.val < t + 1 ∧ adjacentZDiff b k = true).card =
        (Finset.univ.filter fun k : Fin (2 * n) ↦ k.val < t ∧ adjacentZDiff b k = true).card +
        (if adjacentZDiff b ⟨t, by omega⟩ = true then 1 else 0) := by
      let S₁ := Finset.univ.filter fun k : Fin (2 * n) ↦ k.val < t ∧ adjacentZDiff b k = true
      let S₂ := Finset.univ.filter fun k : Fin (2 * n) ↦ k.val < t + 1 ∧ adjacentZDiff b k = true
      by_cases hct : adjacentZDiff b ⟨t, by omega⟩ = true
      · rw [ite_eq_left hct]
        have heq : S₂ = insert ⟨t, by omega⟩ S₁ := by
          ext k; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ⟨hk1, hk2⟩
            by_cases hkt : k.val = t
            · left; exact Fin.ext hkt
            · right; exact ⟨by omega, hk2⟩
          · rintro (rfl | ⟨hk1, hk2⟩)
            · exact ⟨by simp, hct⟩
            · exact ⟨by omega, hk2⟩
        have hnm : (⟨t, by omega⟩ : Fin (2 * n)) ∉ S₁ := by simp [S₁]
        change S₂.card = S₁.card + 1
        rw [heq, Finset.card_insert_of_notMem hnm]
      · rw [ite_eq_right hct, add_zero]
        congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hk1, hk2⟩
          refine ⟨?_, hk2⟩
          by_contra hge
          have hkt : k = ⟨t, by omega⟩ := Fin.ext (by simp; omega)
          rw [hkt] at hk2; exact hct hk2
        · intro ⟨hk1, hk2⟩; exact ⟨by omega, hk2⟩
    rw [hsplit]
    have hprev := ih (by omega)
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty, zero_add]
      have hlt : 0 < 2 * n - 1 := by omega
      have hadj : adjacentZDiff b ⟨0, by omega⟩ = b ⟨0, hlt⟩ := by
        simp [adjacentZDiff, hlt]
      rw [hadj]
      have hcond : 0 < 1 ∧ 1 < 2 * n := by omega
      rw [dite_eq_left hcond]
      cases hb : b ⟨0, hlt⟩ <;> simp
    · have hprev_cond : 0 < t ∧ t < 2 * n := by omega
      rw [dite_eq_left hprev_cond] at hprev
      by_cases hlast : t + 1 < 2 * n
      · have hcond : 0 < t + 1 ∧ t + 1 < 2 * n := by omega
        rw [dite_eq_left hcond]
        have ht_lt : t < 2 * n - 1 := by omega
        have hadj : adjacentZDiff b ⟨t, by omega⟩ =
            (b ⟨t - 1, by omega⟩ ^^ b ⟨t, ht_lt⟩) := by
          simp [adjacentZDiff, Nat.pos_of_ne_zero ht0, ht_lt]
        rw [hadj]
        cases hb1 : b ⟨t - 1, by omega⟩ <;> cases hb2 : b ⟨t, ht_lt⟩
        · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, add_zero, hprev, hb1]
          exact ⟨False.elim, fun h => Bool.false_ne_true (hb2.symm.trans h)⟩
        · simp only [Bool.xor_true, Bool.not_false, ↓reduceIte, Nat.odd_add_one, hprev, hb1]
          exact ⟨fun _ => hb2, fun _ => Bool.false_ne_true⟩
        · simp only [Bool.xor_false, ↓reduceIte, Nat.odd_add_one, hprev, hb1]
          exact ⟨fun h => False.elim (h trivial), fun h _ => Bool.false_ne_true (hb2.symm.trans h)⟩
        · simp only [Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero,
            hprev, hb1]
          exact ⟨fun _ => hb2, fun _ => trivial⟩
      · have hcond : ¬(0 < t + 1 ∧ t + 1 < 2 * n) := by omega
        rw [dite_eq_right hcond]
        have hnotlt : ¬(t < 2 * n - 1) := by omega
        have hadj : adjacentZDiff b ⟨t, by omega⟩ = b ⟨t - 1, by omega⟩ := by
          simp [adjacentZDiff, Nat.pos_of_ne_zero ht0, hnotlt]
        rw [hadj]
        cases hb1 : b ⟨t - 1, by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hprev, hb1]
        · simp only [↓reduceIte, Nat.odd_add_one, hprev, hb1, not_true_eq_false]

/-- Every `adjacentZDiff b` has even Hamming weight (total `Z`-count is even). -/
theorem adjacentZDiff_even {n : ℕ} (b : Fin (2 * n - 1) → Bool) :
    Even (boolWeight (adjacentZDiff b)) := by
  have h := prefix_parity_adjacentZDiff b (2 * n) le_rfl
  have hcond : ¬(0 < 2 * n ∧ 2 * n < 2 * n) := by omega
  rw [dite_eq_right hcond] at h
  have hfilt : (Finset.univ.filter fun k : Fin (2 * n) ↦
      k.val < 2 * n ∧ adjacentZDiff b k = true) =
      Finset.univ.filter fun k : Fin (2 * n) ↦ adjacentZDiff b k = true := by
    ext k; simp
  rw [hfilt, ← boolWeight_eq] at h
  exact Nat.not_odd_iff_even.mp (fun ho => h.mp ho)

/-- **Bridge-qubit parity theorem (occupied half)**: the Hamming weight of `adjacentZDiff b` on
the `n` occupied orbitals `0, …, n - 1` has parity equal to the single bridge bit `b (n - 1)`. -/
theorem adjacentZDiff_occ_parity {n : ℕ} (hn : 1 ≤ n) (b : Fin (2 * n - 1) → Bool) :
    Odd (boolWeight (fun r : Fin n ↦ adjacentZDiff b ⟨r.val, by omega⟩)) ↔
      b ⟨n - 1, by omega⟩ = true := by
  have h := prefix_parity_adjacentZDiff b n (by omega)
  have hcond : 0 < n ∧ n < 2 * n := by omega
  rw [dite_eq_left hcond] at h
  have hcard : boolWeight (fun r : Fin n ↦ adjacentZDiff b ⟨r.val, by omega⟩) =
      (Finset.univ.filter fun k : Fin (2 * n) ↦ k.val < n ∧ adjacentZDiff b k = true).card := by
    rw [boolWeight_eq]
    refine Finset.card_bij (fun r _ => ⟨r.val, by omega⟩) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨r.isLt, hr⟩
    · intro r₁ _ r₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.val, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, Fin.ext rfl⟩
  rw [hcard]
  exact h

/-- **Bridge-qubit parity theorem (virtual half)**: the Hamming weight of `adjacentZDiff b` on
the `n` virtual orbitals `n, …, 2n - 1` ALSO has parity equal to `b (n - 1)`. -/
theorem adjacentZDiff_vir_parity {n : ℕ} (hn : 1 ≤ n) (b : Fin (2 * n - 1) → Bool) :
    Odd (boolWeight (fun r : Fin n ↦ adjacentZDiff b ⟨n + r.val, by omega⟩)) ↔
      b ⟨n - 1, by omega⟩ = true := by
  have hev := adjacentZDiff_even b
  have hocc := adjacentZDiff_occ_parity hn b
  have hsplit : boolWeight (adjacentZDiff b) =
      boolWeight (fun r : Fin n ↦ adjacentZDiff b ⟨r.val, by omega⟩) +
      boolWeight (fun r : Fin n ↦ adjacentZDiff b ⟨n + r.val, by omega⟩) := by
    classical
    let e : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
      { toFun := fun t ↦ if h : t.val < n then Sum.inl ⟨t.val, h⟩
          else Sum.inr ⟨t.val - n, by omega⟩
        invFun := fun s ↦ match s with
          | Sum.inl r => ⟨r.val, by omega⟩
          | Sum.inr r => ⟨n + r.val, by omega⟩
        left_inv := fun t => by
          by_cases h : t.val < n
          · simp [h]
          · simp only [h, ↓reduceDIte]; ext; simp; omega
        right_inv := fun s => by
          cases s with
          | inl r => simp [r.isLt]
          | inr r => simp [show ¬(n + r.val < n) by omega] }
    have hcard : boolWeight (adjacentZDiff b) =
        (Finset.univ.filter fun s : Fin n ⊕ Fin n ↦ adjacentZDiff b (e.symm s) = true).card := by
      rw [boolWeight_eq]
      refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_filter] at ht ⊢; exact ⟨Finset.mem_univ _, by simpa using ht.2⟩
      · intro t₁ _ t₂ _ h; exact e.injective h
      · intro s hs; rw [Finset.mem_filter] at hs
        exact ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩, e.apply_symm_apply s⟩
    rw [hcard]
    have hsum : (Finset.univ.filter fun s : Fin n ⊕ Fin n ↦ adjacentZDiff b (e.symm s) = true) =
        (Finset.univ.filter fun r : Fin n ↦ adjacentZDiff b ⟨r.val, by omega⟩ = true).map
          ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.filter fun r : Fin n ↦ adjacentZDiff b ⟨n + r.val, by omega⟩ = true).map
          ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext s; cases s with | inl r => simp [e] | inr r => simp [e]
    rw [hsum, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    · simp only [boolWeight_eq]
    · rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hs1 hs2
      obtain ⟨_, _, rfl⟩ := hs1; obtain ⟨_, _, h⟩ := hs2; exact Sum.inr_ne_inl h
  rw [hsplit, Nat.even_add] at hev
  simp only [← Nat.not_odd_iff_even] at hev
  tauto

/-- **Bijectivity of the `(2n - 1)`-step adjacent-pair generation** (`main.tex:452`):
`adjacentZDiff` is a bijection from `(Fin (2 * n - 1) → Bool)` onto
`{c : Fin (2 * n) → Bool | Even (boolWeight c)}`, with explicit inverse `prefixXor`. -/
theorem adjacentZDiff_bijective {n : ℕ} (hn : 1 ≤ n) :
    (∀ b : Fin (2 * n - 1) → Bool, prefixXor (adjacentZDiff b) = b) ∧
    (∀ c : Fin (2 * n) → Bool, Even (boolWeight c) → adjacentZDiff (prefixXor c) = c) := by
  have hleft : ∀ b : Fin (2 * n - 1) → Bool, prefixXor (adjacentZDiff b) = b := by
    intro b; funext m
    rw [prefixXor]
    have h := prefix_parity_adjacentZDiff b (m.val + 1) (by omega)
    have hcond : 0 < m.val + 1 ∧ m.val + 1 < 2 * n := by omega
    rw [dite_eq_left hcond] at h
    have hfilt : (Finset.univ.filter fun k : Fin (2 * n) ↦
        k.val ≤ m.val ∧ adjacentZDiff b k = true) =
        Finset.univ.filter fun k : Fin (2 * n) ↦
          k.val < m.val + 1 ∧ adjacentZDiff b k = true := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    rw [hfilt]
    cases hb : b m
    · rw [decide_eq_false_iff_not, h]
      simp [hb]
    · rw [decide_eq_true_iff, h]
      simp [hb]
  refine ⟨hleft, ?_⟩
  -- Injectivity on two finite sets of equal cardinality `2^(2n-1)` implies surjectivity!
  intro c hc
  have hinj : Function.Injective (adjacentZDiff (n := n)) :=
    Function.LeftInverse.injective hleft
  let E : Finset (Fin (2 * n) → Bool) :=
    Finset.univ.filter fun z : Fin (2 * n) → Bool ↦ Even (boolWeight z)
  have hsub : Finset.univ.image (adjacentZDiff (n := n)) ⊆ E := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨b, _, rfl⟩ := hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adjacentZDiff_even b⟩
  have hcard_eq : (Finset.univ.image (adjacentZDiff (n := n))).card = E.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    exact (pauliGroupG2_card (n := 2 * n) (by omega)).symm
  have heq_set : Finset.univ.image (adjacentZDiff (n := n)) = E :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  have hmem : c ∈ Finset.univ.image (adjacentZDiff (n := n)) := by
    rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  rw [Finset.mem_image] at hmem
  obtain ⟨b, _, rfl⟩ := hmem
  rw [hleft b]

/-! ### 3. Rank-2 doubles groups (Eqs. 33–36, Tables 8–9) and rank-3 triples groups (Eqs. 37–48) -/

/-- Explicit 2-qubit Pauli matrices for `G₁ = {YX, XY}` and `G₂ = {XX, YY}` (`main.tex:371`). -/
noncomputable def doubleG (p r : Fin 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  match p.val, r.val with
  | 0, 0 => pauliStringMat ![.Y, .X]
  | 0, 1 => pauliStringMat ![.X, .Y]
  | 1, 0 => pauliStringMat ![.X, .X]
  | _, _ => pauliStringMat ![.Y, .Y]

/-- Explicit 2-qubit Pauli matrices for `G'₁ = {IZ, ZI}` and `G'₂ = {II, ZZ}` (`main.tex:371`). -/
noncomputable def doubleGPrime (p r : Fin 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  match p.val, r.val with
  | 0, 0 => pauliStringMat ![.I, .Z]
  | 0, 1 => pauliStringMat ![.Z, .I]
  | 1, 0 => pauliStringMat ![.I, .I]
  | _, _ => pauliStringMat ![.Z, .Z]

private theorem twoQubit_pauli_mul (a₁ a₂ b₁ b₂ : PauliLetter) :
    pauliStringMat ![a₁, a₂] * pauliStringMat ![b₁, b₂] =
      piKronecker ![pauliLetterMat a₁ * pauliLetterMat b₁,
        pauliLetterMat a₂ * pauliLetterMat b₂] := by
  rw [pauliStringMat_eq_piKronecker, pauliStringMat_eq_piKronecker, piKronecker_mul]
  congr 1; funext k; fin_cases k <;> rfl

/-- **Rank-2 group relations Eqs. (33)–(36) for `G`** (`main.tex:365–370`): hold exactly up to the
`±1, ±i` single-qubit Pauli phases. -/
theorem doubleGroup_projective_relations :
    let ZZ := pauliStringMat ![.Z, .Z]
    let IZ := pauliStringMat ![.I, .Z]
    let ZI := pauliStringMat ![.Z, .I]
    doubleG 0 0 * ZZ = doubleG 0 1 ∧
    doubleG 0 1 * ZZ = doubleG 0 0 ∧
    doubleG 0 0 * IZ = (-Complex.I) • doubleG 1 1 ∧
    doubleG 0 0 * ZI = Complex.I • doubleG 1 0 ∧
    doubleG 1 0 * ZZ = (-1 : ℂ) • doubleG 1 1 ∧
    doubleG 1 1 * ZZ = (-1 : ℂ) • doubleG 1 0 ∧
    doubleG 1 0 * IZ = (-Complex.I) • doubleG 0 1 ∧
    doubleG 1 0 * ZI = (-Complex.I) • doubleG 0 0 := by
  intro ZZ IZ ZI
  have hstep : ∀ (a₁ a₂ b₁ b₂ c₁ c₂ : PauliLetter) (s : ℂ),
      (∀ (y x : Fin 2 → Bool),
        (pauliLetterMat a₁ * pauliLetterMat b₁) (y 0) (x 0) *
        (pauliLetterMat a₂ * pauliLetterMat b₂) (y 1) (x 1) =
        s * (pauliLetterMat c₁ (y 0) (x 0) * pauliLetterMat c₂ (y 1) (x 1))) →
      pauliStringMat ![a₁, a₂] * pauliStringMat ![b₁, b₂] = s • pauliStringMat ![c₁, c₂] := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ s h
    rw [twoQubit_pauli_mul, pauliStringMat_eq_piKronecker]
    ext y x
    simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact h y x
  have hstep1 : ∀ (a₁ a₂ b₁ b₂ c₁ c₂ : PauliLetter),
      (∀ (y x : Fin 2 → Bool),
        (pauliLetterMat a₁ * pauliLetterMat b₁) (y 0) (x 0) *
        (pauliLetterMat a₂ * pauliLetterMat b₂) (y 1) (x 1) =
        pauliLetterMat c₁ (y 0) (x 0) * pauliLetterMat c₂ (y 1) (x 1)) →
      pauliStringMat ![a₁, a₂] * pauliStringMat ![b₁, b₂] = pauliStringMat ![c₁, c₂] := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ h
    have h' := hstep a₁ a₂ b₁ b₂ c₁ c₂ 1 (fun y x => by rw [one_mul]; exact h y x)
    rwa [one_smul] at h'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [doubleG, ZZ, IZ, ZI]
    first | apply hstep | apply hstep1
    intro y x
    simp only [pauliLetterMat_I, pauliLetterMat_X, pauliLetterMat_Y, pauliLetterMat_Z,
      pauliX_mul_pauliZ_eq, pauliY_mul_pauliZ_eq, mul_one, Matrix.smul_apply, smul_eq_mul]
    first | (ring; done) | (ring_nf; rw [Complex.I_sq]; ring)

/-- **Counterexample to literal `G'` index labels in Eqs. (34) & (36)** (`main.tex:367, 369, 371`):
with `G'₁₁ = IZ`, `G'₂₁ = II`, `G'₂₂ = ZZ`, we have `G'₁₁ · (I ⊗ Z) = II = G'₂₁ ≠ G'₂₂` and
`G'₁₁ · (Z ⊗ I) = ZZ = G'₂₂ ≠ G'₂₁` (and likewise in Eq. (36), `G'₂₁ · (I ⊗ Z) = G'₁₁ ≠ G'₁₂`). -/
theorem doubleGroupPrime_eq28_eq30_literal_ne :
    let IZ := pauliStringMat ![.I, .Z]
    let ZI := pauliStringMat ![.Z, .I]
    doubleGPrime 0 0 * IZ = doubleGPrime 1 0 ∧
    doubleGPrime 0 0 * IZ ≠ doubleGPrime 1 1 ∧
    doubleGPrime 0 0 * ZI = doubleGPrime 1 1 ∧
    doubleGPrime 1 0 * IZ = doubleGPrime 0 0 ∧
    doubleGPrime 1 0 * IZ ≠ doubleGPrime 0 1 ∧
    doubleGPrime 1 0 * ZI = doubleGPrime 0 1 := by
  intro IZ ZI
  have hstep1 : ∀ (a₁ a₂ b₁ b₂ c₁ c₂ : PauliLetter),
      pauliLetterMat a₁ * pauliLetterMat b₁ = pauliLetterMat c₁ →
      pauliLetterMat a₂ * pauliLetterMat b₂ = pauliLetterMat c₂ →
      pauliStringMat ![a₁, a₂] * pauliStringMat ![b₁, b₂] = pauliStringMat ![c₁, c₂] := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ h₁ h₂
    rw [twoQubit_pauli_mul, pauliStringMat_eq_piKronecker]
    congr 1; funext k; fin_cases k
    · simpa using h₁
    · simpa using h₂
  have h1 : doubleGPrime 0 0 * IZ = doubleGPrime 1 0 := by
    dsimp only [doubleGPrime, IZ]
    exact hstep1 .I .Z .I .Z .I .I (by simp) (by simp [Cslib.Quantum.pauliZ_mul_self])
  have h2 : doubleGPrime 0 0 * ZI = doubleGPrime 1 1 := by
    dsimp only [doubleGPrime, ZI]
    exact hstep1 .I .Z .Z .I .Z .Z (by simp) (by simp)
  have h3 : doubleGPrime 1 0 * IZ = doubleGPrime 0 0 := by
    dsimp only [doubleGPrime, IZ]
    exact hstep1 .I .I .I .Z .I .Z (by simp) (by simp)
  have h4 : doubleGPrime 1 0 * ZI = doubleGPrime 0 1 := by
    dsimp only [doubleGPrime, ZI]
    exact hstep1 .I .I .Z .I .Z .I (by simp) (by simp)
  have hne1 : doubleGPrime 1 0 ≠ doubleGPrime 1 1 := by
    intro h
    have hv := congrFun (congrFun h ![true, false]) ![true, false]
    simp [doubleGPrime, pauliStringMat_eq_piKronecker, piKronecker_apply, Fin.prod_univ_two] at hv
    norm_num at hv
  have hne2 : doubleGPrime 0 0 ≠ doubleGPrime 0 1 := by
    intro h
    have hv := congrFun (congrFun h ![true, false]) ![true, false]
    simp [doubleGPrime, pauliStringMat_eq_piKronecker, piKronecker_apply, Fin.prod_univ_two] at hv
    norm_num at hv
  exact ⟨h1, h1 ▸ hne1, h2, h3, h3 ▸ hne2, h4⟩

/-- **Disproof of literal rank-3 Eqs. (42) and (44)**
(`main.tex:407, 409`): since `(Z ⊗ Z ⊗ I)^2 = 1` and `(I ⊗ Z ⊗ Z)^2 = 1`, no distinct group
elements `G₂₂, G₂₃, G₂₄` can satisfy `G₂₂ · (Z ⊗ Z ⊗ I) = G₂₃` and `G₂₃ · (Z ⊗ Z ⊗ I) = G₂₄`,
or `G₂₃ · (I ⊗ Z ⊗ Z) = G₂₄` and `G₂₄ · (I ⊗ Z ⊗ Z) = G₂₂`. -/
theorem tripleGroup_eq11_eq12_literal_false
    {G₂₂ G₂₃ G₂₄ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ}
    (hne₂₄ : G₂₂ ≠ G₂₄) (hne₃₂ : G₂₃ ≠ G₂₂) :
    let ZZI := pauliStringMat ![.Z, .Z, .I]
    let IZZ := pauliStringMat ![.I, .Z, .Z]
    ¬(G₂₂ * ZZI = G₂₃ ∧ G₂₃ * ZZI = G₂₄) ∧
    ¬(G₂₃ * IZZ = G₂₄ ∧ G₂₄ * IZZ = G₂₂) := by
  intro ZZI IZZ
  constructor
  · rintro ⟨h1, h2⟩
    have hsq : ZZI * ZZI = 1 := pauliStringMat_mul_self _
    have heq : G₂₂ = G₂₄ := by
      calc G₂₂ = G₂₂ * (ZZI * ZZI) := by rw [hsq, mul_one]
        _ = (G₂₂ * ZZI) * ZZI := (mul_assoc _ _ _).symm
        _ = G₂₃ * ZZI := by rw [h1]
        _ = G₂₄ := h2
    exact hne₂₄ heq
  · rintro ⟨h1, h2⟩
    have hsq : IZZ * IZZ = 1 := pauliStringMat_mul_self _
    have heq : G₂₃ = G₂₂ := by
      calc G₂₃ = G₂₃ * (IZZ * IZZ) := by rw [hsq, mul_one]
        _ = (G₂₃ * IZZ) * IZZ := (mul_assoc _ _ _).symm
        _ = G₂₄ * IZZ := by rw [h1]
        _ = G₂₂ := h2
    exact hne₃₂ heq

/-- Explicit 3-qubit realization of `G₁ = (YXX, YYY, XXY, XYX)` and
`G₂ = (YXY, YYX, XXX, XYY)` witnessing all 12 repaired rank-3 relations (`main.tex:401–414`). -/
noncomputable def tripleG (p : Fin 2) (r : Fin 4) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  match p.val, r.val with
  | 0, 0 => pauliStringMat ![.Y, .X, .X]
  | 0, 1 => pauliStringMat ![.Y, .Y, .Y]
  | 0, 2 => pauliStringMat ![.X, .X, .Y]
  | 0, _ => pauliStringMat ![.X, .Y, .X]
  | 1, 0 => pauliStringMat ![.Y, .X, .Y]
  | 1, 1 => pauliStringMat ![.Y, .Y, .X]
  | 1, 2 => pauliStringMat ![.X, .X, .X]
  | _, _ => pauliStringMat ![.X, .Y, .Y]

private theorem threeQubit_pauli_mul (a₁ a₂ a₃ b₁ b₂ b₃ : PauliLetter) :
    pauliStringMat ![a₁, a₂, a₃] * pauliStringMat ![b₁, b₂, b₃] =
      piKronecker ![pauliLetterMat a₁ * pauliLetterMat b₁,
        pauliLetterMat a₂ * pauliLetterMat b₂,
        pauliLetterMat a₃ * pauliLetterMat b₃] := by
  rw [pauliStringMat_eq_piKronecker, pauliStringMat_eq_piKronecker, piKronecker_mul]
  congr 1; funext k; fin_cases k <;> rfl

/-- **Repaired rank-3 group identities** (`main.tex:401–414`): with Eq. (42) repaired to
`G₂₃ · (Z ⊗ Z ⊗ I) = G₂₂` and Eq. (44) repaired to `G₂₄ · (I ⊗ Z ⊗ Z) = G₂₃`, all 24
projective relations hold simultaneously on `tripleG`. -/
theorem tripleGroup_repaired_relations :
    let ZZI := pauliStringMat ![.Z, .Z, .I]
    let IZZ := pauliStringMat ![.I, .Z, .Z]
    let IIZ := pauliStringMat ![.I, .I, .Z]
    let ZII := pauliStringMat ![.Z, .I, .I]
    (tripleG 0 0 * ZZI = tripleG 0 3 ∧ tripleG 0 3 * ZZI = tripleG 0 0) ∧
    (tripleG 0 1 * ZZI = (-1 : ℂ) • tripleG 0 2 ∧ tripleG 0 2 * ZZI = (-1 : ℂ) • tripleG 0 1) ∧
    (tripleG 0 0 * IZZ = (-1 : ℂ) • tripleG 0 1 ∧ tripleG 0 1 * IZZ = (-1 : ℂ) • tripleG 0 0) ∧
    (tripleG 0 2 * IZZ = tripleG 0 3 ∧ tripleG 0 3 * IZZ = tripleG 0 2) ∧
    (tripleG 1 0 * ZZI = tripleG 1 3 ∧ tripleG 1 3 * ZZI = tripleG 1 0) ∧
    (tripleG 1 1 * ZZI = (-1 : ℂ) • tripleG 1 2 ∧ tripleG 1 2 * ZZI = (-1 : ℂ) • tripleG 1 1) ∧
    (tripleG 1 0 * IZZ = tripleG 1 1 ∧ tripleG 1 1 * IZZ = tripleG 1 0) ∧
    (tripleG 1 2 * IZZ = (-1 : ℂ) • tripleG 1 3 ∧ tripleG 1 3 * IZZ = (-1 : ℂ) • tripleG 1 2) ∧
    (tripleG 0 0 * IIZ = (-Complex.I) • tripleG 1 0 ∧
      tripleG 0 1 * IIZ = Complex.I • tripleG 1 1) ∧
    (tripleG 0 2 * IIZ = Complex.I • tripleG 1 2 ∧
      tripleG 0 3 * IIZ = (-Complex.I) • tripleG 1 3) ∧
    (tripleG 1 0 * ZII = Complex.I • tripleG 0 2 ∧
      tripleG 1 1 * ZII = Complex.I • tripleG 0 3) ∧
    (tripleG 1 2 * ZII = (-Complex.I) • tripleG 0 0 ∧
      tripleG 1 3 * ZII = (-Complex.I) • tripleG 0 1) := by
  intro ZZI IZZ IIZ ZII
  have hstep : ∀ (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : PauliLetter) (s : ℂ),
      (∀ (y x : Fin 3 → Bool),
        (pauliLetterMat a₁ * pauliLetterMat b₁) (y 0) (x 0) *
        (pauliLetterMat a₂ * pauliLetterMat b₂) (y 1) (x 1) *
        (pauliLetterMat a₃ * pauliLetterMat b₃) (y 2) (x 2) =
        s * (pauliLetterMat c₁ (y 0) (x 0) * pauliLetterMat c₂ (y 1) (x 1) *
          pauliLetterMat c₃ (y 2) (x 2))) →
      pauliStringMat ![a₁, a₂, a₃] * pauliStringMat ![b₁, b₂, b₃] =
        s • pauliStringMat ![c₁, c₂, c₃] := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ s h
    rw [threeQubit_pauli_mul, pauliStringMat_eq_piKronecker]
    ext y x
    simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact h y x
  have hstep1 : ∀ (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : PauliLetter),
      (∀ (y x : Fin 3 → Bool),
        (pauliLetterMat a₁ * pauliLetterMat b₁) (y 0) (x 0) *
        (pauliLetterMat a₂ * pauliLetterMat b₂) (y 1) (x 1) *
        (pauliLetterMat a₃ * pauliLetterMat b₃) (y 2) (x 2) =
        pauliLetterMat c₁ (y 0) (x 0) * pauliLetterMat c₂ (y 1) (x 1) *
          pauliLetterMat c₃ (y 2) (x 2)) →
      pauliStringMat ![a₁, a₂, a₃] * pauliStringMat ![b₁, b₂, b₃] =
        pauliStringMat ![c₁, c₂, c₃] := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ h
    have h' := hstep a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ 1 (fun y x => by rw [one_mul]; exact h y x)
    rwa [one_smul] at h'
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
  · dsimp only [tripleG, ZZI, IZZ, IIZ, ZII]
    first | apply hstep | apply hstep1
    intro y x
    simp only [pauliLetterMat_I, pauliLetterMat_X, pauliLetterMat_Y, pauliLetterMat_Z,
      pauliX_mul_pauliZ_eq, pauliY_mul_pauliZ_eq, mul_one, Matrix.smul_apply, smul_eq_mul]
    first | (ring; done) | (ring_nf; rw [Complex.I_sq]; ring)

private theorem complex_I_pow_even_div {k : ℕ} (hk : Even k) :
    Complex.I ^ k = (-1 : ℂ) ^ (k / 2) := by
  obtain ⟨m, rfl⟩ := hk
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv, ← two_mul, pow_mul, Complex.I_sq]

/-- **Exact Pauli-string product identity** for the `(2n - 1)`-step `Select(U)` construction:
multiplying `P_IZ(adjacentZDiff b)` onto the reference `XY` string `Y_{active 0} X_1 ⋯ X_{2n-1}`
produces `(-1)^((|y| - 1)/2) • P_XY(y)` where `y` flips bit `0` of `adjacentZDiff b`. -/
theorem pauliStringMat_iz_mul_xy_head0 {N n : ℕ} (hn : 1 ≤ n)
    (active : Fin (2 * n) → Fin N) (hact : StrictMono active) (b : Fin (2 * n - 1) → Bool) :
    let c := adjacentZDiff b
    let y : Fin (2 * n) → Bool := fun k ↦ if k.val = 0 then !c k else c k
    pauliStringMat (rankNIZString active c) *
      pauliStringMat (rankNXYString active (fun k ↦ decide (k.val = 0))) =
    ((-1 : ℂ) ^ ((boolWeight y - 1) / 2)) • pauliStringMat (rankNXYString active y) := by
  intro c y
  have herase0 : Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * n)) =
      Finset.univ.filter (fun k : Fin (2 * n) ↦ 0 < k.val) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
    constructor
    · intro h; exact Nat.pos_of_ne_zero fun hv => h (Fin.ext hv)
    · intro h heq; exact Nat.ne_of_gt h (by simpa using congrArg Fin.val heq)
  have hev_c : Even (boolWeight c) := adjacentZDiff_even b
  have hprod_phase :
      pauliStringMat (rankNIZString active c) *
        pauliStringMat (rankNXYString active (fun k ↦ decide (k.val = 0))) =
      ((if c ⟨0, by omega⟩ then -Complex.I else 1) *
        ∏ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ 0 < k.val),
          if c k then Complex.I else 1) •
        pauliStringMat (rankNXYString active y) := by
    simp only [pauliStringMat_eq_piKronecker, piKronecker_mul]
    ext row col
    simp only [piKronecker_apply, Matrix.smul_apply, smul_eq_mul]
    let S : Finset (Fin N) := Finset.univ.image active
    rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S, ← mul_assoc]
    congr 1
    · rw [Finset.prod_image (fun u _ v _ huv => hact.injective huv),
        Finset.prod_image (fun u _ v _ huv => hact.injective huv)]
      have hpt (t : Fin (2 * n)) :
          (pauliLetterMat (rankNIZString active c (active t)) *
            pauliLetterMat (rankNXYString active (fun k ↦ decide (k.val = 0)) (active t)))
              (row (active t)) (col (active t)) =
          (if t.val = 0 then (if c ⟨0, by omega⟩ then -Complex.I else 1)
           else if c t then Complex.I else 1) *
            pauliLetterMat (rankNXYString active y (active t))
              (row (active t)) (col (active t)) := by
        rw [rankNIZString_apply_active hact, rankNXYString_apply_active hact,
          rankNXYString_apply_active hact]
        by_cases ht0 : t.val = 0
        · have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
          have hct0 : c t = c ⟨0, by omega⟩ := congrArg c ht_eq
          have hyt0 : y t = !c ⟨0, by omega⟩ := by
            rw [ht_eq]; simp only [y, ↓reduceIte]
          simp only [ht0, ↓reduceIte, decide_true, hct0, hyt0]
          cases hc0 : c ⟨0, by omega⟩
          · simp
          · simp [pauliZ_mul_pauliY_eq]
        · simp only [ht0, ↓reduceIte, decide_false, y]
          cases hct : c t
          · simp
          · simp [pauliZ_mul_pauliX_eq]
      rw [Finset.prod_congr rfl fun t _ => hpt t, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))]
      simp only [↓reduceIte, herase0]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hpos : k.val ≠ 0 := Nat.ne_of_gt (Finset.mem_filter.mp hk).2
      rw [ite_eq_right hpos]
    · refine Finset.prod_congr rfl fun m hm => ?_
      have hnot : ∀ t : Fin (2 * n), active t ≠ m := fun t ht =>
        Finset.mem_compl.mp hm (ht ▸ Finset.mem_image_of_mem active (Finset.mem_univ t))
      rw [rankNIZString_apply_inactive _ hnot, rankNXYString_apply_inactive _ hnot,
        rankNXYString_apply_inactive _ hnot, pauliLetterMat_I, one_mul]
  rw [hprod_phase]
  congr 1
  set wTail := (Finset.univ.filter fun k : Fin (2 * n) ↦ 0 < k.val ∧ c k = true).card
  have hprod_tail : (∏ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ 0 < k.val),
      if c k then Complex.I else 1) = Complex.I ^ wTail := by
    rw [← Finset.prod_filter, Finset.prod_const, Finset.filter_filter]
  have hwc : boolWeight c = (if c ⟨0, by omega⟩ = true then 1 else 0) + wTail := by
    rw [boolWeight_eq, Finset.card_filter,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n))),
      herase0, ← Finset.card_filter, Finset.filter_filter]
  have hwy : boolWeight y = (if c ⟨0, by omega⟩ = true then 0 else 1) + wTail := by
    rw [boolWeight_eq, Finset.card_filter,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n))),
      herase0]
    have h0 : (if y ⟨0, by omega⟩ = true then 1 else 0) =
        if c ⟨0, by omega⟩ = true then 0 else 1 := by
      simp only [y, ↓reduceIte]
      cases c ⟨0, by omega⟩ <;> rfl
    rw [h0]; congr 1
    have hsum_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ 0 < k.val),
        if y k = true then 1 else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ 0 < k.val),
          if c k = true then 1 else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k.val ≠ 0 := Nat.ne_of_gt (Finset.mem_filter.mp hk).2
      simp only [y, hne, ↓reduceIte]
    rw [hsum_eq, ← Finset.card_filter, Finset.filter_filter]
  rw [hprod_tail]
  cases hc0 : c ⟨0, by omega⟩
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul] at hwc hwy ⊢
    have hev_t : Even wTail := by rwa [hwc] at hev_c
    have hdiv : (1 + wTail - 1) / 2 = wTail / 2 := by omega
    rw [hwy, hdiv, complex_I_pow_even_div hev_t]
  · simp only [hc0, ↓reduceIte, zero_add] at hwc hwy ⊢
    have hodd_t : Odd wTail := by
      rw [hwc, add_comm, Nat.even_add_one, Nat.not_even_iff_odd] at hev_c; exact hev_c
    obtain ⟨m, hm⟩ := hodd_t
    have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hwy, hm, hdiv, pow_succ, pow_mul, Complex.I_sq]
    linear_combination -((-1 : ℂ) ^ m) * Complex.I_sq

end Papers.arxiv_2302_08679
