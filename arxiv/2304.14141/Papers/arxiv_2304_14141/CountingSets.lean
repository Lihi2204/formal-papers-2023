module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "On subset sums of
   $\mathbb{Z}_n^{\times}$ which are equally distributed modulo $n$", arXiv:2304.14141 (v1),
   https://arxiv.org/abs/2304.14141, DOI: https://doi.org/10.1007/s00013-023-01853-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2304_14141.Preliminary

/-!
# Counting Equidistributed Subsets of $\mathbb{Z}_q^{\times}$ (Section 3)

This module formalizes Section 3 (`\section{Counting sets}`, lines 167–203 of
`main.tex`, `arXiv:2304.14141v1`):

1. **Section 3.1 (`main.tex:169-176`)**: Signed orbits (`signedPowTwoOrbit`,
   `leaderOrbitFinset`), Remark 3 (`signedPowTwoOrbit_eq_or_disjoint`,
   `mem_signedPowTwoOrbit_iff_eq`, `isSignedPowTwoFinset_of_mem_signedPowTwoOrbit`), Case 1 for odd
   $r$ (`disjoint_cosetPowTwoFinset_neg_of_odd`, `nodup_signedPowTwoBlock_of_odd`,
   `card_signedPowTwoOrbit_of_odd`, `two_mul_orderOfTwoMod_dvd_totient_of_odd`,
   `card_leaderOrbitFinset_of_odd`), and Case 2 for even $r$
   (`two_pow_half_orderOfTwoMod_eq_neg_one`, `signedPowTwoOrbit_eq_cosetPowTwoFinset_of_even`,
   `card_signedPowTwoOrbit_of_even`, `card_leaderOrbitFinset_of_even`,
   `nodup_signedPowTwoBlock_iff_of_even`,
   `toFinset_signedPowTwoBlock_eq_cosetPowTwoFinset_of_even`).
2. **Section 3.2 (`main.tex:177-184`)**: Binary representation of $S_i^+$ (`signVecToNat`,
   `bijOn_signVecToNat_range`, `positiveBlockSum_eq_mul_signVecToNat`,
   `sum_signedPowTwoBlock_eq_two_mul_positiveBlockSum`) and Lemma 3.1 (`\label{lemma}`,
   `card_nonzeroCongruenceSolutions_mul_eq`, `card_nonzeroCongruenceSolutions_eq`,
   `lemma_3_1_mul_eq`, `lemma_3_1_eq`).
3. **Section 3.2 (`main.tex:186-203`)**: Theorem 3.2 odd-$r$ binomial double-sum
   and configuration count (`sum_choose_double_odd_order_eq`,
   `theorem_3_2_odd_formula_binomial_eval`, `card_validOddOrderBlockSubsets_eq`), even-$r$ sign
   family and coset union counts (`theorem_3_2_even_formula_binomial_eval`,
   `card_validEvenOrderSignFamilies_eq`, `card_nonemptyCosetBlockUnions_of_even`), and public
   disproof of the literal even-$r$ formula at $q = 5$ (`counterexample_theorem_3_2_q5`,
   `not_theorem_3_2_even_literal`, `theorem_3_2_hypotheses_nonempty`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2304_14141

/-! ### 1. Section 3.1: Signed Orbits, Remark 3, Case 1 (Odd $r$), and Case 2 (Even $r$) -/

section SignedOrbits

/-- The full signed power-of-two orbit $\{b \cdot (\pm 2^{j-1}) \pmod q : 1 \le j \le r\}$ of a
leader `b : ZMod q` (`main.tex:169-176`). -/
noncomputable def signedPowTwoOrbit (q : ℕ) (b : ZMod q) : Finset (ZMod q) :=
  cosetPowTwoFinset q b ∪ cosetPowTwoFinset q (-b)

lemma signedPowTwoOrbit_def (q : ℕ) (b : ZMod q) :
    signedPowTwoOrbit q b = cosetPowTwoFinset q b ∪ cosetPowTwoFinset q (-b) := by rfl

@[simp, grind =]
theorem signedPowTwoOrbit_neg (q : ℕ) (b : ZMod q) :
    signedPowTwoOrbit q (-b) = signedPowTwoOrbit q b := by
  rw [signedPowTwoOrbit_def, signedPowTwoOrbit_def, neg_neg, Finset.union_comm]

theorem self_mem_signedPowTwoOrbit {q : ℕ} (hq : Odd q) (b : ZMod q) :
    b ∈ signedPowTwoOrbit q b :=
  Finset.mem_union.mpr (Or.inl (self_mem_cosetPowTwoFinset hq b))

theorem neg_self_mem_signedPowTwoOrbit {q : ℕ} (hq : Odd q) (b : ZMod q) :
    -b ∈ signedPowTwoOrbit q b :=
  Finset.mem_union.mpr (Or.inr (self_mem_cosetPowTwoFinset hq (-b)))

theorem signedPowTwoOrbit_subset_units {q : ℕ} (hq : Odd q) [NeZero q]
    {b : ZMod q} (hb : IsUnit b) :
    signedPowTwoOrbit q b ⊆ zmodUnitsFinset q :=
  Finset.union_subset (cosetPowTwoFinset_subset_units hq hb)
    (cosetPowTwoFinset_subset_units hq hb.neg)

private lemma cosetPowTwoFinset_eq_of_mem {q : ℕ} (hq : Odd q) {b₁ b₂ : ZMod q}
    (h : b₁ ∈ cosetPowTwoFinset q b₂) :
    cosetPowTwoFinset q b₁ = cosetPowTwoFinset q b₂ :=
  (cosetPowTwoFinset_eq_or_disjoint hq b₁ b₂).resolve_right fun hdisj ↦
    Finset.disjoint_left.mp hdisj (self_mem_cosetPowTwoFinset hq b₁) h

private lemma neg_mem_cosetPowTwoFinset_neg {q : ℕ} {x b : ZMod q}
    (h : x ∈ cosetPowTwoFinset q b) : -x ∈ cosetPowTwoFinset q (-b) := by
  rw [cosetPowTwoFinset_def, Finset.mem_image] at h ⊢
  rcases h with ⟨j, hj, rfl⟩; exact ⟨j, hj, by ring⟩

private lemma cosetPowTwoFinset_neg_eq_of_eq {q : ℕ} (hq : Odd q) {b₁ b₂ : ZMod q}
    (h : cosetPowTwoFinset q b₁ = cosetPowTwoFinset q b₂) :
    cosetPowTwoFinset q (-b₁) = cosetPowTwoFinset q (-b₂) :=
  cosetPowTwoFinset_eq_of_mem hq
    (neg_mem_cosetPowTwoFinset_neg (h ▸ self_mem_cosetPowTwoFinset hq b₁))

/-- **Remark 3 (`main.tex:175-176`, orbit membership equivalence)**: For odd `q`,
`b₁ ∈ signedPowTwoOrbit q b₂` if and only if
`signedPowTwoOrbit q b₁ = signedPowTwoOrbit q b₂`. -/
theorem mem_signedPowTwoOrbit_iff_eq {q : ℕ} (hq : Odd q) (b₁ b₂ : ZMod q) :
    b₁ ∈ signedPowTwoOrbit q b₂ ↔ signedPowTwoOrbit q b₁ = signedPowTwoOrbit q b₂ := by
  constructor
  · intro h
    rw [signedPowTwoOrbit_def, Finset.mem_union] at h
    rcases h with hpos | hneg
    · have h1 := cosetPowTwoFinset_eq_of_mem hq hpos
      rw [signedPowTwoOrbit_def, signedPowTwoOrbit_def, h1, cosetPowTwoFinset_neg_eq_of_eq hq h1]
    · have h1 := cosetPowTwoFinset_eq_of_mem hq hneg
      have h2 : cosetPowTwoFinset q (-b₁) = cosetPowTwoFinset q b₂ := by
        simpa using cosetPowTwoFinset_neg_eq_of_eq hq h1
      rw [signedPowTwoOrbit_def, signedPowTwoOrbit_def, h1, h2, Finset.union_comm]
  · intro hEq; rw [← hEq]; exact self_mem_signedPowTwoOrbit hq b₁

/-- **Remark 3 (`main.tex:175-176`, orbit partition property)**: For odd `q`, any two signed orbits
`signedPowTwoOrbit q b₁` and `signedPowTwoOrbit q b₂` are either equal or disjoint. -/
theorem signedPowTwoOrbit_eq_or_disjoint {q : ℕ} (hq : Odd q) (b₁ b₂ : ZMod q) :
    signedPowTwoOrbit q b₁ = signedPowTwoOrbit q b₂ ∨
      Disjoint (signedPowTwoOrbit q b₁) (signedPowTwoOrbit q b₂) := by
  by_cases hdisj : Disjoint (signedPowTwoOrbit q b₁) (signedPowTwoOrbit q b₂)
  · exact Or.inr hdisj
  · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hdisj
    exact Or.inl (((mem_signedPowTwoOrbit_iff_eq hq x b₁).mp hx1).symm.trans
      ((mem_signedPowTwoOrbit_iff_eq hq x b₂).mp hx2))

private lemma two_pow_mod_orderOfTwoMod (q m : ℕ) :
    (2 : ZMod q) ^ (m % orderOfTwoMod q) = (2 : ZMod q) ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m (orderOfTwoMod q)]
  rw [pow_add, pow_mul, two_pow_orderOfTwoMod_eq_one, one_pow, mul_one]

private def shiftFinEquiv {r : ℕ} (hr : 0 < r) (x : ℕ) : Fin r ≃ Fin r where
  toFun j := ⟨(j.1 + x) % r, Nat.mod_lt _ hr⟩
  invFun k := ⟨(k.1 + (r - x % r)) % r, Nat.mod_lt _ hr⟩
  left_inv j := by
    ext; dsimp
    have hlt : x % r < r := Nat.mod_lt x hr
    have hdiv : x % r + r * (x / r) = x := Nat.mod_add_div x r
    have hmul : r * (x / r + 1) = r * (x / r) + r := Nat.mul_add_one r (x / r)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j.1 + x + (r - x % r) = j.1 + r * (x / r + 1) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  right_inv k := by
    ext; dsimp
    have hlt : x % r < r := Nat.mod_lt x hr
    have hdiv : x % r + r * (x / r) = x := Nat.mod_add_div x r
    have hmul : r * (x / r + 1) = r * (x / r) + r := Nat.mul_add_one r (x / r)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show k.1 + (r - x % r) + x = k.1 + r * (x / r + 1) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]

private lemma isSignedPowTwoMultiset_of_neg {n r : ℕ} {B : Multiset (ZMod n)} {b : ZMod n}
    (hB : IsSignedPowTwoMultiset n r B (-b)) :
    IsSignedPowTwoMultiset n r B b := by
  rw [isSignedPowTwoMultiset_iff] at hB ⊢
  rcases hB with ⟨hb, ε, hε, rfl⟩
  rw [isSignedVec_iff] at hε
  refine ⟨by simpa using hb.neg, fun j ↦ -ε j, (isSignedVec_iff _).mpr fun j ↦ ?_, ?_⟩
  · rcases hε j with h1 | h2
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · rw [signedPowTwoBlock_def, signedPowTwoBlock_def]; congr 1; ext j; push_cast; ring

private lemma isSignedPowTwoMultiset_of_mul_two_pow {q : ℕ} (hq : Odd q)
    {B : Multiset (ZMod q)} {b : ZMod q} (x : ℕ)
    (hB : IsSignedPowTwoMultiset q (orderOfTwoMod q) B (b * (2 : ZMod q) ^ x)) :
    IsSignedPowTwoMultiset q (orderOfTwoMod q) B b := by
  have hr : 0 < orderOfTwoMod q := orderOfTwoMod_pos hq
  rw [isSignedPowTwoMultiset_iff] at hB ⊢
  rcases hB with ⟨hb, ε, hε, rfl⟩
  rw [isSignedVec_iff] at hε
  have h2 : IsUnit (2 : ZMod q) := by
    rw [← coe_unitTwoMod q hq]; exact (unitTwoMod q hq).isUnit
  have hb_unit : IsUnit b := by
    rcases hb with ⟨u, hu⟩; rcases h2.pow x with ⟨v, hv⟩
    refine ⟨u * v⁻¹, ?_⟩
    push_cast; rw [hu, ← hv, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  let e : Fin (orderOfTwoMod q) ≃ Fin (orderOfTwoMod q) := shiftFinEquiv hr x
  refine ⟨hb_unit, fun k ↦ ε (e.symm k), (isSignedVec_iff _).mpr fun k ↦ hε (e.symm k), ?_⟩
  rw [signedPowTwoBlock_def, signedPowTwoBlock_def]
  have huniv : (Finset.univ : Finset (Fin (orderOfTwoMod q))).val.map e =
      (Finset.univ : Finset (Fin (orderOfTwoMod q))).val :=
    congrArg Finset.val (Finset.map_univ_equiv e)
  conv_rhs => rw [← huniv, Multiset.map_map]
  congr 1; ext j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have hpow : (2 : ZMod q) ^ ((e j : Fin (orderOfTwoMod q)) : ℕ) =
      (2 : ZMod q) ^ (j : ℕ) * (2 : ZMod q) ^ x := by
    change (2 : ZMod q) ^ ((j.1 + x) % orderOfTwoMod q) = _
    rw [two_pow_mod_orderOfTwoMod, pow_add]
  rw [hpow]; ring

/-- **Remark 3 (`main.tex:175-176`)**: Any signed geometric progression block
$B = \{b \cdot (\pm 2^{j-1}) : 1 \le j \le r\}$ whose leader $b$ belongs to
`signedPowTwoOrbit q b_i` can be rewritten with leader `b_i`. -/
theorem isSignedPowTwoFinset_of_mem_signedPowTwoOrbit {q : ℕ} (hq : Odd q)
    {B : Finset (ZMod q)} {b b_i : ZMod q}
    (hmem : b ∈ signedPowTwoOrbit q b_i)
    (hB : IsSignedPowTwoFinset q (orderOfTwoMod q) B b) :
    IsSignedPowTwoFinset q (orderOfTwoMod q) B b_i := by
  rw [isSignedPowTwoFinset_iff] at hB ⊢
  rw [signedPowTwoOrbit_def, Finset.mem_union] at hmem
  rcases hmem with hpos | hneg
  · rw [cosetPowTwoFinset_def, Finset.mem_image] at hpos
    rcases hpos with ⟨x, _, rfl⟩
    exact isSignedPowTwoMultiset_of_mul_two_pow hq x hB
  · rw [cosetPowTwoFinset_def, Finset.mem_image] at hneg
    rcases hneg with ⟨x, _, rfl⟩
    exact isSignedPowTwoMultiset_of_neg (isSignedPowTwoMultiset_of_mul_two_pow hq x hB)

/-! #### Case 1 (`main.tex:170-172`): Odd Multiplicative Order $r$ -/

private lemma two_ne_zero_zmod {q : ℕ} (hq3 : 3 ≤ q) : (2 : ZMod q) ≠ 0 := by
  intro h0
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h0)
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- **Section 3.1, Case 1 (`main.tex:170-172`)**: When `q ≥ 3`, `orderOfTwoMod q` is odd,
and `b` is a unit in `ZMod q`, the positive and negative cosets `cosetPowTwoFinset q b` and
`cosetPowTwoFinset q (-b)` are disjoint. -/
theorem disjoint_cosetPowTwoFinset_neg_of_odd {q : ℕ} (hq3 : 3 ≤ q)
    (hr : Odd (orderOfTwoMod q)) {b : ZMod q} (hb : IsUnit b) :
    Disjoint (cosetPowTwoFinset q b) (cosetPowTwoFinset q (-b)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [cosetPowTwoFinset_def, Finset.mem_image] at hx1 hx2
  rcases hx1 with ⟨i, _, rfl⟩; rcases hx2 with ⟨j, _, hjEq⟩
  rw [show -b * (2 : ZMod q) ^ j = b * (-(2 : ZMod q) ^ j) by ring] at hjEq
  have hpow_r := congrArg (fun z : ZMod q ↦ z ^ orderOfTwoMod q) (hb.mul_left_cancel hjEq.symm)
  have hlhs : ((2 : ZMod q) ^ i) ^ orderOfTwoMod q = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, two_pow_orderOfTwoMod_eq_one, one_pow]
  have hrhs : (-(2 : ZMod q) ^ j) ^ orderOfTwoMod q = -1 := by
    rw [hr.neg_pow, ← pow_mul, mul_comm, pow_mul, two_pow_orderOfTwoMod_eq_one, one_pow]
  rw [hlhs, hrhs] at hpow_r
  have h2 : (2 : ZMod q) = 0 := by
    calc (2 : ZMod q) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by congr 1
      _ = 0 := by ring
  exact two_ne_zero_zmod hq3 h2

/-- **Section 3.1, Case 1 (`main.tex:170-171`)**: When `q ≥ 3` and `orderOfTwoMod q` is
odd, for any unit leader `b` and any sign vector `ε : Fin (orderOfTwoMod q) → ℤ` with
`IsSignedVec ε`, the $r$ elements of `signedPowTwoBlock q (orderOfTwoMod q) b ε` are pairwise
distinct. -/
theorem nodup_signedPowTwoBlock_of_odd {q : ℕ} (hq3 : 3 ≤ q)
    (hr : Odd (orderOfTwoMod q)) {b : ZMod q} (hb : IsUnit b)
    {ε : Fin (orderOfTwoMod q) → ℤ} (hε : IsSignedVec ε) :
    (signedPowTwoBlock q (orderOfTwoMod q) b ε).Nodup := by
  rw [isSignedVec_iff] at hε
  rw [signedPowTwoBlock_def]
  refine (Finset.univ : Finset (Fin (orderOfTwoMod q))).nodup.map_on ?_
  intro i _ j _ hij
  have hdisj := disjoint_cosetPowTwoFinset_neg_of_odd hq3 hr hb
  have hmem_pos : ∀ k : Fin (orderOfTwoMod q),
      b * (2 : ZMod q) ^ (k : ℕ) ∈ cosetPowTwoFinset q b := fun k ↦ by
    rw [cosetPowTwoFinset_def]; exact Finset.mem_image.mpr ⟨k.1, Finset.mem_range.mpr k.2, rfl⟩
  have hmem_neg : ∀ k : Fin (orderOfTwoMod q),
      (-b) * (2 : ZMod q) ^ (k : ℕ) ∈ cosetPowTwoFinset q (-b) := fun k ↦ by
    rw [cosetPowTwoFinset_def]; exact Finset.mem_image.mpr ⟨k.1, Finset.mem_range.mpr k.2, rfl⟩
  have hi_lt : (i : ℕ) < orderOf (2 : ZMod q) := by rw [← orderOfTwoMod_def]; exact i.2
  have hj_lt : (j : ℕ) < orderOf (2 : ZMod q) := by rw [← orderOfTwoMod_def]; exact j.2
  rcases hε i with hi1 | hi2 <;> rcases hε j with hj1 | hj2
  · rw [hi1, hj1, Int.cast_one, mul_one] at hij
    exact Fin.ext (pow_injOn_Iio_orderOf hi_lt hj_lt (hb.mul_left_cancel hij))
  · exfalso
    rw [hi1, hj2, Int.cast_one, Int.cast_neg, Int.cast_one, mul_one,
      show b * (-1 : ZMod q) * (2 : ZMod q) ^ (j : ℕ) = (-b) * (2 : ZMod q) ^ (j : ℕ) by ring]
      at hij
    exact Finset.disjoint_left.mp hdisj (hmem_pos i) (hij ▸ hmem_neg j)
  · exfalso
    rw [hi2, hj1, Int.cast_neg, Int.cast_one, mul_one,
      show b * (-1 : ZMod q) * (2 : ZMod q) ^ (i : ℕ) = (-b) * (2 : ZMod q) ^ (i : ℕ) by ring]
      at hij
    exact Finset.disjoint_left.mp hdisj (hij ▸ hmem_pos j) (hmem_neg i)
  · rw [hi2, hj2, Int.cast_neg, Int.cast_one,
      show b * (-1 : ZMod q) * (2 : ZMod q) ^ (i : ℕ) = (-b) * (2 : ZMod q) ^ (i : ℕ) by ring,
      show b * (-1 : ZMod q) * (2 : ZMod q) ^ (j : ℕ) = (-b) * (2 : ZMod q) ^ (j : ℕ) by ring]
      at hij
    exact Fin.ext (pow_injOn_Iio_orderOf hi_lt hj_lt (hb.neg.mul_left_cancel hij))

theorem card_toFinset_signedPowTwoBlock_of_odd {q : ℕ} (hq3 : 3 ≤ q)
    (hr : Odd (orderOfTwoMod q)) {b : ZMod q} (hb : IsUnit b)
    {ε : Fin (orderOfTwoMod q) → ℤ} (hε : IsSignedVec ε) :
    (signedPowTwoBlock q (orderOfTwoMod q) b ε).toFinset.card = orderOfTwoMod q := by
  rw [Multiset.toFinset_card_of_nodup (nodup_signedPowTwoBlock_of_odd hq3 hr hb hε),
    card_signedPowTwoBlock]

/-- **Section 3.1, Case 1 (`main.tex:171`)**: When `q ≥ 3` and `orderOfTwoMod q` is odd,
the signed orbit `signedPowTwoOrbit q b` of a unit `b` has cardinality `2 * orderOfTwoMod q`. -/
theorem card_signedPowTwoOrbit_of_odd {q : ℕ} (hq3 : 3 ≤ q)
    (hr : Odd (orderOfTwoMod q)) {b : ZMod q} (hb : IsUnit b) :
    (signedPowTwoOrbit q b).card = 2 * orderOfTwoMod q := by
  rw [signedPowTwoOrbit_def,
    Finset.card_union_of_disjoint (disjoint_cosetPowTwoFinset_neg_of_odd hq3 hr hb),
    card_cosetPowTwoFinset hb, card_cosetPowTwoFinset hb.neg, two_mul]

/-- The finite set of all signed leader orbits partitioning $\mathbb{Z}_q^{\times}$
(`main.tex:169-174`). -/
noncomputable def leaderOrbitFinset (q : ℕ) [NeZero q] : Finset (Finset (ZMod q)) :=
  (zmodUnitsFinset q).image (signedPowTwoOrbit q)

lemma leaderOrbitFinset_def (q : ℕ) [NeZero q] :
    leaderOrbitFinset q = (zmodUnitsFinset q).image (signedPowTwoOrbit q) := by rfl

private lemma biUnion_leaderOrbitFinset_eq_zmodUnitsFinset {q : ℕ} [NeZero q] (hq : Odd q) :
    (leaderOrbitFinset q).biUnion id = zmodUnitsFinset q := by
  ext x; rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨O, hO, hxO⟩
    rw [leaderOrbitFinset_def, Finset.mem_image] at hO
    rcases hO with ⟨b, hb, rfl⟩
    exact signedPowTwoOrbit_subset_units hq (mem_zmodUnitsFinset_iff.mp hb) hxO
  · intro hx
    refine ⟨signedPowTwoOrbit q x, ?_, self_mem_signedPowTwoOrbit hq x⟩
    rw [leaderOrbitFinset_def]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

private lemma pairwiseDisjoint_leaderOrbitFinset {q : ℕ} [NeZero q] (hq : Odd q) :
    (leaderOrbitFinset q : Set (Finset (ZMod q))).PairwiseDisjoint id := by
  intro O₁ hO₁ O₂ hO₂ hne
  rw [Finset.mem_coe, leaderOrbitFinset_def, Finset.mem_image] at hO₁ hO₂
  rcases hO₁ with ⟨b₁, _, rfl⟩; rcases hO₂ with ⟨b₂, _, rfl⟩
  exact (signedPowTwoOrbit_eq_or_disjoint hq b₁ b₂).resolve_left hne

private lemma card_leaderOrbitFinset_mul_of_odd {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    (hr : Odd (orderOfTwoMod q)) :
    (leaderOrbitFinset q).card * (2 * orderOfTwoMod q) = q.totient := by
  have hbi := congrArg Finset.card (biUnion_leaderOrbitFinset_eq_zmodUnitsFinset hq)
  rw [card_zmodUnitsFinset, Finset.card_biUnion (pairwiseDisjoint_leaderOrbitFinset hq)] at hbi
  have hconst : ∑ O ∈ leaderOrbitFinset q, (id O).card =
      ∑ _O ∈ leaderOrbitFinset q, 2 * orderOfTwoMod q := by
    refine Finset.sum_congr rfl fun O hO ↦ ?_
    rw [leaderOrbitFinset_def, Finset.mem_image] at hO
    rcases hO with ⟨b, hb, rfl⟩
    exact card_signedPowTwoOrbit_of_odd hq3 hr (mem_zmodUnitsFinset_iff.mp hb)
  rw [hconst, Finset.sum_const, smul_eq_mul] at hbi; exact hbi

/-- **Section 3.1, Case 1 (`main.tex:171`)**: When `q ≥ 3` is odd and `orderOfTwoMod q` is odd,
`2 * orderOfTwoMod q` divides `q.totient`. -/
theorem two_mul_orderOfTwoMod_dvd_totient_of_odd {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hr : Odd (orderOfTwoMod q)) :
    2 * orderOfTwoMod q ∣ q.totient := by
  have : NeZero q := ⟨by omega⟩
  exact ⟨(leaderOrbitFinset q).card, by
    rw [mul_comm, card_leaderOrbitFinset_mul_of_odd hq hq3 hr]⟩

/-- **Section 3.1, Case 1 (`main.tex:171`)**: When `q ≥ 3` is odd and `orderOfTwoMod q` is odd,
the number of signed leader orbits partitioning $\mathbb{Z}_q^{\times}$ is
$t = \varphi(q) / (2r)$. -/
theorem card_leaderOrbitFinset_of_odd {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    (hr : Odd (orderOfTwoMod q)) :
    (leaderOrbitFinset q).card = q.totient / (2 * orderOfTwoMod q) := by
  have hpos : 0 < 2 * orderOfTwoMod q := Nat.mul_pos Nat.two_pos (orderOfTwoMod_pos hq)
  rw [← card_leaderOrbitFinset_mul_of_odd hq hq3 hr, Nat.mul_div_cancel _ hpos]

/-! #### Case 2 (`main.tex:173-174`): Even Multiplicative Order $r$ -/

theorem three_le_of_isPrimePow_of_odd {q : ℕ} (hpp : IsPrimePow q) (hq : Odd q) :
    3 ≤ q := by
  have h1 : 1 < q := hpp.one_lt
  rcases hq with ⟨m, rfl⟩; omega

/-- **Section 3.1, Case 2 (`main.tex:174`)**: If `q` is an odd prime power and
`r = orderOfTwoMod q` is even, then $(2 : \mathrm{ZMod}\,q)^{r / 2} = -1$. -/
theorem two_pow_half_orderOfTwoMod_eq_neg_one {q : ℕ} (hpp : IsPrimePow q) (hq : Odd q)
    (hr : Even (orderOfTwoMod q)) :
    (2 : ZMod q) ^ (orderOfTwoMod q / 2) = -1 := by
  have hq3 : 3 ≤ q := three_le_of_isPrimePow_of_odd hpp hq
  have : NeZero q := ⟨by omega⟩
  let r := orderOfTwoMod q
  let m := r / 2
  have hr_pos : 0 < r := orderOfTwoMod_pos hq
  have hr_eq : r = 2 * m := by rcases hr with ⟨k, hk⟩; omega
  have hm_pos : 0 < m := by omega
  have hm_lt : m < r := by omega
  have h2m_ge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hprod : (2 ^ m - 1) * (2 ^ m + 1) = 2 ^ r - 1 := by
    have hsq : 2 ^ m * 2 ^ m = 2 ^ r := by rw [← pow_add, ← two_mul, ← hr_eq]
    zify [h2m_ge, (Nat.one_le_two_pow : 1 ≤ 2 ^ r)] at hsq ⊢; linarith
  have hdvd_prod : q ∣ (2 ^ m - 1) * (2 ^ m + 1) := by
    rw [hprod, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow,
      Nat.cast_pow, Nat.cast_two, Nat.cast_one, two_pow_orderOfTwoMod_eq_one, sub_self]
  have hcop : Nat.Coprime (2 ^ m - 1) (2 ^ m + 1) := by
    rw [← show (2 ^ m - 1) + 2 = 2 ^ m + 1 by omega, Nat.Coprime, Nat.gcd_self_add_right]
    have hodd : Odd (2 ^ m - 1) := by
      refine ⟨2 ^ (m - 1) - 1, ?_⟩
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
      have hge : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
      omega
    exact (Nat.coprime_two_right.mpr hodd).gcd_eq_one
  rcases hpp with ⟨p, k, hp_prime, hk, rfl⟩
  have hp : p.Prime := Nat.prime_iff.mpr hp_prime
  have hdvd_or : p ^ k ∣ 2 ^ m - 1 ∨ p ^ k ∣ 2 ^ m + 1 := by
    by_cases hpa : p ∣ 2 ^ m - 1
    · have hnot_pb : ¬ p ∣ 2 ^ m + 1 := fun hpb ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
      exact Or.inl (((hp.coprime_iff_not_dvd.mpr hnot_pb).pow_left k).dvd_of_dvd_mul_right
        hdvd_prod)
    · exact Or.inr (((hp.coprime_iff_not_dvd.mpr hpa).pow_left k).dvd_of_dvd_mul_left hdvd_prod)
  rcases hdvd_or with hdvd_sub | hdvd_add
  · exfalso
    have h0 : ((2 ^ m - 1 : ℕ) : ZMod (p ^ k)) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ m - 1) (p ^ k)).mpr hdvd_sub
    rw [Nat.cast_sub h2m_ge, Nat.cast_pow, Nat.cast_two, Nat.cast_one, sub_eq_zero] at h0
    exact Nat.not_dvd_of_pos_of_lt hm_pos hm_lt (orderOfTwoMod_dvd_iff.mpr h0)
  · have h0 : ((2 ^ m + 1 : ℕ) : ZMod (p ^ k)) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ m + 1) (p ^ k)).mpr hdvd_add
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_two, Nat.cast_one, add_eq_zero_iff_eq_neg] at h0
    exact h0

theorem cosetPowTwoFinset_neg_eq_of_even {q : ℕ} (hpp : IsPrimePow q) (hq : Odd q)
    (hr : Even (orderOfTwoMod q)) (b : ZMod q) :
    cosetPowTwoFinset q (-b) = cosetPowTwoFinset q b := by
  apply cosetPowTwoFinset_eq_of_mem hq
  rw [cosetPowTwoFinset_def, Finset.mem_image]
  refine ⟨orderOfTwoMod q / 2,
    Finset.mem_range.mpr (Nat.div_lt_self (orderOfTwoMod_pos hq) (by decide)), ?_⟩
  rw [two_pow_half_orderOfTwoMod_eq_neg_one hpp hq hr]; ring

/-- **Section 3.1, Case 2 (`main.tex:174`)**: When `q` is an odd prime power and
`orderOfTwoMod q` is even, the signed orbit `signedPowTwoOrbit q b` coincides with
`cosetPowTwoFinset q b`. -/
theorem signedPowTwoOrbit_eq_cosetPowTwoFinset_of_even {q : ℕ} (hpp : IsPrimePow q) (hq : Odd q)
    (hr : Even (orderOfTwoMod q)) (b : ZMod q) :
    signedPowTwoOrbit q b = cosetPowTwoFinset q b := by
  rw [signedPowTwoOrbit_def, cosetPowTwoFinset_neg_eq_of_even hpp hq hr b,
    Finset.union_idempotent]

/-- **Section 3.1, Case 2 (`main.tex:174`)**: When `q` is an odd prime power and
`orderOfTwoMod q` is even, the signed orbit of a unit `b` has cardinality `orderOfTwoMod q`. -/
theorem card_signedPowTwoOrbit_of_even {q : ℕ} (hpp : IsPrimePow q) (hq : Odd q)
    (hr : Even (orderOfTwoMod q)) {b : ZMod q} (hb : IsUnit b) :
    (signedPowTwoOrbit q b).card = orderOfTwoMod q := by
  rw [signedPowTwoOrbit_eq_cosetPowTwoFinset_of_even hpp hq hr b, card_cosetPowTwoFinset hb]

/-- **Section 3.1, Case 2 (`main.tex:174`)**: When `q` is an odd prime power and
`orderOfTwoMod q` is even, the number of signed leader orbits partitioning
$\mathbb{Z}_q^{\times}$ is $t = \varphi(q) / r$. -/
theorem card_leaderOrbitFinset_of_even {q : ℕ} [NeZero q] (hpp : IsPrimePow q) (hq : Odd q)
    (hr : Even (orderOfTwoMod q)) :
    (leaderOrbitFinset q).card = q.totient / orderOfTwoMod q := by
  have hbi := congrArg Finset.card (biUnion_leaderOrbitFinset_eq_zmodUnitsFinset hq)
  rw [card_zmodUnitsFinset, Finset.card_biUnion (pairwiseDisjoint_leaderOrbitFinset hq)] at hbi
  have hconst : ∑ O ∈ leaderOrbitFinset q, (id O).card =
      ∑ _O ∈ leaderOrbitFinset q, orderOfTwoMod q := by
    refine Finset.sum_congr rfl fun O hO ↦ ?_
    rw [leaderOrbitFinset_def, Finset.mem_image] at hO
    rcases hO with ⟨b, hb, rfl⟩
    exact card_signedPowTwoOrbit_of_even hpp hq hr (mem_zmodUnitsFinset_iff.mp hb)
  rw [hconst, Finset.sum_const, smul_eq_mul] at hbi
  rw [← hbi, Nat.mul_div_cancel _ (orderOfTwoMod_pos hq)]

private def evenBlockPerm {r : ℕ} (hr : Even r) (ε : Fin r → ℤ) (i : Fin r) : Fin r :=
  if ε i = 1 then i
  else ⟨(i.1 + r / 2) % r, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

private lemma evenBlockPerm_involutive {r : ℕ} (hr : Even r) {ε : Fin r → ℤ}
    (hperiod : ∀ (j : ℕ) (hj : j < r / 2), ε ⟨j + r / 2, by omega⟩ = ε ⟨j, by omega⟩)
    (i : Fin r) :
    evenBlockPerm hr ε (evenBlockPerm hr ε i) = i := by
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hr_eq : r = r / 2 + r / 2 := by rcases hr with ⟨k, hk⟩; omega
  have hmod_lt : (i.1 + r / 2) % r < r := Nat.mod_lt _ hr_pos
  by_cases h1 : ε i = 1
  · simp [evenBlockPerm, h1]
  · have hstep : ((i.1 + r / 2) % r + r / 2) % r = i.1 := by
      rw [Nat.mod_add_mod, show i.1 + r / 2 + r / 2 = i.1 + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hε_shift : ε ⟨(i.1 + r / 2) % r, hmod_lt⟩ = ε i := by
      by_cases hlt : i.1 < r / 2
      · have hfin : (⟨(i.1 + r / 2) % r, hmod_lt⟩ : Fin r) = ⟨i.1 + r / 2, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hfin, hperiod i.1 hlt]
      · have hmod : (i.1 + r / 2) % r = i.1 - r / 2 := by
          rw [show i.1 + r / 2 = (i.1 - r / 2) + r by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hfin1 : (⟨(i.1 + r / 2) % r, hmod_lt⟩ : Fin r) = ⟨i.1 - r / 2, by omega⟩ :=
          Fin.ext hmod
        have hfin2 : i = ⟨(i.1 - r / 2) + r / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin1]
        exact (hperiod (i.1 - r / 2) (by omega)).symm.trans (congrArg ε hfin2.symm)
    have hperm1 : evenBlockPerm hr ε i = ⟨(i.1 + r / 2) % r, hmod_lt⟩ := by
      simp [evenBlockPerm, h1]
    have h1' : ε (evenBlockPerm hr ε i) ≠ 1 := by rw [hperm1, hε_shift]; exact h1
    have hperm2 : evenBlockPerm hr ε (evenBlockPerm hr ε i) =
        ⟨((evenBlockPerm hr ε i).1 + r / 2) % r, Nat.mod_lt _ hr_pos⟩ := by
      conv_lhs => rw [evenBlockPerm]
      simp only [h1', ↓reduceIte]
    rw [hperm2, hperm1]; exact Fin.ext hstep

private lemma evenBlock_term_eq {q : ℕ} (hpp : IsPrimePow q) (hq : Odd q)
    (hr : Even (orderOfTwoMod q)) (b : ZMod q)
    {ε : Fin (orderOfTwoMod q) → ℤ} (hε : IsSignedVec ε) (i : Fin (orderOfTwoMod q)) :
    b * (ε i : ZMod q) * (2 : ZMod q) ^ (i : ℕ) =
      b * (2 : ZMod q) ^ (evenBlockPerm hr ε i : ℕ) := by
  rw [isSignedVec_iff] at hε
  unfold evenBlockPerm
  split_ifs with h1
  · rw [h1, Int.cast_one, mul_one]
  · rcases hε i with hpos | hneg
    · exact (h1 hpos).elim
    · rw [hneg, Int.cast_neg, Int.cast_one]; dsimp
      rw [two_pow_mod_orderOfTwoMod, pow_add, two_pow_half_orderOfTwoMod_eq_neg_one hpp hq hr]
      ring

/-- **Section 3.1, Case 2 (`main.tex:174`)**: When `q` is an odd prime power and
`r = orderOfTwoMod q` is even, for any unit leader `b` and sign vector `ε : Fin r → ℤ` with
`IsSignedVec ε`, `signedPowTwoBlock q r b ε` has $r$ distinct elements (`Nodup`) if and only if
$\varepsilon(j + r / 2) = \varepsilon(j)$ for all $0 \le j < r / 2$. -/
theorem nodup_signedPowTwoBlock_iff_of_even {q : ℕ} (hpp : IsPrimePow q) (hq : Odd q)
    (hr : Even (orderOfTwoMod q)) {b : ZMod q} (hb : IsUnit b)
    {ε : Fin (orderOfTwoMod q) → ℤ} (hε : IsSignedVec ε) :
    (signedPowTwoBlock q (orderOfTwoMod q) b ε).Nodup ↔
      ∀ (j : ℕ) (hj : j < orderOfTwoMod q / 2),
        ε ⟨j + orderOfTwoMod q / 2, by omega⟩ = ε ⟨j, by omega⟩ := by
  have hε' := (isSignedVec_iff ε).mp hε
  have hr_eq : orderOfTwoMod q = orderOfTwoMod q / 2 + orderOfTwoMod q / 2 := by
    rcases hr with ⟨k, hk⟩; omega
  constructor
  · intro hnodup j hj
    rw [signedPowTwoBlock_def] at hnodup
    have hinj := Multiset.inj_on_of_nodup_map hnodup
    let i₁ : Fin (orderOfTwoMod q) := ⟨j, by omega⟩
    let i₂ : Fin (orderOfTwoMod q) := ⟨j + orderOfTwoMod q / 2, by omega⟩
    by_contra hne
    have hneg_eps : (ε i₂ : ZMod q) = -(ε i₁ : ZMod q) := by
      rcases hε' i₁ with h1 | h1 <;> rcases hε' i₂ with h2 | h2
      · exact (hne (h2.trans h1.symm)).elim
      · rw [h1, h2]; push_cast; rfl
      · rw [h1, h2]; push_cast; ring
      · exact (hne (h2.trans h1.symm)).elim
    have hterm_eq :
        b * (ε i₂ : ZMod q) * (2 : ZMod q) ^ (i₂ : ℕ) =
          b * (ε i₁ : ZMod q) * (2 : ZMod q) ^ (i₁ : ℕ) := by
      change b * (ε i₂ : ZMod q) * (2 : ZMod q) ^ (j + orderOfTwoMod q / 2) =
        b * (ε i₁ : ZMod q) * (2 : ZMod q) ^ j
      rw [hneg_eps, pow_add, two_pow_half_orderOfTwoMod_eq_neg_one hpp hq hr]; ring
    have hi_eq : i₂ = i₁ := hinj i₂ (Finset.mem_univ i₂) i₁ (Finset.mem_univ i₁) hterm_eq
    have hval_eq : j + orderOfTwoMod q / 2 = j := congrArg Fin.val hi_eq
    omega
  · intro hperiod
    rw [signedPowTwoBlock_def]
    refine (Finset.univ : Finset (Fin (orderOfTwoMod q))).nodup.map_on ?_
    intro i₁ _ i₂ _ hEq
    rw [evenBlock_term_eq hpp hq hr b hε i₁, evenBlock_term_eq hpp hq hr b hε i₂] at hEq
    have hpow : (2 : ZMod q) ^ (evenBlockPerm hr ε i₁ : ℕ) =
        (2 : ZMod q) ^ (evenBlockPerm hr ε i₂ : ℕ) := hb.mul_left_cancel hEq
    have hlt1 : (evenBlockPerm hr ε i₁ : ℕ) < orderOf (2 : ZMod q) := by
      rw [← orderOfTwoMod_def]; exact (evenBlockPerm hr ε i₁).2
    have hlt2 : (evenBlockPerm hr ε i₂ : ℕ) < orderOf (2 : ZMod q) := by
      rw [← orderOfTwoMod_def]; exact (evenBlockPerm hr ε i₂).2
    have hperm_eq : evenBlockPerm hr ε i₁ = evenBlockPerm hr ε i₂ :=
      Fin.ext (pow_injOn_Iio_orderOf hlt1 hlt2 hpow)
    have hinv := congrArg (evenBlockPerm hr ε) hperm_eq
    rw [evenBlockPerm_involutive hr hperiod i₁, evenBlockPerm_involutive hr hperiod i₂] at hinv
    exact hinv

/-- **Section 3.1, Case 2 (`main.tex:174`)**: When `q` is an odd prime power, `r = orderOfTwoMod q`
is even, and `signedPowTwoBlock q r b ε` has $r$ distinct elements, its underlying `Finset` is
always `cosetPowTwoFinset q b`. -/
theorem toFinset_signedPowTwoBlock_eq_cosetPowTwoFinset_of_even {q : ℕ} (hpp : IsPrimePow q)
    (hq : Odd q) (hr : Even (orderOfTwoMod q)) {b : ZMod q} (hb : IsUnit b)
    {ε : Fin (orderOfTwoMod q) → ℤ} (hε : IsSignedVec ε)
    (hnodup : (signedPowTwoBlock q (orderOfTwoMod q) b ε).Nodup) :
    (signedPowTwoBlock q (orderOfTwoMod q) b ε).toFinset = cosetPowTwoFinset q b := by
  have hsub : (signedPowTwoBlock q (orderOfTwoMod q) b ε).toFinset ⊆ cosetPowTwoFinset q b := by
    intro x hx
    rw [Multiset.mem_toFinset, signedPowTwoBlock_def, Multiset.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    rw [evenBlock_term_eq hpp hq hr b hε i, cosetPowTwoFinset_def, Finset.mem_image]
    exact ⟨(evenBlockPerm hr ε i : ℕ), Finset.mem_range.mpr (evenBlockPerm hr ε i).2, rfl⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [card_cosetPowTwoFinset hb, Multiset.toFinset_card_of_nodup hnodup, card_signedPowTwoBlock]

end SignedOrbits

/-! ### 2. Section 3.2: Binary Representation of $S_i^+$, Congruence (6), and Lemma 3.1 -/

section Lemma3_1

/-- The binary evaluation $\sum_{j < r, \varepsilon_j = \mathrm{true}} 2^j$ in
$\{0, \dots, 2^r - 1\}$ corresponding to a choice of `"+"` signs inside a block $B_i$
(`main.tex:177-178`). -/
def signVecToNat {r : ℕ} (ε : Fin r → Bool) : ℕ :=
  ∑ j : Fin r, if ε j then 2 ^ (j : ℕ) else 0

lemma signVecToNat_def {r : ℕ} (ε : Fin r → Bool) :
    signVecToNat ε = ∑ j : Fin r, if ε j then 2 ^ (j : ℕ) else 0 := by rfl

theorem signVecToNat_lt_two_pow {r : ℕ} (ε : Fin r → Bool) :
    signVecToNat ε < 2 ^ r := by
  induction r with
  | zero => simp [signVecToNat_def]
  | succ r ih =>
    rw [signVecToNat_def, Fin.sum_univ_castSucc]
    change signVecToNat (fun i : Fin r ↦ ε i.castSucc) +
      (if ε (Fin.last r) then 2 ^ r else 0) < 2 ^ (r + 1)
    have hlt := ih (fun i : Fin r ↦ ε i.castSucc)
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; ring
    split_ifs <;> omega

theorem injective_signVecToNat (r : ℕ) :
    Function.Injective (signVecToNat (r := r)) := by
  induction r with
  | zero => intro ε₁ ε₂ _; ext j; exact Fin.elim0 j
  | succ r ih =>
    intro ε₁ ε₂ hEq
    rw [signVecToNat_def, signVecToNat_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hEq
    change signVecToNat (fun i : Fin r ↦ ε₁ i.castSucc) +
        (if ε₁ (Fin.last r) then 2 ^ r else 0) =
      signVecToNat (fun i : Fin r ↦ ε₂ i.castSucc) +
        (if ε₂ (Fin.last r) then 2 ^ r else 0) at hEq
    have hlt1 := signVecToNat_lt_two_pow (fun i : Fin r ↦ ε₁ i.castSucc)
    have hlt2 := signVecToNat_lt_two_pow (fun i : Fin r ↦ ε₂ i.castSucc)
    have hlast : ε₁ (Fin.last r) = ε₂ (Fin.last r) := by
      cases h1 : ε₁ (Fin.last r) <;> cases h2 : ε₂ (Fin.last r)
      · rfl
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hEq; omega
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hEq; omega
      · rfl
    rw [hlast] at hEq
    have hinit := ih (Nat.add_right_cancel hEq)
    ext j; exact Fin.lastCases hlast (fun i ↦ congrFun hinit i) j

@[simp, grind =]
theorem image_signVecToNat_univ (r : ℕ) :
    (Finset.univ : Finset (Fin r → Bool)).image (signVecToNat (r := r)) =
      Finset.range (2 ^ r) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_image] at hx; rcases hx with ⟨ε, _, rfl⟩
    exact Finset.mem_range.mpr (signVecToNat_lt_two_pow ε)
  · rw [Finset.card_range, Finset.card_image_of_injective _ (injective_signVecToNat r),
      Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_fin, Fintype.card_bool]

/-- Binary representation bijection (`main.tex:177-178`): `signVecToNat` is a bijection from
`Fin r → Bool` onto `Finset.range (2 ^ r)`. -/
theorem bijOn_signVecToNat_range (r : ℕ) :
    Set.BijOn (signVecToNat (r := r)) Set.univ (Finset.range (2 ^ r) : Set ℕ) := by
  refine ⟨fun ε _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (signVecToNat_lt_two_pow ε)),
    fun ε₁ _ ε₂ _ h ↦ injective_signVecToNat r h, ?_⟩
  intro x hx
  rw [Finset.mem_coe, ← image_signVecToNat_univ r, Finset.mem_image] at hx
  rcases hx with ⟨ε, _, rfl⟩; exact ⟨ε, Set.mem_univ ε, rfl⟩

/-- Conversion of a boolean choice vector `ε : Fin r → Bool` to a $\{1, -1\}$-valued sign vector
`Fin r → ℤ`. -/
def boolToSign {r : ℕ} (ε : Fin r → Bool) : Fin r → ℤ :=
  fun j ↦ if ε j then 1 else -1

lemma boolToSign_def {r : ℕ} (ε : Fin r → Bool) :
    boolToSign ε = fun j ↦ if ε j then 1 else -1 := by rfl

theorem isSignedVec_boolToSign {r : ℕ} (ε : Fin r → Bool) :
    IsSignedVec (boolToSign ε) := by
  rw [isSignedVec_iff]; intro j; rw [boolToSign_def]; dsimp; split_ifs <;> simp

/-- The sum $S_i^+$ of the positive-sign elements of a block $B_i$ with leader `b : ZMod q` and
sign choices `ε : Fin r → Bool` (`main.tex:177`). -/
def positiveBlockSum (q r : ℕ) (b : ZMod q) (ε : Fin r → Bool) : ZMod q :=
  ∑ j : Fin r, if ε j then b * (2 : ZMod q) ^ (j : ℕ) else 0

lemma positiveBlockSum_def (q r : ℕ) (b : ZMod q) (ε : Fin r → Bool) :
    positiveBlockSum q r b ε =
      ∑ j : Fin r, if ε j then b * (2 : ZMod q) ^ (j : ℕ) else 0 := by rfl

/-- Congruence (6) (`\label{eq:6}`, `main.tex:177-178`): the positive-sign sum $S_i^+$ of a block
with leader `b` and boolean signs `ε` equals `b * (signVecToNat ε : ZMod q)`. -/
theorem positiveBlockSum_eq_mul_signVecToNat (q r : ℕ) (b : ZMod q) (ε : Fin r → Bool) :
    positiveBlockSum q r b ε = b * (signVecToNat ε : ZMod q) := by
  rw [positiveBlockSum_def, signVecToNat_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp

private lemma sum_two_pow_range_zmod (q m : ℕ) :
    ∑ j ∈ Finset.range m, (2 : ZMod q) ^ j = (2 : ZMod q) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- In `ZMod q`, the total sum of `signedPowTwoBlock q (orderOfTwoMod q) b (boolToSign ε)` equals
`2 * positiveBlockSum q (orderOfTwoMod q) b ε` (`main.tex:160, 177`). -/
theorem sum_signedPowTwoBlock_eq_two_mul_positiveBlockSum (q : ℕ) (b : ZMod q)
    (ε : Fin (orderOfTwoMod q) → Bool) :
    (signedPowTwoBlock q (orderOfTwoMod q) b (boolToSign ε)).sum =
      2 * positiveBlockSum q (orderOfTwoMod q) b ε := by
  rw [signedPowTwoBlock_def, ← Finset.sum_eq_multiset_sum, positiveBlockSum_def, Finset.mul_sum]
  have hgeom : ∑ j : Fin (orderOfTwoMod q), (2 : ZMod q) ^ (j : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (2 : ZMod q) ^ j),
      sum_two_pow_range_zmod, two_pow_orderOfTwoMod_eq_one, sub_self]
  have hsplit :
      (∑ j : Fin (orderOfTwoMod q),
          b * (boolToSign ε j : ZMod q) * (2 : ZMod q) ^ (j : ℕ)) =
        (∑ j : Fin (orderOfTwoMod q),
            2 * (if ε j then b * (2 : ZMod q) ^ (j : ℕ) else 0)) -
          b * ∑ j : Fin (orderOfTwoMod q), (2 : ZMod q) ^ (j : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [boolToSign_def]; dsimp; split_ifs <;> ring
  rw [hsplit, hgeom, mul_zero, sub_zero]

/-! #### Lemma 3.1 (`\label{lemma}`, `main.tex:179-184`) -/

/-- For a fixed subset of leader indices `J ⊆ Fin t`, the finite set of maps `x : Fin t → ℕ` with
`x i ∈ {1, ..., k * q}` for `i ∈ J`, `x i = 0` for `i ∉ J`, and
$\sum_{i \in J} b_i x_i \equiv 0 \pmod q$. -/
def fixedLeaderNonzeroSolutions (q t k : ℕ) (b : Fin t → ZMod q) (J : Finset (Fin t)) :
    Finset (Fin t → ℕ) :=
  (Fintype.piFinset (fun i : Fin t ↦ if i ∈ J then Finset.Icc 1 (k * q) else {0})).filter
    (fun x ↦ ∑ i ∈ J, b i * (x i : ZMod q) = 0)

lemma fixedLeaderNonzeroSolutions_def (q t k : ℕ) (b : Fin t → ZMod q) (J : Finset (Fin t)) :
    fixedLeaderNonzeroSolutions q t k b J =
      (Fintype.piFinset (fun i : Fin t ↦ if i ∈ J then Finset.Icc 1 (k * q) else {0})).filter
        (fun x ↦ ∑ i ∈ J, b i * (x i : ZMod q) = 0) := by rfl

/-- For a fixed subset of leader indices `I ⊆ Fin t`, the finite set of maps `x : Fin t → ℕ` with
`x i ∈ {0, 1, ..., k * q}` for `i ∈ I`, `x i = 0` for `i ∉ I`, and
$\sum_{i \in I} b_i x_i \equiv 0 \pmod q$. -/
def fixedLeaderCongruenceSolutions (q t k : ℕ) (b : Fin t → ZMod q) (I : Finset (Fin t)) :
    Finset (Fin t → ℕ) :=
  (Fintype.piFinset (fun i : Fin t ↦ if i ∈ I then Finset.Iic (k * q) else {0})).filter
    (fun x ↦ ∑ i ∈ I, b i * (x i : ZMod q) = 0)

lemma fixedLeaderCongruenceSolutions_def (q t k : ℕ) (b : Fin t → ZMod q) (I : Finset (Fin t)) :
    fixedLeaderCongruenceSolutions q t k b I =
      (Fintype.piFinset (fun i : Fin t ↦ if i ∈ I then Finset.Iic (k * q) else {0})).filter
        (fun x ↦ ∑ i ∈ I, b i * (x i : ZMod q) = 0) := by rfl

/-- The finite set of solutions counted by $\mathcal{H}^*(n, \mathbf{b}, \mathbf{x})$ in the proof
of Lemma 3.1 (`main.tex:182`): pairs `(I, x)` where `I` is an $n$-element subset of `Fin t` and
`x ∈ fixedLeaderNonzeroSolutions q t k b I`. -/
def nonzeroCongruenceSolutions (q t k n : ℕ) (b : Fin t → ZMod q) :
    Finset (Σ _I : Finset (Fin t), Fin t → ℕ) :=
  ((Finset.univ : Finset (Fin t)).powersetCard n).sigma (fixedLeaderNonzeroSolutions q t k b)

lemma nonzeroCongruenceSolutions_def (q t k n : ℕ) (b : Fin t → ZMod q) :
    nonzeroCongruenceSolutions q t k n b =
      ((Finset.univ : Finset (Fin t)).powersetCard n).sigma
        (fixedLeaderNonzeroSolutions q t k b) := by rfl

/-- The finite set of solutions counted by $\mathcal{H}(n, \mathbf{b}, \mathbf{x})$ in Lemma 3.1
(`\label{lemma}`, `main.tex:179-184`): pairs `(I, x)` where `I` is an $n$-element subset of
`Fin t` and `x ∈ fixedLeaderCongruenceSolutions q t k b I`. -/
def congruenceSolutions (q t k n : ℕ) (b : Fin t → ZMod q) :
    Finset (Σ _I : Finset (Fin t), Fin t → ℕ) :=
  ((Finset.univ : Finset (Fin t)).powersetCard n).sigma (fixedLeaderCongruenceSolutions q t k b)

lemma congruenceSolutions_def (q t k n : ℕ) (b : Fin t → ZMod q) :
    congruenceSolutions q t k n b =
      ((Finset.univ : Finset (Fin t)).powersetCard n).sigma
        (fixedLeaderCongruenceSolutions q t k b) := by rfl

private lemma card_filter_Ico_natCast_eq (q : ℕ) [NeZero q] (k : ℕ) (c : ZMod q) :
    ((Finset.Ico 1 (k * q + 1)).filter (fun y : ℕ ↦ (y : ZMod q) = c)).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico 1 ((k + 1) * q + 1) =
        Finset.Ico 1 (k * q + 1) ∪ Finset.Ico (k * q + 1) ((k + 1) * q + 1) := by
      rw [add_mul, one_mul, add_right_comm (k * q) q 1]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint
        ((Finset.Ico 1 (k * q + 1)).filter (fun y : ℕ ↦ (y : ZMod q) = c))
        ((Finset.Ico (k * q + 1) ((k + 1) * q + 1)).filter (fun y : ℕ ↦ (y : ZMod q) = c)) := by
      rw [Finset.disjoint_iff_ne]
      intro x hx y hy; rw [Finset.mem_filter, Finset.mem_Ico] at hx hy; omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih]
    let r : ℕ := (c - ((k * q + 1 : ℕ) : ZMod q)).val
    have hr_lt : r < q := ZMod.val_lt _
    have hsing :
        (Finset.Ico (k * q + 1) ((k + 1) * q + 1)).filter (fun y : ℕ ↦ (y : ZMod q) = c) =
          {k * q + 1 + r} := by
      ext y; rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      have hmul : (k + 1) * q = k * q + q := add_one_mul k q
      constructor
      · rintro ⟨⟨hle, hlt⟩, hyc⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        have hd_lt : d < q := by omega
        have hd_eq : (d : ZMod q) = c - ((k * q + 1 : ℕ) : ZMod q) := by
          rw [← hyc, Nat.cast_add, add_sub_cancel_left]
        have hval := congrArg ZMod.val hd_eq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt] at hval; rw [hval]
      · rintro rfl
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
    rw [hsing, Finset.card_singleton]

private lemma card_filter_Icc_unit_mul_natCast_eq {q : ℕ} [NeZero q] (k : ℕ)
    {b : ZMod q} (hb : IsUnit b) (m : ZMod q) :
    ((Finset.Icc 1 (k * q)).filter (fun y : ℕ ↦ b * (y : ZMod q) = m)).card = k := by
  rcases hb with ⟨u, rfl⟩
  have hfilter :
      (Finset.Icc 1 (k * q)).filter (fun y : ℕ ↦ (u : ZMod q) * (y : ZMod q) = m) =
        (Finset.Ico 1 (k * q + 1)).filter (fun y : ℕ ↦ (y : ZMod q) = (↑u⁻¹ : ZMod q) * m) := by
    ext y; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    refine ⟨fun ⟨hy, hEq⟩ ↦ ⟨by omega, ?_⟩, fun ⟨hy, hEq⟩ ↦ ⟨by omega, ?_⟩⟩
    · rw [← hEq, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · rw [hEq, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [hfilter, card_filter_Ico_natCast_eq]

private lemma card_piFinset_support {t : ℕ} {α : Type*}
    (D : Finset α) (a₀ : α) (J : Finset (Fin t)) :
    (Fintype.piFinset (fun i : Fin t ↦ if i ∈ J then D else {a₀})).card =
      D.card ^ J.card := by
  rw [Fintype.card_piFinset, ← Finset.prod_mul_prod_compl J]
  have h1 : (∏ i ∈ J, (if i ∈ J then D else {a₀}).card) = D.card ^ J.card := by
    calc (∏ i ∈ J, (if i ∈ J then D else {a₀}).card)
        = ∏ _i ∈ J, D.card := Finset.prod_congr rfl fun i hi ↦ by simp [hi]
      _ = D.card ^ J.card := by rw [Finset.prod_const]
  have h2 : (∏ i ∈ Jᶜ, (if i ∈ J then D else {a₀}).card) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by rw [Finset.mem_compl] at hi; simp [hi]
  rw [h1, h2, mul_one]

@[simp, grind =]
theorem card_fixedLeaderNonzeroSolutions_empty (q t k : ℕ) (b : Fin t → ZMod q) :
    (fixedLeaderNonzeroSolutions q t k b ∅).card = 1 := by
  rw [fixedLeaderNonzeroSolutions_def, Finset.filter_true_of_mem (fun _ _ ↦ by simp),
    card_piFinset_support, Finset.card_empty, pow_zero]

theorem card_fixedLeaderNonzeroSolutions_of_nonempty {q t k : ℕ} [NeZero q]
    {b : Fin t → ZMod q} {J : Finset (Fin t)} (hJ : J.Nonempty)
    (hb : ∀ i ∈ J, IsUnit (b i)) :
    (fixedLeaderNonzeroSolutions q t k b J).card = (k * q) ^ (J.card - 1) * k := by
  rcases hJ with ⟨i₀, hi₀⟩
  let J' := J.erase i₀
  have hi₀_not : i₀ ∉ J' := Finset.notMem_erase i₀ J
  have hins : insert i₀ J' = J := Finset.insert_erase hi₀
  have hcard_J' : J'.card = J.card - 1 := Finset.card_erase_of_mem hi₀
  let P' := Fintype.piFinset (fun i : Fin t ↦ if i ∈ J' then Finset.Icc 1 (k * q) else {0})
  let F : (Fin t → ℕ) → Finset ℕ := fun x' ↦
    (Finset.Icc 1 (k * q)).filter
      (fun y : ℕ ↦ b i₀ * (y : ZMod q) = - ∑ i ∈ J', b i * (x' i : ZMod q))
  have hbij :
      (fixedLeaderNonzeroSolutions q t k b J).card = (P'.sigma F).card := by
    refine Finset.card_bij (fun x _ ↦ ⟨Function.update x i₀ 0, x i₀⟩) ?_ ?_ ?_
    · intro x hx
      rw [fixedLeaderNonzeroSolutions_def, Finset.mem_filter, Fintype.mem_piFinset] at hx
      rcases hx with ⟨hx_dom, hx_sum⟩
      rw [Finset.mem_sigma, Fintype.mem_piFinset]
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp
        by_cases hi : i = i₀
        · subst hi; simp [hi₀_not]
        · rw [Function.update_of_ne hi]
          have hmem : i ∈ J' ↔ i ∈ J := by rw [← hins, Finset.mem_insert]; tauto
          simpa [hmem] using hx_dom i
      · simp only [F, Finset.mem_filter]
        have hdom₀ := hx_dom i₀; simp only [hi₀, ↓reduceIte] at hdom₀
        refine ⟨hdom₀, ?_⟩
        rw [← hins, Finset.sum_insert hi₀_not, add_eq_zero_iff_eq_neg] at hx_sum
        rw [hx_sum]; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (fun h : i = i₀ ↦ hi₀_not (h ▸ hi))]
    · rintro x₁ _ x₂ _ hEq
      rw [Sigma.mk.inj_iff] at hEq; rcases hEq with ⟨hupd, hval⟩
      ext i
      by_cases hi : i = i₀
      · subst hi; exact eq_of_heq hval
      · simpa [Function.update_of_ne hi] using congrFun hupd i
    · rintro ⟨x', y⟩ hxy
      rw [Finset.mem_sigma, Fintype.mem_piFinset] at hxy
      rcases hxy with ⟨hx'_dom, hy⟩
      simp only [F, Finset.mem_filter] at hy; rcases hy with ⟨hy_dom, hy_sum⟩
      refine ⟨Function.update x' i₀ y, ?_, ?_⟩
      · rw [fixedLeaderNonzeroSolutions_def, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i ↦ ?_, ?_⟩
        · by_cases hi : i = i₀
          · subst hi; simpa [hi₀] using hy_dom
          · rw [Function.update_of_ne hi]
            have hmem : i ∈ J ↔ i ∈ J' := by rw [← hins, Finset.mem_insert]; tauto
            simpa [hmem] using hx'_dom i
        · rw [← hins, Finset.sum_insert hi₀_not, Function.update_self]
          have hrest :
              ∑ i ∈ J', b i * (Function.update x' i₀ y i : ZMod q) =
                ∑ i ∈ J', b i * (x' i : ZMod q) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Function.update_of_ne (fun h : i = i₀ ↦ hi₀_not (h ▸ hi))]
          rw [hrest, hy_sum, neg_add_cancel]
      · have hx'₀ : x' i₀ = 0 := by simpa [hi₀_not] using hx'_dom i₀
        refine Sigma.ext ?_ (heq_of_eq (Function.update_self i₀ y x'))
        ext i; by_cases hi : i = i₀
        · subst hi; simp [hx'₀]
        · simp [Function.update_of_ne hi]
  rw [hbij, Finset.card_sigma]
  have hconst : ∑ x' ∈ P', (F x').card = ∑ _x' ∈ P', k :=
    Finset.sum_congr rfl fun x' _ ↦ card_filter_Icc_unit_mul_natCast_eq k (hb i₀ hi₀) _
  rw [hconst, Finset.sum_const, smul_eq_mul, card_piFinset_support, Nat.card_Icc,
    Nat.add_sub_cancel, hcard_J']

theorem card_fixedLeaderNonzeroSolutions_mul_eq {q t k : ℕ} [NeZero q]
    {b : Fin t → ZMod q} {J : Finset (Fin t)} (hJ : J.Nonempty)
    (hb : ∀ i ∈ J, IsUnit (b i)) :
    q * (fixedLeaderNonzeroSolutions q t k b J).card = (k * q) ^ J.card := by
  have hpos : 0 < J.card := Finset.Nonempty.card_pos hJ
  rw [card_fixedLeaderNonzeroSolutions_of_nonempty hJ hb]
  calc q * ((k * q) ^ (J.card - 1) * k)
      = (k * q) ^ (J.card - 1) * (k * q) := by ring
    _ = (k * q) ^ (J.card - 1 + 1) := (pow_succ (k * q) (J.card - 1)).symm
    _ = (k * q) ^ J.card := by rw [Nat.sub_add_cancel hpos]

/-- **Lemma 3.1 ($\mathcal{H}^*$ identity, `main.tex:182`)**: For $n \ge 1$ and $t$ unit leaders
`b : Fin t → ZMod q`, the number of nonzero congruence solutions satisfies
$q \cdot \mathcal{H}^*(n) = \binom{t}{n} (kq)^n$. -/
theorem card_nonzeroCongruenceSolutions_mul_eq {q t k n : ℕ} [NeZero q] (hn : 1 ≤ n)
    {b : Fin t → ZMod q} (hb : ∀ i, IsUnit (b i)) :
    q * (nonzeroCongruenceSolutions q t k n b).card = t.choose n * (k * q) ^ n := by
  rw [nonzeroCongruenceSolutions_def, Finset.card_sigma]
  have hconst :
      ∑ I ∈ (Finset.univ : Finset (Fin t)).powersetCard n,
          (fixedLeaderNonzeroSolutions q t k b I).card =
        ∑ _I ∈ (Finset.univ : Finset (Fin t)).powersetCard n, (k * q) ^ (n - 1) * k := by
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hcard : I.card = n := (Finset.mem_powersetCard.mp hI).2
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    rw [card_fixedLeaderNonzeroSolutions_of_nonempty hne (fun i _ ↦ hb i), hcard]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  calc q * (t.choose n * ((k * q) ^ (n - 1) * k))
      = t.choose n * ((k * q) ^ (n - 1) * (k * q)) := by ring
    _ = t.choose n * (k * q) ^ (n - 1 + 1) := by rw [← pow_succ]
    _ = t.choose n * (k * q) ^ n := by rw [Nat.sub_add_cancel hn]

/-- **Lemma 3.1 ($\mathcal{H}^*$ explicit quotient formula, `main.tex:182`)**: For $n \ge 1$ and
$t$ unit leaders `b : Fin t → ZMod q`, $\mathcal{H}^*(n) = \binom{t}{n} (kq)^n / q$. -/
theorem card_nonzeroCongruenceSolutions_eq {q t k n : ℕ} [NeZero q] (hn : 1 ≤ n)
    {b : Fin t → ZMod q} (hb : ∀ i, IsUnit (b i)) :
    (nonzeroCongruenceSolutions q t k n b).card = t.choose n * (k * q) ^ n / q := by
  rw [← card_nonzeroCongruenceSolutions_mul_eq hn hb, Nat.mul_div_right _ (NeZero.pos q)]

private lemma fixedLeaderCongruenceSolutions_eq_biUnion (q t k : ℕ) (b : Fin t → ZMod q)
    (I : Finset (Fin t)) :
    fixedLeaderCongruenceSolutions q t k b I =
      I.powerset.biUnion (fixedLeaderNonzeroSolutions q t k b) := by
  ext x
  rw [fixedLeaderCongruenceSolutions_def, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨hx_dom, hx_sum⟩
    let J := I.filter (fun i ↦ x i ≠ 0)
    refine ⟨J, Finset.mem_powerset.mpr (Finset.filter_subset _ I), ?_⟩
    rw [fixedLeaderNonzeroSolutions_def, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hiJ : i ∈ J
      · simp only [hiJ, ↓reduceIte, Finset.mem_Icc]
        rw [Finset.mem_filter] at hiJ
        have hdom := hx_dom i; simp only [hiJ.1, ↓reduceIte, Finset.mem_Iic] at hdom
        exact ⟨Nat.pos_of_ne_zero hiJ.2, hdom⟩
      · simp only [hiJ, ↓reduceIte, Finset.mem_singleton]
        by_cases hiI : i ∈ I
        · by_contra hne0; exact hiJ (Finset.mem_filter.mpr ⟨hiI, hne0⟩)
        · simpa [hiI] using hx_dom i
    · rw [← hx_sum]
      refine Finset.sum_subset (Finset.filter_subset _ I) fun i hiI hiJ ↦ ?_
      have hx0 : x i = 0 := by by_contra hne0; exact hiJ (Finset.mem_filter.mpr ⟨hiI, hne0⟩)
      simp [hx0]
  · rintro ⟨J, hJI, hxJ⟩
    rw [Finset.mem_powerset] at hJI
    rw [fixedLeaderNonzeroSolutions_def, Finset.mem_filter, Fintype.mem_piFinset] at hxJ
    rcases hxJ with ⟨hxJ_dom, hxJ_sum⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hiI : i ∈ I
      · simp only [hiI, ↓reduceIte, Finset.mem_Iic]
        have hdom := hxJ_dom i
        by_cases hiJ : i ∈ J
        · simp only [hiJ, ↓reduceIte, Finset.mem_Icc] at hdom; exact hdom.2
        · simp only [hiJ, ↓reduceIte, Finset.mem_singleton] at hdom; omega
      · have hiJ : i ∉ J := fun h ↦ hiI (hJI h)
        simpa [hiI, hiJ] using hxJ_dom i
    · rw [← hxJ_sum]
      refine (Finset.sum_subset hJI fun i _ hiJ ↦ ?_).symm
      have hdom := hxJ_dom i; simp only [hiJ, ↓reduceIte, Finset.mem_singleton] at hdom
      simp [hdom]

private lemma pairwiseDisjoint_fixedLeaderNonzeroSolutions (q t k : ℕ) (b : Fin t → ZMod q)
    (I : Finset (Fin t)) :
    (I.powerset : Set (Finset (Fin t))).PairwiseDisjoint (fixedLeaderNonzeroSolutions q t k b) := by
  intro J₁ _ J₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [fixedLeaderNonzeroSolutions_def, Finset.mem_filter, Fintype.mem_piFinset] at hx₁ hx₂
  apply hne; ext i; constructor
  · intro hi₁
    have hdom₁ := hx₁.1 i; simp only [hi₁, ↓reduceIte, Finset.mem_Icc] at hdom₁
    by_contra hi₂
    have hdom₂ := hx₂.1 i; simp only [hi₂, ↓reduceIte, Finset.mem_singleton] at hdom₂; omega
  · intro hi₂
    have hdom₂ := hx₂.1 i; simp only [hi₂, ↓reduceIte, Finset.mem_Icc] at hdom₂
    by_contra hi₁
    have hdom₁ := hx₁.1 i; simp only [hi₁, ↓reduceIte, Finset.mem_singleton] at hdom₁; omega

private lemma powerset_eq_biUnion_powersetCard {t : ℕ} (S : Finset (Fin t)) :
    S.powerset = (Finset.range (S.card + 1)).biUnion S.powersetCard := by
  ext Z; rw [Finset.mem_powerset, Finset.mem_biUnion]
  exact ⟨fun hZS ↦ ⟨Z.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card hZS)),
      Finset.mem_powersetCard.mpr ⟨hZS, rfl⟩⟩,
    fun ⟨_, _, hZ⟩ ↦ (Finset.mem_powersetCard.mp hZ).1⟩

private lemma sum_powerset_apply_card {t : ℕ} (S : Finset (Fin t)) (f : ℕ → ℕ) :
    ∑ Z ∈ S.powerset, f Z.card =
      ∑ z ∈ Finset.range (S.card + 1), S.card.choose z * f z := by
  have hdisj : (Finset.range (S.card + 1) : Set ℕ).PairwiseDisjoint S.powersetCard := by
    intro z₁ _ z₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro Z hZ₁ hZ₂
    exact hne ((Finset.mem_powersetCard.mp hZ₁).2.symm.trans (Finset.mem_powersetCard.mp hZ₂).2)
  rw [powerset_eq_biUnion_powersetCard S, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hconst : ∑ Z ∈ S.powersetCard z, f Z.card = ∑ _Z ∈ S.powersetCard z, f z :=
    Finset.sum_congr rfl fun Z hZ ↦ by rw [(Finset.mem_powersetCard.mp hZ).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

theorem card_fixedLeaderCongruenceSolutions_mul_eq {q t k : ℕ} [NeZero q]
    {b : Fin t → ZMod q} {I : Finset (Fin t)} (hb : ∀ i ∈ I, IsUnit (b i)) :
    q * (fixedLeaderCongruenceSolutions q t k b I).card = (k * q + 1) ^ I.card + (q - 1) := by
  have hpos : 1 ≤ q := NeZero.one_le
  rw [fixedLeaderCongruenceSolutions_eq_biUnion,
    Finset.card_biUnion (pairwiseDisjoint_fixedLeaderNonzeroSolutions q t k b I),
    Finset.mul_sum]
  have hmem_empty : (∅ : Finset (Fin t)) ∈ I.powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset I)
  rw [← Finset.add_sum_erase _ _ hmem_empty, card_fixedLeaderNonzeroSolutions_empty, mul_one]
  have herase :
      ∑ J ∈ I.powerset.erase ∅, q * (fixedLeaderNonzeroSolutions q t k b J).card =
        ∑ J ∈ I.powerset.erase ∅, (k * q) ^ J.card := by
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [Finset.mem_erase, Finset.mem_powerset] at hJ
    exact card_fixedLeaderNonzeroSolutions_mul_eq
      (Finset.nonempty_iff_ne_empty.mpr hJ.1) (fun i hi ↦ hb i (hJ.2 hi))
  rw [herase]
  have hbinom : (k * q + 1) ^ I.card = ∑ J ∈ I.powerset, (k * q) ^ J.card := by
    rw [sum_powerset_apply_card I (fun s ↦ (k * q) ^ s), add_pow]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [mul_comm]
  rw [hbinom, ← Finset.add_sum_erase _ _ hmem_empty, Finset.card_empty, pow_zero]
  omega

theorem card_fixedLeaderCongruenceSolutions_eq {q t k : ℕ} [NeZero q]
    {b : Fin t → ZMod q} {I : Finset (Fin t)} (hb : ∀ i ∈ I, IsUnit (b i)) :
    (fixedLeaderCongruenceSolutions q t k b I).card = ((k * q + 1) ^ I.card + (q - 1)) / q := by
  rw [← card_fixedLeaderCongruenceSolutions_mul_eq hb, Nat.mul_div_right _ (NeZero.pos q)]

/-- **Lemma 3.1 (`\label{lemma}`, multiplicative form, `main.tex:179-184`)**: Given $t$ unit
leaders $b_1, \dots, b_t \in \mathbb{Z}_q^{\times}$, the number $\mathcal{H}(n)$ of $n$-leader
congruence solutions in $\{0, 1, \dots, kq\}^n$ satisfies
$q \cdot \mathcal{H}(n) = \binom{t}{n} \left((kq + 1)^n + q - 1\right)$. -/
theorem lemma_3_1_mul_eq {q t k n : ℕ} [NeZero q]
    {b : Fin t → ZMod q} (hb : ∀ i, IsUnit (b i)) :
    q * (congruenceSolutions q t k n b).card = t.choose n * ((k * q + 1) ^ n + (q - 1)) := by
  rw [congruenceSolutions_def, Finset.card_sigma, Finset.mul_sum]
  have hconst :
      ∑ I ∈ (Finset.univ : Finset (Fin t)).powersetCard n,
          q * (fixedLeaderCongruenceSolutions q t k b I).card =
        ∑ _I ∈ (Finset.univ : Finset (Fin t)).powersetCard n, ((k * q + 1) ^ n + (q - 1)) := by
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [card_fixedLeaderCongruenceSolutions_mul_eq (fun i _ ↦ hb i),
      (Finset.mem_powersetCard.mp hI).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- **Lemma 3.1 (`\label{lemma}`, `main.tex:179-184`)**: Given $t$ unit leaders
$b_1, \dots, b_t \in \mathbb{Z}_q^{\times}$,
$\mathcal{H}(n, \mathbf{b}, \mathbf{x}) =
  \frac{1}{q}\binom{t}{n}\left((kq + 1)^n + q - 1\right)$. -/
theorem lemma_3_1_eq {q t k n : ℕ} [NeZero q]
    {b : Fin t → ZMod q} (hb : ∀ i, IsUnit (b i)) :
    (congruenceSolutions q t k n b).card = t.choose n * ((k * q + 1) ^ n + (q - 1)) / q := by
  rw [← lemma_3_1_mul_eq hb, Nat.mul_div_right _ (NeZero.pos q)]

end Lemma3_1

/-! ### 3. Section 3.2: Theorem 3.2 and Disproof of Literal Even-$r$ Formula -/

section Theorem3_2

instance instDecidableIsZModEquidistributed (n : ℕ) [NeZero n] (A : Multiset (ZMod n)) :
    Decidable (IsZModEquidistributed n A) :=
  decidable_of_iff
    (∀ m₁ m₂ : ZMod n, zmodSubsetSumCount n A m₁ = zmodSubsetSumCount n A m₂)
    (isZModEquidistributed_iff n A).symm

instance instDecidableIsFinsetEquidistributedMod (n : ℕ) [NeZero n] (S : Finset (ZMod n)) :
    Decidable (IsFinsetEquidistributedMod n S) :=
  decidable_of_iff (IsZModEquidistributed n S.val) (isFinsetEquidistributedMod_iff n S).symm

/-- The finite set of all non-empty subsets $A \subseteq \mathbb{Z}_q^{\times}$ having non-empty
subset sums equally distributed modulo $q$ (`main.tex:168, 187`). -/
def equidistributedUnitsSubsets (q : ℕ) [NeZero q] : Finset (Finset (ZMod q)) :=
  (zmodUnitsFinset q).powerset.filter (fun A ↦ A.Nonempty ∧ IsFinsetEquidistributedMod q A)

lemma equidistributedUnitsSubsets_def (q : ℕ) [NeZero q] :
    equidistributedUnitsSubsets q =
      (zmodUnitsFinset q).powerset.filter
        (fun A ↦ A.Nonempty ∧ IsFinsetEquidistributedMod q A) := by rfl

@[simp, grind =]
theorem mem_equidistributedUnitsSubsets_iff {q : ℕ} [NeZero q] {A : Finset (ZMod q)} :
    A ∈ equidistributedUnitsSubsets q ↔
      A ⊆ zmodUnitsFinset q ∧ A.Nonempty ∧ IsFinsetEquidistributedMod q A := by
  rw [equidistributedUnitsSubsets_def, Finset.mem_filter, Finset.mem_powerset]

/-- The count $\mathcal{E}(q)$ of non-empty subsets $A \subseteq \mathbb{Z}_q^{\times}$ having
non-empty subset sums equally distributed modulo $q$ (`main.tex:168, 187`). -/
def equidistributedUnitsSubsetCount (q : ℕ) [NeZero q] : ℕ :=
  (equidistributedUnitsSubsets q).card

lemma equidistributedUnitsSubsetCount_def (q : ℕ) [NeZero q] :
    equidistributedUnitsSubsetCount q = (equidistributedUnitsSubsets q).card := by rfl

/-! #### Case 1 (`main.tex:193-197`): Odd-$r$ Binomial Double Sum and Configuration Count -/

private lemma sum_choose_inner_odd_order_eq (q r m : ℕ) :
    ∑ z ∈ Finset.range (m + 1), m.choose z * ((2 ^ r) ^ z + (q - 1)) =
      (2 ^ r + 1) ^ m + (q - 1) * 2 ^ m := by
  have hsplit :
      (∑ z ∈ Finset.range (m + 1), m.choose z * ((2 ^ r) ^ z + (q - 1))) =
        (∑ z ∈ Finset.range (m + 1), m.choose z * (2 ^ r) ^ z) +
          ∑ z ∈ Finset.range (m + 1), m.choose z * (q - 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hsplit]; congr 1
  · rw [add_pow]; exact Finset.sum_congr rfl fun z _ ↦ by simp [mul_comm]
  · rw [← Finset.sum_mul, Nat.sum_range_choose, mul_comm]

/-- **Theorem 3.2, Case 1 binomial double-sum identity (`main.tex:195-197`)**:
$\sum_{v=0}^t \binom{t}{v} \sum_{z=0}^{t-v} \binom{t-v}{z} ((2^r)^z + (q - 1)) =
  (2^r + 2)^t + (q - 1) \cdot 3^t$. -/
theorem sum_choose_double_odd_order_eq (q r t : ℕ) :
    ∑ v ∈ Finset.range (t + 1),
        t.choose v *
          (∑ z ∈ Finset.range (t - v + 1), (t - v).choose z * ((2 ^ r) ^ z + (q - 1))) =
      (2 ^ r + 2) ^ t + (q - 1) * 3 ^ t := by
  have hinner :
      (∑ v ∈ Finset.range (t + 1),
          t.choose v *
            (∑ z ∈ Finset.range (t - v + 1), (t - v).choose z * ((2 ^ r) ^ z + (q - 1)))) =
        (∑ v ∈ Finset.range (t + 1), t.choose v * (2 ^ r + 1) ^ (t - v)) +
          (q - 1) * ∑ v ∈ Finset.range (t + 1), t.choose v * 2 ^ (t - v) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [sum_choose_inner_odd_order_eq]; ring
  rw [hinner]; congr 1
  · rw [show 2 ^ r + 2 = 1 + (2 ^ r + 1) by omega, add_pow]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [mul_comm]
  · congr 1; conv_rhs => rw [show (3 : ℕ) = 1 + 2 from rfl, add_pow]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [mul_comm]

private lemma dvd_two_pow_pow_add_pred {q r : ℕ} (hq : 1 ≤ q) (hdvd : q ∣ 2 ^ r - 1) (z : ℕ) :
    q ∣ (2 ^ r) ^ z + (q - 1) := by
  have : NeZero q := ⟨by omega⟩
  have hge : 1 ≤ (2 ^ r) ^ z := Nat.one_le_pow z (2 ^ r) Nat.one_le_two_pow
  rw [show (2 ^ r) ^ z + (q - 1) = ((2 ^ r) ^ z - 1) + q by omega]
  refine Nat.dvd_add ?_ (dvd_refl q)
  rw [← ZMod.natCast_eq_zero_iff]
  have h2r : ((2 ^ r : ℕ) : ZMod q) = 1 := by
    have h0 : ((2 ^ r - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one, sub_eq_zero] at h0; exact h0
  rw [Nat.cast_sub hge, Nat.cast_pow, h2r, one_pow, Nat.cast_one, sub_self]

private lemma sum_div_eq_div_sum {α : Type*} (s : Finset α) (f : α → ℕ) (q : ℕ)
    (hdvd : ∀ x ∈ s, q ∣ f x) :
    (∑ x ∈ s, f x / q) = (∑ x ∈ s, f x) / q := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hmul : (∑ x ∈ s, f x / q) * q = ∑ x ∈ s, f x := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x hx ↦ Nat.div_mul_cancel (hdvd x hx)
    rw [← hmul, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hq0)]

/-- **Theorem 3.2, Case 1 quotient sum evaluation (`main.tex:195-197`)**: When $q \ge 1$ divides
$2^r - 1$,
$\sum_{v=0}^t \binom{t}{v} \sum_{z=0}^{t-v} \frac{1}{q}\binom{t-v}{z}((2^r)^z + q - 1) - 1 =
  \frac{1}{q}\left((2^r + 2)^t + (q - 1)\cdot 3^t\right) - 1$. -/
theorem theorem_3_2_odd_formula_binomial_eval {q r t : ℕ} (hq : 1 ≤ q) (hdvd : q ∣ 2 ^ r - 1) :
    (∑ v ∈ Finset.range (t + 1),
        t.choose v *
          (∑ z ∈ Finset.range (t - v + 1),
            (t - v).choose z * ((2 ^ r) ^ z + (q - 1)) / q)) - 1 =
      ((2 ^ r + 2) ^ t + (q - 1) * 3 ^ t) / q - 1 := by
  congr 1
  have houter :
      (∑ v ∈ Finset.range (t + 1),
          t.choose v *
            (∑ z ∈ Finset.range (t - v + 1),
              (t - v).choose z * ((2 ^ r) ^ z + (q - 1)) / q)) =
        ∑ v ∈ Finset.range (t + 1),
          (t.choose v *
            ∑ z ∈ Finset.range (t - v + 1),
              (t - v).choose z * ((2 ^ r) ^ z + (q - 1))) / q := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hinner_dvd : ∀ z ∈ Finset.range (t - v + 1),
        q ∣ (t - v).choose z * ((2 ^ r) ^ z + (q - 1)) :=
      fun z _ ↦ dvd_mul_of_dvd_right (dvd_two_pow_pow_add_pred hq hdvd z) _
    rw [sum_div_eq_div_sum _ _ q hinner_dvd]
    exact (Nat.mul_div_assoc (t.choose v) (Finset.dvd_sum hinner_dvd)).symm
  rw [houter, sum_div_eq_div_sum, sum_choose_double_odd_order_eq]
  intro v _
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun z _ ↦ ?_) _
  exact dvd_mul_of_dvd_right (dvd_two_pow_pow_add_pred hq hdvd z) _

/-- The finite set of non-empty valid odd-order signed-block configurations $(V, Z, x)$ for $t$
leaders `b : Fin t → ZMod q` (`main.tex:193-197`), where `V ⊆ Fin t` is the set of leaders
appearing as a full pair $B_i \cup B_{i'}$, `Z ⊆ Fin t \ V` is the set of leaders appearing as a
single signed block $B_i$, $(V, Z) \ne (\emptyset, \emptyset)$, and
`x ∈ fixedLeaderCongruenceSolutions q t ((2 ^ orderOfTwoMod q - 1) / q) b Z`. -/
noncomputable def validOddOrderBlockSubsets (q t : ℕ) (b : Fin t → ZMod q) :
    Finset (Σ _VZ : (Σ _V : Finset (Fin t), Finset (Fin t)), Fin t → ℕ) :=
  (((Finset.univ : Finset (Fin t)).powerset.sigma
      (fun V ↦ (Finset.univ \ V).powerset)).filter
    (fun VZ ↦ VZ.1.Nonempty ∨ VZ.2.Nonempty)).sigma
    (fun VZ ↦
      fixedLeaderCongruenceSolutions q t ((2 ^ orderOfTwoMod q - 1) / q) b VZ.2)

lemma validOddOrderBlockSubsets_def (q t : ℕ) (b : Fin t → ZMod q) :
    validOddOrderBlockSubsets q t b =
      (((Finset.univ : Finset (Fin t)).powerset.sigma
          (fun V ↦ (Finset.univ \ V).powerset)).filter
        (fun VZ ↦ VZ.1.Nonempty ∨ VZ.2.Nonempty)).sigma
        (fun VZ ↦
          fixedLeaderCongruenceSolutions q t ((2 ^ orderOfTwoMod q - 1) / q) b VZ.2) := by rfl

/-- **Theorem 3.2, Case 1 configuration count (`main.tex:188, 193-197`)**: For nonzero `q` and any
$t$ unit leaders `b : Fin t → ZMod q`, the number of non-empty valid odd-order signed-block
configurations equals `((2 ^ orderOfTwoMod q + 2) ^ t + (q - 1) * 3 ^ t) / q - 1`. -/
theorem card_validOddOrderBlockSubsets_eq {q t : ℕ} [NeZero q]
    {b : Fin t → ZMod q} (hb : ∀ i, IsUnit (b i)) :
    (validOddOrderBlockSubsets q t b).card =
      ((2 ^ orderOfTwoMod q + 2) ^ t + (q - 1) * 3 ^ t) / q - 1 := by
  let r := orderOfTwoMod q
  let k := (2 ^ r - 1) / q
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hdvd : q ∣ 2 ^ r - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_two, Nat.cast_one,
      two_pow_orderOfTwoMod_eq_one, sub_self]
  have hkq : k * q + 1 = 2 ^ r := by
    have hmul : k * q = 2 ^ r - 1 := Nat.div_mul_cancel hdvd; omega
  let S := (Finset.univ : Finset (Fin t)).powerset.sigma (fun V ↦ (Finset.univ \ V).powerset)
  let F : (Σ _V : Finset (Fin t), Finset (Fin t)) → Finset (Fin t → ℕ) :=
    fun VZ ↦ fixedLeaderCongruenceSolutions q t k b VZ.2
  have h0_mem : (⟨∅, ∅⟩ : Σ _V : Finset (Fin t), Finset (Fin t)) ∈ S := by simp [S]
  have hfilter :
      S.filter (fun VZ ↦ VZ.1.Nonempty ∨ VZ.2.Nonempty) = S.erase ⟨∅, ∅⟩ := by
    ext ⟨V, Z⟩
    rw [Finset.mem_filter, Finset.mem_erase, ne_eq, Sigma.mk.inj_iff, heq_eq_eq,
      Finset.nonempty_iff_ne_empty, Finset.nonempty_iff_ne_empty]; tauto
  rw [validOddOrderBlockSubsets_def]
  change ((S.filter (fun VZ ↦ VZ.1.Nonempty ∨ VZ.2.Nonempty)).sigma F).card = _
  rw [hfilter, Finset.card_sigma]
  have hF0 : (F ⟨∅, ∅⟩).card = 1 := by
    dsimp [F]
    rw [card_fixedLeaderCongruenceSolutions_eq (fun i _ ↦ hb i), Finset.card_empty, pow_zero]
    have hq_pos : 1 ≤ q := NeZero.one_le
    rw [show 1 + (q - 1) = q by omega, Nat.div_self (NeZero.pos q)]
  have htot :
      (∑ VZ ∈ S.erase ⟨∅, ∅⟩, (F VZ).card) + 1 = ∑ VZ ∈ S, (F VZ).card := by
    rw [← hF0, add_comm]
    exact Finset.add_sum_erase S (fun VZ ↦ (F VZ).card) h0_mem
  have hS_sum :
      ∑ VZ ∈ S, (F VZ).card =
        ∑ v ∈ Finset.range (t + 1),
          t.choose v *
            (∑ z ∈ Finset.range (t - v + 1),
              (t - v).choose z * ((2 ^ r) ^ z + (q - 1)) / q) := by
    rw [Finset.sum_sigma]
    have hinner_eq :
        ∀ V : Finset (Fin t),
          ∑ Z ∈ (Finset.univ \ V).powerset, (F ⟨V, Z⟩).card =
            ∑ z ∈ Finset.range (t - V.card + 1),
              (t - V.card).choose z * ((2 ^ r) ^ z + (q - 1)) / q := by
      intro V
      have hcard_compl : (Finset.univ \ V).card = t - V.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hcongr :
          ∑ Z ∈ (Finset.univ \ V).powerset, (F ⟨V, Z⟩).card =
            ∑ Z ∈ (Finset.univ \ V).powerset, (((2 ^ r) ^ Z.card + (q - 1)) / q) := by
        refine Finset.sum_congr rfl fun Z _ ↦ ?_
        dsimp [F]; rw [card_fixedLeaderCongruenceSolutions_eq (fun i _ ↦ hb i), hkq]
      rw [hcongr, sum_powerset_apply_card (Finset.univ \ V) (fun z ↦ ((2 ^ r) ^ z + (q - 1)) / q),
        hcard_compl]
      exact Finset.sum_congr rfl fun z _ ↦
        (Nat.mul_div_assoc _ (dvd_two_pow_pow_add_pred NeZero.one_le hdvd z)).symm
    have hV_sum :
        (∑ V ∈ (Finset.univ : Finset (Fin t)).powerset,
            ∑ Z ∈ (Finset.univ \ V).powerset, (F ⟨V, Z⟩).card) =
          ∑ V ∈ (Finset.univ : Finset (Fin t)).powerset,
            ∑ z ∈ Finset.range (t - V.card + 1),
              (t - V.card).choose z * ((2 ^ r) ^ z + (q - 1)) / q :=
      Finset.sum_congr rfl fun V _ ↦ hinner_eq V
    rw [hV_sum,
      sum_powerset_apply_card (Finset.univ : Finset (Fin t))
        (fun v ↦ ∑ z ∈ Finset.range (t - v + 1), (t - v).choose z * ((2 ^ r) ^ z + (q - 1)) / q),
      Finset.card_univ, Fintype.card_fin]
  rw [← theorem_3_2_odd_formula_binomial_eval NeZero.one_le hdvd, ← hS_sum, ← htot,
    Nat.add_sub_cancel]

/-! #### Case 2 (`main.tex:198-201`): Even-$r$ Binomial Sum, Coset Unions, and $q = 5$ Disproof -/

/-- **Theorem 3.2, Case 2 binomial sum evaluation (`main.tex:199-200`)**:
$\sum_{z=1}^t \binom{t}{z} (2^{r/2})^z = (2^{r/2} + 1)^t - 1$. -/
theorem theorem_3_2_even_formula_binomial_eval (r t : ℕ) :
    ∑ z ∈ Finset.Icc 1 t, t.choose z * (2 ^ (r / 2)) ^ z = (2 ^ (r / 2) + 1) ^ t - 1 := by
  have h1 : 1 ≤ (2 ^ (r / 2) + 1) ^ t := Nat.one_le_pow t _ (Nat.succ_pos _)
  have hsplit : Finset.range (t + 1) = insert 0 (Finset.Icc 1 t) := by
    ext z; rw [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hnotMem : (0 : ℕ) ∉ Finset.Icc 1 t := by simp
  have hbinom :
      (2 ^ (r / 2) + 1) ^ t =
        1 + ∑ z ∈ Finset.Icc 1 t, t.choose z * (2 ^ (r / 2)) ^ z := by
    rw [add_pow, hsplit, Finset.sum_insert hnotMem]
    simp only [pow_zero, Nat.sub_zero, one_pow, Nat.choose_zero_right, mul_one]
    congr 1; exact Finset.sum_congr rfl fun z _ ↦ by simp [mul_comm]
  omega

/-- The finite set of non-empty valid even-order sign assignment families $(Z, \varepsilon)$ for
$t$ leaders (`main.tex:199-200`), where `Z ⊆ Fin t` is non-empty and for each `i ∈ Z`,
`ε i : Fin (r / 2) → Bool` assigns the $r/2$ periodic signs of block $B_i$. -/
def validEvenOrderSignFamilies (r t : ℕ) :
    Finset (Σ _Z : Finset (Fin t), Fin t → (Fin (r / 2) → Bool)) :=
  ((Finset.univ : Finset (Fin t)).powerset.erase ∅).sigma
    (fun Z ↦ Fintype.piFinset (fun i : Fin t ↦ if i ∈ Z then Finset.univ else {fun _ ↦ false}))

lemma validEvenOrderSignFamilies_def (r t : ℕ) :
    validEvenOrderSignFamilies r t =
      ((Finset.univ : Finset (Fin t)).powerset.erase ∅).sigma
        (fun Z ↦
          Fintype.piFinset (fun i : Fin t ↦ if i ∈ Z then Finset.univ else {fun _ ↦ false})) := by
  rfl

/-- **Theorem 3.2, Case 2 sign-family count (`main.tex:199-200`)**: The number of non-empty
even-order sign assignment families $(Z, \varepsilon)$ is $(2^{r/2} + 1)^t - 1$. -/
theorem card_validEvenOrderSignFamilies_eq (r t : ℕ) :
    (validEvenOrderSignFamilies r t).card = (2 ^ (r / 2) + 1) ^ t - 1 := by
  rw [validEvenOrderSignFamilies_def, Finset.card_sigma]
  have hmem_empty : (∅ : Finset (Fin t)) ∈ (Finset.univ : Finset (Fin t)).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hsum :
      (∑ Z ∈ (Finset.univ : Finset (Fin t)).powerset, (2 ^ (r / 2)) ^ Z.card) =
        (2 ^ (r / 2) + 1) ^ t := by
    rw [sum_powerset_apply_card (Finset.univ : Finset (Fin t)) (fun z ↦ (2 ^ (r / 2)) ^ z),
      Finset.card_univ, Fintype.card_fin, add_pow]
    exact Finset.sum_congr rfl fun z _ ↦ by simp [mul_comm]
  have htot :
      1 + (∑ Z ∈ (Finset.univ : Finset (Fin t)).powerset.erase ∅,
          (Fintype.piFinset (fun i : Fin t ↦
            if i ∈ Z then (Finset.univ : Finset (Fin (r / 2) → Bool))
            else {fun _ ↦ false})).card) =
        (2 ^ (r / 2) + 1) ^ t := by
    rw [← hsum, ← Finset.add_sum_erase _ _ hmem_empty, Finset.card_empty, pow_zero]
    congr 1
    refine Finset.sum_congr rfl fun Z _ ↦ ?_
    rw [card_piFinset_support, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_fin, Fintype.card_bool]
  omega

/-- The finite set of distinct non-empty subsets of $\mathbb{Z}_q^{\times}$ formed as unions of
coset blocks `cosetPowTwoFinset q (b i)` for a family of leaders `b : Fin t → ZMod q`. -/
noncomputable def nonemptyCosetBlockUnions (q t : ℕ) (b : Fin t → ZMod q) :
    Finset (Finset (ZMod q)) :=
  ((Finset.univ : Finset (Fin t)).powerset.erase ∅).image
    (fun Z ↦ Z.biUnion (fun i ↦ cosetPowTwoFinset q (b i)))

lemma nonemptyCosetBlockUnions_def (q t : ℕ) (b : Fin t → ZMod q) :
    nonemptyCosetBlockUnions q t b =
      ((Finset.univ : Finset (Fin t)).powerset.erase ∅).image
        (fun Z ↦ Z.biUnion (fun i ↦ cosetPowTwoFinset q (b i))) := by rfl

/-- Because all $2^{r/2}$ valid sign assignments for leader $b_i$ produce the same underlying set
`cosetPowTwoFinset q (b i)` (`toFinset_signedPowTwoBlock_eq_cosetPowTwoFinset_of_even`), the
number of distinct non-empty subsets formed as unions of coset blocks from $t$ pairwise disjoint
leader orbits is $2^t - 1$. -/
theorem card_nonemptyCosetBlockUnions_of_even {q t : ℕ} (hq : Odd q)
    {b : Fin t → ZMod q}
    (hdisj :
      Pairwise (fun i j ↦ Disjoint (cosetPowTwoFinset q (b i)) (cosetPowTwoFinset q (b j)))) :
    (nonemptyCosetBlockUnions q t b).card = 2 ^ t - 1 := by
  rw [nonemptyCosetBlockUnions_def]
  have hinj :
      Function.Injective
        (fun Z : Finset (Fin t) ↦ Z.biUnion (fun i ↦ cosetPowTwoFinset q (b i))) := by
    intro Z₁ Z₂ hEq; dsimp at hEq; ext i
    have hmem : ∀ Z : Finset (Fin t),
        b i ∈ Z.biUnion (fun j ↦ cosetPowTwoFinset q (b j)) ↔ i ∈ Z := by
      intro Z; rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨j, hjZ, hbij⟩
        by_cases hij : i = j
        · exact hij ▸ hjZ
        · exact (Finset.disjoint_left.mp (hdisj hij)
            (self_mem_cosetPowTwoFinset hq (b i)) hbij).elim
      · intro hiZ; exact ⟨i, hiZ, self_mem_cosetPowTwoFinset hq (b i)⟩
    rw [← hmem Z₁, hEq, hmem Z₂]
  rw [Finset.card_image_of_injective _ hinj,
    Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
    Finset.card_powerset, Finset.card_univ, Fintype.card_fin]

/-! #### Explicit Counterexample at $q = 5$ Refuting the Literal Even-$r$ Formula of Theorem 3.2 -/

private lemma isPrimePow_five : IsPrimePow 5 := Nat.Prime.isPrimePow (by decide)

private lemma odd_five : Odd 5 := by decide

private lemma totient_five : (5 : ℕ).totient = 4 := by decide

theorem orderOfTwoMod_five : orderOfTwoMod 5 = 4 := by
  rw [orderOfTwoMod_def, orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm1 hm2 ↦ ?_⟩
  have hmem : m ∈ Finset.Ico 1 4 := Finset.mem_Ico.mpr ⟨hm2, hm1⟩
  revert m; decide

theorem even_orderOfTwoMod_five : Even (orderOfTwoMod 5) := by
  rw [orderOfTwoMod_five]; decide

theorem equidistributedUnitsSubsets_five :
    equidistributedUnitsSubsets 5 = {zmodUnitsFinset 5} := by
  ext A; rw [mem_equidistributedUnitsSubsets_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hA_sub, hA_ne, hA_eq⟩
    rw [isFinsetEquidistributedMod_iff] at hA_eq
    have hdvd : orderOfTwoMod 5 ∣ A.card := by
      simpa using orderOfTwoMod_dvd_card_of_isZModEquidistributed (by decide : 3 ≤ 5) hA_eq
    rw [orderOfTwoMod_five] at hdvd
    apply Finset.eq_of_subset_of_card_le hA_sub
    rw [card_zmodUnitsFinset, totient_five]
    exact Nat.le_of_dvd hA_ne.card_pos hdvd
  · rintro rfl
    refine ⟨Finset.Subset.refl _, ?_, nonemptySubsetSums_units_equidistributed odd_five⟩
    rw [← Finset.card_pos, card_zmodUnitsFinset, totient_five]; decide

theorem equidistributedUnitsSubsetCount_five :
    equidistributedUnitsSubsetCount 5 = 1 := by
  rw [equidistributedUnitsSubsetCount_def, equidistributedUnitsSubsets_five,
    Finset.card_singleton]

/-- **Counterexample to the literal even-$r$ formula of Theorem 3.2 at $q = 5$
(`main.tex:186-190, 198-201`)**:
For the odd prime power $q = 5$, $r = \mathrm{orderOfTwoMod}(5) = 4$ is even and
$\varphi(5) = 4$, so $t = \varphi(5)/r = 1$. The only non-empty equidistributed subset of
$\mathbb{Z}_5^{\times} = \{1, 2, 3, 4\}$ is $\mathbb{Z}_5^{\times}$ itself, giving
$\mathcal{E}(5) = 1 = 2^t - 1$, whereas the literal even-$r$ formula
$(2^{r/2} + 1)^{\varphi(q)/r} - 1$ of Theorem 3.2 (`main.tex:189`) evaluates to
$(2^2 + 1)^1 - 1 = 4 \ne 1$. -/
theorem counterexample_theorem_3_2_q5 :
    IsPrimePow 5 ∧ Odd 5 ∧ Even (orderOfTwoMod 5) ∧
    equidistributedUnitsSubsetCount 5 = 1 ∧
    (2 ^ (orderOfTwoMod 5 / 2) + 1) ^ ((5 : ℕ).totient / orderOfTwoMod 5) - 1 = 4 ∧
    equidistributedUnitsSubsetCount 5 ≠
      (2 ^ (orderOfTwoMod 5 / 2) + 1) ^ ((5 : ℕ).totient / orderOfTwoMod 5) - 1 := by
  refine ⟨isPrimePow_five, odd_five, even_orderOfTwoMod_five,
    equidistributedUnitsSubsetCount_five, ?_, ?_⟩
  · rw [orderOfTwoMod_five, totient_five]; rfl
  · rw [equidistributedUnitsSubsetCount_five, orderOfTwoMod_five, totient_five]; decide

/-- **Public disproof of the literal even-$r$ case of Theorem 3.2 (`\label{count}`,
`main.tex:186-190`)**: The universal claim that for every odd prime power $q$ with even
$r = \mathrm{orderOfTwoMod}(q)$, $\mathcal{E}(q) = (2^{r/2} + 1)^{\varphi(q)/r} - 1$, is false. -/
theorem not_theorem_3_2_even_literal :
    ¬ (∀ (q : ℕ) [NeZero q], IsPrimePow q → Odd q → Even (orderOfTwoMod q) →
        equidistributedUnitsSubsetCount q =
          (2 ^ (orderOfTwoMod q / 2) + 1) ^ (q.totient / orderOfTwoMod q) - 1) := by
  intro h
  exact counterexample_theorem_3_2_q5.2.2.2.2.2
    (h 5 isPrimePow_five odd_five even_orderOfTwoMod_five)

/-- **Non-vacuity witness for the standing hypotheses of Theorem 3.2 (`main.tex:187`)**: There
exist odd prime powers $q$ satisfying the even-order hypotheses (`q = 5`, `r = 4`) as well as odd
prime powers $q$ satisfying the odd-order hypotheses (`q = 7`, `r = 3`). -/
theorem theorem_3_2_hypotheses_nonempty :
    (∃ (q : ℕ) (_ : NeZero q), IsPrimePow q ∧ Odd q ∧ Even (orderOfTwoMod q)) ∧
    (∃ (q : ℕ) (_ : NeZero q), IsPrimePow q ∧ Odd q ∧ Odd (orderOfTwoMod q)) := by
  refine ⟨⟨5, inferInstance, isPrimePow_five, odd_five, even_orderOfTwoMod_five⟩,
    ⟨7, inferInstance, Nat.Prime.isPrimePow (by decide), by decide, ?_⟩⟩
  have h7 : orderOfTwoMod 7 = 3 := by
    rw [orderOfTwoMod_def, orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm1 hm2 ↦ ?_⟩
    have hmem : m ∈ Finset.Ico 1 3 := Finset.mem_Ico.mpr ⟨hm2, hm1⟩
    revert m; decide
  rw [h7]; decide

end Theorem3_2

end Papers.arxiv_2304_14141
