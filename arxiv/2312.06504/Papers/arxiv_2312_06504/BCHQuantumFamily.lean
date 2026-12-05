module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.LisonekLengthening
public import TauCeti.InformationTheory.Coding.Krawtchouk

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BCH Quantum Code Family, Length-39 Splitting, and Errata Counterexamples

This module formalizes the BCH-based quantum code family from Section 4.2, the length-`39`
`ω`-constacyclic splitting example from Section 4.3, and the two verified errata counterexamples
for `arXiv:2312.06504v1`:

* **Section 4.2, unnumbered Theorem** (`exists_quantum_code_five_mul_three_pow_add_one`): for
  every integer `i ≥ 1`, lengthening the cyclic code of length `5 * 3 ^ i` over `𝔽₄` with
  defining set `A_i = {0} ∪ {s ∈ ZMod (5 * 3 ^ i) | s mod 15 ∈ Z(1) ∪ Z(2) ∪ Z(3)}` produces an
  `[[5 * 3 ^ i + 1, 3 ^ i - 1, d ≥ 6]]₂` binary quantum stabilizer code (correcting the
  misprinted dimension `3 ^ i + 1` in the theorem statement to `3 ^ i - 1` from the proof).
* **Section 4.3, Example** (`example_length_39_splitting`): verification that
  `X = Z(13)`, `S₁ = Z(1) ∪ Z(7) ∪ Z(19)`, and `S₂ = Z(10) ∪ Z(25) ∪ Z(58)` form a splitting
  of `Ω_ω` modulo `117` under `μ_{-2}` with `|X| = 3`.
* **Erratum 1 (`README.md#formalization-notes`)** (`not_exists_quantum_code_16_4_6`): linear
  programming disproof
  via the symplectic MacWilliams identity and quaternary Krawtchouk polynomials showing that no
  `[[16, 4, d ≥ 6]]₂` binary stabilizer code exists.
* **Erratum 2 (`README.md#formalization-notes`)** (`not_isPermutationEquivalent_duadic_omega_five`):
  explicit
  counterexample at length `n = 5` (`a = ω`) showing that the even-like duadic `ω`-constacyclic
  codes `D₁` and `D₂` associated with a `μ_{-2}`-splitting of `Ω_ω` need not be permutation
  equivalent.

## Main declarations

* `Papers.arxiv_2312_06504.exists_quantum_code_five_mul_three_pow_add_one`
* `Papers.arxiv_2312_06504.example_length_39_splitting`
* `Papers.arxiv_2312_06504.not_exists_quantum_code_16_4_6`
* `Papers.arxiv_2312_06504.not_isPermutationEquivalent_duadic_omega_five`

## Source correspondence

* Section 4.2 (`[[(5 * 3^i) + 1, 3^i - 1, d ≥ 6]]_2`):
  `exists_quantum_code_five_mul_three_pow_add_one`.
* Section 4.3 (`n = 39` splitting of `Ω_ω`): `example_length_39_splitting`.
* `README.md#formalization-notes`: `not_exists_quantum_code_16_4_6`,
  `not_isPermutationEquivalent_duadic_omega_five`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Section 4.2: Infinite BCH-derived family `[[5 * 3 ^ i + 1, 3 ^ i - 1, d ≥ 6]]₂` -/

section BCHQuantumFamily

private def bchBaseSet15 : Finset (ZMod 15) := {1, 4, 2, 8, 3, 12}

private lemma five_mul_three_pow_pos (i : ℕ) : 0 < 5 * 3 ^ i :=
  Nat.mul_pos (by decide) (pow_pos (by decide) i)

private lemma orderOf_one_mul_five_mul_three_pow_eq {i : ℕ} (hi : 1 ≤ i) :
    orderOf (1 : GF4ˣ) * (5 * 3 ^ i) = 15 * 3 ^ (i - 1) := by
  rw [orderOf_one, one_mul]
  conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
  ring

private noncomputable def mod15Hom {i : ℕ} (hi : 1 ≤ i) :
    ZMod (orderOf (1 : GF4ˣ) * (5 * 3 ^ i)) →+* ZMod 15 :=
  ZMod.castHom ⟨3 ^ (i - 1), orderOf_one_mul_five_mul_three_pow_eq hi⟩ (ZMod 15)

private lemma mod15Hom_apply {i : ℕ} (hi : 1 ≤ i)
    (s : ZMod (orderOf (1 : GF4ˣ) * (5 * 3 ^ i))) :
    mod15Hom hi s = ((s.val % 15 : ℕ) : ZMod 15) := by
  have : NeZero (orderOf (1 : GF4ˣ) * (5 * 3 ^ i)) :=
    neZero_orderOf_mul (five_mul_three_pow_pos i) (1 : GF4ˣ)
  rw [mod15Hom, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_mod]

private noncomputable def bchDefSet (i : ℕ) :
    Finset (ZMod (orderOf (1 : GF4ˣ) * (5 * 3 ^ i))) := by
  have : NeZero (orderOf (1 : GF4ˣ) * (5 * 3 ^ i)) :=
    neZero_orderOf_mul (five_mul_three_pow_pos i) (1 : GF4ˣ)
  exact Finset.univ.filter fun s ↦ s = 0 ∨ ((s.val % 15 : ℕ) : ZMod 15) ∈ bchBaseSet15

private lemma mem_bchDefSet_iff {i : ℕ} (s : ZMod (orderOf (1 : GF4ˣ) * (5 * 3 ^ i))) :
    s ∈ bchDefSet i ↔ s = 0 ∨ ((s.val % 15 : ℕ) : ZMod 15) ∈ bchBaseSet15 := by
  have : NeZero (orderOf (1 : GF4ˣ) * (5 * 3 ^ i)) :=
    neZero_orderOf_mul (five_mul_three_pow_pos i) (1 : GF4ˣ)
  simp [bchDefSet]

private lemma bchDefSet_subset_omegaSet (i : ℕ) :
    bchDefSet i ⊆ omegaSet (5 * 3 ^ i) (orderOf (1 : GF4ˣ)) := by
  have ht : orderOf (1 : GF4ˣ) = 1 := orderOf_one
  intro s _
  rw [mem_omegaSet_iff (five_mul_three_pow_pos i) (1 : GF4ˣ)]
  exact (congrArg (fun t ↦ s.val % t) ht).trans
    ((Nat.mod_one _).trans ((Nat.mod_one 1).symm.trans (congrArg (fun t ↦ 1 % t) ht).symm))

private lemma isCyclotomicUnion_bchDefSet {i : ℕ} (hi : 1 ≤ i) :
    IsCyclotomicUnion (orderOf (1 : GF4ˣ) * (5 * 3 ^ i)) (bchDefSet i) := by
  have : NeZero (orderOf (1 : GF4ˣ) * (5 * 3 ^ i)) :=
    neZero_orderOf_mul (five_mul_three_pow_pos i) (1 : GF4ˣ)
  have hmul4 : ∀ u ∈ bchBaseSet15, u * (4 : ZMod 15) ∈ bchBaseSet15 := by decide
  intro s hs x hx
  rw [mem_bchDefSet_iff] at hs ⊢
  rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset] at hx
  rcases hx with ⟨k, rfl⟩
  rcases hs with rfl | hsU
  · left; simp
  · right
    rw [← mod15Hom_apply hi] at hsU ⊢
    rw [map_mul, map_pow, map_natCast]
    induction k with
    | zero => simpa using hsU
    | succ k ih => rw [pow_succ, ← mul_assoc]; exact hmul4 _ ih

private lemma card_bchDefSet {i : ℕ} (hi : 1 ≤ i) :
    (bchDefSet i).card = 2 * 3 ^ i + 1 := by
  have : NeZero (orderOf (1 : GF4ˣ) * (5 * 3 ^ i)) :=
    neZero_orderOf_mul (five_mul_three_pow_pos i) (1 : GF4ˣ)
  let nz : Finset (ZMod (orderOf (1 : GF4ˣ) * (5 * 3 ^ i))) :=
    Finset.univ.filter fun s ↦ ((s.val % 15 : ℕ) : ZMod 15) ∈ bchBaseSet15
  have hsplit : bchDefSet i = insert 0 nz := by
    ext s; rw [mem_bchDefSet_iff, Finset.mem_insert]; simp [nz]
  have h0_not_mem : (0 : ZMod (orderOf (1 : GF4ˣ) * (5 * 3 ^ i))) ∉ nz := by
    simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_zero,
      Nat.zero_mod, Nat.cast_zero]; decide
  have hm_eq := orderOf_one_mul_five_mul_three_pow_eq hi
  have hcard_nz : nz.card = 3 ^ (i - 1) * bchBaseSet15.card := by
    rw [← Fintype.card_fin (3 ^ (i - 1)), ← Fintype.card_coe bchBaseSet15, ← Fintype.card_prod]
    symm
    refine Finset.card_bij
      (fun p (_ : p ∈ (Finset.univ : Finset (Fin (3 ^ (i - 1)) × bchBaseSet15))) ↦
        ((p.1.1 * 15 + p.2.1.val : ℕ) : ZMod (orderOf (1 : GF4ˣ) * (5 * 3 ^ i))))
      ?_ ?_ ?_
    · rintro ⟨q, ⟨u, hu⟩⟩ _
      have hu_lt := u.val_lt
      have hlt : q.1 * 15 + u.val < orderOf (1 : GF4ˣ) * (5 * 3 ^ i) := by
        rw [hm_eq]; have := q.2; nlinarith
      simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and,
        ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt, ZMod.natCast_zmod_val]
      exact hu
    · rintro ⟨q₁, ⟨u₁, _⟩⟩ _ ⟨q₂, ⟨u₂, _⟩⟩ _ heq
      have hlt₁ : q₁.1 * 15 + u₁.val < orderOf (1 : GF4ˣ) * (5 * 3 ^ i) := by
        rw [hm_eq]; have := q₁.2; have := u₁.val_lt; nlinarith
      have hlt₂ : q₂.1 * 15 + u₂.val < orderOf (1 : GF4ˣ) * (5 * 3 ^ i) := by
        rw [hm_eq]; have := q₂.2; have := u₂.val_lt; nlinarith
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₂] at hval
      have := u₁.val_lt; have := u₂.val_lt
      simp [Fin.ext (by omega : q₁.1 = q₂.1), ZMod.val_injective 15 (by omega : u₁.val = u₂.val)]
    · intro s hs
      simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hs_lt : s.val < 15 * 3 ^ (i - 1) := hm_eq ▸ s.val_lt
      refine ⟨(⟨s.val / 15, by omega⟩, ⟨((s.val % 15 : ℕ) : ZMod 15), hs⟩), Finset.mem_univ _, ?_⟩
      apply ZMod.val_injective
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
      change (s.val / 15 * 15 + s.val % 15) % (orderOf (1 : GF4ˣ) * (5 * 3 ^ i)) = s.val
      rw [Nat.mul_comm, Nat.div_add_mod, Nat.mod_eq_of_lt s.val_lt]
  have hbase_card : bchBaseSet15.card = 6 := by decide
  rw [hsplit, Finset.card_insert_of_notMem h0_not_mem, hcard_nz, hbase_card]
  conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
  omega

private lemma bchDefSet_inter_negTwo {i : ℕ} (hi : 1 ≤ i) :
    bchDefSet i ∩ (bchDefSet i).image (multiplier (orderOf (1 : GF4ˣ) * (5 * 3 ^ i)) (-2)) =
      {0} := by
  have hdisj15 : ∀ u ∈ bchBaseSet15, (-2 : ZMod 15) * u ∉ bchBaseSet15 := by decide
  ext y
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨hyA, s, hsA, hys⟩
    by_cases hy0 : y = 0
    · exact hy0
    · exfalso
      have hs0 : s ≠ 0 := fun hs0 ↦ hy0 (by rw [← hys, hs0, multiplier_apply, mul_zero])
      rw [mem_bchDefSet_iff] at hyA hsA
      have hyU : mod15Hom hi y ∈ bchBaseSet15 := by
        rw [mod15Hom_apply]; exact hyA.resolve_left hy0
      have hsU : mod15Hom hi s ∈ bchBaseSet15 := by
        rw [mod15Hom_apply]; exact hsA.resolve_left hs0
      rw [← hys, multiplier_apply, map_mul, map_intCast] at hyU
      exact hdisj15 _ hsU hyU
  · rintro rfl
    have h0A := (mem_bchDefSet_iff (0 : ZMod (orderOf (1 : GF4ˣ) * (5 * 3 ^ i)))).mpr (Or.inl rfl)
    exact ⟨h0A, 0, h0A, by simp⟩

private lemma fifteen_le_orderOf_one_mul_five_mul_three_pow {i : ℕ} (hi : 1 ≤ i) :
    15 ≤ orderOf (1 : GF4ˣ) * (5 * 3 ^ i) := by
  rw [orderOf_one_mul_five_mul_three_pow_eq hi]
  have hpos : 1 ≤ 3 ^ (i - 1) := Nat.one_le_pow (i - 1) 3 (by decide)
  omega

private lemma natCast_mem_bchDefSet_of_lt_five {i : ℕ} (hi : 1 ≤ i) {j : ℕ} (hj : j < 5) :
    (j : ZMod (orderOf (1 : GF4ˣ) * (5 * 3 ^ i))) ∈ bchDefSet i := by
  have : NeZero (orderOf (1 : GF4ˣ) * (5 * 3 ^ i)) :=
    neZero_orderOf_mul (five_mul_three_pow_pos i) (1 : GF4ˣ)
  have h15_le := fifteen_le_orderOf_one_mul_five_mul_three_pow hi
  rw [mem_bchDefSet_iff]
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : j < orderOf (1 : GF4ˣ) * (5 * 3 ^ i)),
    Nat.mod_eq_of_lt (by omega : j < 15)]
  interval_cases j
  · left; exact Nat.cast_zero
  · right; decide
  · right; decide
  · right; decide
  · right; decide

/-- **Section 4.2, unnumbered Theorem**: For every `i ≥ 1`, there exists a binary quantum
stabilizer code of length `5 * 3 ^ i + 1` with logical dimension `3 ^ i - 1` and minimum
distance at least `6`. -/
theorem exists_quantum_code_five_mul_three_pow_add_one {i : ℕ} (hi : 1 ≤ i) :
    ∃ Q : BinaryStabilizerCode (5 * 3 ^ i + 1),
      Q.logicalDim = 3 ^ i - 1 ∧ 6 ≤ Q.minDist := by
  classical
  set n : ℕ := 5 * 3 ^ i
  have hn : Odd n := Odd.mul ⟨2, rfl⟩ (Odd.pow ⟨1, rfl⟩)
  have hn_pos : 0 < n := hn.pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero (orderOf (1 : GF4ˣ) * n) := neZero_orderOf_mul hn_pos (1 : GF4ˣ)
  obtain ⟨K, _, _, _, α, hα⟩ := isPrimitiveRoot_constacyclic_exists n hn (1 : GF4ˣ)
  have hA_sub := bchDefSet_subset_omegaSet i
  have hA_union := isCyclotomicUnion_bchDefSet hi
  have hA_card := card_bchDefSet hi
  let gA := genPolyOfSet hn_pos (1 : GF4ˣ) hα hA_union
  let D := cyclicCodeOfGenPoly n gA
  have h3pow_ge : 3 ≤ 3 ^ i := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) hi
  have hD_dim : Module.finrank GF4 D = 3 * 3 ^ i - 1 := by
    rw [finrank_cyclicCodeOfGenPoly_genPolyOfSet hn_pos (1 : GF4ˣ) hα hA_sub hA_union, hA_card]
    dsimp only [n]; omega
  have hD_ne : D ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hD_dim; omega
  have hD_dist : 6 ≤ (D : Set (Fin n → GF4)).hammingMinDist := by
    refine le_hammingMinDist_constacyclic_bch hn (1 : GF4ˣ) hα hD_ne (by decide : 2 ≤ 6) ⟨0, ?_⟩
    intro j hj
    rw [Finset.mem_range] at hj
    rw [definingSet_genPolyOfSet hn_pos (1 : GF4ˣ) hα hA_sub hA_union]
    have hcast : ((0 + (j : ℤ) * (orderOf (1 : GF4ˣ) : ℤ) : ℤ) :
        ZMod (orderOf (1 : GF4ˣ) * n)) = (j : ZMod (orderOf (1 : GF4ˣ) * n)) := by
      rw [orderOf_one]; push_cast; ring
    rw [hcast]
    exact natCast_mem_bchDefSet_of_lt_five hi (by omega)
  let B : Finset (ZMod (orderOf (1 : GF4ˣ) * n)) := bchDefSet i \ {0}
  have h0_mem := (mem_bchDefSet_iff (0 : ZMod (orderOf (1 : GF4ˣ) * n))).mpr (Or.inl rfl)
  have hB_sub : B ⊆ omegaSet n (orderOf (1 : GF4ˣ)) := Finset.sdiff_subset.trans hA_sub
  have hB_union : IsCyclotomicUnion (orderOf (1 : GF4ˣ) * n) B := by
    intro s hs
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hs
    refine Finset.subset_sdiff.mpr
      ⟨hA_union s hs.1, Finset.disjoint_singleton_right.mpr fun h0s ↦ ?_⟩
    rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset] at h0s
    rcases h0s with ⟨k, hk⟩
    have hu4 : IsUnit ((4 : ZMod (orderOf (1 : GF4ˣ) * n)) ^ k) :=
      ((ZMod.isUnit_iff_coprime 4 (orderOf (1 : GF4ˣ) * n)).mpr
        (coprime_four_orderOf_mul hn (1 : GF4ˣ))).pow k
    exact hs.2 (hu4.mul_left_eq_zero.mp hk.symm)
  have hB_card : B.card = 2 * 3 ^ i := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0_mem),
      Finset.card_singleton, hA_card]; omega
  let gB := genPolyOfSet hn_pos (1 : GF4ˣ) hα hB_union
  let DB := cyclicCodeOfGenPoly n gB
  have hDB_dim : Module.finrank GF4 DB = 3 * 3 ^ i := by
    rw [finrank_cyclicCodeOfGenPoly_genPolyOfSet hn_pos (1 : GF4ˣ) hα hB_sub hB_union, hB_card]
    dsimp only [n]; omega
  have hDB_ne : DB ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hDB_dim; omega
  have hDB_dist : 5 ≤ (DB : Set (Fin n → GF4)).hammingMinDist := by
    refine le_hammingMinDist_constacyclic_bch hn (1 : GF4ˣ) hα hDB_ne (by decide : 2 ≤ 5) ⟨1, ?_⟩
    intro j hj
    rw [Finset.mem_range] at hj
    rw [definingSet_genPolyOfSet hn_pos (1 : GF4ˣ) hα hB_sub hB_union, Finset.mem_sdiff,
      Finset.mem_singleton]
    have hcast : ((1 + (j : ℤ) * (orderOf (1 : GF4ˣ) : ℤ) : ℤ) :
        ZMod (orderOf (1 : GF4ˣ) * n)) = ((j + 1 : ℕ) : ZMod (orderOf (1 : GF4ˣ) * n)) := by
      rw [orderOf_one]; push_cast; ring
    rw [hcast]
    refine ⟨natCast_mem_bchDefSet_of_lt_five hi (by omega), fun h0 ↦ ?_⟩
    have h15_le := fifteen_le_orderOf_one_mul_five_mul_three_pow hi
    dsimp only [n] at h0 ⊢
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hparam : lisonekParam D = 1 := by
    rw [lisonekParam_constacyclic_eq_card_inter_negTwo hn (1 : GF4ˣ) hα hA_sub hA_union,
      bchDefSet_inter_negTwo hi, Finset.card_singleton]
  have hsup_eq : D ⊔ hermitianDual D = DB := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le ?_ ?_) ?_
    · apply cyclicCodeOfGenPoly_antitone
      rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet,
        ← Finset.prod_sdiff (Finset.sdiff_subset : B ⊆ bchDefSet i)]
      exact dvd_mul_left _ _
    · rw [definingSet_hermitianDual hn (1 : GF4ˣ) hα hA_sub hA_union]
      apply cyclicCodeOfGenPoly_antitone
      have hB_sub_dual : B ⊆ omegaSet n (orderOf (1 : GF4ˣ)) \
          (bchDefSet i).image (multiplier (orderOf (1 : GF4ˣ) * n) (-2)) := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
        refine Finset.mem_sdiff.mpr ⟨hA_sub hx.1, fun hx_neg ↦ hx.2 ?_⟩
        have hx_inter : x ∈ bchDefSet i ∩
            (bchDefSet i).image (multiplier (orderOf (1 : GF4ˣ) * n) (-2)) :=
          Finset.mem_inter.mpr ⟨hx.1, hx_neg⟩
        rw [bchDefSet_inter_negTwo hi, Finset.mem_singleton] at hx_inter
        exact hx_inter
      rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet,
        ← Finset.prod_sdiff hB_sub_dual]
      exact dvd_mul_left _ _
    · have hmod := Submodule.finrank_sup_add_finrank_inf_eq D (hermitianDual D)
      have hdual := RingEquiv.finrank_add_finrank_galoisDual (frobeniusEquiv GF4 2) D
      rw [Fintype.card_fin, ← hermitianDual_def] at hdual
      have hinf_dim : Module.finrank GF4 (D ⊓ hermitianDual D : LinearCode GF4 (Fin n)) =
          2 * 3 ^ i := by
        have hlp := lisonekParam_def D
        rw [hparam, hD_dim] at hlp; dsimp only [n] at hlp ⊢; omega
      rw [hDB_dim]; omega
  have hdim_cond : n < 2 * Module.finrank GF4 D + lisonekParam D := by
    rw [hD_dim, hparam]; dsimp only [n]; omega
  obtain ⟨Q, hQ_dim, hQ_dist⟩ := exists_lisonek_stabilizerCode D hdim_cond
  have htransport : ∀ (e : ℕ) (he : e = 1) (Q₀ : BinaryStabilizerCode (n + e)),
      ∃ Q₁ : BinaryStabilizerCode (n + 1),
        Q₁.logicalDim = Q₀.logicalDim ∧ Q₁.minDist = Q₀.minDist := by
    intro e he Q₀; subst he; exact ⟨Q₀, rfl, rfl⟩
  obtain ⟨Q', hQ'_dim, hQ'_dist⟩ := htransport (lisonekParam D) hparam Q
  refine ⟨Q', ?_, ?_⟩
  · rw [hQ'_dim, hQ_dim, hparam, hD_dim]; dsimp only [n]; omega
  · rw [← hQ'_dist, hsup_eq] at hQ_dist; omega

end BCHQuantumFamily

/-! ### Cyclotomic coset evaluation helpers -/

section CosetHelpers

private lemma cyclotomicCoset4_eq_of_bounded {m : ℕ} [NeZero m] (bound : ℕ) (s : ZMod m)
    (L : Finset (ZMod m)) (hsL : s ∈ L) (hmul : ∀ x ∈ L, x * (4 : ZMod m) ∈ L)
    (hsub : ∀ x ∈ L, ∃ k < bound, x = s * (4 : ZMod m) ^ k) :
    cyclotomicCoset4 m s = L := by
  have hpow : ∀ k : ℕ, s * (4 : ZMod m) ^ k ∈ L := fun k ↦ by
    induction k with
    | zero => simpa using hsL
    | succ k ih => rw [pow_succ, ← mul_assoc]; exact hmul _ ih
  refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_le_card fun x hx ↦ ?_)
  · rw [cyclotomicCoset4_def, ZMod.cyclotomicCoset_def, Finset.image_subset_iff]
    exact fun k _ ↦ hpow k
  · obtain ⟨k, _, rfl⟩ := hsub x hx
    rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]
    exact ⟨k, rfl⟩

private lemma forall_mem_exists_lt_six {m : ℕ} (L : Finset (ZMod m)) (s : ZMod m)
    (h : ∀ x ∈ L, x = s * (4 : ZMod m) ^ 0 ∨ x = s * (4 : ZMod m) ^ 1 ∨
      x = s * (4 : ZMod m) ^ 2 ∨ x = s * (4 : ZMod m) ^ 3 ∨
      x = s * (4 : ZMod m) ^ 4 ∨ x = s * (4 : ZMod m) ^ 5) :
    ∀ x ∈ L, ∃ k < 6, x = s * (4 : ZMod m) ^ k := fun x hx ↦ by
  rcases h x hx with h | h | h | h | h | h
  · exact ⟨0, by decide, h⟩
  · exact ⟨1, by decide, h⟩
  · exact ⟨2, by decide, h⟩
  · exact ⟨3, by decide, h⟩
  · exact ⟨4, by decide, h⟩
  · exact ⟨5, by decide, h⟩

private lemma isCyclotomicUnion_of_closed {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hmul : ∀ x ∈ S, x * (4 : ZMod m) ∈ S) :
    IsCyclotomicUnion m S := by
  intro s hs x hx
  rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset] at hx
  rcases hx with ⟨k, rfl⟩
  induction k with
  | zero => simpa using hs
  | succ k ih => rw [pow_succ, ← mul_assoc]; exact hmul _ ih

private lemma image_multiplier_eq_of_closed {m : ℕ} (b : ℤ) (L R : Finset (ZMod m))
    (hmap : ∀ x ∈ L, multiplier m b x ∈ R)
    (hsurj : ∀ y ∈ R, ∃ x ∈ L, multiplier m b x = y) :
    L.image (multiplier m b) = R := by
  ext y; simp only [Finset.mem_image]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact hmap x hx, hsurj y⟩

private lemma eq_omegaSet_three_of_subset {n : ℕ} (hn : 0 < n) (U : Finset (ZMod (3 * n)))
    (hsub : ∀ x ∈ U, x.val % 3 = 1) (hcard : U.card = n) :
    U = omegaSet n 3 := by
  have : NeZero (3 * n) := ⟨by omega⟩
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · rw [omegaSet_def, Finset.mem_image]
    have hx_lt := x.val_lt; have hx3 := hsub x hx
    refine ⟨x.val / 3, Finset.mem_range.mpr (by omega), ZMod.val_injective (3 * n) ?_⟩
    rw [ZMod.val_natCast, show x.val / 3 * 3 + 1 = x.val by omega, Nat.mod_eq_of_lt hx_lt]
  · rw [omegaSet_def, Finset.card_image_of_injOn, Finset.card_range, hcard]
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    omega

end CosetHelpers

/-! ### Section 4.3: Length-`39` splitting of `Ω_ω` modulo `117` -/

section ExampleLength39

private lemma example_length_39_splitting_aux (t : ℕ) (ht : t = 3) :
    let X : Finset (ZMod (t * 39)) := cyclotomicCoset4 (t * 39) 13
    let S₁ : Finset (ZMod (t * 39)) :=
      cyclotomicCoset4 (t * 39) 1 ∪ cyclotomicCoset4 (t * 39) 7 ∪ cyclotomicCoset4 (t * 39) 19
    let S₂ : Finset (ZMod (t * 39)) :=
      cyclotomicCoset4 (t * 39) 10 ∪ cyclotomicCoset4 (t * 39) 25 ∪ cyclotomicCoset4 (t * 39) 58
    Int.gcd (-2) (t * 39) = 1 ∧
    IsCyclotomicUnion (t * 39) X ∧
    IsCyclotomicUnion (t * 39) S₁ ∧
    IsCyclotomicUnion (t * 39) S₂ ∧
    X ∪ S₁ ∪ S₂ = omegaSet 39 t ∧
    X.Nonempty ∧ S₁.Nonempty ∧ S₂.Nonempty ∧
    Disjoint X S₁ ∧ Disjoint X S₂ ∧ Disjoint S₁ S₂ ∧
    S₁.image (multiplier (t * 39) (-2)) = S₂ ∧
    S₂.image (multiplier (t * 39) (-2)) = S₁ ∧
    (∀ s ∈ X, (cyclotomicCoset4 (t * 39) s).image (multiplier (t * 39) (-2)) =
      cyclotomicCoset4 (t * 39) s) ∧
    X.card = 3 := by
  subst ht; dsimp only
  have hc13 : cyclotomicCoset4 (3 * 39) 13 = {13, 52, 91} :=
    cyclotomicCoset4_eq_of_bounded 3 13 _ (by decide) (by decide) (by decide)
  have hc1 : cyclotomicCoset4 (3 * 39) 1 = {1, 4, 16, 64, 22, 88} :=
    cyclotomicCoset4_eq_of_bounded 6 1 _ (by decide) (by decide)
      (forall_mem_exists_lt_six _ 1 (by decide))
  have hc7 : cyclotomicCoset4 (3 * 39) 7 = {7, 28, 112, 97, 37, 31} :=
    cyclotomicCoset4_eq_of_bounded 6 7 _ (by decide) (by decide)
      (forall_mem_exists_lt_six _ 7 (by decide))
  have hc19 : cyclotomicCoset4 (3 * 39) 19 = {19, 76, 70, 46, 67, 34} :=
    cyclotomicCoset4_eq_of_bounded 6 19 _ (by decide) (by decide)
      (forall_mem_exists_lt_six _ 19 (by decide))
  have hc10 : cyclotomicCoset4 (3 * 39) 10 = {10, 40, 43, 55, 103, 61} :=
    cyclotomicCoset4_eq_of_bounded 6 10 _ (by decide) (by decide)
      (forall_mem_exists_lt_six _ 10 (by decide))
  have hc25 : cyclotomicCoset4 (3 * 39) 25 = {25, 100, 49, 79, 82, 94} :=
    cyclotomicCoset4_eq_of_bounded 6 25 _ (by decide) (by decide)
      (forall_mem_exists_lt_six _ 25 (by decide))
  have hc58 : cyclotomicCoset4 (3 * 39) 58 = {58, 115, 109, 85, 106, 73} :=
    cyclotomicCoset4_eq_of_bounded 6 58 _ (by decide) (by decide)
      (forall_mem_exists_lt_six _ 58 (by decide))
  rw [hc13, hc1, hc7, hc19, hc10, hc25, hc58]
  have hdisj_XS₁ : Disjoint ({13, 52, 91} : Finset (ZMod (3 * 39)))
      ({1, 4, 16, 64, 22, 88} ∪ {7, 28, 112, 97, 37, 31} ∪ {19, 76, 70, 46, 67, 34}) := by decide
  have hdisj_XS₂ : Disjoint ({13, 52, 91} : Finset (ZMod (3 * 39)))
      ({10, 40, 43, 55, 103, 61} ∪ {25, 100, 49, 79, 82, 94} ∪ {58, 115, 109, 85, 106, 73}) := by
    decide
  have hdisj_S₁S₂ : Disjoint
      ({1, 4, 16, 64, 22, 88} ∪ {7, 28, 112, 97, 37, 31} ∪ {19, 76, 70, 46, 67, 34} :
        Finset (ZMod (3 * 39)))
      ({10, 40, 43, 55, 103, 61} ∪ {25, 100, 49, 79, 82, 94} ∪ {58, 115, 109, 85, 106, 73}) := by
    decide
  have hcard_union :
      (({13, 52, 91} : Finset (ZMod (3 * 39))) ∪
        ({1, 4, 16, 64, 22, 88} ∪ {7, 28, 112, 97, 37, 31} ∪ {19, 76, 70, 46, 67, 34}) ∪
        ({10, 40, 43, 55, 103, 61} ∪ {25, 100, 49, 79, 82, 94} ∪
          {58, 115, 109, 85, 106, 73})).card = 39 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_XS₂, hdisj_S₁S₂⟩),
      Finset.card_union_of_disjoint hdisj_XS₁,
      Finset.card_union_of_disjoint (by decide), Finset.card_union_of_disjoint (by decide),
      Finset.card_union_of_disjoint (by decide), Finset.card_union_of_disjoint (by decide)]
    decide
  have hm13 : ∀ x ∈ ({13, 52, 91} : Finset (ZMod (3 * 39))), x.val % 3 = 1 := by decide
  have hm1 : ∀ x ∈ ({1, 4, 16, 64, 22, 88} : Finset (ZMod (3 * 39))), x.val % 3 = 1 := by decide
  have hm7 : ∀ x ∈ ({7, 28, 112, 97, 37, 31} : Finset (ZMod (3 * 39))), x.val % 3 = 1 := by decide
  have hm19 : ∀ x ∈ ({19, 76, 70, 46, 67, 34} : Finset (ZMod (3 * 39))), x.val % 3 = 1 := by decide
  have hm10 : ∀ x ∈ ({10, 40, 43, 55, 103, 61} : Finset (ZMod (3 * 39))), x.val % 3 = 1 := by decide
  have hm25 : ∀ x ∈ ({25, 100, 49, 79, 82, 94} : Finset (ZMod (3 * 39))), x.val % 3 = 1 := by decide
  have hm58 :
      ∀ x ∈ ({58, 115, 109, 85, 106, 73} : Finset (ZMod (3 * 39))), x.val % 3 = 1 := by decide
  have hmod3 :
      ∀ x ∈ ({13, 52, 91} : Finset (ZMod (3 * 39))) ∪
        ({1, 4, 16, 64, 22, 88} ∪ {7, 28, 112, 97, 37, 31} ∪ {19, 76, 70, 46, 67, 34}) ∪
        ({10, 40, 43, 55, 103, 61} ∪ {25, 100, 49, 79, 82, 94} ∪ {58, 115, 109, 85, 106, 73}),
        x.val % 3 = 1 := by
    intro x hx
    simp only [Finset.mem_union] at hx
    rcases hx with (h | (h | h) | h) | ((h | h) | h)
    · exact hm13 x h
    · exact hm1 x h
    · exact hm7 x h
    · exact hm19 x h
    · exact hm10 x h
    · exact hm25 x h
    · exact hm58 x h
  have hcu_union : ∀ {A B : Finset (ZMod (3 * 39))},
      IsCyclotomicUnion (3 * 39) A → IsCyclotomicUnion (3 * 39) B →
      IsCyclotomicUnion (3 * 39) (A ∪ B) := fun hA hB s hs ↦ by
    rcases Finset.mem_union.mp hs with hsA | hsB
    · exact (hA s hsA).trans Finset.subset_union_left
    · exact (hB s hsB).trans Finset.subset_union_right
  have himg_eq : ∀ (L R : Finset (ZMod (3 * 39))),
      (∀ x ∈ L, x * (115 : ZMod (3 * 39)) ∈ R) →
      (∀ y ∈ R, y * (58 : ZMod (3 * 39)) ∈ L) →
      L.image (multiplier (3 * 39) (-2)) = R := by
    intro L R hmap hinv
    have hmul : multiplier (3 * 39) (-2) = fun x : ZMod (3 * 39) ↦ x * (115 : ZMod (3 * 39)) := by
      ext x; rw [multiplier_apply,
        (by decide : ((-2 : ℤ) : ZMod (3 * 39)) = (115 : ZMod (3 * 39))),
        mul_comm (115 : ZMod (3 * 39)) x]
    have h115_58 : (58 : ZMod (3 * 39)) * (115 : ZMod (3 * 39)) = 1 := by decide
    rw [hmul]; ext y; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hmap x hx,
      fun hy ↦ ⟨y * 58, hinv y hy, by rw [mul_assoc, h115_58, mul_one]⟩⟩
  have himg1 : ({1, 4, 16, 64, 22, 88} : Finset (ZMod (3 * 39))).image (multiplier (3 * 39) (-2)) =
      {58, 115, 109, 85, 106, 73} := himg_eq _ _ (by decide) (by decide)
  have himg7 :
      ({7, 28, 112, 97, 37, 31} : Finset (ZMod (3 * 39))).image (multiplier (3 * 39) (-2)) =
        {10, 40, 43, 55, 103, 61} := himg_eq _ _ (by decide) (by decide)
  have himg19 :
      ({19, 76, 70, 46, 67, 34} : Finset (ZMod (3 * 39))).image (multiplier (3 * 39) (-2)) =
        {25, 100, 49, 79, 82, 94} := himg_eq _ _ (by decide) (by decide)
  have himg58 :
      ({58, 115, 109, 85, 106, 73} : Finset (ZMod (3 * 39))).image (multiplier (3 * 39) (-2)) =
        {1, 4, 16, 64, 22, 88} := himg_eq _ _ (by decide) (by decide)
  have himg10 :
      ({10, 40, 43, 55, 103, 61} : Finset (ZMod (3 * 39))).image (multiplier (3 * 39) (-2)) =
        {7, 28, 112, 97, 37, 31} := himg_eq _ _ (by decide) (by decide)
  have himg25 :
      ({25, 100, 49, 79, 82, 94} : Finset (ZMod (3 * 39))).image (multiplier (3 * 39) (-2)) =
        {19, 76, 70, 46, 67, 34} := himg_eq _ _ (by decide) (by decide)
  have himg_S₁S₂ :
      (({1, 4, 16, 64, 22, 88} : Finset (ZMod (3 * 39))) ∪ {7, 28, 112, 97, 37, 31} ∪
        {19, 76, 70, 46, 67, 34}).image (multiplier (3 * 39) (-2)) =
      {10, 40, 43, 55, 103, 61} ∪ {25, 100, 49, 79, 82, 94} ∪ {58, 115, 109, 85, 106, 73} := by
    rw [Finset.image_union, Finset.image_union, himg1, himg7, himg19,
      Finset.union_comm ({58, 115, 109, 85, 106, 73} : Finset (ZMod (3 * 39))),
      Finset.union_right_comm]
  have himg_S₂S₁ :
      (({10, 40, 43, 55, 103, 61} : Finset (ZMod (3 * 39))) ∪ {25, 100, 49, 79, 82, 94} ∪
        {58, 115, 109, 85, 106, 73}).image (multiplier (3 * 39) (-2)) =
      {1, 4, 16, 64, 22, 88} ∪ {7, 28, 112, 97, 37, 31} ∪ {19, 76, 70, 46, 67, 34} := by
    rw [Finset.image_union, Finset.image_union, himg10, himg25, himg58,
      Finset.union_comm _ ({1, 4, 16, 64, 22, 88} : Finset (ZMod (3 * 39))),
      ← Finset.union_assoc]
  refine ⟨by decide,
    isCyclotomicUnion_of_closed _ (by decide),
    hcu_union (hcu_union (isCyclotomicUnion_of_closed _ (by decide))
      (isCyclotomicUnion_of_closed _ (by decide))) (isCyclotomicUnion_of_closed _ (by decide)),
    hcu_union (hcu_union (isCyclotomicUnion_of_closed _ (by decide))
      (isCyclotomicUnion_of_closed _ (by decide))) (isCyclotomicUnion_of_closed _ (by decide)),
    eq_omegaSet_three_of_subset (by decide) _ hmod3 hcard_union,
    by decide, by decide, by decide, hdisj_XS₁, hdisj_XS₂, hdisj_S₁S₂,
    himg_S₁S₂, himg_S₂S₁, fun s hs ↦ ?_, by decide⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · rw [hc13]; exact himg_eq _ _ (by decide) (by decide)
  · rw [cyclotomicCoset4_eq_of_bounded 3 52 {13, 52, 91} (by decide) (by decide) (by decide)]
    exact himg_eq _ _ (by decide) (by decide)
  · rw [cyclotomicCoset4_eq_of_bounded 3 91 {13, 52, 91} (by decide) (by decide) (by decide)]
    exact himg_eq _ _ (by decide) (by decide)

/-- **Section 4.3, Example**: For `n = 39` and `a = ω`, the sets `X = Z(13)`,
`S₁ = Z(1) ∪ Z(7) ∪ Z(19)`, and `S₂ = Z(10) ∪ Z(25) ∪ Z(58)` form a splitting of `Ω_ω` modulo
`117` under `μ_{-2}` with `|X| = 3`. -/
theorem example_length_39_splitting :
    IsSplitting 39 omegaUnit
      (cyclotomicCoset4 (orderOf omegaUnit * 39) 13)
      (cyclotomicCoset4 (orderOf omegaUnit * 39) 1 ∪
        cyclotomicCoset4 (orderOf omegaUnit * 39) 7 ∪
        cyclotomicCoset4 (orderOf omegaUnit * 39) 19)
      (cyclotomicCoset4 (orderOf omegaUnit * 39) 10 ∪
        cyclotomicCoset4 (orderOf omegaUnit * 39) 25 ∪
        cyclotomicCoset4 (orderOf omegaUnit * 39) 58)
      (-2) ∧
    (cyclotomicCoset4 (orderOf omegaUnit * 39) 13).card = 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    example_length_39_splitting_aux (orderOf omegaUnit) orderOf_omegaUnit
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, h15⟩

end ExampleLength39

/-! ### Erratum 1: Nonexistence of a `[[16, 4, d ≥ 6]]₂` binary stabilizer code -/

section Nonexistence16_4_6

private def sympChi (x : ZMod 2) : ℚ := if x.val = 0 then 1 else -1

private lemma sympChi_add (a b : ZMod 2) : sympChi (a + b) = sympChi a * sympChi b := by
  have ha := a.val_lt; have hb := b.val_lt
  simp only [sympChi, ZMod.val_add]
  interval_cases a.val <;> interval_cases b.val <;> norm_num

private lemma sympChi_neg (x : ZMod 2) : sympChi (-x) = sympChi x := by
  rw [CharTwo.neg_eq]

private lemma sympChi_sub (x y : ZMod 2) : sympChi (x - y) = sympChi x * sympChi y := by
  rw [sub_eq_add_neg, sympChi_add, sympChi_neg]

private noncomputable def sympWtMonom (a : ZMod 2 × ZMod 2) : Polynomial ℚ :=
  if a = (0, 0) then 1 else X

private noncomputable def sympKrawFactor (a : ZMod 2 × ZMod 2) : Polynomial ℚ :=
  if a = (0, 0) then 1 + 3 * X else 1 - X

private lemma sum_sympChi_wtMonom (a : ZMod 2 × ZMod 2) :
    (∑ b : ZMod 2 × ZMod 2, C (sympChi (a.1 * b.2 - a.2 * b.1)) * sympWtMonom b) =
      sympKrawFactor a := by
  have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have ha1 := a.1.val_lt; have ha2 := a.2.val_lt
  have h00 : (a = (0, 0)) ↔ a.1.val = 0 ∧ a.2.val = 0 := by
    rw [Prod.ext_iff, ← ZMod.val_eq_zero, ← ZMod.val_eq_zero]
  rw [Fintype.sum_prod_type, huniv2]
  simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), sympWtMonom, sympKrawFactor,
    h00, mul_zero, mul_one, sympChi_sub]
  dsimp only [sympChi]
  interval_cases a.1.val <;> interval_cases a.2.val <;> norm_num <;> ring

private lemma prod_sympWtMonom_eq_X_pow {n : ℕ} (v : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (∏ i : Fin n, sympWtMonom (v.1 i, v.2 i)) = X ^ TauCeti.symplecticWeight v := by
  rw [TauCeti.symplecticWeight_def, hammingNorm]
  have hite : ∀ i : Fin n,
      sympWtMonom (v.1 i, v.2 i) = if (v.1 i, v.2 i) ≠ (0, 0) then X else 1 := fun i ↦ by
    dsimp only [sympWtMonom]
    by_cases h : (v.1 i, v.2 i) = (0, 0)
    · rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h),
        ite_eq_right_iff.mpr fun h' ↦ False.elim (h' h)]
    · rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (h h'),
        ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)]
  simp_rw [hite]
  rw [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, mul_one]; rfl

private lemma sum_sympChi_prod_wtMonom {n : ℕ} (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (∑ v : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        C (sympChi (TauCeti.symplecticForm u v)) * X ^ TauCeti.symplecticWeight v) =
      (1 + 3 * X) ^ (n - TauCeti.symplecticWeight u) * (1 - X) ^ TauCeti.symplecticWeight u := by
  have hchi_prod : ∀ v : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      sympChi (TauCeti.symplecticForm u v) =
        ∏ i : Fin n, sympChi (u.1 i * v.2 i - u.2 i * v.1 i) := by
    intro v
    rw [TauCeti.symplecticForm_apply, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [sympChi]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sympChi_add, ih]
  let e : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃ (Fin n → ZMod 2 × ZMod 2) :=
    { toFun := fun v i ↦ (v.1 i, v.2 i)
      invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrew :
      (∑ v : (Fin n → ZMod 2) × (Fin n → ZMod 2),
          C (sympChi (TauCeti.symplecticForm u v)) * X ^ TauCeti.symplecticWeight v) =
        ∑ f : Fin n → ZMod 2 × ZMod 2,
          ∏ i : Fin n, C (sympChi (u.1 i * (f i).2 - u.2 i * (f i).1)) * sympWtMonom (f i) := by
    refine Fintype.sum_equiv e _ _ fun v ↦ ?_
    rw [hchi_prod v, ← prod_sympWtMonom_eq_X_pow v, map_prod, ← Finset.prod_mul_distrib]; rfl
  rw [hrew, ← Fintype.prod_sum
    (fun (i : Fin n) (a : ZMod 2 × ZMod 2) ↦
      C (sympChi (u.1 i * a.2 - u.2 i * a.1)) * sympWtMonom a)]
  simp_rw [sum_sympChi_wtMonom (u.1 _, u.2 _)]; dsimp only [sympKrawFactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    TauCeti.symplecticWeight_def, hammingNorm]
  have hcomp : (Finset.univ.filter fun i : Fin n ↦ (u.1 i, u.2 i) = (0, 0)) =
      Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ ¬ (u.1 i, u.2 i) = (0, 0)) := by
    ext i; simp
  have hcard_eq : (Finset.univ.filter fun i : Fin n ↦ ¬ (u.1 i, u.2 i) = (0, 0)).card =
      (Finset.univ.filter fun i : Fin n ↦ (u.1 i, u.2 i) ≠ 0).card := by
    simp
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    hcard_eq]

private noncomputable def stabFinset {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) := by
  classical
  exact Finset.univ.filter (· ∈ S)

private lemma mem_stabFinset_iff {n : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    {u : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    u ∈ stabFinset S ↔ u ∈ S := by
  classical
  change u ∈ Finset.univ.filter (· ∈ S) ↔ u ∈ S
  simp

private noncomputable def sympWeightEnum {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) (w : ℕ) : ℕ :=
  {u : (Fin n → ZMod 2) × (Fin n → ZMod 2) | u ∈ S ∧ TauCeti.symplecticWeight u = w}.ncard

private lemma symplecticWeight_le {n : ℕ} (u : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    TauCeti.symplecticWeight u ≤ n := by
  rw [TauCeti.symplecticWeight_def, hammingNorm]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

private lemma sympWeightEnum_zero {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    sympWeightEnum S 0 = 1 := by
  have hset :
      {u : (Fin n → ZMod 2) × (Fin n → ZMod 2) | u ∈ S ∧ TauCeti.symplecticWeight u = 0} =
        {(0 : (Fin n → ZMod 2) × (Fin n → ZMod 2))} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun h ↦ TauCeti.symplecticWeight_eq_zero_iff.mp h.2, fun h ↦ ?_⟩
    subst h; exact ⟨S.zero_mem, TauCeti.symplecticWeight_zero⟩
  rw [sympWeightEnum, hset, Set.ncard_singleton]

private lemma sympWeightEnum_eq_zero_of_lt {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) {w : ℕ} (hw : n < w) :
    sympWeightEnum S w = 0 := by
  have hempty :
      {u : (Fin n → ZMod 2) × (Fin n → ZMod 2) | u ∈ S ∧ TauCeti.symplecticWeight u = w} =
        ∅ := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _; have := symplecticWeight_le u; omega
  rw [sympWeightEnum, hempty, Set.ncard_empty]

private lemma sum_stabFinset_eq_sum_sympWeightEnum {n : ℕ} {α : Type*} [AddCommMonoid α]
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) (f : ℕ → α) :
    (∑ u ∈ stabFinset S, f (TauCeti.symplecticWeight u)) =
      ∑ j ∈ Finset.range (n + 1), sympWeightEnum S j • f j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u ↦ TauCeti.symplecticWeight u)
    (t := Finset.range (n + 1))
    (fun u _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (symplecticWeight_le u)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : ∀ u ∈ (stabFinset S).filter (fun u ↦ TauCeti.symplecticWeight u = j),
      f (TauCeti.symplecticWeight u) = f j := fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
  have hcard_j :
      ((stabFinset S).filter (fun u ↦ TauCeti.symplecticWeight u = j)).card =
        sympWeightEnum S j := by
    rw [← Set.ncard_coe_finset, sympWeightEnum]
    congr 1; ext u; simp [mem_stabFinset_iff]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_j]

private lemma sum_chi_symplecticForm_of_mem {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    {v : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hv : v ∈ TauCeti.symplecticDual S) :
    (∑ u ∈ stabFinset S, sympChi (TauCeti.symplecticForm u v)) =
      (2 ^ Module.finrank (ZMod 2) S : ℚ) := by
  classical
  have h1 : ∀ u ∈ stabFinset S, sympChi (TauCeti.symplecticForm u v) = 1 := by
    intro u hu; rw [TauCeti.mem_symplecticDual.mp hv u (mem_stabFinset_iff.mp hu)]; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (stabFinset S).card = 2 ^ Module.finrank (ZMod 2) S := by
    have : Module.Free (ZMod 2) S := Module.Free.of_divisionRing (ZMod 2) S
    rw [← Fintype.card_coe (stabFinset S),
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_stabFinset_iff),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := S), ZMod.card]
  exact_mod_cast hcard

private lemma sum_chi_symplecticForm_of_notMem {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    {v : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hv : v ∉ TauCeti.symplecticDual S) :
    (∑ u ∈ stabFinset S, sympChi (TauCeti.symplecticForm u v)) = 0 := by
  obtain ⟨u₀, hu₀S, hu₀v⟩ : ∃ u₀ ∈ S, TauCeti.symplecticForm u₀ v ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (TauCeti.mem_symplecticDual.mpr hall)
  have hu₀v1 : TauCeti.symplecticForm u₀ v = 1 :=
    ((by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) _).resolve_left hu₀v
  have hbij : ∑ u ∈ stabFinset S, sympChi (TauCeti.symplecticForm (u + u₀) v) =
      ∑ w ∈ stabFinset S, sympChi (TauCeti.symplecticForm w v) :=
    Finset.sum_bij (fun u _ ↦ u + u₀)
      (fun u hu ↦ mem_stabFinset_iff.mpr (S.add_mem (mem_stabFinset_iff.mp hu) hu₀S))
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun u hu ↦ ⟨u - u₀, mem_stabFinset_iff.mpr (S.sub_mem (mem_stabFinset_iff.mp hu) hu₀S),
        sub_add_cancel u u₀⟩)
      (fun _ _ ↦ rfl)
  have hform_add : ∀ u : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      TauCeti.symplecticForm (u + u₀) v =
        TauCeti.symplecticForm u v + TauCeti.symplecticForm u₀ v := fun u ↦ by
    simp only [TauCeti.symplecticForm_apply, Prod.fst_add, Prod.snd_add, dotProduct, Pi.add_apply,
      add_mul, Finset.sum_add_distrib]
    ring
  have hshift : ∑ u ∈ stabFinset S, sympChi (TauCeti.symplecticForm (u + u₀) v) =
      -(∑ u ∈ stabFinset S, sympChi (TauCeti.symplecticForm u v)) := by
    have hterm : ∀ u ∈ stabFinset S,
        sympChi (TauCeti.symplecticForm (u + u₀) v) = -sympChi (TauCeti.symplecticForm u v) := by
      intro u _
      rw [hform_add u, sympChi_add, hu₀v1, (by decide : sympChi 1 = -1)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  linarith

private lemma symplectic_macWilliams_coeff {n : ℕ}
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))) (w : ℕ) :
    (2 ^ Module.finrank (ZMod 2) S : ℚ) * (sympWeightEnum (TauCeti.symplecticDual S) w : ℚ) =
      ∑ j ∈ Finset.range (n + 1), (sympWeightEnum S j : ℚ) * (TauCeti.krawtchouk 4 n w j : ℚ) := by
  classical
  let V := (Fin n → ZMod 2) × (Fin n → ZMod 2)
  have hpoly_lhs :
      (∑ u ∈ stabFinset S, ∑ v : V,
          C (sympChi (TauCeti.symplecticForm u v)) * X ^ TauCeti.symplecticWeight v) =
        C (2 ^ Module.finrank (ZMod 2) S : ℚ) *
          ∑ j ∈ Finset.range (n + 1),
            C (sympWeightEnum (TauCeti.symplecticDual S) j : ℚ) * X ^ j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have hsplit : (∑ v : V,
        C (∑ u ∈ stabFinset S, sympChi (TauCeti.symplecticForm u v)) *
          X ^ TauCeti.symplecticWeight v) =
        C (2 ^ Module.finrank (ZMod 2) S : ℚ) *
          ∑ v ∈ stabFinset (TauCeti.symplecticDual S), X ^ TauCeti.symplecticWeight v := by
      have hterm : ∀ v : V,
          C (∑ u ∈ stabFinset S, sympChi (TauCeti.symplecticForm u v)) *
            X ^ TauCeti.symplecticWeight v =
          if v ∈ stabFinset (TauCeti.symplecticDual S) then
            C (2 ^ Module.finrank (ZMod 2) S : ℚ) * X ^ TauCeti.symplecticWeight v
          else 0 := by
        intro v
        by_cases hv : v ∈ TauCeti.symplecticDual S
        · have hv' : v ∈ stabFinset (TauCeti.symplecticDual S) := mem_stabFinset_iff.mpr hv
          rw [sum_chi_symplecticForm_of_mem S hv,
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hv')]
        · have hv' : v ∉ stabFinset (TauCeti.symplecticDual S) :=
            fun h ↦ hv (mem_stabFinset_iff.mp h)
          rw [sum_chi_symplecticForm_of_notMem S hv,
            ite_eq_right_iff.mpr fun h ↦ False.elim (hv' h), map_zero, zero_mul]
      have hfilt_univ : Finset.univ.filter (· ∈ stabFinset (TauCeti.symplecticDual S)) =
          stabFinset (TauCeti.symplecticDual S) := by ext v; simp
      rw [Finset.sum_congr rfl fun v _ ↦ hterm v, ← Finset.sum_filter, hfilt_univ, ← Finset.mul_sum]
    rw [hsplit, sum_stabFinset_eq_sum_sympWeightEnum (TauCeti.symplecticDual S)
      (fun j ↦ (X : Polynomial ℚ) ^ j)]
    simp only [nsmul_eq_mul, map_natCast]
  have hpoly_rhs :
      (∑ u ∈ stabFinset S,
          ((1 + 3 * X : Polynomial ℚ) ^ (n - TauCeti.symplecticWeight u) *
            (1 - X) ^ TauCeti.symplecticWeight u)) =
        ∑ j ∈ Finset.range (n + 1), C (sympWeightEnum S j : ℚ) *
          ((1 + 3 * X : Polynomial ℚ) ^ (n - j) * (1 - X) ^ j) := by
    rw [sum_stabFinset_eq_sum_sympWeightEnum S
      (fun j ↦ (1 + 3 * X : Polynomial ℚ) ^ (n - j) * (1 - X) ^ j)]
    simp only [nsmul_eq_mul, map_natCast]
  have hpoly_eq :
      C (2 ^ Module.finrank (ZMod 2) S : ℚ) *
        ∑ j ∈ Finset.range (n + 1), C (sympWeightEnum (TauCeti.symplecticDual S) j : ℚ) * X ^ j =
      ∑ j ∈ Finset.range (n + 1), C (sympWeightEnum S j : ℚ) *
        ((1 + 3 * X : Polynomial ℚ) ^ (n - j) * (1 - X) ^ j) := by
    rw [← hpoly_lhs, ← hpoly_rhs]
    exact Finset.sum_congr rfl fun u _ ↦ sum_sympChi_prod_wtMonom u
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ),
      (∑ j ∈ s, f j).coeff w = ∑ j ∈ s, (f j).coeff w := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff w) hpoly_eq
  simp only [Polynomial.coeff_C_mul, hcoeff_sum, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range] at hcoeff
  by_cases hw : w < n + 1
  · simp only [hw, ↓reduceIte] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hmap_poly :
        (((1 + (4 - 1 : Polynomial ℤ) * X) ^ (n - j) * (1 - X) ^ j : Polynomial ℤ)).map
          (Int.castRingHom ℚ) =
        (1 + 3 * X : Polynomial ℚ) ^ (n - j) * (1 - X) ^ j := by
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
        Polynomial.map_one, Polynomial.map_X, Polynomial.map_ofNat]
      norm_num
    rw [← hmap_poly, Polynomial.coeff_map, ← TauCeti.coeff_krawtchouk_generating]
    norm_num
  · have hn_lt_w : n < w := by omega
    rw [sympWeightEnum_eq_zero_of_lt _ hn_lt_w, Nat.cast_zero, mul_zero]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [TauCeti.krawtchouk_eq_zero_of_lt 4 n w j (by omega) hn_lt_w, Int.cast_zero, mul_zero]

private def lpWeights16 : ℕ → ℤ
  | 0 => 1296 | 1 => 207 | 2 => 140 | 3 => 42 | 4 => 12 | 5 => 3 | _ => 0

private lemma lpWeights16_krawtchouk_bound :
    ∀ j ∈ Finset.range 17,
      (if j = 0 then (442368 : ℤ) else 0) ≤
        (∑ w ∈ Finset.range 6, lpWeights16 w * TauCeti.krawtchouk 4 16 w j) -
          (if j < 6 then 4096 * lpWeights16 j else 0) := by
  intro j hj; rw [Finset.mem_range] at hj
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, lpWeights16,
    TauCeti.krawtchouk_def]
  interval_cases j <;> decide

/-- **Erratum 1 (`README.md#formalization-notes`)**: There does not exist a binary quantum
stabilizer code with
parameters `[[16, 4, d ≥ 6]]₂` (disproving the `i = 1` misprint `[[16, 4, d ≥ 6]]₂` in the
statement of the unnumbered Theorem in Section 4.2). -/
theorem not_exists_quantum_code_16_4_6 :
    ¬ ∃ Q : BinaryStabilizerCode 16, Q.logicalDim = 4 ∧ 6 ≤ Q.minDist := by
  rintro ⟨Q, hdim, hdist⟩
  have hV_dim : Module.finrank (ZMod 2) ((Fin 16 → ZMod 2) × (Fin 16 → ZMod 2)) = 32 := by
    simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
  have hS_le : Module.finrank (ZMod 2) Q.stabilizer ≤ 32 :=
    hV_dim ▸ Submodule.finrank_le Q.stabilizer
  have hS_dim : Module.finrank (ZMod 2) Q.stabilizer = 12 := by
    rw [BinaryStabilizerCode.logicalDim_def] at hdim; omega
  have hsub_dual : Q.stabilizer ≤ TauCeti.symplecticDual Q.stabilizer := Q.isotropic
  have hB_eq_A : ∀ w < 6, sympWeightEnum (TauCeti.symplecticDual Q.stabilizer) w =
      sympWeightEnum Q.stabilizer w := by
    classical
    by_cases heq_dual : Q.stabilizer = TauCeti.symplecticDual Q.stabilizer
    · intro w _; rw [← heq_dual]
    · have hminDist_eq : Q.minDist = sInf {d : ℕ | ∃ u ∈ TauCeti.symplecticDual Q.stabilizer,
          u ∉ Q.stabilizer ∧ TauCeti.symplecticWeight u = d} := by
        rw [BinaryStabilizerCode.minDist_def,
          ite_eq_right_iff.mpr fun h ↦ False.elim (heq_dual h)]
      have hdual_wt_ge : ∀ u ∈ TauCeti.symplecticDual Q.stabilizer, u ∉ Q.stabilizer →
          6 ≤ TauCeti.symplecticWeight u := fun u hu1 hu2 ↦ by
        rw [hminDist_eq] at hdist; exact hdist.trans (Nat.sInf_le ⟨u, hu1, hu2, rfl⟩)
      intro w _
      dsimp only [sympWeightEnum]
      congr 1; ext u; simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨hu1, hu2⟩ ↦ ⟨?_, hu2⟩, fun ⟨hu1, hu2⟩ ↦ ⟨hsub_dual hu1, hu2⟩⟩
      by_contra hu2'; have := hdual_wt_ge u hu1 hu2'; omega
  let A : ℕ → ℚ := fun j ↦ (sympWeightEnum Q.stabilizer j : ℚ)
  let B : ℕ → ℚ := fun j ↦ (sympWeightEnum (TauCeti.symplecticDual Q.stabilizer) j : ℚ)
  have hsum_eq :
      (∑ w ∈ Finset.range 6, (lpWeights16 w : ℚ) * (4096 * B w)) =
        ∑ w ∈ Finset.range 6, (lpWeights16 w : ℚ) *
          ∑ j ∈ Finset.range 17, A j * (TauCeti.krawtchouk 4 16 w j : ℚ) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hmw := symplectic_macWilliams_coeff Q.stabilizer w
    rw [hS_dim, show (2 : ℚ) ^ 12 = 4096 by norm_num] at hmw
    rw [hmw]
  have hrew_lhs :
      (∑ w ∈ Finset.range 6, (lpWeights16 w : ℚ) * (4096 * B w)) =
        ∑ j ∈ Finset.range 17, A j *
          ((if j < 6 then (4096 * lpWeights16 j : ℤ) else 0 : ℤ) : ℚ) := by
    have hsplit : Finset.range 17 = Finset.range 6 ∪ Finset.Ico 6 17 := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hzero_tail : (∑ j ∈ Finset.Ico 6 17, A j *
        ((if j < 6 then (4096 * lpWeights16 j : ℤ) else 0 : ℤ) : ℚ)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Ico] at hj; simp [show ¬ j < 6 by omega]
    rw [hsplit, Finset.sum_union (by simp [Finset.disjoint_left]; omega), hzero_tail, add_zero]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.mem_range] at hw
    have hBA : B w = A w := by dsimp only [A, B]; exact_mod_cast hB_eq_A w hw
    rw [hBA]; simp only [hw, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]; ring
  have hrew_rhs :
      (∑ w ∈ Finset.range 6, (lpWeights16 w : ℚ) *
          ∑ j ∈ Finset.range 17, A j * (TauCeti.krawtchouk 4 16 w j : ℚ)) =
        ∑ j ∈ Finset.range 17, A j *
          ((∑ w ∈ Finset.range 6, lpWeights16 w * TauCeti.krawtchouk 4 16 w j : ℤ) : ℚ) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Int.cast_mul]; ring
  rw [hrew_lhs, hrew_rhs] at hsum_eq
  have hdiff_zero : (∑ j ∈ Finset.range 17, A j *
      (((∑ w ∈ Finset.range 6, lpWeights16 w * TauCeti.krawtchouk 4 16 w j) -
        (if j < 6 then 4096 * lpWeights16 j else 0) : ℤ) : ℚ)) = 0 := by
    simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hlower : (∑ j ∈ Finset.range 17, A j * ((if j = 0 then (442368 : ℤ) else 0 : ℤ) : ℚ)) ≤
      ∑ j ∈ Finset.range 17, A j *
        (((∑ w ∈ Finset.range 6, lpWeights16 w * TauCeti.krawtchouk 4 16 w j) -
          (if j < 6 then 4096 * lpWeights16 j else 0) : ℤ) : ℚ) :=
    Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (Int.cast_le.mpr (lpWeights16_krawtchouk_bound j hj))
        (Nat.cast_nonneg _)
  have hlower_val :
      (∑ j ∈ Finset.range 17, A j * ((if j = 0 then (442368 : ℤ) else 0 : ℤ) : ℚ)) = 442368 := by
    rw [Finset.sum_eq_single 0]
    · simp only [A, ↓reduceIte, sympWeightEnum_zero, Nat.cast_one, Int.cast_ofNat, one_mul]
    · intro j _ hj0; simp only [hj0, ↓reduceIte, Int.cast_zero, mul_zero]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by decide)))
  linarith

end Nonexistence16_4_6

/-! ### Erratum 2: Non-permutation-equivalence of duadic `ω`-constacyclic codes at `n = 5` -/

section DuadicOmegaFiveCounterexample

private lemma coset15_10 : cyclotomicCoset4 (3 * 5) 10 = {10} :=
  cyclotomicCoset4_eq_of_bounded 1 10 _ (by decide) (by decide) (by decide)

private lemma splitting_five_omega_aux (t : ℕ) (ht : t = 3) :
    let X : Finset (ZMod (t * 5)) := cyclotomicCoset4 (t * 5) 10
    let S₁ : Finset (ZMod (t * 5)) := cyclotomicCoset4 (t * 5) 1
    let S₂ : Finset (ZMod (t * 5)) := cyclotomicCoset4 (t * 5) 7
    Int.gcd (-2) (t * 5) = 1 ∧
    IsCyclotomicUnion (t * 5) X ∧
    IsCyclotomicUnion (t * 5) S₁ ∧
    IsCyclotomicUnion (t * 5) S₂ ∧
    X ∪ S₁ ∪ S₂ = omegaSet 5 t ∧
    X.Nonempty ∧ S₁.Nonempty ∧ S₂.Nonempty ∧
    Disjoint X S₁ ∧ Disjoint X S₂ ∧ Disjoint S₁ S₂ ∧
    S₁.image (multiplier (t * 5) (-2)) = S₂ ∧
    S₂.image (multiplier (t * 5) (-2)) = S₁ ∧
    (∀ s ∈ X, (cyclotomicCoset4 (t * 5) s).image (multiplier (t * 5) (-2)) =
      cyclotomicCoset4 (t * 5) s) := by
  subst ht; dsimp only
  have hc1 : cyclotomicCoset4 (3 * 5) 1 = {1, 4} :=
    cyclotomicCoset4_eq_of_bounded 2 1 _ (by decide) (by decide) (by decide)
  have hc7 : cyclotomicCoset4 (3 * 5) 7 = {7, 13} :=
    cyclotomicCoset4_eq_of_bounded 2 7 _ (by decide) (by decide) (by decide)
  rw [coset15_10, hc1, hc7]
  refine ⟨by decide,
    isCyclotomicUnion_of_closed _ (by decide),
    isCyclotomicUnion_of_closed _ (by decide),
    isCyclotomicUnion_of_closed _ (by decide),
    eq_omegaSet_three_of_subset (by decide) _ (by decide) (by decide),
    by decide, by decide, by decide, by decide, by decide, by decide,
    image_multiplier_eq_of_closed (-2) _ _ (by decide) (by decide),
    image_multiplier_eq_of_closed (-2) _ _ (by decide) (by decide),
    fun s hs ↦ ?_⟩
  simp only [Finset.mem_singleton] at hs; subst hs; rw [coset15_10]
  exact image_multiplier_eq_of_closed (-2) _ _ (by decide) (by decide)

private noncomputable def quadFiveA : GF4[X] := X ^ 2 + C 1 * X + C omega
private noncomputable def quadFiveB : GF4[X] := X ^ 2 + C omega * X + C omega
private noncomputable def genFiveA : GF4[X] := (X + C (omega ^ 2)) * quadFiveA
private noncomputable def genFiveB : GF4[X] := (X + C (omega ^ 2)) * quadFiveB

private lemma monic_and_natDegree_quad (a b : GF4) :
    (X ^ 2 + C a * X + C b).Monic ∧ (X ^ 2 + C a * X + C b).natDegree = 2 := by
  rw [add_assoc]
  have hdeg : (C a * X + C b : GF4[X]).degree < (2 : WithBot ℕ) :=
    lt_of_le_of_lt ((Polynomial.degree_add_le _ _).trans
      (max_le (Polynomial.degree_C_mul_X_le a) (Polynomial.degree_C_le.trans (by decide))))
      (by decide)
  refine ⟨Polynomial.monic_X_pow_add hdeg, ?_⟩
  have hndeg : (C a * X + C b : GF4[X]).natDegree < (X ^ 2 : GF4[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have h1 : (C a * X + C b : GF4[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le a X).trans (by simp)) (by simp))
    omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hndeg, Polynomial.natDegree_X_pow]

private lemma irreducible_quadFiveA : Irreducible quadFiveA := by
  have h2 : ∀ z : GF4, z + z = 0 := CharTwo.add_self_eq_zero
  have hno_root : ∀ r : GF4, quadFiveA.eval r ≠ 0 := by
    intro r
    simp only [quadFiveA, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, map_one, one_mul]
    rcases gf4_eq_cases r with rfl | rfl | rfl | rfl
    · simpa using omega_ne_zero
    · rw [one_pow, h2 1, zero_add]; exact omega_ne_zero
    · rw [omega_sq, add_assoc, h2 omega, add_zero]
      intro h0; apply omega_ne_one
      calc omega = (omega + 1) + 1 := by rw [add_assoc, h2 1, add_zero]
        _ = 1 := by rw [h0, zero_add]
    · have hw4 : (omega ^ 2) ^ 2 = omega := by
        calc (omega ^ 2) ^ 2 = omega ^ 3 * omega := by ring
          _ = omega := by rw [omega_pow_three, one_mul]
      rw [hw4, omega_sq, ← add_assoc, h2 omega, zero_add]
      intro h0; apply omega_ne_one
      calc omega = omega + (1 + 1) := by rw [h2 1, add_zero]
        _ = (1 + omega) + 1 := by ring
        _ = 1 := by rw [h0, zero_add]
  have hmonA : quadFiveA.Monic := (monic_and_natDegree_quad 1 omega).1
  have hdegA : quadFiveA.natDegree = 2 := (monic_and_natDegree_quad 1 omega).2
  refine ⟨fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [hdegA] at this; omega,
    fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h0 ↦ hmonA.ne_zero (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 ↦ hmonA.ne_zero (by rw [hab, h0, mul_zero])
  have hdeg_sum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdegA]
  rcases Nat.eq_zero_or_pos a.natDegree with ha | ha
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero ha] at hab ⊢
    exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc0 ↦ ha0
      (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc0, map_zero]))
  · rcases Nat.eq_zero_or_pos b.natDegree with hb | hb
    · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hb] at hab ⊢
      exact Polynomial.isUnit_C.mpr (Ne.isUnit fun hc0 ↦ hb0
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb, hc0, map_zero]))
    · exfalso
      obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one (by omega : a.natDegree = 1)
      apply hno_root r
      rw [hab, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]

private lemma genFiveA_mul_genFiveB :
    genFiveA * genFiveB = (X + C (omega ^ 2)) * (X ^ 5 - C omega) := by
  have h2 : ∀ z : GF4, z + z = 0 := CharTwo.add_self_eq_zero
  have hw_sum : omega ^ 2 + omega = 1 := by
    calc omega ^ 2 + omega = (omega + 1) + omega := by rw [omega_sq]
      _ = (omega + omega) + 1 := by ring
      _ = 1 := by rw [h2, zero_add]
  have hw4 : omega ^ 4 = omega := by
    calc omega ^ 4 = omega ^ 3 * omega := by ring
      _ = omega := by rw [omega_pow_three, one_mul]
  have hquad_prod : quadFiveA * quadFiveB =
      X ^ 4 + C (omega ^ 2) * X ^ 3 + C omega * X ^ 2 + X + C (omega ^ 2) := by
    have hcoeff2 : omega + omega + omega = omega := by rw [h2 omega, zero_add]
    calc
      quadFiveA * quadFiveB
          = X ^ 4 + C (omega + 1) * X ^ 3 + C (omega + omega + omega) * X ^ 2 +
              C (omega ^ 2 + omega) * X + C (omega ^ 2) := by
            dsimp only [quadFiveA, quadFiveB]; simp only [map_add, map_pow, map_one]; ring
      _ = X ^ 4 + C (omega ^ 2) * X ^ 3 + C omega * X ^ 2 + X + C (omega ^ 2) := by
            rw [← omega_sq, hcoeff2, hw_sum, map_one, one_mul]
  have hlin_prod :
      (X + C (omega ^ 2)) *
          (X ^ 4 + C (omega ^ 2) * X ^ 3 + C omega * X ^ 2 + X + C (omega ^ 2)) =
        X ^ 5 - C omega := by
    have hc3 : omega + omega ^ 4 = 0 := by rw [hw4, h2]
    calc
      (X + C (omega ^ 2)) *
          (X ^ 4 + C (omega ^ 2) * X ^ 3 + C omega * X ^ 2 + X + C (omega ^ 2))
          = X ^ 5 + C (omega ^ 2 + omega ^ 2) * X ^ 4 + C (omega + omega ^ 4) * X ^ 3 +
              C (1 + omega ^ 3) * X ^ 2 + C (omega ^ 2 + omega ^ 2) * X + C (omega ^ 4) := by
            simp only [map_add, map_pow, map_one]; ring
      _ = X ^ 5 - C omega := by
            rw [h2 (omega ^ 2), hc3, omega_pow_three, h2 1, hw4, map_zero, zero_mul, zero_mul,
              zero_mul, zero_mul, add_zero, add_zero, add_zero, add_zero,
              sub_eq_add_neg, ← map_neg, CharTwo.neg_eq]
  calc
    genFiveA * genFiveB
        = (X + C (omega ^ 2)) * ((X + C (omega ^ 2)) * (quadFiveA * quadFiveB)) := by
          dsimp only [genFiveA, genFiveB]; ring
    _ = (X + C (omega ^ 2)) * (X ^ 5 - C omega) := by rw [hquad_prod, hlin_prod]

private noncomputable def gf4ToFin4 (x : GF4) : Fin 4 :=
  (TauCeti.finFourEquiv (GaloisField.card 2 2 (by decide)) omega_sq_add_omega_add_one).symm x

private lemma not_isPermutationEquivalent_genFiveA_genFiveB :
    ¬ TauCeti.IsPermutationEquivalent (cyclicCodeOfGenPoly 5 genFiveA)
      (cyclicCodeOfGenPoly 5 genFiveB) := by
  rw [TauCeti.isPermutationEquivalent_iff]
  rintro ⟨e, heq⟩
  have h2 : ∀ z : GF4, z + z = 0 := CharTwo.add_self_eq_zero
  have hf0 : gf4ToFin4 0 = 0 := (Equiv.symm_apply_eq _).mpr (by simp [TauCeti.finFourEquiv_apply])
  have hf1 : gf4ToFin4 1 = 1 := (Equiv.symm_apply_eq _).mpr (by simp [TauCeti.finFourEquiv_apply])
  have hfw : gf4ToFin4 omega = 2 :=
    (Equiv.symm_apply_eq _).mpr (by simp [TauCeti.finFourEquiv_apply])
  have hfw2 : gf4ToFin4 (omega ^ 2) = 3 :=
    (Equiv.symm_apply_eq _).mpr (by simp [TauCeti.finFourEquiv_apply])
  have hw_sum : omega ^ 2 + omega = 1 := by
    calc omega ^ 2 + omega = (omega + 1) + omega := by rw [omega_sq]
      _ = (omega + omega) + 1 := by ring
      _ = 1 := by rw [h2, zero_add]
  have hw21 : omega ^ 2 + 1 = omega := by
    calc omega ^ 2 + 1 = (omega + 1) + 1 := by rw [omega_sq]
      _ = omega + (1 + 1) := by ring
      _ = omega := by rw [h2, add_zero]
  have hgenA_poly : genFiveA = C 1 + C 1 * X + C omega * X ^ 2 + C 1 * X ^ 3 := by
    calc genFiveA
        = X ^ 3 + C (omega ^ 2 + 1) * X ^ 2 + C (omega ^ 2 + omega) * X + C (omega ^ 3) := by
          dsimp only [genFiveA, quadFiveA]; simp only [map_add, map_pow, map_one]; ring
      _ = C 1 + C 1 * X + C omega * X ^ 2 + C 1 * X ^ 3 := by
          rw [hw21, hw_sum, omega_pow_three, map_one]; ring
  have hgenB_poly : genFiveB = C 1 + C (omega ^ 2) * X + C 1 * X ^ 2 + C 1 * X ^ 3 := by
    calc genFiveB
        = X ^ 3 + C (omega ^ 2 + omega) * X ^ 2 + C (omega ^ 3 + omega) * X + C (omega ^ 3) := by
          dsimp only [genFiveB, quadFiveB]; simp only [map_add, map_pow]; ring
      _ = C 1 + C (omega ^ 2) * X + C 1 * X ^ 2 + C 1 * X ^ 3 := by
          rw [hw_sum, omega_pow_three, add_comm 1 omega, ← omega_sq, map_one]; ring
  have hmonB : quadFiveB.Monic := (monic_and_natDegree_quad omega omega).1
  have hdegQB : quadFiveB.natDegree = 2 := (monic_and_natDegree_quad omega omega).2
  have hdegB : genFiveB.natDegree = 3 := by
    rw [genFiveB, Polynomial.natDegree_mul (Polynomial.monic_X_add_C _).ne_zero
      hmonB.ne_zero, Polynomial.natDegree_X_add_C, hdegQB]
  have hdegA_lt : genFiveA.degree < 5 := by
    have hmonA : quadFiveA.Monic := (monic_and_natDegree_quad 1 omega).1
    have hdegQA : quadFiveA.natDegree = 2 := (monic_and_natDegree_quad 1 omega).2
    have hdegA : genFiveA.natDegree = 3 := by
      rw [genFiveA, Polynomial.natDegree_mul (Polynomial.monic_X_add_C _).ne_zero
        hmonA.ne_zero, Polynomial.natDegree_X_add_C, hdegQA]
    exact (Polynomial.degree_le_natDegree.trans_lt (by rw [hdegA]; decide))
  let v₀ : Fin 5 → GF4 := polyToCodeword 5 genFiveA
  have hv₀_mem : v₀ ∈ cyclicCodeOfGenPoly 5 genFiveA := by
    rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hdegA_lt]
  let w : Fin 5 → GF4 := LinearEquiv.funCongrLeft GF4 GF4 e.symm v₀
  have hw_mem : w ∈ cyclicCodeOfGenPoly 5 genFiveB := heq ▸ Submodule.mem_map_of_mem hv₀_mem
  have hcount : ∀ c : Fin 4,
      (Finset.univ.filter fun i : Fin 5 ↦ gf4ToFin4 (w i) = c).card =
        (Finset.univ.filter fun i : Fin 5 ↦ gf4ToFin4 (v₀ i) = c).card := fun c ↦
    Finset.card_bij (fun i _ ↦ e.symm i)
      (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun j hj ↦ ⟨e j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [w] using (Finset.mem_filter.mp hj).2⟩, e.symm_apply_apply j⟩)
  have hv₀_f4 : ∀ i : Fin 5, gf4ToFin4 (v₀ i) = (![1, 1, 2, 1, 0] : Fin 5 → Fin 4) i := fun i ↦ by
    fin_cases i <;>
      simp only [v₀, polyToCodeword_apply, hgenA_poly, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] <;>
      norm_num [hf0, hf1, hfw]
  have hw_c1 : (Finset.univ.filter fun i : Fin 5 ↦ gf4ToFin4 (w i) = 1).card = 3 := by
    rw [hcount 1]; simp only [hv₀_f4]; decide
  have hw_c2 : (Finset.univ.filter fun i : Fin 5 ↦ gf4ToFin4 (w i) = 2).card = 1 := by
    rw [hcount 2]; simp only [hv₀_f4]; decide
  obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hw_mem
  have hq_deg : q.natDegree ≤ 1 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hlt := natDegree_codewordToPoly_lt w
      have hgenB_ne : genFiveB ≠ 0 := fun h0 ↦ by simp [h0] at hdegB
      rw [hq, Polynomial.natDegree_mul hgenB_ne hq0, hdegB] at hlt
      omega
  generalize hc₀_def : q.coeff 0 = c₀
  generalize hc₁_def : q.coeff 1 = c₁
  have hq_eq : q = C c₀ + C c₁ * X := by
    ext k; rcases k with _ | _ | k
    · simp [hc₀_def]
    · simp [hc₁_def]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k + 2)]; simp
  have hprod_poly :
      genFiveB * (C c₀ + C c₁ * X) =
        C c₀ + C (c₀ * omega ^ 2 + c₁) * X + C (c₀ + c₁ * omega ^ 2) * X ^ 2 +
          C (c₀ + c₁) * X ^ 3 + C c₁ * X ^ 4 := by
    rw [hgenB_poly]; simp only [map_add, map_mul, map_one]; ring
  have hcoeff := fun k : Fin 5 ↦ congrArg (fun p : GF4[X] ↦ p.coeff k.1) hq
  have h0 := hcoeff 0; have h1 := hcoeff 1; have h2' := hcoeff 2
  have h3 := hcoeff 3; have h4 := hcoeff 4
  rw [hq_eq, hprod_poly] at h0 h1 h2' h3 h4
  simp only [coeff_codewordToPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h0 h1 h2' h3 h4
  norm_num at h0 h1 h2' h3 h4
  let ok (p : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
    ((if p.1 = 1 then (1 : ℕ) else 0) + (if p.2.1 = 1 then 1 else 0) +
      (if p.2.2.1 = 1 then 1 else 0) + (if p.2.2.2.1 = 1 then 1 else 0) +
      (if p.2.2.2.2 = 1 then 1 else 0) == 3) &&
    ((if p.1 = 2 then (1 : ℕ) else 0) + (if p.2.1 = 2 then 1 else 0) +
      (if p.2.2.1 = 2 then 1 else 0) + (if p.2.2.2.1 = 2 then 1 else 0) +
      (if p.2.2.2.2 = 2 then 1 else 0) == 1)
  have hok_true :
      ok (gf4ToFin4 (w 0), gf4ToFin4 (w 1), gf4ToFin4 (w 2), gf4ToFin4 (w 3), gf4ToFin4 (w 4)) =
        true := by
    have hc1 := hw_c1
    have hc2 := hw_c2
    rw [Finset.card_filter, Fin.sum_univ_five] at hc1 hc2
    dsimp only [ok]
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    exact ⟨hc1, hc2⟩
  have hok_false :
      ok (gf4ToFin4 (w 0), gf4ToFin4 (w 1), gf4ToFin4 (w 2), gf4ToFin4 (w 3), gf4ToFin4 (w 4)) =
        false := by
    rw [h0, h1, h2', h3, h4]
    have hfw1 : gf4ToFin4 (omega + 1) = 3 := by rw [← omega_sq]; exact hfw2
    have hww : omega * omega = omega + 1 := (sq omega).symm.trans omega_sq
    have h1w : 1 + omega = omega + 1 := add_comm 1 omega
    have h1w_add : ∀ x : GF4, 1 + (omega + x) = omega + (1 + x) := fun x ↦ by ring
    have hw_cancel : ∀ x : GF4, omega + (omega + x) = x := fun x ↦ by
      rw [← add_assoc, h2 omega, zero_add]
    rcases gf4_eq_cases c₀ with rfl | rfl | rfl | rfl <;>
      rcases gf4_eq_cases c₁ with rfl | rfl | rfl | rfl <;>
      simp only [zero_mul, one_mul, mul_one, mul_add, add_mul, zero_add, add_zero,
        omega_sq, hww, h1w, h1w_add, hw_cancel, add_assoc, h2, hf0, hf1, hfw, hfw1] <;>
      decide
  rw [hok_true] at hok_false
  exact Bool.noConfusion hok_false

private lemma eq_quadFiveA_of_monic_dvd {q : GF4[X]} (hq_mon : q.Monic) (hq_deg : q.natDegree = 2)
    (hdvd : quadFiveA ∣ q) : q = quadFiveA := by
  obtain ⟨c, hc⟩ := hdvd
  have hmonA : quadFiveA.Monic := (monic_and_natDegree_quad 1 omega).1
  have hdegA : quadFiveA.natDegree = 2 := (monic_and_natDegree_quad 1 omega).2
  have hc0 : c ≠ 0 := fun h0 ↦ hq_mon.ne_zero (by rw [hc, h0, mul_zero])
  have hc_deg : c.natDegree = 0 := by
    have hsum := Polynomial.natDegree_mul hmonA.ne_zero hc0
    rw [← hc, hq_deg, hdegA] at hsum; omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg] at hc
  have hlead := congrArg Polynomial.leadingCoeff hc
  rw [hq_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hmonA.leadingCoeff,
    one_mul, Polynomial.leadingCoeff_C] at hlead
  rw [hc, ← hlead, map_one, mul_one]

/-- **Erratum 2 (`README.md#formalization-notes`)**: For `n = 5` and `a = ω`, the sets `X = Z(10)`,
`S₁ = Z(1)`, and
`S₂ = Z(7)` form a `μ_{-2}`-splitting of `Ω_ω` modulo `15`, yet the corresponding even-like duadic
`ω`-constacyclic codes `D₁` and `D₂` with defining sets `S₁ ∪ X` and `S₂ ∪ X` are not permutation
equivalent (disproving Theorem `\ref{T:2}` Part 1 when `3 ∣ |Ω_a|`). -/
theorem not_isPermutationEquivalent_duadic_omega_five :
    let X : Finset (ZMod (orderOf omegaUnit * 5)) :=
      cyclotomicCoset4 (orderOf omegaUnit * 5) 10
    let S₁ : Finset (ZMod (orderOf omegaUnit * 5)) :=
      cyclotomicCoset4 (orderOf omegaUnit * 5) 1
    let S₂ : Finset (ZMod (orderOf omegaUnit * 5)) :=
      cyclotomicCoset4 (orderOf omegaUnit * 5) 7
    ∃ (hsplit : IsSplitting 5 omegaUnit X S₁ S₂ (-2)),
      ∀ {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
        {α : K} (hα : IsConstacyclicRoot 5 omegaUnit α),
        let hS₁X : IsCyclotomicUnion (orderOf omegaUnit * 5) (S₁ ∪ X) := fun s hs ↦ by
          rcases Finset.mem_union.mp hs with hs₁ | hsX
          · exact (hsplit.isUnion_S₁ s hs₁).trans Finset.subset_union_left
          · exact (hsplit.isUnion_X s hsX).trans Finset.subset_union_right
        let hS₂X : IsCyclotomicUnion (orderOf omegaUnit * 5) (S₂ ∪ X) := fun s hs ↦ by
          rcases Finset.mem_union.mp hs with hs₂ | hsX
          · exact (hsplit.isUnion_S₂ s hs₂).trans Finset.subset_union_left
          · exact (hsplit.isUnion_X s hsX).trans Finset.subset_union_right
        ¬ TauCeti.IsPermutationEquivalent
          (cyclicCodeOfGenPoly 5 (genPolyOfSet (by decide : 0 < 5) omegaUnit hα hS₁X))
          (cyclicCodeOfGenPoly 5 (genPolyOfSet (by decide : 0 < 5) omegaUnit hα hS₂X)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    splitting_five_omega_aux (orderOf omegaUnit) orderOf_omegaUnit
  let hsplit : IsSplitting 5 omegaUnit
      (cyclotomicCoset4 (orderOf omegaUnit * 5) 10)
      (cyclotomicCoset4 (orderOf omegaUnit * 5) 1)
      (cyclotomicCoset4 (orderOf omegaUnit * 5) 7) (-2) :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  refine ⟨hsplit, ?_⟩
  intro K _ _ _ α hα hS₁X hS₂X hperm
  let Xset := cyclotomicCoset4 (orderOf omegaUnit * 5) 10
  let S₁ := cyclotomicCoset4 (orderOf omegaUnit * 5) 1
  let S₂ := cyclotomicCoset4 (orderOf omegaUnit * 5) 7
  let g₁ := genPolyOfSet (by decide : 0 < 5) omegaUnit hα hS₁X
  let g₂ := genPolyOfSet (by decide : 0 < 5) omegaUnit hα hS₂X
  have hX_eq : Xset = {(10 : ZMod (orderOf omegaUnit * 5))} := by
    have haux : ∀ t : ℕ, t = 3 → cyclotomicCoset4 (t * 5) 10 = {(10 : ZMod (t * 5))} := by
      intro t ht; subst ht; exact coset15_10
    exact haux (orderOf omegaUnit) orderOf_omegaUnit
  have hunion_eq : (S₁ ∪ Xset) ∪ (S₂ ∪ Xset) = omegaSet 5 (orderOf omegaUnit) := by
    rw [← hsplit.union_eq]; ext s; simp only [Finset.mem_union]; tauto
  have hinter_eq : (S₁ ∪ Xset) ∩ (S₂ ∪ Xset) = Xset := by
    ext s; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨by rintro ⟨hs₁ | hsX, hs₂ | hsX⟩
              · exact False.elim (Finset.disjoint_left.mp hsplit.disjoint_S₁S₂ hs₁ hs₂)
              · exact hsX
              · exact hsX
              · exact hsX,
      fun hsX ↦ ⟨Or.inr hsX, Or.inr hsX⟩⟩
  have h10_val : ((10 : ZMod (orderOf omegaUnit * 5)).val) = 10 := by
    have haux : ∀ t : ℕ, t = 3 → ((10 : ZMod (t * 5)).val) = 10 := by
      intro t ht; subst ht; decide
    exact haux (orderOf omegaUnit) orderOf_omegaUnit
  have hα10 : α ^ ((10 : ZMod (orderOf omegaUnit * 5)).val) =
      algebraMap GF4 K (omega ^ 2) := by
    rw [h10_val, show (10 : ℕ) = 5 * 2 by norm_num, pow_mul, hα.2, coe_omegaUnit, map_pow]
  have hneg_w2 : -(algebraMap GF4 K (omega ^ 2)) = algebraMap GF4 K (omega ^ 2) := by
    have hcharK : CharP K 2 := charP_of_injective_algebraMap (algebraMap GF4 K).injective 2
    exact CharTwo.neg_eq _
  have hlin_eq : Polynomial.X - C (algebraMap GF4 K (omega ^ 2)) =
      Polynomial.X + C (algebraMap GF4 K (omega ^ 2)) := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg, hneg_w2]
  have hprod_g : g₁ * g₂ = genFiveA * genFiveB := by
    apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
    rw [Polynomial.map_mul, map_genPolyOfSet, map_genPolyOfSet,
      ← Finset.prod_union_inter, hunion_eq, hinter_eq, hX_eq, Finset.prod_singleton,
      ← map_X_pow_sub_C_eq_prod_omegaSet (by decide : 0 < 5) hα, hα10, coe_omegaUnit,
      genFiveA_mul_genFiveB, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, hlin_eq]
    ring
  have hdvd_lin : ∀ (S : Finset (ZMod (orderOf omegaUnit * 5))) (g : GF4[X]),
      g.map (algebraMap GF4 K) = ∏ s ∈ S, (Polynomial.X - C (α ^ s.val)) →
      (10 : ZMod (orderOf omegaUnit * 5)) ∈ S →
      (Polynomial.X + C (omega ^ 2)) ∣ g := by
    intro S g hg h10_in
    rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), hg, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, ← hlin_eq, ← hα10]
    exact Finset.dvd_prod_of_mem _ h10_in
  obtain ⟨q₁, hq₁⟩ := hdvd_lin (S₁ ∪ Xset) g₁ (map_genPolyOfSet (by decide) omegaUnit hα hS₁X)
    (Finset.mem_union_right _ (hX_eq ▸ Finset.mem_singleton_self _))
  obtain ⟨q₂, hq₂⟩ := hdvd_lin (S₂ ∪ Xset) g₂ (map_genPolyOfSet (by decide) omegaUnit hα hS₂X)
    (Finset.mem_union_right _ (hX_eq ▸ Finset.mem_singleton_self _))
  have hlin_ne : (Polynomial.X + C (omega ^ 2) : GF4[X]) ≠ 0 :=
    (Polynomial.monic_X_add_C _).ne_zero
  have hq_prod : q₁ * q₂ = quadFiveA * quadFiveB := by
    refine mul_left_cancel₀ (mul_ne_zero hlin_ne hlin_ne) ?_
    calc
      ((Polynomial.X + C (omega ^ 2)) * (Polynomial.X + C (omega ^ 2))) * (q₁ * q₂)
          = ((Polynomial.X + C (omega ^ 2)) * q₁) * ((Polynomial.X + C (omega ^ 2)) * q₂) := by
            ring
      _ = g₁ * g₂ := by rw [← hq₁, ← hq₂]
      _ = genFiveA * genFiveB := hprod_g
      _ = ((Polynomial.X + C (omega ^ 2)) * (Polynomial.X + C (omega ^ 2))) *
            (quadFiveA * quadFiveB) := by dsimp only [genFiveA, genFiveB]; ring
  have hq_prop : ∀ {S : Finset (ZMod (orderOf omegaUnit * 5))}
      {hS : IsCyclotomicUnion (orderOf omegaUnit * 5) S} {q : GF4[X]},
      S.card = 3 →
      genPolyOfSet (by decide : 0 < 5) omegaUnit hα hS = (Polynomial.X + C (omega ^ 2)) * q →
      q.Monic ∧ q.natDegree = 2 := by
    intro S hS q hcard hfac
    have hm := monic_genPolyOfSet (by decide : 0 < 5) omegaUnit hα hS
    rw [Polynomial.Monic, hfac, Polynomial.leadingCoeff_mul,
      (Polynomial.monic_X_add_C _).leadingCoeff, one_mul] at hm
    have hq_mon : q.Monic := hm
    have hd : (genPolyOfSet (by decide : 0 < 5) omegaUnit hα hS).natDegree = 3 := by
      rw [natDegree_genPolyOfSet, hcard]
    rw [hfac, Polynomial.natDegree_mul hlin_ne hq_mon.ne_zero, Polynomial.natDegree_X_add_C] at hd
    exact ⟨hq_mon, by omega⟩
  have hcard1 : (S₁ ∪ Xset).card = 3 := by
    have haux : ∀ t : ℕ, t = 3 →
        (cyclotomicCoset4 (t * 5) 1 ∪ cyclotomicCoset4 (t * 5) 10).card = 3 := by
      intro t ht; subst ht
      rw [cyclotomicCoset4_eq_of_bounded 2 1 {1, 4} (by decide) (by decide) (by decide),
        coset15_10]; decide
    exact haux (orderOf omegaUnit) orderOf_omegaUnit
  have hcard2 : (S₂ ∪ Xset).card = 3 := by
    have haux : ∀ t : ℕ, t = 3 →
        (cyclotomicCoset4 (t * 5) 7 ∪ cyclotomicCoset4 (t * 5) 10).card = 3 := by
      intro t ht; subst ht
      rw [cyclotomicCoset4_eq_of_bounded 2 7 {7, 13} (by decide) (by decide) (by decide),
        coset15_10]; decide
    exact haux (orderOf omegaUnit) orderOf_omegaUnit
  obtain ⟨hq₁_mon, hq₁_deg⟩ := hq_prop hcard1 hq₁
  obtain ⟨hq₂_mon, hq₂_deg⟩ := hq_prop hcard2 hq₂
  have hmonA : quadFiveA.Monic := (monic_and_natDegree_quad 1 omega).1
  have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_quadFiveA
  rcases hprime.dvd_or_dvd ⟨quadFiveB, hq_prod⟩ with hdvd1 | hdvd2
  · have hq₁_eq := eq_quadFiveA_of_monic_dvd hq₁_mon hq₁_deg hdvd1
    have hq₂_eq := mul_left_cancel₀ hmonA.ne_zero (hq₁_eq ▸ hq_prod)
    have hg₁_eq : genPolyOfSet (by decide : 0 < 5) omegaUnit hα hS₁X = genFiveA := by
      change g₁ = genFiveA; rw [hq₁, hq₁_eq]; rfl
    have hg₂_eq : genPolyOfSet (by decide : 0 < 5) omegaUnit hα hS₂X = genFiveB := by
      change g₂ = genFiveB; rw [hq₂, hq₂_eq]; rfl
    rw [hg₁_eq, hg₂_eq] at hperm
    exact not_isPermutationEquivalent_genFiveA_genFiveB hperm
  · have hq₂_eq := eq_quadFiveA_of_monic_dvd hq₂_mon hq₂_deg hdvd2
    have hq₁_eq := mul_right_cancel₀ hmonA.ne_zero
      ((hq₂_eq ▸ hq_prod).trans (mul_comm quadFiveA quadFiveB))
    have hg₁_eq : genPolyOfSet (by decide : 0 < 5) omegaUnit hα hS₁X = genFiveB := by
      change g₁ = genFiveB; rw [hq₁, hq₁_eq]; rfl
    have hg₂_eq : genPolyOfSet (by decide : 0 < 5) omegaUnit hα hS₂X = genFiveA := by
      change g₂ = genFiveA; rw [hq₂, hq₂_eq]; rfl
    rw [hg₁_eq, hg₂_eq, TauCeti.isPermutationEquivalent_iff] at hperm
    obtain ⟨e, heq⟩ := hperm
    apply not_isPermutationEquivalent_genFiveA_genFiveB
    rw [TauCeti.isPermutationEquivalent_iff]
    refine ⟨e.symm, ?_⟩
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← heq] at hy
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
      convert hz using 1
      ext i; simp
    · intro hx
      refine ⟨fun i ↦ x (e.symm i), ?_, by ext i; simp⟩
      rw [← heq]
      exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩

end DuadicOmegaFiveCounterexample

end Papers.arxiv_2312_06504
