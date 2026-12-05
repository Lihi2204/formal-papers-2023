module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Prime Power Residue and
   Linear Coverings of Vector Space over $\mathbb{F}_{q}$", arXiv:2305.01856,
   https://arxiv.org/abs/2305.01856, DOI: https://doi.org/10.1016/j.ffa.2023.102199. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2305_01856.Defs
public import Papers.arxiv_2305_01856.LinearCovering

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear-Algebraic Reformulation of Skalba's Condition and Hyperplane Coverings

This module formalizes the reduction from Skalba's multiplicative `q`-th power condition to
linear algebra over `ZMod q` and linear coverings by associated hyperplanes in `Fin k → ZMod q`.

## Main declarations

* `Papers.arxiv_2305_01856.skalbaSeqCondition_powerFreePart_iff`,
  `Papers.arxiv_2305_01856.skalbaCondition_image_powerFreePart_iff`: for `0 < q` and odd `q`,
  replacing nonzero integers by the `q`-free parts of their absolute values preserves
  `skalbaSeqCondition` and `skalbaCondition`.
* `Papers.arxiv_2305_01856.eq_prod_pow_of_exactPrimePowDvd`,
  `Papers.arxiv_2305_01856.exists_rat_pow_prod_zpow_iff_sum_mul_eq_zero`: exact prime-power
  factorization over an injective prime tuple and equivalence between rational `q`-th power
  products and linear congruences modulo `q`.
* `Papers.arxiv_2305_01856.exists_mulVec_scaledExponentMatrix_eq_zero_iff_notMem_span`,
  `Papers.arxiv_2305_01856.forall_exists_mulVec_scaledExponentMatrix_iff_forall_notMem_span`,
  `Papers.arxiv_2305_01856.skalbaSeqCondition_iff_forall_exists_mulVec_scaledExponentMatrix`,
  `Papers.arxiv_2305_01856.skalbaSeqCondition_iff_forall_notMem_span_scaledExponentMatrix`,
  `Papers.arxiv_2305_01856.skalbaSeqCondition_scaledExponentMatrix_tfae`: equivalence between
  `skalbaSeqCondition`, existence of kernel vectors of `scaledExponentMatrix` with nonzero
  coordinate sum, and exclusion of the all-ones vector from the row span of `scaledExponentMatrix`.
* `Papers.arxiv_2305_01856.counterexample_literal_nonzero_kernel_witness`: concrete refutation
  at `q = 3`, `k = 3`, `l = 5`, `b = ![2, 5, 10, 50, 7]` showing that requiring every entry of the
  kernel witness `f` to be nonzero in `ZMod q` fails even when all standing arithmetic and
  covering hypotheses hold.
* In `Papers.arxiv_2305_01856`: `exists_subset_associatedHyperplaneSet_isLinearCovering_iff`,
  `forall_notMem_span_scaledExponentMatrix_iff_exists_subset_isLinearCovering`,
  `forall_notMem_span_scaledExponentMatrix_iff_isLinearCovering`,
  `exists_associatedExponent_ne_zero`,
  `skalbaSeqCondition_iff_exists_subset_isLinearCovering`,
  `skalbaSeqCondition_iff_isLinearCovering_associatedHyperplaneSet`:
  equivalence between row-span exclusion of the all-ones vector and linear coverings by
  `associatedHyperplaneSet`, together with the combined equivalence from `skalbaSeqCondition` to
  hyperplane linear coverings.

## Source correspondence

* `elsarticle-template-num.tex`:
  - Section 2 (`\label{restatement}`, lines 226–257):
    `skalbaSeqCondition_powerFreePart_iff`, `skalbaCondition_image_powerFreePart_iff`,
    `eq_prod_pow_of_exactPrimePowDvd`, `exists_rat_pow_prod_zpow_iff_sum_mul_eq_zero`,
    `exists_mulVec_scaledExponentMatrix_eq_zero_iff_notMem_span`,
    `forall_exists_mulVec_scaledExponentMatrix_iff_forall_notMem_span`,
    `skalbaSeqCondition_iff_forall_exists_mulVec_scaledExponentMatrix`,
    `skalbaSeqCondition_iff_forall_notMem_span_scaledExponentMatrix`,
    `skalbaSeqCondition_scaledExponentMatrix_tfae`.
  - Section 2.1–2.2 (`(I) ↔ (II)`, lines 259–280):
    `exists_subset_associatedHyperplaneSet_isLinearCovering_iff`,
    `forall_notMem_span_scaledExponentMatrix_iff_exists_subset_isLinearCovering`,
    `forall_notMem_span_scaledExponentMatrix_iff_isLinearCovering`,
    `exists_associatedExponent_ne_zero`,
    `skalbaSeqCondition_iff_exists_subset_isLinearCovering`,
    `skalbaSeqCondition_iff_isLinearCovering_associatedHyperplaneSet`.

## Formalization Notes

* Statement discrepancy in the Lemma of Section 2 (`elsarticle-template-num.tex`, line 245):
  condition `B` writes `(f_j)_{j=1}^l ∈ (𝔽_q \ {0})^l` rather than `(f_j)_{j=1}^l ∈ 𝔽_q^l`. The
  author's proof (`elsarticle-template-num.tex`, lines 254–257) characterizes condition `C` via
  `Null(M((c_j))) ⊈ Null([1 ... 1])`, which yields a vector `f ∈ 𝔽_q^l` with `∑_j f_j ≠ 0` whose
  individual entries may vanish. With `(f_j) ∈ 𝔽_q^l`, the three conditions are equivalent
  (`skalbaSeqCondition_scaledExponentMatrix_tfae`), whereas the literal requirement `∀ j, f j ≠ 0`
  is refuted under all standing hypotheses at `q = 3`, `k = 3`, `l = 5`, `b = ![2, 5, 10, 50, 7]`
  (`counterexample_literal_nonzero_kernel_witness`).
-/

public section

open PaperLib

namespace Papers.arxiv_2305_01856

/-- If `m ≠ 0` has all prime factors in the image of an injective prime tuple `p : Fin k → ℕ` and
`Int.ExactPrimePowDvd (p i) (μ i) (m : ℤ)` holds for every `i`, then
`m = ∏ i : Fin k, p i ^ μ i`. -/
theorem eq_prod_pow_of_exactPrimePowDvd {k m : ℕ} {p μ : Fin k → ℕ} (hm : m ≠ 0)
    (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (hsupp : ∀ r ∈ m.primeFactors, r ∈ Finset.univ.image p)
    (hμ : ∀ i, Int.ExactPrimePowDvd (p i) (μ i) (m : ℤ)) :
    m = ∏ i : Fin k, p i ^ μ i := by
  have hm_int : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
  have hμ_eq : ∀ i : Fin k, μ i = m.factorization (p i) := fun i ↦ by
    have h := (Int.exactPrimePowDvd_iff_factorization_eq (hp i) hm_int).mp (hμ i)
    rw [Int.natAbs_natCast] at h
    exact h.symm
  have hprod_self : (∏ r ∈ m.primeFactors, r ^ m.factorization r) = m :=
    Nat.prod_factorization_pow_eq_self hm
  calc
    m = ∏ r ∈ m.primeFactors, r ^ m.factorization r := hprod_self.symm
    _ = ∏ r ∈ Finset.univ.image p, r ^ m.factorization r := by
      refine Finset.prod_subset (fun r hr ↦ hsupp r hr) fun r _ hr ↦ ?_
      have hzero : m.factorization r = 0 := Finsupp.notMem_support_iff.mp (by simpa using hr)
      rw [hzero, pow_zero]
    _ = ∏ i : Fin k, p i ^ m.factorization (p i) :=
      Finset.prod_image fun i₁ _ i₂ _ h ↦ hp_inj h
    _ = ∏ i : Fin k, p i ^ μ i :=
      Finset.prod_congr rfl fun i _ ↦ by rw [hμ_eq i]

/-! ### `q`-free reduction for `skalbaSeqCondition` and `skalbaCondition` -/

/-- Every nonzero integer `z` factors as `(Nat.powerFreePart q z.natAbs : ℤ) * s ^ q` for a
nonzero integer `s` whenever `Odd q`. -/
private lemma exists_eq_powerFreePart_mul_pow_int {q : ℕ} {z : ℤ}
    (hq_odd : Odd q) (hz : z ≠ 0) :
    ∃ s : ℤ, s ≠ 0 ∧ z = (Nat.powerFreePart q z.natAbs : ℤ) * s ^ q := by
  rcases Int.exists_eq_powerFreePart_mul_pow q z with ⟨r, hr_eq, _⟩
  have hr_ne : (r : ℤ) ≠ 0 := fun hr0 ↦ hz <| by
    rw [hr_eq, hr0, zero_pow hq_odd.pos.ne', mul_zero]
  rw [Int.powerFreePart_def] at hr_eq
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · refine ⟨-(r : ℤ), neg_ne_zero.mpr hr_ne, ?_⟩
    rw [Int.sign_eq_neg_one_of_neg hz_neg, neg_one_mul, neg_mul] at hr_eq
    rw [hq_odd.neg_pow, mul_neg]
    exact hr_eq
  · exact absurd rfl hz
  · refine ⟨(r : ℤ), hr_ne, ?_⟩
    rw [Int.sign_eq_one_of_pos hz_pos, one_mul] at hr_eq
    exact hr_eq

private lemma prod_zpow_rat {ι : Type*} (S : Finset ι) (f : ι → ℚ) (n : ℤ) :
    (∏ i ∈ S, f i) ^ n = ∏ i ∈ S, f i ^ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, mul_zpow, ih, Finset.prod_insert ha]

private lemma zpow_sum_rat {ι : Type*} (S : Finset ι) {x : ℚ} (hx : x ≠ 0) (f : ι → ℤ) :
    x ^ (∑ i ∈ S, f i) = ∏ i ∈ S, x ^ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, zpow_add₀ hx, ih, Finset.prod_insert ha]

/-- Replacing a nonzero integer tuple `b : ι → ℤ` by `(Nat.powerFreePart q (b j).natAbs : ℤ)`
leaves existence of a rational `q`-th power witness for `∏ j, (b j : ℚ) ^ (c j * f j)` unchanged
when `Odd q`. -/
private lemma exists_rat_pow_prod_powerFreePart_iff {q : ℕ} {ι : Type*} [Fintype ι] {b : ι → ℤ}
    (hq_odd : Odd q) (hb : ∀ j, b j ≠ 0) (c f : ι → ℤ) :
    (∃ r : ℚ, ∏ j : ι, (b j : ℚ) ^ (c j * f j) = r ^ q) ↔
      ∃ r : ℚ, ∏ j : ι, ((Nat.powerFreePart q (b j).natAbs : ℤ) : ℚ) ^ (c j * f j) = r ^ q := by
  choose s hs_ne hs_eq using fun j ↦ exists_eq_powerFreePart_mul_pow_int hq_odd (hb j)
  let t : ℚ := ∏ j : ι, (s j : ℚ) ^ (c j * f j)
  have ht_ne : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    zpow_ne_zero _ (Int.cast_ne_zero.mpr (hs_ne j))
  have hrel : (∏ j : ι, (b j : ℚ) ^ (c j * f j)) =
      (∏ j : ι, ((Nat.powerFreePart q (b j).natAbs : ℤ) : ℚ) ^ (c j * f j)) * t ^ q := by
    have hterm : ∀ j : ι, (b j : ℚ) ^ (c j * f j) =
        ((Nat.powerFreePart q (b j).natAbs : ℤ) : ℚ) ^ (c j * f j) *
          ((s j : ℚ) ^ (c j * f j)) ^ q := by
      intro j
      have hbj : (b j : ℚ) =
          ((Nat.powerFreePart q (b j).natAbs : ℤ) : ℚ) * (s j : ℚ) ^ q := by
        conv_lhs => rw [hs_eq j]
        push_cast
        rfl
      have hs_pow : ((s j : ℚ) ^ q) ^ (c j * f j) = ((s j : ℚ) ^ (c j * f j)) ^ q := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm (q : ℤ) (c j * f j), zpow_mul, zpow_natCast]
      rw [hbj, mul_zpow, hs_pow]
    calc
      ∏ j : ι, (b j : ℚ) ^ (c j * f j) =
          ∏ j : ι, (((Nat.powerFreePart q (b j).natAbs : ℤ) : ℚ) ^ (c j * f j) *
            ((s j : ℚ) ^ (c j * f j)) ^ q) :=
        Finset.prod_congr rfl fun j _ ↦ hterm j
      _ = (∏ j : ι, ((Nat.powerFreePart q (b j).natAbs : ℤ) : ℚ) ^ (c j * f j)) *
            ∏ j : ι, ((s j : ℚ) ^ (c j * f j)) ^ q := Finset.prod_mul_distrib
      _ = (∏ j : ι, ((Nat.powerFreePart q (b j).natAbs : ℤ) : ℚ) ^ (c j * f j)) * t ^ q := by
        rw [Finset.prod_pow]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r * t⁻¹, ?_⟩
    rw [mul_pow, inv_pow, ← hr, hrel, mul_assoc, mul_inv_cancel₀ (pow_ne_zero q ht_ne), mul_one]
  · rintro ⟨r, hr⟩
    refine ⟨r * t, ?_⟩
    rw [mul_pow, ← hr, hrel]

/-- For `0 < q`, odd `q`, and a finite family of nonzero integers `b : ι → ℤ`, Skalba's indexed
condition holds for `b` if and only if it holds for
`fun j ↦ (Nat.powerFreePart q (b j).natAbs : ℤ)`. -/
theorem skalbaSeqCondition_powerFreePart_iff {q : ℕ} {ι : Type*} [Fintype ι] {b : ι → ℤ}
    (hq : 0 < q) (hq_odd : Odd q) (hb : ∀ j, b j ≠ 0) :
    skalbaSeqCondition q b ↔
      skalbaSeqCondition q (fun j ↦ (Nat.powerFreePart q (b j).natAbs : ℤ)) := by
  have hb' : ∀ j : ι, (Nat.powerFreePart q (b j).natAbs : ℤ) ≠ 0 := fun j ↦
    Nat.cast_ne_zero.mpr (Nat.powerFreePart_ne_zero (Int.natAbs_ne_zero.mpr (hb j)))
  rw [skalbaSeqCondition_iff_exists_rat_pow hq hb, skalbaSeqCondition_iff_exists_rat_pow hq hb']
  exact forall_congr' fun c ↦ exists_congr fun f ↦ and_congr_right fun _ ↦
    exists_rat_pow_prod_powerFreePart_iff hq_odd hb c f

/-- Reindexing a nonzero family `g : κ → ℤ` along any surjective map `π : ι → κ` of finite index
types preserves `skalbaSeqCondition`. -/
private lemma skalbaSeqCondition_comp_surjective_iff {q : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {π : ι → κ} (hπ : Function.Surjective π) {g : κ → ℤ} (hq : 0 < q) (hg : ∀ x, g x ≠ 0) :
    skalbaSeqCondition q (fun i ↦ g (π i)) ↔ skalbaSeqCondition q g := by
  classical
  rw [skalbaSeqCondition_iff_exists_rat_pow hq (fun i ↦ hg (π i)),
    skalbaSeqCondition_iff_exists_rat_pow hq hg]
  constructor
  · intro h c'
    rcases h (fun i ↦ c' (π i)) with ⟨f, hf_sum, r, hr⟩
    let f' : κ → ℤ := fun x ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ π i = x), f i
    refine ⟨f', ?_, r, ?_⟩
    · have hsum : (∑ x : κ, f' x) = ∑ i : ι, f i := by
        simpa [f'] using
          (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
            (fun _ _ ↦ Finset.mem_univ _) f)
      have hcast : (∑ x : κ, (f' x : ZMod q)) = ∑ i : ι, (f i : ZMod q) := by
        simpa only [← Int.cast_sum] using congrArg (Int.cast (R := ZMod q)) hsum
      rwa [hcast]
    · rw [← hr]
      have hfiber : ∀ x : κ,
          (g x : ℚ) ^ (c' x * f' x) =
            ∏ i ∈ Finset.univ.filter (fun i ↦ π i = x), (g (π i) : ℚ) ^ (c' (π i) * f i) := by
        intro x
        have hgx : (g x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hg x)
        have hmul_sum : c' x * f' x =
            ∑ i ∈ Finset.univ.filter (fun i ↦ π i = x), c' x * f i := Finset.mul_sum _ _ _
        rw [hmul_sum, zpow_sum_rat _ hgx]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hπi : π i = x := (Finset.mem_filter.mp hi).2
        rw [hπi]
      calc
        ∏ x : κ, (g x : ℚ) ^ (c' x * f' x) =
            ∏ x : κ, ∏ i ∈ Finset.univ.filter (fun i ↦ π i = x),
              (g (π i) : ℚ) ^ (c' (π i) * f i) :=
          Finset.prod_congr rfl fun x _ ↦ hfiber x
        _ = ∏ i : ι, (g (π i) : ℚ) ^ (c' (π i) * f i) := by
          simpa using
            (Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
              (fun _ _ ↦ Finset.mem_univ _) fun i ↦ (g (π i) : ℚ) ^ (c' (π i) * f i))
  · intro h c
    choose σ hσ using hπ
    rcases h (fun x ↦ c (σ x)) with ⟨f', hf'_sum, r, hr⟩
    let f : ι → ℤ := fun i ↦ ∑ x : κ, if σ x = i then f' x else 0
    refine ⟨f, ?_, r, ?_⟩
    · have hsum : (∑ i : ι, f i) = ∑ x : κ, f' x := by
        dsimp [f]
        rw [Finset.sum_comm]
        simp
      have hcast : (∑ i : ι, (f i : ZMod q)) = ∑ x : κ, (f' x : ZMod q) := by
        simpa only [← Int.cast_sum] using congrArg (Int.cast (R := ZMod q)) hsum
      rwa [hcast]
    · rw [← hr]
      have hterm : ∀ i : ι,
          (g (π i) : ℚ) ^ (c i * f i) =
            ∏ x : κ, if σ x = i then (g (π i) : ℚ) ^ (c i * f' x) else 1 := by
        intro i
        have hgi : (g (π i) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hg (π i))
        have hexp : c i * f i = ∑ x : κ, if σ x = i then c i * f' x else 0 := by
          dsimp [f]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
        rw [hexp, zpow_sum_rat _ hgi]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp
      calc
        ∏ i : ι, (g (π i) : ℚ) ^ (c i * f i) =
            ∏ i : ι, ∏ x : κ, if σ x = i then (g (π i) : ℚ) ^ (c i * f' x) else 1 :=
          Finset.prod_congr rfl fun i _ ↦ hterm i
        _ = ∏ x : κ, ∏ i : ι, if σ x = i then (g (π i) : ℚ) ^ (c i * f' x) else 1 :=
          Finset.prod_comm
        _ = ∏ x : κ, (g x : ℚ) ^ (c (σ x) * f' x) := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          simp [hσ x]

/-- Replacing each element `b ∈ B` of a finite set of nonzero integers by
`(Nat.powerFreePart q b.natAbs : ℤ)` preserves `skalbaCondition` when `0 < q` and `Odd q`. -/
theorem skalbaCondition_image_powerFreePart_iff {q : ℕ} {B : Finset ℤ}
    (hq : 0 < q) (hq_odd : Odd q) (hB : ∀ b ∈ B, b ≠ 0) :
    skalbaCondition q (B.image fun b ↦ (Nat.powerFreePart q b.natAbs : ℤ)) ↔
      skalbaCondition q B := by
  classical
  let B' := B.image fun b ↦ (Nat.powerFreePart q b.natAbs : ℤ)
  let π : B → B' := fun x ↦
    ⟨(Nat.powerFreePart q (x : ℤ).natAbs : ℤ), Finset.mem_image_of_mem _ x.2⟩
  have hπ : Function.Surjective π := by
    rintro ⟨y, hy⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb⟩, rfl⟩
  have hg : ∀ y : B', (y : ℤ) ≠ 0 := by
    rintro ⟨y, hy⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    exact Nat.cast_ne_zero.mpr (Nat.powerFreePart_ne_zero (Int.natAbs_ne_zero.mpr (hB b hb)))
  rw [skalbaCondition_iff, ← skalbaSeqCondition_iff (b := fun y : B' ↦ (y : ℤ)),
    skalbaCondition_iff, ← skalbaSeqCondition_iff (b := fun x : B ↦ (x : ℤ)),
    skalbaSeqCondition_powerFreePart_iff hq hq_odd (fun x : B ↦ hB x.1 x.2)]
  exact (skalbaSeqCondition_comp_surjective_iff hπ hq hg).symm

/-! ### Prime-factorization congruence rewrite -/

private lemma padicValRat_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (S : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ S, f i ≠ 0) :
    padicValRat p (∏ i ∈ S, f i) = ∑ i ∈ S, padicValRat p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, padicValRat.mul hfa hprod, ih hfs, Finset.sum_insert ha]

/-- For an injective family of primes `p : Fin k → ℕ` and integer exponents `e : Fin k → ℤ`, the
rational product `∏ i, (p i : ℚ) ^ (e i)` is a rational `q`-th power if and only if `(q : ℤ)`
divides every `e i`. -/
private lemma exists_rat_pow_prod_prime_zpow_iff {q k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) (e : Fin k → ℤ) :
    (∃ r : ℚ, ∏ i : Fin k, (p i : ℚ) ^ e i = r ^ q) ↔ ∀ i : Fin k, (q : ℤ) ∣ e i := by
  constructor
  · rintro ⟨r, hr⟩ i₀
    have : Fact (p i₀).Prime := ⟨hp i₀⟩
    have hterm_ne : ∀ i : Fin k, (p i : ℚ) ^ e i ≠ 0 := fun i ↦
      zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hp i).ne_zero)
    have hval := congrArg (padicValRat (p i₀)) hr
    rw [padicValRat.pow, padicValRat_prod Finset.univ (fun i _ ↦ hterm_ne i)] at hval
    have hsum : (∑ i : Fin k, padicValRat (p i₀) ((p i : ℚ) ^ e i)) = e i₀ := by
      have hsingle : ∀ i : Fin k,
          padicValRat (p i₀) ((p i : ℚ) ^ e i) = if i = i₀ then e i₀ else 0 := by
        intro i
        rw [padicValRat.zpow]
        by_cases hi : i = i₀
        · subst hi
          simp [padicValRat.self (hp i).one_lt]
        · simp only [hi, ↓reduceIte, padicValRat.of_nat]
          have hndvd : ¬ p i₀ ∣ p i := by
            rw [Nat.dvd_prime (hp i)]
            rintro (h1 | heq)
            · exact (hp i₀).ne_one h1
            · exact hi (hp_inj heq.symm)
          rw [multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero, mul_zero]
      simp [hsingle]
    rw [hsum] at hval
    exact ⟨padicValRat (p i₀) r, hval⟩
  · intro hdvd
    choose d hd using hdvd
    refine ⟨∏ i : Fin k, (p i : ℚ) ^ d i, ?_⟩
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm (d i) (q : ℤ), ← hd i]

/-- Under an odd exponent `q`, for nonzero integers `b : Fin l → ℤ`, an injective enumeration
`p : Fin k → ℕ` of `powFreePrimeFactors q (Finset.univ.image b)`, and exact prime-power exponents
`ν i j` of `Nat.powerFreePart q (b j).natAbs`, the rational product
`∏ j, (b j : ℚ) ^ (c j * f j)` is a `q`-th power in `ℚ` if and only if
`∑ j, (ν i j : ZMod q) * (c j : ZMod q) * (f j : ZMod q) = 0` holds for every `i : Fin k`. -/
theorem exists_rat_pow_prod_zpow_iff_sum_mul_eq_zero {q k l : ℕ}
    {b : Fin l → ℤ} {p : Fin k → ℕ} {ν : Fin k → Fin l → ℕ} {c f : Fin l → ℤ}
    (hq_odd : Odd q) (hb : ∀ j, b j ≠ 0)
    (hp_inj : Function.Injective p)
    (hp_set : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b))
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ)) :
    (∃ r : ℚ, ∏ j : Fin l, (b j : ℚ) ^ (c j * f j) = r ^ q) ↔
      ∀ i : Fin k, ∑ j : Fin l, (ν i j : ZMod q) * (c j : ZMod q) * (f j : ZMod q) = 0 := by
  have hp_prime : ∀ i : Fin k, (p i).Prime := by
    intro i
    have hmem : p i ∈ powFreePrimeFactors q (Finset.univ.image b) := by
      rw [← hp_set]
      exact Finset.mem_image_of_mem p (Finset.mem_univ i)
    exact prime_of_mem_powFreePrimeFactors hmem
  have hfact : ∀ j : Fin l, Nat.powerFreePart q (b j).natAbs = ∏ i : Fin k, p i ^ ν i j := by
    intro j
    have hm : Nat.powerFreePart q (b j).natAbs ≠ 0 :=
      Nat.powerFreePart_ne_zero (Int.natAbs_ne_zero.mpr (hb j))
    refine eq_prod_pow_of_exactPrimePowDvd hm hp_prime hp_inj (fun r hr ↦ ?_) (fun i ↦ hν i j)
    rw [hp_set, mem_powFreePrimeFactors_iff]
    exact ⟨b j, Finset.mem_image_of_mem b (Finset.mem_univ j), hr⟩
  have hprod_eq : (∏ j : Fin l, ((Nat.powerFreePart q (b j).natAbs : ℤ) : ℚ) ^ (c j * f j)) =
      ∏ i : Fin k, (p i : ℚ) ^ (∑ j : Fin l, (ν i j : ℤ) * (c j * f j)) := by
    have hcol : ∀ j : Fin l,
        ((Nat.powerFreePart q (b j).natAbs : ℤ) : ℚ) ^ (c j * f j) =
          ∏ i : Fin k, (p i : ℚ) ^ ((ν i j : ℤ) * (c j * f j)) := by
      intro j
      rw [Int.cast_natCast, hfact j]
      push_cast
      rw [prod_zpow_rat]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← zpow_natCast, ← zpow_mul]
    calc
      ∏ j : Fin l, ((Nat.powerFreePart q (b j).natAbs : ℤ) : ℚ) ^ (c j * f j) =
          ∏ j : Fin l, ∏ i : Fin k, (p i : ℚ) ^ ((ν i j : ℤ) * (c j * f j)) :=
        Finset.prod_congr rfl fun j _ ↦ hcol j
      _ = ∏ i : Fin k, ∏ j : Fin l, (p i : ℚ) ^ ((ν i j : ℤ) * (c j * f j)) :=
        Finset.prod_comm
      _ = ∏ i : Fin k, (p i : ℚ) ^ (∑ j : Fin l, (ν i j : ℤ) * (c j * f j)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact (zpow_sum_rat Finset.univ (Nat.cast_ne_zero.mpr (hp_prime i).ne_zero) _).symm
  rw [exists_rat_pow_prod_powerFreePart_iff hq_odd hb c f, hprod_eq,
    exists_rat_pow_prod_prime_zpow_iff hp_prime hp_inj]
  refine forall_congr' fun i ↦ ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hsum_eq :
      (∑ x : Fin l, (ν i x : ZMod q) * ((c x : ZMod q) * (f x : ZMod q))) =
        ∑ j : Fin l, (ν i j : ZMod q) * (c j : ZMod q) * (f j : ZMod q) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]

/-! ### Equivalence of Skalba's condition, kernel witnesses, and row-span exclusion -/

/-- Over `ZMod q` with `q` prime, there exists a vector `f : Fin l → ZMod q` in the kernel of
`scaledExponentMatrix q ν c` with `∑ j, f j ≠ 0` if and only if the all-ones vector does not lie
in the row span of `scaledExponentMatrix q ν c`. -/
theorem exists_mulVec_scaledExponentMatrix_eq_zero_iff_notMem_span {q k l : ℕ}
    {ν : Fin k → Fin l → ℕ} {c : Fin l → ZMod q} (hq : q.Prime) :
    (∃ f : Fin l → ZMod q, (scaledExponentMatrix q ν c).mulVec f = 0 ∧ ∑ j, f j ≠ 0) ↔
      (fun _ ↦ (1 : ZMod q)) ∉
        Submodule.span (ZMod q) (Set.range (scaledExponentMatrix q ν c)) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let Φ : (Fin l → ZMod q) →ₗ[ZMod q] Module.Dual (ZMod q) (Fin l → ZMod q) :=
    { toFun := fun r ↦
        { toFun := fun f ↦ ∑ j : Fin l, r j * f j
          map_add' := fun f₁ f₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun a f ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _ }
      map_add' := fun r₁ r₂ ↦ by ext f; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a r ↦ by ext f; simp [mul_assoc, Finset.mul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    intro r₁ r₂ hr
    ext j₀
    have heval := DFunLike.congr_fun hr (fun j ↦ if j = j₀ then 1 else 0)
    simpa [Φ] using heval
  let M : Fin k → Fin l → ZMod q := scaledExponentMatrix q ν c
  have hspan : (fun _ ↦ (1 : ZMod q)) ∈
        Submodule.span (ZMod q) (Set.range (scaledExponentMatrix q ν c)) ↔
      Φ (fun _ ↦ (1 : ZMod q)) ∈
        Submodule.span (ZMod q) (Set.range fun i : Fin k ↦ Φ (scaledExponentMatrix q ν c i)) := by
    change (fun _ ↦ (1 : ZMod q)) ∈ Submodule.span (ZMod q) (Set.range M) ↔
      Φ (fun _ ↦ (1 : ZMod q)) ∈ Submodule.span (ZMod q) (Set.range (Φ ∘ M))
    rw [Set.range_comp, ← Submodule.map_span]
    exact ⟨fun h ↦ Submodule.mem_map_of_mem h, fun h ↦ by
      rcases Submodule.mem_map.mp h with ⟨r, hr, hΦr⟩
      exact hΦ_inj hΦr ▸ hr⟩
  rw [hspan, mem_span_range_iff_iInf_ker_le_ker]
  have hle : ((⨅ i : Fin k, LinearMap.ker (Φ (scaledExponentMatrix q ν c i))) ≤
        LinearMap.ker (Φ (fun _ ↦ (1 : ZMod q)))) ↔
      ∀ f : Fin l → ZMod q, (scaledExponentMatrix q ν c).mulVec f = 0 → ∑ j, f j = 0 := by
    refine ⟨fun h f hf ↦ ?_, fun h f hf ↦ ?_⟩
    · have hmem : f ∈ ⨅ i : Fin k, LinearMap.ker (Φ (scaledExponentMatrix q ν c i)) := by
        rw [Submodule.mem_iInf]
        intro i
        rw [LinearMap.mem_ker]
        have hfi := congr_fun hf i
        rw [mulVec_scaledExponentMatrix] at hfi
        simpa [Φ] using hfi
      have hker := h hmem
      simpa [Φ] using LinearMap.mem_ker.mp hker
    · rw [LinearMap.mem_ker]
      have hf' : (scaledExponentMatrix q ν c).mulVec f = 0 := by
        ext i
        rw [mulVec_scaledExponentMatrix]
        have hi := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hf i)
        simpa [Φ] using hi
      simpa [Φ] using h f hf'
  rw [hle]
  push Not
  rfl

/-- Quantified row-nullspace duality over `(ZMod q \ {0}) ^ l` (`q` prime): existence of a kernel
vector with nonzero coordinate sum for every nowhere-zero `c : Fin l → ZMod q` is equivalent to the
all-ones vector lying outside the row span of `scaledExponentMatrix q ν c` for every nowhere-zero
`c`. -/
theorem forall_exists_mulVec_scaledExponentMatrix_iff_forall_notMem_span {q k l : ℕ}
    {ν : Fin k → Fin l → ℕ} (hq : q.Prime) :
    (∀ c : Fin l → ZMod q, (∀ j, c j ≠ 0) →
        ∃ f : Fin l → ZMod q, (scaledExponentMatrix q ν c).mulVec f = 0 ∧ ∑ j, f j ≠ 0) ↔
      (∀ c : Fin l → ZMod q, (∀ j, c j ≠ 0) →
        (fun _ ↦ (1 : ZMod q)) ∉
          Submodule.span (ZMod q) (Set.range (scaledExponentMatrix q ν c))) :=
  forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    exists_mulVec_scaledExponentMatrix_eq_zero_iff_notMem_span hq

/-- Equivalence between `skalbaSeqCondition q b` and existence, for every nowhere-zero tuple
`c : Fin l → ZMod q`, of a vector `f : Fin l → ZMod q` in the kernel of
`scaledExponentMatrix q ν c` with `∑ j, f j ≠ 0`. -/
theorem skalbaSeqCondition_iff_forall_exists_mulVec_scaledExponentMatrix {q k l : ℕ}
    {b : Fin l → ℤ} {p : Fin k → ℕ} {ν : Fin k → Fin l → ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (hb : ∀ j, b j ≠ 0)
    (hp_inj : Function.Injective p)
    (hp_set : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b))
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ)) :
    skalbaSeqCondition q b ↔
      ∀ c : Fin l → ZMod q, (∀ j, c j ≠ 0) →
        ∃ f : Fin l → ZMod q, (scaledExponentMatrix q ν c).mulVec f = 0 ∧ ∑ j, f j ≠ 0 := by
  let _ : Fact q.Prime := ⟨hq⟩
  rw [skalbaSeqCondition_iff_exists_rat_pow hq.pos hb]
  constructor
  · intro h c hc
    rcases h (fun j ↦ ((c j).val : ℤ)) with ⟨f_int, hf_sum, hrat⟩
    rw [exists_rat_pow_prod_zpow_iff_sum_mul_eq_zero hq_odd hb hp_inj hp_set hν] at hrat
    refine ⟨fun j ↦ (f_int j : ZMod q), ?_, ?_⟩
    · ext i
      rw [mulVec_scaledExponentMatrix]
      simpa using hrat i
    · simpa using hf_sum
  · intro h c_int
    by_cases hzero : ∃ j₀ : Fin l, (c_int j₀ : ZMod q) = 0
    · rcases hzero with ⟨j₀, hj₀⟩
      let f_int : Fin l → ℤ := fun j ↦ if j = j₀ then 1 else 0
      refine ⟨f_int, ?_, ?_⟩
      · have hsum : (∑ j : Fin l, f_int j : ZMod q) = 1 := by
          simp [f_int]
        rw [hsum]
        exact one_ne_zero
      · rw [exists_rat_pow_prod_zpow_iff_sum_mul_eq_zero hq_odd hb hp_inj hp_set hν]
        intro i
        have hrow : (∑ j : Fin l, (ν i j : ZMod q) * (c_int j : ZMod q) * (f_int j : ZMod q)) =
            (ν i j₀ : ZMod q) * (c_int j₀ : ZMod q) := by
          simp [f_int]
        rw [hrow, hj₀, mul_zero]
    · push Not at hzero
      rcases h (fun j ↦ (c_int j : ZMod q)) hzero with ⟨f, hmul, hf_sum⟩
      let f_int : Fin l → ℤ := fun j ↦ ((f j).val : ℤ)
      refine ⟨f_int, ?_, ?_⟩
      · simpa [f_int] using hf_sum
      · rw [exists_rat_pow_prod_zpow_iff_sum_mul_eq_zero hq_odd hb hp_inj hp_set hν]
        intro i
        have hi := congr_fun hmul i
        rw [mulVec_scaledExponentMatrix] at hi
        simpa [f_int] using hi

/-- Equivalence between `skalbaSeqCondition q b` and exclusion of the all-ones vector from the
row span of `scaledExponentMatrix q ν c` for every nowhere-zero `c : Fin l → ZMod q`. -/
theorem skalbaSeqCondition_iff_forall_notMem_span_scaledExponentMatrix {q k l : ℕ}
    {b : Fin l → ℤ} {p : Fin k → ℕ} {ν : Fin k → Fin l → ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (hb : ∀ j, b j ≠ 0)
    (hp_inj : Function.Injective p)
    (hp_set : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b))
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ)) :
    skalbaSeqCondition q b ↔
      ∀ c : Fin l → ZMod q, (∀ j, c j ≠ 0) →
        (fun _ ↦ (1 : ZMod q)) ∉
          Submodule.span (ZMod q) (Set.range (scaledExponentMatrix q ν c)) :=
  (skalbaSeqCondition_iff_forall_exists_mulVec_scaledExponentMatrix hq hq_odd hb hp_inj hp_set
    hν).trans (forall_exists_mulVec_scaledExponentMatrix_iff_forall_notMem_span hq)

/-- Three-way equivalence (`List.TFAE`) between `skalbaSeqCondition q b`, existence of a kernel
vector `f : Fin l → ZMod q` of `scaledExponentMatrix q ν c` with nonzero coordinate sum for every
nowhere-zero `c`, and exclusion of the all-ones vector from the row span of
`scaledExponentMatrix q ν c` for every nowhere-zero `c`. -/
theorem skalbaSeqCondition_scaledExponentMatrix_tfae {q k l : ℕ}
    {b : Fin l → ℤ} {p : Fin k → ℕ} {ν : Fin k → Fin l → ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (hb : ∀ j, b j ≠ 0)
    (hp_inj : Function.Injective p)
    (hp_set : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b))
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ)) :
    [skalbaSeqCondition q b,
      ∀ c : Fin l → ZMod q, (∀ j, c j ≠ 0) →
        ∃ f : Fin l → ZMod q, (scaledExponentMatrix q ν c).mulVec f = 0 ∧ ∑ j, f j ≠ 0,
      ∀ c : Fin l → ZMod q, (∀ j, c j ≠ 0) →
        (fun _ ↦ (1 : ZMod q)) ∉
          Submodule.span (ZMod q) (Set.range (scaledExponentMatrix q ν c))].TFAE := by
  have hAB :=
    skalbaSeqCondition_iff_forall_exists_mulVec_scaledExponentMatrix hq hq_odd hb hp_inj hp_set hν
  have hBC := forall_exists_mulVec_scaledExponentMatrix_iff_forall_notMem_span (ν := ν) hq
  refine List.tfae_of_forall (b := ∀ c : Fin l → ZMod q, (∀ j, c j ≠ 0) →
      ∃ f : Fin l → ZMod q, (scaledExponentMatrix q ν c).mulVec f = 0 ∧ ∑ j, f j ≠ 0) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact hAB
  · exact Iff.rfl
  · exact hBC.symm

/-! ### Hyperplane linear covering equivalence -/

/-- When every column `j` of `ν` has at least one nonzero entry in `ZMod q`,
`associatedHyperplaneSet q ν` contains a linear covering of `Fin k → ZMod q` if and only if
`associatedHyperplaneSet q ν` itself is a linear covering. -/
theorem exists_subset_associatedHyperplaneSet_isLinearCovering_iff {q k : ℕ} [Fact q.Prime]
    {ι : Type*} {ν : Fin k → ι → ℕ} (hcol : ∀ j : ι, ∃ i : Fin k, (ν i j : ZMod q) ≠ 0) :
    (∃ S ⊆ associatedHyperplaneSet q ν, Submodule.IsLinearCovering S) ↔
      Submodule.IsLinearCovering (associatedHyperplaneSet q ν) := by
  refine (Submodule.isLinearCovering_iff_exists_subset fun H hH ↦ ?_).symm
  rcases mem_associatedHyperplaneSet_iff.mp hH with ⟨j, rfl⟩
  exact ZMod.coordHyperplane_ne_top_iff.mpr (Function.ne_iff.mpr (hcol j))

/-- Over `ZMod q` with `q` prime, when every column of `ν : Fin k → Fin l → ℕ` has a nonzero entry
modulo `q`, the all-ones vector lies outside the row span of `scaledExponentMatrix q ν c` for every
nowhere-zero `c : Fin l → ZMod q` if and only if `associatedHyperplaneSet q ν` contains a linear
covering of `Fin k → ZMod q`. -/
theorem forall_notMem_span_scaledExponentMatrix_iff_exists_subset_isLinearCovering {q k l : ℕ}
    [Fact q.Prime] {ν : Fin k → Fin l → ℕ}
    (hcol : ∀ j : Fin l, ∃ i : Fin k, (ν i j : ZMod q) ≠ 0) :
    (∀ c : Fin l → ZMod q, (∀ j, c j ≠ 0) →
        (fun _ ↦ (1 : ZMod q)) ∉
          Submodule.span (ZMod q) (Set.range (scaledExponentMatrix q ν c))) ↔
      (∃ S ⊆ associatedHyperplaneSet q ν, Submodule.IsLinearCovering S) := by
  rw [exists_subset_associatedHyperplaneSet_isLinearCovering_iff hcol]
  have hproper : ∀ H ∈ associatedHyperplaneSet q ν, H ≠ ⊤ := by
    intro H hH
    rcases mem_associatedHyperplaneSet_iff.mp hH with ⟨j, rfl⟩
    exact ZMod.coordHyperplane_ne_top_iff.mpr (Function.ne_iff.mpr (hcol j))
  constructor
  · intro hspan
    rw [Submodule.isLinearCovering_iff]
    refine ⟨hproper, fun d ↦ ?_⟩
    by_contra! hnot
    have hd_nz : ∀ j : Fin l, ∑ i : Fin k, (ν i j : ZMod q) * d i ≠ 0 := fun j ↦ by
      have hj := hnot (ZMod.coordHyperplane (fun i ↦ (ν i j : ZMod q)))
        (mem_associatedHyperplaneSet_iff.mpr ⟨j, rfl⟩)
      rwa [ZMod.mem_coordHyperplane_iff] at hj
    let c : Fin l → ZMod q := fun j ↦ (∑ i : Fin k, (ν i j : ZMod q) * d i)⁻¹
    have hc : ∀ j : Fin l, c j ≠ 0 := fun j ↦ inv_ne_zero (hd_nz j)
    let M : Fin k → Fin l → ZMod q := scaledExponentMatrix q ν c
    refine hspan c hc ?_
    change (fun _ ↦ (1 : ZMod q)) ∈ Submodule.span (ZMod q) (Set.range M)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨d, ?_⟩
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, scaledExponentMatrix_apply]
    calc
      ∑ i : Fin k, d i * ((ν i j : ZMod q) * c j) =
          (∑ i : Fin k, (ν i j : ZMod q) * d i) * c j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 := mul_inv_cancel₀ (hd_nz j)
  · intro hcov c _ hmem
    rcases (Submodule.mem_span_range_iff_exists_fun (ZMod q)).mp hmem with ⟨d, hd⟩
    rcases hcov.exists_mem d with ⟨H, hH, hdH⟩
    rcases mem_associatedHyperplaneSet_iff.mp hH with ⟨j₀, rfl⟩
    rw [ZMod.mem_coordHyperplane_iff] at hdH
    have heval := congr_fun hd j₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, scaledExponentMatrix_apply] at heval
    have hzero : (∑ i : Fin k, d i * ((ν i j₀ : ZMod q) * c j₀)) = 0 := by
      calc
        ∑ i : Fin k, d i * ((ν i j₀ : ZMod q) * c j₀) =
            (∑ i : Fin k, (ν i j₀ : ZMod q) * d i) * c j₀ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hdH, zero_mul]
    exact one_ne_zero (heval.symm.trans hzero)

/-- Over `ZMod q` with `q` prime, when every column of `ν : Fin k → Fin l → ℕ` has a nonzero entry
modulo `q`, the all-ones vector lies outside the row span of `scaledExponentMatrix q ν c` for every
nowhere-zero `c` if and only if `associatedHyperplaneSet q ν` is a linear covering of
`Fin k → ZMod q`. -/
theorem forall_notMem_span_scaledExponentMatrix_iff_isLinearCovering {q k l : ℕ}
    [Fact q.Prime] {ν : Fin k → Fin l → ℕ}
    (hcol : ∀ j : Fin l, ∃ i : Fin k, (ν i j : ZMod q) ≠ 0) :
    (∀ c : Fin l → ZMod q, (∀ j, c j ≠ 0) →
        (fun _ ↦ (1 : ZMod q)) ∉
          Submodule.span (ZMod q) (Set.range (scaledExponentMatrix q ν c))) ↔
      Submodule.IsLinearCovering (associatedHyperplaneSet q ν) :=
  (forall_notMem_span_scaledExponentMatrix_iff_exists_subset_isLinearCovering hcol).trans
    (exists_subset_associatedHyperplaneSet_isLinearCovering_iff hcol)

/-- If `q` is an odd prime and each `b j` (`j : Fin l`) is a nonzero integer that is not a perfect
`q`-th power, then every column of the exact exponent array `ν` of
`Nat.powerFreePart q (b j).natAbs` over `powFreePrimeFactors q (Finset.univ.image b)` has at
least one nonzero entry modulo `q`. -/
theorem exists_associatedExponent_ne_zero {q k l : ℕ}
    {b : Fin l → ℤ} {p : Fin k → ℕ} {ν : Fin k → Fin l → ℕ}
    (hq : q.Prime) (hq_odd : Odd q)
    (hb : ∀ j, b j ≠ 0) (hnpow : ∀ j, ¬ Monoid.IsPower q (b j))
    (hp_set : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b))
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ))
    (j : Fin l) :
    ∃ i : Fin k, (ν i j : ZMod q) ≠ 0 := by
  let m := Nat.powerFreePart q (b j).natAbs
  have hm_ne_zero : m ≠ 0 := Nat.powerFreePart_ne_zero (Int.natAbs_ne_zero.mpr (hb j))
  have hm_ne_one : m ≠ 1 := fun h1 ↦
    hnpow j ((isPower_iff_powerFreePart_natAbs_eq_one hq_odd (hb j)).mpr h1)
  rcases Nat.exists_prime_and_dvd hm_ne_one with ⟨r, hr_prime, hr_dvd⟩
  have hr_mem : r ∈ powFreePrimeFactors q (Finset.univ.image b) :=
    mem_powFreePrimeFactors_iff.mpr ⟨b j, Finset.mem_image_of_mem b (Finset.mem_univ j),
      Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd, hm_ne_zero⟩⟩
  rw [← hp_set] at hr_mem
  rcases Finset.mem_image.mp hr_mem with ⟨i, _, rfl⟩
  refine ⟨i, ?_⟩
  have hν_eq : ν i j = m.factorization (p i) := by
    have h := (Int.exactPrimePowDvd_iff_factorization_eq hr_prime
      (Int.natCast_ne_zero.mpr hm_ne_zero)).mp (hν i j)
    rw [Int.natAbs_natCast] at h
    exact h.symm
  have hν_pos : 0 < ν i j := by
    rw [hν_eq]
    exact Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (by
        simpa using (Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd, hm_ne_zero⟩)))
  have hν_lt : ν i j < q := by
    rw [hν_eq]
    exact factorization_powerFreePart_lt hq.pos (p i)
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hν_pos hν_lt

/-- Under an odd prime `q`, for nonzero non-perfect-`q`-th-power integers `b : Fin l → ℤ`,
`skalbaSeqCondition q b` holds if and only if `associatedHyperplaneSet q ν` contains a linear
covering of `Fin k → ZMod q`. -/
theorem skalbaSeqCondition_iff_exists_subset_isLinearCovering {q k l : ℕ}
    {b : Fin l → ℤ} {p : Fin k → ℕ} {ν : Fin k → Fin l → ℕ}
    (hq : q.Prime) (hq_odd : Odd q)
    (hb : ∀ j, b j ≠ 0) (hnpow : ∀ j, ¬ Monoid.IsPower q (b j))
    (hp_inj : Function.Injective p)
    (hp_set : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b))
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ)) :
    skalbaSeqCondition q b ↔
      ∃ S ⊆ associatedHyperplaneSet q ν, Submodule.IsLinearCovering S := by
  let _ : Fact q.Prime := ⟨hq⟩
  exact (skalbaSeqCondition_iff_forall_notMem_span_scaledExponentMatrix hq hq_odd hb hp_inj hp_set
    hν).trans (forall_notMem_span_scaledExponentMatrix_iff_exists_subset_isLinearCovering
      (exists_associatedExponent_ne_zero hq hq_odd hb hnpow hp_set hν))

/-- Under an odd prime `q`, for nonzero non-perfect-`q`-th-power integers `b : Fin l → ℤ`,
`skalbaSeqCondition q b` holds if and only if `associatedHyperplaneSet q ν` is a linear covering
of `Fin k → ZMod q`. -/
theorem skalbaSeqCondition_iff_isLinearCovering_associatedHyperplaneSet {q k l : ℕ}
    {b : Fin l → ℤ} {p : Fin k → ℕ} {ν : Fin k → Fin l → ℕ}
    (hq : q.Prime) (hq_odd : Odd q)
    (hb : ∀ j, b j ≠ 0) (hnpow : ∀ j, ¬ Monoid.IsPower q (b j))
    (hp_inj : Function.Injective p)
    (hp_set : Finset.univ.image p = powFreePrimeFactors q (Finset.univ.image b))
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart q (b j).natAbs : ℤ)) :
    skalbaSeqCondition q b ↔ Submodule.IsLinearCovering (associatedHyperplaneSet q ν) := by
  let _ : Fact q.Prime := ⟨hq⟩
  exact (skalbaSeqCondition_iff_forall_notMem_span_scaledExponentMatrix hq hq_odd hb hp_inj hp_set
    hν).trans (forall_notMem_span_scaledExponentMatrix_iff_isLinearCovering
      (exists_associatedExponent_ne_zero hq hq_odd hb hnpow hp_set hν))

/-! ### Counterexample to nowhere-zero kernel witnesses -/

private lemma powerFreePart_eq_self_of_exactPrimePowDvd {q k n : ℕ} (hn : n ≠ 0) {p μ : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime)
    (hsupp : ∀ r ∈ n.primeFactors, r ∈ Finset.univ.image p)
    (hμ : ∀ i, Int.ExactPrimePowDvd (p i) (μ i) (n : ℤ)) (hlt : ∀ i, μ i < q) :
    Nat.powerFreePart q n = n := by
  have hn_int : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
  refine Nat.eq_of_factorization_eq (Nat.powerFreePart_ne_zero hn) hn fun r ↦ ?_
  rw [Nat.factorization_powerFreePart hn]
  by_cases hr : r ∈ n.primeFactors
  · rcases Finset.mem_image.mp (hsupp r hr) with ⟨i, _, rfl⟩
    have hμ_eq := (Int.exactPrimePowDvd_iff_factorization_eq (hp i) hn_int).mp (hμ i)
    rw [Int.natAbs_natCast] at hμ_eq
    rw [hμ_eq, Nat.mod_eq_of_lt (hlt i)]
  · have hzero : n.factorization r = 0 := Finsupp.notMem_support_iff.mp (by simpa using hr)
    rw [hzero, Nat.zero_mod]

/-- Concrete witness at `q = 3`, `k = 3`, `l = 5`, `b = ![2, 5, 10, 50, 7]`, `p = ![2, 5, 7]`, and
`ν = ![![1, 0, 1, 1, 0], ![0, 1, 1, 2, 0], ![0, 0, 0, 0, 1]]` satisfying every standing arithmetic
assumption (`1 < b j`, `Int.IsPowerFree 3 (b j)`, `¬ Monoid.IsPower 3 (b j)`, `(p i).Prime`,
`p i ≠ 3`, `2 ≤ 3`), `skalbaSeqCondition 3 b`, row-span exclusion of the all-ones vector, and
hyperplane linear covering of `Fin 3 → ZMod 3`, while refuting the existence of nowhere-zero kernel
vectors `f : Fin 5 → ZMod 3` (`∀ j, f j ≠ 0`) for `c = fun _ ↦ 1`. -/
theorem counterexample_literal_nonzero_kernel_witness :
    let b : Fin 5 → ℤ := ![2, 5, 10, 50, 7]
    let p : Fin 3 → ℕ := ![2, 5, 7]
    let ν : Fin 3 → Fin 5 → ℕ := ![![1, 0, 1, 1, 0], ![0, 1, 1, 2, 0], ![0, 0, 0, 0, 1]]
    (Nat.Prime 3 ∧ Odd 3 ∧ 2 ≤ 3) ∧
      (Function.Injective b ∧ (∀ j, 0 < b j) ∧ (∀ j, 1 < b j) ∧ (∀ j, b j ≠ 0) ∧
        (∀ j, ¬ Monoid.IsPower 3 (b j)) ∧ (∀ j, Int.IsPowerFree 3 (b j)) ∧
        (∀ j, Nat.powerFreePart 3 (b j).natAbs = (b j).natAbs)) ∧
      (Function.Injective p ∧ (∀ i, (p i).Prime ∧ p i ≠ 3) ∧
        Finset.univ.image p = powFreePrimeFactors 3 (Finset.univ.image b) ∧
        ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart 3 (b j).natAbs : ℤ)) ∧
      (skalbaSeqCondition 3 b ∧
        (∀ c : Fin 5 → ZMod 3, (∀ j, c j ≠ 0) →
          (fun _ ↦ (1 : ZMod 3)) ∉
            Submodule.span (ZMod 3) (Set.range (scaledExponentMatrix 3 ν c))) ∧
        (∃ S ⊆ associatedHyperplaneSet 3 ν, Submodule.IsLinearCovering S)) ∧
      ¬ (∀ c : Fin 5 → ZMod 3, (∀ j, c j ≠ 0) →
        ∃ f : Fin 5 → ZMod 3, (∀ j, f j ≠ 0) ∧
          (scaledExponentMatrix 3 ν c).mulVec f = 0 ∧ ∑ j, f j ≠ 0) := by
  intro b p ν
  have hq : Nat.Prime 3 := Nat.prime_three
  have hq_odd : Odd 3 := ⟨1, rfl⟩
  have hb_inj : Function.Injective b := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂ <;> simp [b] at h ⊢
  have hb_pos : ∀ j : Fin 5, 0 < b j := by
    intro j
    fin_cases j <;> decide
  have hb_gt_one : ∀ j : Fin 5, 1 < b j := by
    intro j
    fin_cases j <;> decide
  have hb_ne : ∀ j : Fin 5, b j ≠ 0 := fun j ↦ (hb_pos j).ne'
  have hp_inj : Function.Injective p := by
    intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂ <;> simp [p] at h ⊢
  have hp_spec : ∀ i : Fin 3, (p i).Prime ∧ p i ≠ 3 := by
    intro i
    fin_cases i <;> decide
  have hp_prime : ∀ i : Fin 3, (p i).Prime := fun i ↦ (hp_spec i).1
  have hν_raw : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) ((b j).natAbs : ℤ) := by
    intro i j
    rw [Int.exactPrimePowDvd_def]
    fin_cases i <;> fin_cases j <;> decide
  have hsupp_each : ∀ j : Fin 5, ∀ r ∈ (b j).natAbs.primeFactors, r ∈ Finset.univ.image p := by
    intro j r hr
    rcases Nat.mem_primeFactors.mp hr with ⟨hr_prime, hr_dvd, -⟩
    have hp_img : Finset.univ.image p = ({2, 5, 7} : Finset ℕ) := by decide
    rw [hp_img]
    fin_cases j
    · change r ∣ 2 at hr_dvd
      have := (Nat.dvd_prime Nat.prime_two).mp hr_dvd
      rcases this with rfl | rfl
      · exact absurd rfl hr_prime.ne_one
      · simp
    · change r ∣ 5 at hr_dvd
      have := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hr_dvd
      rcases this with rfl | rfl
      · exact absurd rfl hr_prime.ne_one
      · simp
    · change r ∣ 2 * 5 at hr_dvd
      rcases hr_prime.dvd_mul.mp hr_dvd with h2 | h5
      · rcases (Nat.dvd_prime Nat.prime_two).mp h2 with rfl | rfl
        · exact absurd rfl hr_prime.ne_one
        · simp
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 with rfl | rfl
        · exact absurd rfl hr_prime.ne_one
        · simp
    · change r ∣ 2 * 5 ^ 2 at hr_dvd
      rcases hr_prime.dvd_mul.mp hr_dvd with h2 | h5
      · rcases (Nat.dvd_prime Nat.prime_two).mp h2 with rfl | rfl
        · exact absurd rfl hr_prime.ne_one
        · simp
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hr_prime.dvd_of_dvd_pow h5) with
          rfl | rfl
        · exact absurd rfl hr_prime.ne_one
        · simp
    · change r ∣ 7 at hr_dvd
      have := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hr_dvd
      rcases this with rfl | rfl
      · exact absurd rfl hr_prime.ne_one
      · simp
  have hpowFree : ∀ j : Fin 5, Nat.powerFreePart 3 (b j).natAbs = (b j).natAbs := by
    intro j
    refine powerFreePart_eq_self_of_exactPrimePowDvd (Int.natAbs_ne_zero.mpr (hb_ne j)) hp_prime
      (hsupp_each j) (fun i ↦ hν_raw i j) fun i ↦ ?_
    fin_cases i <;> fin_cases j <;> decide
  have hb_npow : ∀ j : Fin 5, ¬ Monoid.IsPower 3 (b j) := by
    intro j hpow
    have h1 := (isPower_iff_powerFreePart_natAbs_eq_one hq_odd (hb_ne j)).mp hpow
    rw [hpowFree j] at h1
    revert h1
    fin_cases j <;> decide
  have hb_pf : ∀ j : Fin 5, Int.IsPowerFree 3 (b j) := by
    intro j
    have hpf := Int.isPowerFree_powerFreePart (by decide : 1 ≤ 3) (hb_ne j)
    have hcast : Int.powerFreePart 3 (b j) = b j := by
      have hnonneg : 0 ≤ b j := (hb_pos j).le
      conv_lhs => rw [← Int.natAbs_of_nonneg hnonneg, Int.powerFreePart_natCast, hpowFree j]
      exact Int.natAbs_of_nonneg hnonneg
    rwa [hcast] at hpf
  have hν : ∀ i j,
      Int.ExactPrimePowDvd (p i) (ν i j) (Nat.powerFreePart 3 (b j).natAbs : ℤ) := by
    intro i j
    rw [hpowFree j]
    exact hν_raw i j
  have hp_set : Finset.univ.image p = powFreePrimeFactors 3 (Finset.univ.image b) := by
    ext r
    rw [mem_powFreePrimeFactors_iff]
    constructor
    · intro hr
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      fin_cases i
      · refine ⟨b 0, Finset.mem_image_of_mem b (Finset.mem_univ 0), ?_⟩
        rw [hpowFree 0, Nat.mem_primeFactors]
        exact ⟨Nat.prime_two, by decide, by decide⟩
      · refine ⟨b 1, Finset.mem_image_of_mem b (Finset.mem_univ 1), ?_⟩
        rw [hpowFree 1, Nat.mem_primeFactors]
        exact ⟨by decide, by decide, by decide⟩
      · refine ⟨b 4, Finset.mem_image_of_mem b (Finset.mem_univ 4), ?_⟩
        rw [hpowFree 4, Nat.mem_primeFactors]
        exact ⟨by decide, by decide, by decide⟩
    · rintro ⟨_, hb_mem, hr⟩
      rcases Finset.mem_image.mp hb_mem with ⟨j, _, rfl⟩
      rw [hpowFree j] at hr
      exact hsupp_each j r hr
  have hcol : ∀ j : Fin 5, ∃ i : Fin 3, (ν i j : ZMod 3) ≠ 0 :=
    exists_associatedExponent_ne_zero hq hq_odd hb_ne hb_npow hp_set hν
  let _ : Fact (Nat.Prime 3) := ⟨hq⟩
  have hcov_all : Submodule.IsLinearCovering (associatedHyperplaneSet 3 ν) := by
    rw [Submodule.isLinearCovering_iff]
    refine ⟨fun H hH ↦ ?_, fun x ↦ ?_⟩
    · rcases mem_associatedHyperplaneSet_iff.mp hH with ⟨j, rfl⟩
      exact ZMod.coordHyperplane_ne_top_iff.mpr (Function.ne_iff.mpr (hcol j))
    · have hex_j : ∃ j : Fin 5, ∑ i : Fin 3, (ν i j : ZMod 3) * x i = 0 := by
        by_cases hx0 : x 0 = 0
        · exact ⟨0, by simp [Fin.sum_univ_three, ν, hx0]⟩
        by_cases hx1 : x 1 = 0
        · exact ⟨1, by simp [Fin.sum_univ_three, ν, hx1]⟩
        by_cases hsum : x 0 + x 1 = 0
        · exact ⟨2, by simpa [Fin.sum_univ_three, ν] using hsum⟩
        · refine ⟨3, ?_⟩
          have hsq : ∀ y : ZMod 3, y ≠ 0 → y ^ 2 = 1 := fun y hy ↦
            mul_left_cancel₀ hy (calc
              y * y ^ 2 = y ^ 3 := by ring
              _ = y * 1 := by rw [ZMod.pow_card, mul_one])
          have hprod : (x 0 + 2 * x 1) * (x 0 + x 1) = 0 := by
            have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
            calc
              (x 0 + 2 * x 1) * (x 0 + x 1) =
                  x 0 ^ 2 - x 1 ^ 2 + 3 * (x 0 * x 1 + x 1 ^ 2) := by ring
              _ = 0 := by rw [hsq (x 0) hx0, hsq (x 1) hx1, h3]; ring
          have hzero : x 0 + 2 * x 1 = 0 := (mul_eq_zero.mp hprod).resolve_right hsum
          simpa [Fin.sum_univ_three, ν] using hzero
      rcases hex_j with ⟨j, hj⟩
      exact ⟨ZMod.coordHyperplane (fun i ↦ (ν i j : ZMod 3)),
        mem_associatedHyperplaneSet_iff.mpr ⟨j, rfl⟩,
        ZMod.mem_coordHyperplane_iff.mpr hj⟩
  have hcov : ∃ S ⊆ associatedHyperplaneSet 3 ν, Submodule.IsLinearCovering S :=
    ⟨associatedHyperplaneSet 3 ν, Set.Subset.rfl, hcov_all⟩
  have hspan : ∀ c : Fin 5 → ZMod 3, (∀ j, c j ≠ 0) →
      (fun _ ↦ (1 : ZMod 3)) ∉ Submodule.span (ZMod 3) (Set.range (scaledExponentMatrix 3 ν c)) :=
    (forall_notMem_span_scaledExponentMatrix_iff_isLinearCovering hcol).mpr hcov_all
  have hskalba : skalbaSeqCondition 3 b :=
    (skalbaSeqCondition_iff_forall_notMem_span_scaledExponentMatrix hq hq_odd hb_ne hp_inj hp_set
      hν).mpr hspan
  have hrefute : ¬ (∀ c : Fin 5 → ZMod 3, (∀ j, c j ≠ 0) →
      ∃ f : Fin 5 → ZMod 3, (∀ j, f j ≠ 0) ∧
        (scaledExponentMatrix 3 ν c).mulVec f = 0 ∧ ∑ j, f j ≠ 0) := by
    intro h
    rcases h (fun _ ↦ 1) (fun _ ↦ one_ne_zero) with ⟨f, hf_nz, hmul, -⟩
    have hrow2 := congr_fun hmul 2
    rw [mulVec_scaledExponentMatrix] at hrow2
    have hf4 : f 4 = 0 := by
      simpa [Fin.sum_univ_five, ν] using hrow2
    exact hf_nz 4 hf4
  exact ⟨⟨hq, hq_odd, by decide⟩, ⟨hb_inj, hb_pos, hb_gt_one, hb_ne, hb_npow, hb_pf, hpowFree⟩,
    ⟨hp_inj, hp_spec, hp_set, hν⟩, ⟨hskalba, hspan, hcov⟩, hrefute⟩

end Papers.arxiv_2305_01856
