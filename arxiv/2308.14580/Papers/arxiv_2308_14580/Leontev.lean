module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritik Jain, Han-Bom Moon, Peter Wu,
   "Distribution of the number of zeros of polynomials over a finite field", arXiv:2308.14580,
   https://arxiv.org/abs/2308.14580, DOI: https://doi.org/10.2140/involve.2025.18.707. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2308_14580.Samples

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Leont'ev Generating Function and Monic-Layer Root Counts (`arXiv:2308.14580`, Section 3)

Formalization of the univariate combinatorial root-count machinery in Section 3
(`\label{sec:singlevar}`, lines 279–299) of *Distribution of the number of zeros of polynomials
over a finite field* (`arXiv:2308.14580`):
1. Monic root-count cardinalities `monicRootCount`, vanishing bounds, and degree totals.
2. Direct proof under standard Lean axioms of Leont'ev's generating function
   (`sum_monicRootCount_div_pow`, `sum_monicRootCount_range_card_div_pow`,
   `tsum_monicRootCount_div_pow`) together with a compiling `ZMod 2` counterexample disproving the
   source's `q ^ k` denominator typo (`leontev_denom_pow_root_disproof`).
3. Monic-layer decomposition of bounded-degree univariate root counts `boundedDegreeRootCount`
   (`\label{lem:cdqk}`: `boundedDegreeRootCount_eq_ite`, `boundedDegreeRootCount_of_ne`,
   `boundedDegreeRootCount_card`).

## Main declarations

- `Papers.arxiv_2308_14580.monicRootCount`,
  `Papers.arxiv_2308_14580.monicRootCount_def`,
  `Papers.arxiv_2308_14580.monicRootCount_eq_zero_of_natDegree_lt`,
  `Papers.arxiv_2308_14580.monicRootCount_eq_zero_of_card_lt`,
  `Papers.arxiv_2308_14580.sum_monicRootCount_eq_pow_of_le`,
  `Papers.arxiv_2308_14580.sum_monicRootCount_eq_pow`,
  `Papers.arxiv_2308_14580.sum_monicRootCount_range_card_eq_pow`
- `Papers.arxiv_2308_14580.boundedDegreeRootCount`,
  `Papers.arxiv_2308_14580.boundedDegreeRootCount_def`
- `Papers.arxiv_2308_14580.sum_monicRootCount_div_pow`,
  `Papers.arxiv_2308_14580.sum_monicRootCount_range_card_div_pow`,
  `Papers.arxiv_2308_14580.tsum_monicRootCount_div_pow`,
  `Papers.arxiv_2308_14580.leontev_denom_pow_root_disproof`
- `Papers.arxiv_2308_14580.boundedDegreeRootCount_eq_ite`,
  `Papers.arxiv_2308_14580.boundedDegreeRootCount_of_ne`,
  `Papers.arxiv_2308_14580.boundedDegreeRootCount_card`

## Source correspondence

`Probability_distribution.tex` (Section 3, lines 279–299):
- `\label{eqn:Leontevgenerating}` (line 281): `sum_monicRootCount_div_pow`,
  `sum_monicRootCount_range_card_div_pow`, `tsum_monicRootCount_div_pow`,
  `leontev_denom_pow_root_disproof`.
- `\label{lem:cdqk}` (lines 286–298): `boundedDegreeRootCount`, `boundedDegreeRootCount_eq_ite`,
  `boundedDegreeRootCount_of_ne`, `boundedDegreeRootCount_card`.

## Formalization Notes

Line 281 writes `q ^ k` instead of `q ^ d` in the denominator
(`B_{d,q,k} / q^k`), whereas lines 317–319 use `q ^ d` / `q ^ e`. For `F = ZMod 2`, `d = 2`,
`t = 1`, the literal `q ^ k` sum equals `9 / 4 ≠ 1` (`leontev_denom_pow_root_disproof`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_14580

open Polynomial
open scoped FiniteFieldPolyZeros

/-! ### 1. Monic and bounded-degree root counts -/

/-- Number of monic polynomials of degree `d` over a field `F` having exactly `k` distinct
roots in `F`. -/
def monicRootCount (F : Type*) [Field F] (d k : ℕ) : ℕ :=
  Nat.card {f : Polynomial F // f.Monic ∧ f.natDegree = d ∧ rootCount f = k}

/-- Defining cardinality formula for `monicRootCount`. -/
theorem monicRootCount_def (F : Type*) [Field F] (d k : ℕ) :
    monicRootCount F d k =
      Nat.card {f : Polynomial F // f.Monic ∧ f.natDegree = d ∧ rootCount f = k} :=
  (rfl)

/-- No monic polynomial of degree `d` can have more than `d` roots. -/
theorem monicRootCount_eq_zero_of_natDegree_lt {F : Type*} [Field F] {d k : ℕ}
    (h : d < k) : monicRootCount F d k = 0 := by
  rw [monicRootCount_def]
  have : IsEmpty {f : Polynomial F // f.Monic ∧ f.natDegree = d ∧ rootCount f = k} := by
    refine ⟨fun f ↦ ?_⟩
    have hle := rootCount_le_natDegree f.2.1.ne_zero
    omega
  exact Nat.card_of_isEmpty

/-- No polynomial over a finite field `F` can have more than `Fintype.card F` distinct roots. -/
theorem monicRootCount_eq_zero_of_card_lt {F : Type*} [Field F] [Fintype F] (d : ℕ) {k : ℕ}
    (h : Fintype.card F < k) : monicRootCount F d k = 0 := by
  rw [monicRootCount_def]
  have : IsEmpty {f : Polynomial F // f.Monic ∧ f.natDegree = d ∧ rootCount f = k} := by
    refine ⟨fun f ↦ ?_⟩
    have hle := (rootCount_le f.1).trans_eq (Nat.card_eq_fintype_card)
    omega
  exact Nat.card_of_isEmpty

/-- Summing `monicRootCount F d k` over `0 ≤ k ≤ N` equals `(Fintype.card F) ^ d` whenever `N`
bounds either `d` or `Fintype.card F`. -/
theorem sum_monicRootCount_eq_pow_of_le (F : Type*) [Field F] [Fintype F] (d N : ℕ)
    (hN : d ≤ N ∨ Fintype.card F ≤ N) :
    ∑ k ∈ Finset.range (N + 1), monicRootCount F d k = Fintype.card F ^ d := by
  classical
  let _ : Finite {f : Polynomial F // f.Monic ∧ f.natDegree = d} :=
    Finite.of_equiv _ ((monicEquivDegreeLT d).trans (degreeLTEquiv F d).toEquiv).symm
  let _ : Fintype {f : Polynomial F // f.Monic ∧ f.natDegree = d} := Fintype.ofFinite _
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset {f : Polynomial F // f.Monic ∧ f.natDegree = d}))
    (t := Finset.range (N + 1)) (f := fun p ↦ rootCount p.1) fun p _ ↦ by
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      rcases hN with hd | hF
      · exact (rootCount_le_natDegree p.2.1.ne_zero).trans (by rw [p.2.2]; exact hd)
      · exact (rootCount_le p.1).trans (by rw [Nat.card_eq_fintype_card]; exact hF)
  have htot : (Finset.univ : Finset {f : Polynomial F // f.Monic ∧ f.natDegree = d}).card =
      Fintype.card F ^ d := by
    rw [Finset.card_univ, Fintype.card_congr
      (α := {f : Polynomial F // f.Monic ∧ f.natDegree = d}) (β := Fin d → F)
      ((monicEquivDegreeLT d).trans (degreeLTEquiv F d).toEquiv),
      Fintype.card_fun, Fintype.card_fin]
  rw [htot] at hfib
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hfib.symm
  let e : {p : {f : Polynomial F // f.Monic ∧ f.natDegree = d} // rootCount p.1 = k} ≃
      {f : Polynomial F // f.Monic ∧ f.natDegree = d ∧ rootCount f = k} :=
    { toFun := fun p ↦ ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
      invFun := fun f ↦ ⟨⟨f.1, f.2.1, f.2.2.1⟩, f.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [monicRootCount_def, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Summing `monicRootCount F d k` over `0 ≤ k ≤ d` counts all `(Fintype.card F) ^ d` monic
polynomials of degree `d`. -/
theorem sum_monicRootCount_eq_pow (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), monicRootCount F d k = Fintype.card F ^ d :=
  sum_monicRootCount_eq_pow_of_le F d d (Or.inl le_rfl)

/-- Summing `monicRootCount F d k` over `0 ≤ k ≤ Fintype.card F` counts all `(Fintype.card F) ^ d`
monic polynomials of degree `d`. -/
theorem sum_monicRootCount_range_card_eq_pow (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    ∑ k ∈ Finset.range (Fintype.card F + 1), monicRootCount F d k = Fintype.card F ^ d :=
  sum_monicRootCount_eq_pow_of_le F d (Fintype.card F) (Or.inr le_rfl)

/-- Number of univariate polynomials of degree at most `d` over a field `F` having exactly
`k` distinct roots in `F`. -/
def boundedDegreeRootCount (F : Type*) [Field F] (d k : ℕ) : ℕ :=
  Nat.card {f : degreeLE F d // rootCount f.1 = k}

/-- Defining cardinality formula for `boundedDegreeRootCount`. -/
theorem boundedDegreeRootCount_def (F : Type*) [Field F] (d k : ℕ) :
    boundedDegreeRootCount F d k = Nat.card {f : degreeLE F d // rootCount f.1 = k} :=
  (rfl)

/-! ### 2. Leont'ev generating function and erratum disproof -/

private lemma prod_X_sub_C_dvd_iff_forall_eval_zero {F : Type*} [Field F] {f : Polynomial F}
    (hf : f ≠ 0) (S : Finset F) :
    (∏ a ∈ S, (X - C a)) ∣ f ↔ ∀ a ∈ S, f.eval a = 0 := by
  classical
  refine ⟨fun hdvd a ha ↦
    dvd_iff_isRoot.mp ((Finset.dvd_prod_of_mem (fun b ↦ X - C b) ha).trans hdvd), fun hroots ↦ ?_⟩
  rw [show (∏ a ∈ S, (X - C a)) = (S.val.map fun a ↦ X - C a).prod from rfl,
    Multiset.prod_X_sub_C_dvd_iff_le_roots hf S.val, Multiset.le_iff_count]
  intro a; by_cases ha : a ∈ S
  · rw [Multiset.count_eq_one_of_mem S.nodup ha]
    exact Nat.succ_le_of_lt (Multiset.count_pos.mpr ((mem_roots hf).mpr (hroots a ha)))
  · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _

private lemma card_monic_natDegree_dvd_prod_X_sub_C (F : Type*) [Field F] [Fintype F] (d : ℕ)
    (S : Finset F) :
    Nat.card {f : Polynomial F // f.Monic ∧ f.natDegree = d ∧ (∏ a ∈ S, (X - C a)) ∣ f} =
      if S.card ≤ d then Fintype.card F ^ (d - S.card) else 0 := by
  classical
  let P : Polynomial F := ∏ a ∈ S, (X - C a)
  have hP_monic : P.Monic := monic_prod_X_sub_C _ _
  have hP_deg : P.natDegree = S.card := by simp [P]
  split_ifs with hSd
  · let e : {g : Polynomial F // g.Monic ∧ g.natDegree = d - S.card} ≃
        {f : Polynomial F // f.Monic ∧ f.natDegree = d ∧ P ∣ f} :=
    { toFun := fun g ↦ ⟨P * g.1, hP_monic.mul g.2.1, by
        rw [hP_monic.natDegree_mul' g.2.1.ne_zero, hP_deg, g.2.2]; omega, dvd_mul_right P g.1⟩
      invFun := fun f ↦
        let g := f.2.2.2.choose
        have hg_eq : f.1 = P * g := f.2.2.2.choose_spec
        have hg_monic : g.Monic := hP_monic.of_mul_monic_left (hg_eq ▸ f.2.1)
        ⟨g, hg_monic, by
          have hdeg := congrArg Polynomial.natDegree hg_eq
          rw [hP_monic.natDegree_mul' hg_monic.ne_zero, hP_deg, f.2.2.1] at hdeg; omega⟩
      left_inv := fun g ↦
        Subtype.ext <| mul_left_cancel₀ hP_monic.ne_zero ((dvd_mul_right P g.1).choose_spec.symm)
      right_inv := fun f ↦ Subtype.ext f.2.2.2.choose_spec.symm }
    rw [Nat.card_congr e.symm, Nat.card_congr ((monicEquivDegreeLT (d - S.card)).trans
      (degreeLTEquiv F (d - S.card)).toEquiv), Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]
  · have : IsEmpty {f : Polynomial F // f.Monic ∧ f.natDegree = d ∧ P ∣ f} :=
      ⟨fun f ↦ hSd (by rw [← hP_deg, ← f.2.2.1]; exact natDegree_le_of_dvd f.2.2.2 f.2.1.ne_zero)⟩
    exact Nat.card_of_isEmpty

private lemma sum_monicRootCount_mul_pow (F : Type*) [Field F] [Fintype F] (d : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (d + 1), (monicRootCount F d k : ℝ) * t ^ k =
      ∑ i ∈ Finset.range (d + 1),
        ((Fintype.card F).choose i : ℝ) * (Fintype.card F : ℝ) ^ (d - i) * (t - 1) ^ i := by
  classical
  let q : ℝ := Fintype.card F
  let M := {f : Polynomial F // f.Monic ∧ f.natDegree = d}
  let _ : Finite M :=
    Finite.of_equiv _ ((monicEquivDegreeLT d).trans (degreeLTEquiv F d).toEquiv).symm
  let _ : Fintype M := Fintype.ofFinite M
  let R (f : Polynomial F) : Finset F := Finset.univ.filter fun a ↦ f.eval a = 0
  have hfib : ∑ k ∈ Finset.range (d + 1), (monicRootCount F d k : ℝ) * t ^ k =
      ∑ f : M, t ^ rootCount f.1 := by
    have hmap : ∀ f ∈ (Finset.univ : Finset M), rootCount f.1 ∈ Finset.range (d + 1) :=
      fun f _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((rootCount_le_natDegree f.2.1.ne_zero).trans_eq f.2.2))
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun f ↦ t ^ rootCount f.1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∑ f ∈ Finset.univ.filter (fun f : M ↦ rootCount f.1 = k), t ^ rootCount f.1 =
        ((Finset.univ.filter (fun f : M ↦ rootCount f.1 = k)).card : ℝ) * t ^ k := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun f hf ↦ congrArg (t ^ ·) (Finset.mem_filter.mp hf).2
    let e : {p : M // rootCount p.1 = k} ≃
        {f : Polynomial F // f.Monic ∧ f.natDegree = d ∧ rootCount f = k} :=
      { toFun := fun p ↦ ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
        invFun := fun f ↦ ⟨⟨f.1, f.2.1, f.2.2.1⟩, f.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [hconst, monicRootCount_def, Nat.card_congr e.symm, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hroot_pow (f : Polynomial F) : t ^ rootCount f =
      ∑ S ∈ (Finset.univ : Finset F).powerset, if S ⊆ R f then (t - 1) ^ S.card else 0 := by
    have hrc : rootCount f = (R f).card := by
      rw [rootCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hpow : t ^ (R f).card = ∑ S ∈ (R f).powerset, (t - 1) ^ S.card := by
      rw [show t = 1 + (t - 1) by ring, ← Finset.prod_const (b := 1 + (t - 1)),
        Finset.prod_one_add]
      simp_rw [Finset.prod_const, add_sub_cancel_left]
    rw [hrc, hpow, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext S; simp [Finset.mem_powerset, Finset.mem_filter])
      fun _ _ ↦ rfl
  have hswap : ∑ f : M, t ^ rootCount f.1 = ∑ S ∈ (Finset.univ : Finset F).powerset,
      (t - 1) ^ S.card * (if S.card ≤ d then q ^ (d - S.card) else 0) := by
    simp_rw [hroot_pow]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hcount : ∑ f : M, (if S ⊆ R f.1 then (t - 1) ^ S.card else 0) =
        (t - 1) ^ S.card * ((Finset.univ.filter fun f : M ↦ S ⊆ R f.1).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    let e : {f : M // S ⊆ R f.1} ≃
        {f : Polynomial F // f.Monic ∧ f.natDegree = d ∧ (∏ a ∈ S, (X - C a)) ∣ f} :=
      { toFun := fun f ↦ ⟨f.1.1, f.1.2.1, f.1.2.2,
          (prod_X_sub_C_dvd_iff_forall_eval_zero f.1.2.1.ne_zero S).mpr fun a ha ↦
            (Finset.mem_filter.mp (f.2 ha)).2⟩
        invFun := fun f ↦ ⟨⟨f.1, f.2.1, f.2.2.1⟩, fun a ha ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ a,
            (prod_X_sub_C_dvd_iff_forall_eval_zero f.2.1.ne_zero S).mp f.2.2.2 a ha⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hnat : (Finset.univ.filter fun f : M ↦ S ⊆ R f.1).card =
        if S.card ≤ d then Fintype.card F ^ (d - S.card) else 0 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e,
        card_monic_natDegree_dvd_prod_X_sub_C]
    rw [hcount, hnat]; split_ifs <;> simp [q]
  rw [hfib, hswap, Finset.powerset_card_biUnion,
    Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_powersetCard_of_ne hij _ _,
    Finset.card_univ]
  have hgroup : ∑ i ∈ Finset.range (Fintype.card F + 1),
      ∑ S ∈ (Finset.univ : Finset F).powersetCard i,
        (t - 1) ^ S.card * (if S.card ≤ d then q ^ (d - S.card) else 0) =
      ∑ i ∈ Finset.range (Fintype.card F + 1), ((Fintype.card F).choose i : ℝ) *
        (if i ≤ d then q ^ (d - i) else 0) * (t - 1) ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hgroup]
  rcases le_total (Fintype.card F) d with hqd | hdq
  · rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hqd)) fun i _ hni ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.not.mp hni |> Nat.le_of_not_lt)]; simp]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [q, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)]
  · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdq)) fun i _ hni ↦ by
      have hgt : d < i := Finset.mem_range.not.mp hni |> Nat.le_of_not_lt
      simp [not_le_of_gt hgt]]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [q, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)]

/-- Repaired Leont'ev generating function for monic polynomials of degree `d` over a finite field
`F` (summing over `k ≤ d`). -/
theorem sum_monicRootCount_div_pow (F : Type*) [Field F] [Fintype F] (d : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (d + 1), (monicRootCount F d k : ℝ) / (Fintype.card F : ℝ) ^ d * t ^ k =
      ∑ i ∈ Finset.range (d + 1),
        ((Fintype.card F).choose i : ℝ) / (Fintype.card F : ℝ) ^ i * (t - 1) ^ i := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul := congrArg (· / (Fintype.card F : ℝ) ^ d) (sum_monicRootCount_mul_pow F d t)
  rw [Finset.sum_div, Finset.sum_div] at hmul
  refine (Finset.sum_congr rfl fun _ _ ↦ by ring).trans
    (hmul.trans (Finset.sum_congr rfl fun i hi ↦ ?_))
  have hpow : (Fintype.card F : ℝ) ^ d =
      (Fintype.card F : ℝ) ^ (d - i) * (Fintype.card F : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [hpow]; field_simp [pow_ne_zero (d - i) hq, pow_ne_zero i hq]

/-- Repaired Leont'ev generating function for monic polynomials of degree `d` over a finite field
`F` (summing over `k ≤ Fintype.card F`). -/
theorem sum_monicRootCount_range_card_div_pow (F : Type*) [Field F] [Fintype F] (d : ℕ)
    (t : ℝ) :
    ∑ k ∈ Finset.range (Fintype.card F + 1),
        (monicRootCount F d k : ℝ) / (Fintype.card F : ℝ) ^ d * t ^ k =
      ∑ i ∈ Finset.range (d + 1),
        ((Fintype.card F).choose i : ℝ) / (Fintype.card F : ℝ) ^ i * (t - 1) ^ i := by
  rw [← sum_monicRootCount_div_pow F d t]
  rcases le_total d (Fintype.card F) with hdq | hqd
  · refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdq)) fun k _ hnk ↦ by
      rw [monicRootCount_eq_zero_of_natDegree_lt (Finset.mem_range.not.mp hnk |>
        Nat.le_of_not_lt)]; simp).symm
  · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hqd)) fun k _ hnk ↦ by
      rw [monicRootCount_eq_zero_of_card_lt d (Finset.mem_range.not.mp hnk |>
        Nat.le_of_not_lt)]; simp

/-- Infinite-series form of the repaired Leont'ev generating function for monic polynomials of
degree `d` over a finite field `F`. -/
theorem tsum_monicRootCount_div_pow (F : Type*) [Field F] [Fintype F] (d : ℕ) (t : ℝ) :
    ∑' k : ℕ, (monicRootCount F d k : ℝ) / (Fintype.card F : ℝ) ^ d * t ^ k =
      ∑ i ∈ Finset.range (d + 1),
        ((Fintype.card F).choose i : ℝ) / (Fintype.card F : ℝ) ^ i * (t - 1) ^ i := by
  rw [tsum_eq_sum (s := Finset.range (d + 1)) fun k hk ↦ by
    rw [monicRootCount_eq_zero_of_natDegree_lt (Finset.mem_range.not.mp hk |>
      Nat.le_of_not_lt)]; simp, sum_monicRootCount_div_pow]

/-- Compiling counterexample showing `(Fintype.card (ZMod 2) : ℝ) ^ k` cannot replace
`(Fintype.card (ZMod 2) : ℝ) ^ 2` as the denominator in the Leont'ev root-count generating
function: for `F = ZMod 2`, `d = 2`, `t = 1`, the left-hand side equals `9 / 4` whereas the
right-hand side equals `1`. -/
theorem leontev_denom_pow_root_disproof :
    ∑ k ∈ Finset.range 3,
        (monicRootCount (ZMod 2) 2 k : ℝ) / (Fintype.card (ZMod 2) : ℝ) ^ k * (1 : ℝ) ^ k ≠
      ∑ i ∈ Finset.range 3,
        ((Fintype.card (ZMod 2)).choose i : ℝ) / (Fintype.card (ZMod 2) : ℝ) ^ i *
          (1 - 1 : ℝ) ^ i := by
  have h1 := sum_monicRootCount_div_pow (ZMod 2) 2 1
  have h0 := sum_monicRootCount_div_pow (ZMod 2) 2 0
  have hm1 := sum_monicRootCount_div_pow (ZMod 2) 2 (-1)
  simp only [ZMod.card, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_ofNat, pow_zero, pow_one, mul_one] at h1 h0 hm1
  norm_num at h1 h0 hm1
  have hB0 : (monicRootCount (ZMod 2) 2 0 : ℝ) = 1 := by exact_mod_cast h0
  simp only [ZMod.card, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_ofNat, pow_zero, pow_one, mul_one, sub_self]
  rw [hB0, show (monicRootCount (ZMod 2) 2 1 : ℝ) = 2 by linarith,
    show (monicRootCount (ZMod 2) 2 2 : ℝ) = 1 by linarith]; norm_num

/-! ### 3. Bounded-degree root counts from monic layers -/

/-- Exact decomposition of the number of degree-`≤ d` polynomials with `k` distinct roots in `F`
into `(Fintype.card F - 1) * ∑ e ≤ d, monicRootCount F e k` plus `1` for the zero polynomial when
`k = Fintype.card F`. -/
theorem boundedDegreeRootCount_eq_ite (F : Type*) [Field F] [Fintype F] (d k : ℕ) :
    boundedDegreeRootCount F d k =
      if k = Fintype.card F then
        (Fintype.card F - 1) * ∑ e ∈ Finset.range (d + 1), monicRootCount F e k + 1
      else
        (Fintype.card F - 1) * ∑ e ∈ Finset.range (d + 1), monicRootCount F e k := by
  classical
  let NZ := {f : degreeLE F d // f ≠ 0 ∧ rootCount f.1 = k}
  let _ : Finite NZ := Subtype.finite
  let _ : Fintype NZ := Fintype.ofFinite NZ
  have hcardNZ : Nat.card NZ =
      (Fintype.card F - 1) * ∑ e ∈ Finset.range (d + 1), monicRootCount F e k := by
    have hmap : ∀ f ∈ (Finset.univ : Finset NZ), f.1.1.natDegree ∈ Finset.range (d + 1) :=
      fun f _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        (natDegree_le_of_degree_le (mem_degreeLE.mp f.1.2)))
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun f : NZ ↦ f.1.1.natDegree) hmap
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hfib
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hed : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    let _ : Finite {g : Polynomial F // g.Monic ∧ g.natDegree = e} :=
      Finite.of_equiv _ ((monicEquivDegreeLT e).trans (degreeLTEquiv F e).toEquiv).symm
    let _ : Finite {g : Polynomial F // g.Monic ∧ g.natDegree = e ∧ rootCount g = k} :=
      Finite.of_injective
        (fun g : {g : Polynomial F // g.Monic ∧ g.natDegree = e ∧ rootCount g = k} ↦
          (⟨g.1, g.2.1, g.2.2.1⟩ : {p : Polynomial F // p.Monic ∧ p.natDegree = e}))
        fun _ _ h ↦ Subtype.ext (congrArg
          (fun p : {p : Polynomial F // p.Monic ∧ p.natDegree = e} ↦ p.1) h)
    let eqv : {f : NZ // f.1.1.natDegree = e} ≃
        Fˣ × {g : Polynomial F // g.Monic ∧ g.natDegree = e ∧ rootCount g = k} :=
      { toFun := fun f ↦
          have hf0 : f.1.1.1 ≠ 0 := fun h ↦ f.1.2.1 (Subtype.ext h)
          let c : Fˣ := Units.mk0 f.1.1.1.leadingCoeff (leadingCoeff_ne_zero.mpr hf0)
          let g : Polynomial F := C (c⁻¹ : Fˣ).1 * f.1.1.1
          have hg_monic : g.Monic := by
            rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, Units.val_inv_eq_inv_val]
            exact inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf0)
          ⟨c, ⟨g, hg_monic, by rw [natDegree_C_mul (Units.ne_zero c⁻¹), f.2],
            by simpa only [g, f.1.2.2] using rootCount_C_mul_of_isUnit (c⁻¹).isUnit f.1.1.1⟩⟩
        invFun := fun ⟨c, g⟩ ↦
          have hmem : C (c : F) * g.1 ∈ degreeLE F d := by
            rw [mem_degreeLE]; refine (degree_mul_le _ _).trans ?_
            rw [degree_C c.ne_zero, zero_add]
            exact degree_le_of_natDegree_le ((le_of_eq g.2.2.1).trans hed)
          have hne : (⟨C (c : F) * g.1, hmem⟩ : degreeLE F d) ≠ 0 := fun h0 ↦
            mul_ne_zero (C_ne_zero.mpr c.ne_zero) g.2.1.ne_zero (congrArg Subtype.val h0)
          ⟨⟨⟨C (c : F) * g.1, hmem⟩, hne,
              (rootCount_C_mul_of_isUnit c.isUnit g.1).trans g.2.2.2⟩,
            by rw [natDegree_C_mul c.ne_zero, g.2.2.1]⟩
        left_inv := fun f ↦ by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; dsimp only
          rw [← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul]
        right_inv := fun ⟨c, g⟩ ↦ by
          have hlc : (C (c : F) * g.1).leadingCoeff = c := by
            rw [leadingCoeff_mul, leadingCoeff_C, g.2.1.leadingCoeff, mul_one]
          refine Prod.ext (Units.ext (by simp [hlc])) (Subtype.ext ?_)
          have hc1 : ((Units.mk0 (C (c : F) * g.1).leadingCoeff (leadingCoeff_ne_zero.mpr
              (mul_ne_zero (C_ne_zero.mpr c.ne_zero) g.2.1.ne_zero)) : Fˣ) : F) = c := by
            rw [Units.val_mk0, hlc]
          dsimp only; rw [Units.val_inv_eq_inv_val, hc1, ← mul_assoc, ← C_mul,
            inv_mul_cancel₀ c.ne_zero, C_1, one_mul] }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr eqv, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units, monicRootCount_def]
  have hpart : {f : degreeLE F d // rootCount f.1 = k} ≃
      NZ ⊕ {f : degreeLE F d // f = 0 ∧ rootCount f.1 = k} :=
    { toFun := fun f ↦ if h : f.1 = 0 then Sum.inr ⟨f.1, h, f.2⟩ else Sum.inl ⟨f.1, h, f.2⟩
      invFun := Sum.elim (fun f ↦ ⟨f.1, f.2.2⟩) (fun f ↦ ⟨f.1, f.2.2⟩)
      left_inv := fun f ↦ by
        by_cases h : f.1 = 0
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Subtype.ext h.symm
        · simp [h]
      right_inv := by rintro (⟨f, hf, _⟩ | ⟨f, hf, _⟩) <;> simp [hf] }
  have hzero : Nat.card {f : degreeLE F d // f = 0 ∧ rootCount f.1 = k} =
      if k = Fintype.card F then 1 else 0 := by
    have hrc0 : rootCount (0 : Polynomial F) = Fintype.card F := by
      rw [rootCount_zero, Nat.card_eq_fintype_card]
    split_ifs with hk
    · have : Unique {f : degreeLE F d // f = 0 ∧ rootCount f.1 = k} :=
        ⟨⟨0, rfl, by simp [ZeroMemClass.coe_zero, hrc0, hk]⟩, fun f ↦ Subtype.ext f.2.1⟩
      exact Nat.card_unique
    · have : IsEmpty {f : degreeLE F d // f = 0 ∧ rootCount f.1 = k} :=
        ⟨fun f ↦ hk (by simpa [f.2.1, hrc0] using f.2.2.symm)⟩
      exact Nat.card_of_isEmpty
  let _ : Finite {f : degreeLE F d // f = 0 ∧ rootCount f.1 = k} := Subtype.finite
  rw [boundedDegreeRootCount_def, Nat.card_congr hpart, Nat.card_sum, hcardNZ, hzero]
  split_ifs <;> simp

/-- When `k ≠ Fintype.card F`, the number of degree-`≤ d` polynomials with `k` distinct roots
equals `(Fintype.card F - 1) * ∑ e ≤ d, monicRootCount F e k`. -/
theorem boundedDegreeRootCount_of_ne (F : Type*) [Field F] [Fintype F] (d : ℕ) {k : ℕ}
    (hk : k ≠ Fintype.card F) :
    boundedDegreeRootCount F d k =
      (Fintype.card F - 1) * ∑ e ∈ Finset.range (d + 1), monicRootCount F e k := by
  rw [boundedDegreeRootCount_eq_ite]; simp [hk]

/-- At `k = Fintype.card F`, the number of degree-`≤ d` polynomials with `Fintype.card F` distinct
roots equals `(Fintype.card F - 1) * ∑ e ≤ d, monicRootCount F e (Fintype.card F) + 1`. -/
theorem boundedDegreeRootCount_card (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    boundedDegreeRootCount F d (Fintype.card F) =
      (Fintype.card F - 1) *
        ∑ e ∈ Finset.range (d + 1), monicRootCount F e (Fintype.card F) + 1 := by
  rw [boundedDegreeRootCount_eq_ite]; simp

end Papers.arxiv_2308_14580
