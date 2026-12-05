module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, "Generating functions for the
   quotients of numerical semigroups", arXiv:2312.10889, https://arxiv.org/abs/2312.10889, DOI:
   https://doi.org/10.1017/S0004972724000054. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10889.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Systems of Generators for Quotients of Numerical Semigroups

This module formalizes Theorem 1.1, Table 1, and Section 3 from Feihu Liu, *Generating functions
for the quotients of numerical semigroups* (`arXiv:2312.10889`, Section 1 and Section 3):

- The residue-tuple set `residueTuples p t` (`𝒯_p`) of tuples `x : Fin n → ℕ` with `x i < p`
  such that `∑ i, x i * t i` is a nonzero multiple of `p`, and the corresponding generator set
  `quotientGeneratorSet p a t`.
- Theorem 1.1 (`generalQuotiA`): explicit system of generators for `quotientBy ⟨A⟩ p` when every
  generator `a i = p * k i + t i` satisfies `1 ≤ t i ≤ p - 1`, together with
  `generalQuotiA_isNumericalSemigroup` when `Nat.setGcd (Set.range a) = 1`.
- Corollary 3.1 (`cor_three_generators`): specialization of Theorem 1.1 to `n = 3` generators.
- Equation (10) (`quotientBy_closure_split_dvd`): splitting a generating family `Sum.elim a b`
  where `∀ i, p ∣ a i` into `{a i / p}` together with generators of `⟨b⟩ / p`.
- Corollary 3.2 (`cor_rosales_two_even_odd`, `cor_rosales_two_odd_odd`) and Corollary 3.3
  (`cor_rosales_three_one_one`, `cor_rosales_three_two_two`, `cor_rosales_three_one_two`),
  recovering Corollaries 18 and 19 of Rosales and Urbano-Blanco (2006).
- All 12 rows of Table 1 (`table1_p2_001` through `table1_p3_222`), giving systems of
  generators for `⟨a₁, a₂, a₃⟩ / p` when `p = 2, 3`.

## Main declarations

- `Papers.arxiv_2312_10889.residueTuples`: residue-tuple Finset `𝒯_p`.
- `Papers.arxiv_2312_10889.quotientGeneratorSet`: generator set `{a₁, ..., aₙ} ∪ {(∑ xᵢ aᵢ)/p}`.
- `Papers.arxiv_2312_10889.generalQuotiA` and
  `Papers.arxiv_2312_10889.generalQuotiA_isNumericalSemigroup`: Theorem 1.1.
- `Papers.arxiv_2312_10889.cor_three_generators`: Corollary 3.1 (`n = 3`).
- `Papers.arxiv_2312_10889.quotientBy_closure_split_dvd`: Equation (10).
- `Papers.arxiv_2312_10889.cor_rosales_two_even_odd` and
  `Papers.arxiv_2312_10889.cor_rosales_two_odd_odd`: Corollary 3.2.
- `Papers.arxiv_2312_10889.cor_rosales_three_one_one`,
  `Papers.arxiv_2312_10889.cor_rosales_three_two_two`, and
  `Papers.arxiv_2312_10889.cor_rosales_three_one_two`: Corollary 3.3.
- `Papers.arxiv_2312_10889.table1_p2_001` through `Papers.arxiv_2312_10889.table1_p3_222`:
  all 12 rows of Table 1.

## Source correspondence

Compiled source `main.tex` (`arXiv:2312.10889`):
- Section 1 (`Table 1`, , `lines 156–190`): `table1_p2_001`–`table1_p3_222`.
- Section 1 & Section 3 (`Theorem 1.1`, , `lines 193–198`, `476–484`):
  `residueTuples`, `quotientGeneratorSet`, `generalQuotiA`, `generalQuotiA_isNumericalSemigroup`.
- Section 3 (`Corollary 3.1`, `lines 487–493`): `cor_three_generators`.
- Section 3 (`Equation (10)`, , `lines 497–502`):
  `quotientBy_closure_split_dvd`.
- Section 3 (`Corollary 3.2`, `lines 511–516`): `cor_rosales_two_even_odd`,
  `cor_rosales_two_odd_odd`.
- Section 3 (`Corollary 3.3`, `lines 519–528`): `cor_rosales_three_one_one`,
  `cor_rosales_three_two_two`, `cor_rosales_three_one_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10889

/-! ### Helper Lemmas on Finite-Range Submonoid Closures -/

/-- Membership in `AddSubmonoid.closure (Set.range a)` as a finite nonnegative linear
combination. -/
private lemma mem_closure_range_iff_exists_sum {ι : Type*} [Fintype ι] (a : ι → ℕ) (m : ℕ) :
    m ∈ AddSubmonoid.closure (Set.range a) ↔ ∃ y : ι → ℕ, ∑ i : ι, y i * a i = m := by
  constructor
  · intro hmem
    have hspan : m ∈ Submodule.span ℕ (Set.range a) :=
      (Submodule.span_nat_eq_addSubmonoidClosure (Set.range a)).ge hmem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hspan
    obtain ⟨c, hc⟩ := hspan
    refine ⟨fun i ↦ c i, ?_⟩
    simpa [Finsupp.sum_fintype, smul_eq_mul] using hc
  · rintro ⟨y, rfl⟩
    refine sum_mem fun i _ ↦ ?_
    rw [← smul_eq_mul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) (y i)

/-- A finite sum `∑ i, y i * f i` belongs to any submonoid containing every `f i`. -/
private lemma sum_fin_mem_closure_of_mem {n : ℕ} {S : AddSubmonoid ℕ} {f : Fin n → ℕ}
    (hf : ∀ i, f i ∈ S) (y : Fin n → ℕ) :
    (∑ i : Fin n, y i * f i) ∈ S := by
  refine sum_mem fun i _ ↦ ?_
  rw [← smul_eq_mul]
  exact S.nsmul_mem (hf i) (y i)

/-- When `p > 0` is coprime to `b`, taking the quotient of `⟨b⟩` by `p` leaves `⟨b⟩` unchanged. -/
private lemma quotientBy_closure_singleton_of_coprime {p b : ℕ} (hp : 0 < p)
    (hcp : Nat.Coprime p b) :
    quotientBy (AddSubmonoid.closure ({b} : Set ℕ)) p = AddSubmonoid.closure ({b} : Set ℕ) := by
  apply le_antisymm
  · intro n hn
    rw [mem_quotientBy, AddSubmonoid.mem_closure_singleton] at hn
    obtain ⟨y, hy⟩ := hn
    simp only [smul_eq_mul] at hy
    have hp_dvd : p ∣ y * b := ⟨n, hy⟩
    obtain ⟨q, rfl⟩ := hcp.dvd_of_dvd_mul_right hp_dvd
    have hnq : n = q * b := Nat.mul_left_cancel hp (by linarith)
    rw [hnq, AddSubmonoid.mem_closure_singleton]
    exact ⟨q, smul_eq_mul q b⟩
  · exact le_quotientBy _ p

private lemma range_fin_one (a₁ : ℕ) : Set.range ![a₁] = {a₁} := by ext x; simp

private lemma range_fin_two (a₁ a₂ : ℕ) : Set.range ![a₁, a₂] = {a₁, a₂} := by
  ext x; simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
    Matrix.cons_val_zero, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma range_fin_three (a₁ a₂ a₃ : ℕ) : Set.range ![a₁, a₂, a₃] = {a₁, a₂, a₃} := by
  ext x; simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
    Matrix.cons_val_zero, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma range_sum_elim_one_one (a₁ a₂ : ℕ) :
    Set.range (Sum.elim ![a₁] ![a₂]) = {a₁, a₂} := by
  ext x; simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff]; tauto

private lemma range_sum_elim_two_one (a₁ a₂ a₃ : ℕ) :
    Set.range (Sum.elim ![a₁, a₂] ![a₃]) = {a₁, a₂, a₃} := by
  ext x; simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff]; tauto

private lemma range_sum_elim_one_two (a₁ a₂ a₃ : ℕ) :
    Set.range (Sum.elim ![a₁] ![a₂, a₃]) = {a₁, a₂, a₃} := by
  ext x; simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff]; tauto

/-! ### Theorem 1.1 (`generalQuotiA`) and Corollary 3.1 -/

/-- The finite set `𝒯_p` of residue tuples `x : Fin n → ℕ` with `0 ≤ x i < p` for all `i`
such that `∑ i, x i * t i` is a nonzero multiple of `p`. -/
def residueTuples (p : ℕ) {n : ℕ} (t : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range p).filter
    fun x : Fin n → ℕ ↦ p ∣ (∑ i : Fin n, x i * t i) ∧ (∑ i : Fin n, x i * t i) ≠ 0

/-- Membership characterization for `residueTuples`. -/
@[simp]
theorem mem_residueTuples {p : ℕ} {n : ℕ} {t : Fin n → ℕ} {x : Fin n → ℕ} :
    x ∈ residueTuples p t ↔
      (∀ i : Fin n, x i < p) ∧ p ∣ (∑ i : Fin n, x i * t i) ∧ (∑ i : Fin n, x i * t i) ≠ 0 := by
  simp [residueTuples, Fintype.mem_piFinset, Finset.mem_range]

/-- The generating set `{a₁, ..., aₙ} ∪ {(∑ i, x i * a i) / p | x ∈ 𝒯_p}` for `⟨A⟩ / p`. -/
def quotientGeneratorSet (p : ℕ) {n : ℕ} (a t : Fin n → ℕ) : Set ℕ :=
  Set.range a ∪
    ((fun x : Fin n → ℕ ↦ (∑ i : Fin n, x i * a i) / p) '' (residueTuples p t : Set (Fin n → ℕ)))

/-- Membership characterization for `quotientGeneratorSet`. -/
@[simp]
theorem mem_quotientGeneratorSet {p : ℕ} {n : ℕ} {a t : Fin n → ℕ} {m : ℕ} :
    m ∈ quotientGeneratorSet p a t ↔
      m ∈ Set.range a ∨ ∃ x ∈ residueTuples p t, (∑ i : Fin n, x i * a i) / p = m := by
  simp [quotientGeneratorSet]

/-- Theorem 1.1: if `0 < p` and `a i = p * k i + t i` with
`1 ≤ t i ≤ p - 1` for all `i : Fin n`, then `quotientBy ⟨A⟩ p` is generated by
`quotientGeneratorSet p a t = {a₁, ..., aₙ} ∪ {(∑ i, x i * a i) / p | x ∈ 𝒯_p}`. -/
theorem generalQuotiA {p n : ℕ} (hp : 0 < p) {a k t : Fin n → ℕ}
    (ha : ∀ i, a i = p * k i + t i) (ht : ∀ i, 1 ≤ t i ∧ t i ≤ p - 1) :
    quotientBy (AddSubmonoid.closure (Set.range a)) p =
      AddSubmonoid.closure (quotientGeneratorSet p a t) := by
  have hsum_decomp : ∀ x : Fin n → ℕ,
      ∑ i : Fin n, x i * a i = p * (∑ i : Fin n, x i * k i) + ∑ i : Fin n, x i * t i := by
    intro x
    calc
      ∑ i : Fin n, x i * a i
          = ∑ i : Fin n, (p * (x i * k i) + x i * t i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [ha i]
              ring
      _ = (∑ i : Fin n, p * (x i * k i)) + ∑ i : Fin n, x i * t i := Finset.sum_add_distrib
      _ = p * (∑ i : Fin n, x i * k i) + ∑ i : Fin n, x i * t i := by
            rw [Finset.mul_sum]
  apply le_antisymm
  · intro x hx
    rw [mem_quotientBy, mem_closure_range_iff_exists_sum] at hx
    obtain ⟨y, hy⟩ := hx
    let m : Fin n → ℕ := fun i ↦ y i / p
    let r : Fin n → ℕ := fun i ↦ y i % p
    have hy_div : ∀ i, y i = p * m i + r i := fun i ↦ (Nat.div_add_mod (y i) p).symm
    have hr_lt : ∀ i, r i < p := fun i ↦ Nat.mod_lt (y i) hp
    have hsplit : p * x = p * (∑ i : Fin n, m i * a i) + ∑ i : Fin n, r i * a i := by
      calc
        p * x = ∑ i : Fin n, y i * a i := hy.symm
        _ = ∑ i : Fin n, (p * (m i * a i) + r i * a i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hy_div i]
              ring
        _ = (∑ i : Fin n, p * (m i * a i)) + ∑ i : Fin n, r i * a i := Finset.sum_add_distrib
        _ = p * (∑ i : Fin n, m i * a i) + ∑ i : Fin n, r i * a i := by
              rw [Finset.mul_sum]
    have hdvd_ra : p ∣ ∑ i : Fin n, r i * a i := by
      refine ⟨x - ∑ i : Fin n, m i * a i, ?_⟩
      have hpm : p * (∑ i : Fin n, m i * a i) ≤ p * x := by omega
      have hle : ∑ i : Fin n, m i * a i ≤ x := Nat.le_of_mul_le_mul_left hpm hp
      rw [Nat.mul_sub]
      omega
    have hx_eq : x = (∑ i : Fin n, m i * a i) + (∑ i : Fin n, r i * a i) / p := by
      obtain ⟨q, hq⟩ := hdvd_ra
      have hq_div : (∑ i : Fin n, r i * a i) / p = q := by
        rw [hq, Nat.mul_div_right q hp]
      rw [hq_div]
      exact Nat.mul_left_cancel hp (by linarith)
    rw [hx_eq]
    refine (AddSubmonoid.closure (quotientGeneratorSet p a t)).add_mem ?_ ?_
    · refine sum_fin_mem_closure_of_mem (fun i ↦ ?_) m
      exact AddSubmonoid.subset_closure (mem_quotientGeneratorSet.mpr (Or.inl ⟨i, rfl⟩))
    · have hdvd_rt : p ∣ ∑ i : Fin n, r i * t i := by
        rw [hsum_decomp r] at hdvd_ra
        exact (Nat.dvd_add_right ⟨∑ i : Fin n, r i * k i, rfl⟩).mp hdvd_ra
      by_cases hrt0 : ∑ i : Fin n, r i * t i = 0
      · have hr0 : ∀ i : Fin n, r i = 0 := by
          rw [Finset.sum_eq_zero_iff] at hrt0
          intro i
          have hti : 1 ≤ t i := (ht i).1
          have hprod0 := hrt0 i (Finset.mem_univ i)
          exact (Nat.mul_eq_zero.mp hprod0).resolve_right (by omega)
        have hra0 : ∑ i : Fin n, r i * a i = 0 := by
          simp [hr0]
        rw [hra0, Nat.zero_div]
        exact (AddSubmonoid.closure (quotientGeneratorSet p a t)).zero_mem
      · have hr_mem : r ∈ residueTuples p t :=
          mem_residueTuples.mpr ⟨hr_lt, hdvd_rt, hrt0⟩
        exact AddSubmonoid.subset_closure
          (mem_quotientGeneratorSet.mpr (Or.inr ⟨r, hr_mem, rfl⟩))
  · refine AddSubmonoid.closure_le.mpr ?_
    intro g hg
    rw [mem_quotientGeneratorSet] at hg
    rcases hg with ⟨i, rfl⟩ | ⟨x, hx, rfl⟩
    · exact le_quotientBy _ p (AddSubmonoid.subset_closure ⟨i, rfl⟩)
    · rw [mem_residueTuples] at hx
      rw [SetLike.mem_coe, mem_quotientBy]
      have hdvd_xa : p ∣ ∑ i : Fin n, x i * a i := by
        rw [hsum_decomp x]
        exact dvd_add ⟨∑ i : Fin n, x i * k i, rfl⟩ hx.2.1
      rw [Nat.mul_div_cancel' hdvd_xa, mem_closure_range_iff_exists_sum]
      exact ⟨x, rfl⟩

/-- When `Nat.setGcd (Set.range a) = 1`, the quotient generator closure in Theorem 1.1 is a
numerical semigroup. -/
theorem generalQuotiA_isNumericalSemigroup {p n : ℕ} (hp : 0 < p) {a k t : Fin n → ℕ}
    (ha : ∀ i, a i = p * k i + t i) (ht : ∀ i, 1 ≤ t i ∧ t i ≤ p - 1)
    (hgcd : Nat.setGcd (Set.range a) = 1) :
    (AddSubmonoid.closure (quotientGeneratorSet p a t)).IsNumericalSemigroup := by
  rw [← generalQuotiA hp ha ht]
  refine isNumericalSemigroup_quotientBy ?_ p
  rw [AddSubmonoid.isNumericalSemigroup_iff_setGcd, Nat.setGcd_closure]
  exact hgcd

/-- Corollary 3.1: specialization of Theorem 1.1 to `n = 3` generators `a = ![a₁, a₂, a₃]`. -/
theorem cor_three_generators {p : ℕ} (hp : 0 < p) {a k t : Fin 3 → ℕ}
    (ha : ∀ i, a i = p * k i + t i) (ht : ∀ i, 1 ≤ t i ∧ t i ≤ p - 1) :
    quotientBy (AddSubmonoid.closure (Set.range a)) p =
      AddSubmonoid.closure (quotientGeneratorSet p a t) :=
  generalQuotiA hp ha ht

/-! ### Equation (10) -/

/-- Equation (10): if `0 < p`, `p ∣ a i` for all `i : Fin e`, and
`AddSubmonoid.closure L = quotientBy (AddSubmonoid.closure (Set.range b)) p`, then
`quotientBy ⟨Sum.elim a b⟩ p = ⟨{a i / p | i : Fin e} ∪ L⟩`. -/
theorem quotientBy_closure_split_dvd {p e m : ℕ} (hp : 0 < p)
    {a : Fin e → ℕ} {b : Fin m → ℕ} (ha : ∀ i, p ∣ a i) {L : Set ℕ}
    (hL : AddSubmonoid.closure L = quotientBy (AddSubmonoid.closure (Set.range b)) p) :
    quotientBy (AddSubmonoid.closure (Set.range (Sum.elim a b))) p =
      AddSubmonoid.closure (Set.range (fun i : Fin e ↦ a i / p) ∪ L) := by
  apply le_antisymm
  · intro x hx
    rw [mem_quotientBy, mem_closure_range_iff_exists_sum] at hx
    obtain ⟨y, hy⟩ := hx
    rw [Fintype.sum_sum_type] at hy
    simp only [Sum.elim_inl, Sum.elim_inr] at hy
    have hsum_a : ∑ i : Fin e, y (Sum.inl i) * a i =
        p * (∑ i : Fin e, y (Sum.inl i) * (a i / p)) := by
      calc
        ∑ i : Fin e, y (Sum.inl i) * a i
            = ∑ i : Fin e, p * (y (Sum.inl i) * (a i / p)) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hdiv := Nat.mul_div_cancel' (ha i)
                calc
                  y (Sum.inl i) * a i = y (Sum.inl i) * (p * (a i / p)) := by rw [hdiv]
                  _ = p * (y (Sum.inl i) * (a i / p)) := by ring
        _ = p * (∑ i : Fin e, y (Sum.inl i) * (a i / p)) := (Finset.mul_sum _ _ _).symm
    have hdvd_b : p ∣ ∑ j : Fin m, y (Sum.inr j) * b j := by
      refine ⟨x - ∑ i : Fin e, y (Sum.inl i) * (a i / p), ?_⟩
      have hpa : p * (∑ i : Fin e, y (Sum.inl i) * (a i / p)) ≤ p * x := by omega
      have hle : ∑ i : Fin e, y (Sum.inl i) * (a i / p) ≤ x := Nat.le_of_mul_le_mul_left hpa hp
      rw [Nat.mul_sub]
      omega
    have hx_eq : x = (∑ i : Fin e, y (Sum.inl i) * (a i / p)) +
        (∑ j : Fin m, y (Sum.inr j) * b j) / p := by
      obtain ⟨q, hq⟩ := hdvd_b
      have hq_div : (∑ j : Fin m, y (Sum.inr j) * b j) / p = q := by
        rw [hq, Nat.mul_div_right q hp]
      rw [hq_div]
      exact Nat.mul_left_cancel hp (by linarith)
    rw [hx_eq]
    refine (AddSubmonoid.closure (Set.range (fun i : Fin e ↦ a i / p) ∪ L)).add_mem ?_ ?_
    · refine sum_fin_mem_closure_of_mem (fun i ↦ ?_) (fun i ↦ y (Sum.inl i))
      exact AddSubmonoid.subset_closure (Or.inl ⟨i, rfl⟩)
    · have hb_mem : (∑ j : Fin m, y (Sum.inr j) * b j) / p ∈
          quotientBy (AddSubmonoid.closure (Set.range b)) p := by
        rw [mem_quotientBy, Nat.mul_div_cancel' hdvd_b, mem_closure_range_iff_exists_sum]
        exact ⟨fun j ↦ y (Sum.inr j), rfl⟩
      rw [← hL] at hb_mem
      exact AddSubmonoid.closure_mono Set.subset_union_right hb_mem
  · refine AddSubmonoid.closure_le.mpr ?_
    intro z hz
    rcases hz with ⟨i, rfl⟩ | hzL
    · rw [SetLike.mem_coe, mem_quotientBy, Nat.mul_div_cancel' (ha i)]
      exact AddSubmonoid.subset_closure ⟨Sum.inl i, rfl⟩
    · have hz_quot : z ∈ quotientBy (AddSubmonoid.closure (Set.range b)) p := by
        rw [← hL]
        exact AddSubmonoid.subset_closure hzL
      rw [mem_quotientBy] at hz_quot
      rw [SetLike.mem_coe, mem_quotientBy]
      refine AddSubmonoid.closure_mono ?_ hz_quot
      rintro _ ⟨j, rfl⟩
      exact ⟨Sum.inr j, rfl⟩

/-! ### Helper Lemmas for 2- and 3-Generator Specializations -/

/-- Pair specialization of `quotientBy_closure_split_dvd` when `p ∣ a₁`. -/
private lemma split_pair_dvd {p a₁ a₂ : ℕ} (hp : 0 < p) (ha₁ : p ∣ a₁) {L : Set ℕ}
    (hL : AddSubmonoid.closure L = quotientBy (AddSubmonoid.closure ({a₂} : Set ℕ)) p) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂} : Set ℕ)) p =
      AddSubmonoid.closure (insert (a₁ / p) L) := by
  rw [← range_fin_one a₂] at hL
  have h := quotientBy_closure_split_dvd hp (a := ![a₁]) (b := ![a₂])
    (fun i ↦ by fin_cases i; exact ha₁) hL
  rw [range_sum_elim_one_one] at h
  have hset : Set.range (fun i : Fin 1 ↦ (![a₁] : Fin 1 → ℕ) i / p) ∪ L = insert (a₁ / p) L := by
    ext x
    simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Matrix.cons_val_zero, Set.mem_insert_iff]
    tauto
  rwa [hset] at h

/-- Triple specialization of `quotientBy_closure_split_dvd` when `p ∣ a₁` and `p ∣ a₂`. -/
private lemma split_triple_dvd_two {p a₁ a₂ a₃ : ℕ} (hp : 0 < p) (ha₁ : p ∣ a₁) (ha₂ : p ∣ a₂)
    {L : Set ℕ}
    (hL : AddSubmonoid.closure L = quotientBy (AddSubmonoid.closure ({a₃} : Set ℕ)) p) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) p =
      AddSubmonoid.closure ({a₁ / p, a₂ / p} ∪ L) := by
  rw [← range_fin_one a₃] at hL
  have h := quotientBy_closure_split_dvd hp (a := ![a₁, a₂]) (b := ![a₃])
    (fun i ↦ by fin_cases i <;> assumption) hL
  rw [range_sum_elim_two_one] at h
  have hset : Set.range (fun i : Fin 2 ↦ (![a₁, a₂] : Fin 2 → ℕ) i / p) ∪ L =
      {a₁ / p, a₂ / p} ∪ L := by
    ext x
    simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Matrix.cons_val_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rwa [hset] at h

/-- Triple specialization of `quotientBy_closure_split_dvd` when `p ∣ a₁`. -/
private lemma split_triple_dvd_one {p a₁ a₂ a₃ : ℕ} (hp : 0 < p) (ha₁ : p ∣ a₁) {L : Set ℕ}
    (hL : AddSubmonoid.closure L = quotientBy (AddSubmonoid.closure ({a₂, a₃} : Set ℕ)) p) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) p =
      AddSubmonoid.closure (insert (a₁ / p) L) := by
  rw [← range_fin_two a₂ a₃] at hL
  have h := quotientBy_closure_split_dvd hp (a := ![a₁]) (b := ![a₂, a₃])
    (fun i ↦ by fin_cases i; exact ha₁) hL
  rw [range_sum_elim_one_two] at h
  have hset : Set.range (fun i : Fin 1 ↦ (![a₁] : Fin 1 → ℕ) i / p) ∪ L = insert (a₁ / p) L := by
    ext x
    simp only [Set.mem_union, Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Matrix.cons_val_zero, Set.mem_insert_iff]
    tauto
  rwa [hset] at h

/-- Two-generator reduction from `generalQuotiA` to checking explicit generator witnesses. -/
private lemma closure_quotientGeneratorSet_two_eq {p a₁ a₂ k₁ k₂ t₁ t₂ : ℕ}
    (hp : 0 < p) (ha₁ : a₁ = p * k₁ + t₁) (ha₂ : a₂ = p * k₂ + t₂)
    (ht₁ : 1 ≤ t₁ ∧ t₁ ≤ p - 1) (ht₂ : 1 ≤ t₂ ∧ t₂ ≤ p - 1)
    {G : Set ℕ} (ha₁G : a₁ ∈ G) (ha₂G : a₂ ∈ G)
    (hG_sub : ∀ g ∈ G, g = a₁ ∨ g = a₂ ∨
      ∃ x₁ x₂ : ℕ, x₁ < p ∧ x₂ < p ∧ p ∣ (x₁ * t₁ + x₂ * t₂) ∧
        x₁ * t₁ + x₂ * t₂ ≠ 0 ∧ (x₁ * a₁ + x₂ * a₂) / p = g)
    (hT_mem : ∀ x₁ x₂ : ℕ, x₁ < p → x₂ < p → p ∣ (x₁ * t₁ + x₂ * t₂) →
      x₁ * t₁ + x₂ * t₂ ≠ 0 → (x₁ * a₁ + x₂ * a₂) / p ∈ AddSubmonoid.closure G) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂} : Set ℕ)) p = AddSubmonoid.closure G := by
  have hmain := generalQuotiA hp (a := ![a₁, a₂]) (k := ![k₁, k₂]) (t := ![t₁, t₂])
    (fun i ↦ by fin_cases i <;> simp [ha₁, ha₂])
    (fun i ↦ by fin_cases i <;> simp [ht₁, ht₂])
  rw [range_fin_two] at hmain
  rw [hmain]
  apply le_antisymm
  · refine AddSubmonoid.closure_le.mpr ?_
    intro g hg
    rw [mem_quotientGeneratorSet, range_fin_two] at hg
    rcases hg with hg12 | ⟨x, hx, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg12
      rcases hg12 with rfl | rfl
      · exact AddSubmonoid.subset_closure ha₁G
      · exact AddSubmonoid.subset_closure ha₂G
    · rw [mem_residueTuples] at hx
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hx ⊢
      exact hT_mem (x 0) (x 1) (hx.1 0) (hx.1 1) hx.2.1 hx.2.2
  · refine AddSubmonoid.closure_le.mpr ?_
    intro g hg
    apply AddSubmonoid.subset_closure
    rw [mem_quotientGeneratorSet, range_fin_two]
    rcases hG_sub g hg with rfl | rfl | ⟨x₁, x₂, hx₁, hx₂, hdvd, hne, hdiv⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · refine Or.inr ⟨![x₁, x₂], mem_residueTuples.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i; fin_cases i <;> assumption
      · simpa [Fin.sum_univ_two] using hdvd
      · simpa [Fin.sum_univ_two] using hne
      · simpa [Fin.sum_univ_two] using hdiv

/-- Three-generator reduction from `generalQuotiA` to checking explicit generator witnesses. -/
private lemma closure_quotientGeneratorSet_three_eq {p a₁ a₂ a₃ k₁ k₂ k₃ t₁ t₂ t₃ : ℕ}
    (hp : 0 < p) (ha₁ : a₁ = p * k₁ + t₁) (ha₂ : a₂ = p * k₂ + t₂) (ha₃ : a₃ = p * k₃ + t₃)
    (ht₁ : 1 ≤ t₁ ∧ t₁ ≤ p - 1) (ht₂ : 1 ≤ t₂ ∧ t₂ ≤ p - 1) (ht₃ : 1 ≤ t₃ ∧ t₃ ≤ p - 1)
    {G : Set ℕ} (ha₁G : a₁ ∈ G) (ha₂G : a₂ ∈ G) (ha₃G : a₃ ∈ G)
    (hG_sub : ∀ g ∈ G, g = a₁ ∨ g = a₂ ∨ g = a₃ ∨
      ∃ x₁ x₂ x₃ : ℕ, x₁ < p ∧ x₂ < p ∧ x₃ < p ∧ p ∣ (x₁ * t₁ + x₂ * t₂ + x₃ * t₃) ∧
        x₁ * t₁ + x₂ * t₂ + x₃ * t₃ ≠ 0 ∧ (x₁ * a₁ + x₂ * a₂ + x₃ * a₃) / p = g)
    (hT_mem : ∀ x₁ x₂ x₃ : ℕ, x₁ < p → x₂ < p → x₃ < p →
      p ∣ (x₁ * t₁ + x₂ * t₂ + x₃ * t₃) → x₁ * t₁ + x₂ * t₂ + x₃ * t₃ ≠ 0 →
      (x₁ * a₁ + x₂ * a₂ + x₃ * a₃) / p ∈ AddSubmonoid.closure G) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) p = AddSubmonoid.closure G := by
  have hmain := generalQuotiA hp (a := ![a₁, a₂, a₃]) (k := ![k₁, k₂, k₃]) (t := ![t₁, t₂, t₃])
    (fun i ↦ by fin_cases i <;> simp [ha₁, ha₂, ha₃])
    (fun i ↦ by fin_cases i <;> simp [ht₁, ht₂, ht₃])
  rw [range_fin_three] at hmain
  rw [hmain]
  apply le_antisymm
  · refine AddSubmonoid.closure_le.mpr ?_
    intro g hg
    rw [mem_quotientGeneratorSet, range_fin_three] at hg
    rcases hg with hg123 | ⟨x, hx, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg123
      rcases hg123 with rfl | rfl | rfl
      · exact AddSubmonoid.subset_closure ha₁G
      · exact AddSubmonoid.subset_closure ha₂G
      · exact AddSubmonoid.subset_closure ha₃G
    · rw [mem_residueTuples] at hx
      simp only [Fin.sum_univ_three] at hx ⊢
      have hxdvd : p ∣ x 0 * t₁ + x 1 * t₂ + x 2 * t₃ := hx.2.1
      have hxne : x 0 * t₁ + x 1 * t₂ + x 2 * t₃ ≠ 0 := hx.2.2
      exact hT_mem (x 0) (x 1) (x 2) (hx.1 0) (hx.1 1) (hx.1 2) hxdvd hxne
  · refine AddSubmonoid.closure_le.mpr ?_
    intro g hg
    apply AddSubmonoid.subset_closure
    rw [mem_quotientGeneratorSet, range_fin_three]
    rcases hG_sub g hg with rfl | rfl | rfl |
      ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, hdvd, hne, hdiv⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · refine Or.inr ⟨![x₁, x₂, x₃], mem_residueTuples.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i; fin_cases i <;> assumption
      · simp only [Fin.sum_univ_three]
        exact hdvd
      · simp only [Fin.sum_univ_three]
        exact hne
      · simp only [Fin.sum_univ_three]
        exact hdiv

/-! ### Corollaries 3.2 and 3.3 (Rosales and Urbano-Blanco, Corollaries 18 and 19) -/

/-- Corollary 3.2 (Rosales and Urbano-Blanco, Corollary 18), case `(t₁, t₂) = (0, 1)`:
if `a₁ = 2 * k₁` and `a₂ = 2 * k₂ + 1`, then `⟨a₁, a₂⟩ / 2 = ⟨a₁ / 2, a₂⟩`. -/
theorem cor_rosales_two_even_odd {a₁ a₂ k₁ k₂ : ℕ}
    (ha₁ : a₁ = 2 * k₁) (ha₂ : a₂ = 2 * k₂ + 1) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂} : Set ℕ)) 2 =
      AddSubmonoid.closure ({a₁ / 2, a₂} : Set ℕ) := by
  have hcp : Nat.Coprime 2 a₂ := Nat.coprime_two_left.mpr ⟨k₂, ha₂⟩
  exact split_pair_dvd (by decide) ⟨k₁, ha₁⟩
    (quotientBy_closure_singleton_of_coprime (by decide) hcp).symm

/-- Corollary 3.2 (Rosales and Urbano-Blanco, Corollary 18), case `(t₁, t₂) = (1, 1)`:
if `a₁ = 2 * k₁ + 1` and `a₂ = 2 * k₂ + 1`, then `⟨a₁, a₂⟩ / 2 = ⟨a₁, a₂, (a₁ + a₂) / 2⟩`. -/
theorem cor_rosales_two_odd_odd {a₁ a₂ k₁ k₂ : ℕ}
    (ha₁ : a₁ = 2 * k₁ + 1) (ha₂ : a₂ = 2 * k₂ + 1) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂} : Set ℕ)) 2 =
      AddSubmonoid.closure ({a₁, a₂, (a₁ + a₂) / 2} : Set ℕ) := by
  refine closure_quotientGeneratorSet_two_eq (by decide) ha₁ ha₂ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (by simp) (by simp) ?_ ?_
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨1, 1, by omega, by omega, by omega, by omega, by simp⟩)
  · intro x₁ x₂ hx₁ hx₂ hdvd hne
    interval_cases x₁ <;> interval_cases x₂ <;>
      simp only [zero_mul, one_mul, add_zero, zero_add] at hdvd hne ⊢ <;>
      try omega
    exact AddSubmonoid.subset_closure (by simp)

/-- Helper proving membership in `AddSubmonoid.closure S` for an explicit insert/singleton set. -/
private lemma subset_closure_tauto {x : ℕ} {S : Set ℕ}
    (hx : x ∈ S := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) :
    x ∈ AddSubmonoid.closure S :=
  AddSubmonoid.subset_closure hx

/-- Shared solver for Corollary 3.3 when `(t₁, t₂) = (1, 1)` or `(2, 2)`. -/
private lemma cor_rosales_three_uniform {a₁ a₂ k₁ k₂ t : ℕ}
    (ha₁ : a₁ = 3 * k₁ + t) (ha₂ : a₂ = 3 * k₂ + t) (ht : t = 1 ∨ t = 2) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂} : Set ℕ)) 3 =
      AddSubmonoid.closure ({a₁, a₂, (2 * a₁ + a₂) / 3, (2 * a₂ + a₁) / 3} : Set ℕ) := by
  refine closure_quotientGeneratorSet_two_eq (by decide) ha₁ ha₂ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (by simp) (by simp) ?_ ?_
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨2, 1, by omega, by omega, by omega, by omega, by simp⟩)
    · exact Or.inr (Or.inr ⟨1, 2, by omega, by omega, by omega, by omega, by congr 1; ring⟩)
  · intro x₁ x₂ hx₁ hx₂ hdvd hne
    rcases ht with rfl | rfl <;>
    · interval_cases x₁ <;> interval_cases x₂ <;> try omega
      · simp only [one_mul]
        have hcomm : (a₁ + 2 * a₂) / 3 = (2 * a₂ + a₁) / 3 := by congr 1; ring
        rw [hcomm]; exact subset_closure_tauto
      · simp only [one_mul]
        exact subset_closure_tauto

/-- Corollary 3.3 (Rosales and Urbano-Blanco, Corollary 19), case `(t₁, t₂) = (1, 1)`:
if `a₁ = 3 * k₁ + 1` and `a₂ = 3 * k₂ + 1`, then
`⟨a₁, a₂⟩ / 3 = ⟨a₁, a₂, (2 * a₁ + a₂) / 3, (2 * a₂ + a₁) / 3⟩`. -/
theorem cor_rosales_three_one_one {a₁ a₂ k₁ k₂ : ℕ}
    (ha₁ : a₁ = 3 * k₁ + 1) (ha₂ : a₂ = 3 * k₂ + 1) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂} : Set ℕ)) 3 =
      AddSubmonoid.closure ({a₁, a₂, (2 * a₁ + a₂) / 3, (2 * a₂ + a₁) / 3} : Set ℕ) :=
  cor_rosales_three_uniform ha₁ ha₂ (Or.inl rfl)

/-- Corollary 3.3 (Rosales and Urbano-Blanco, Corollary 19), case `(t₁, t₂) = (2, 2)`:
if `a₁ = 3 * k₁ + 2` and `a₂ = 3 * k₂ + 2`, then
`⟨a₁, a₂⟩ / 3 = ⟨a₁, a₂, (2 * a₁ + a₂) / 3, (2 * a₂ + a₁) / 3⟩`. -/
theorem cor_rosales_three_two_two {a₁ a₂ k₁ k₂ : ℕ}
    (ha₁ : a₁ = 3 * k₁ + 2) (ha₂ : a₂ = 3 * k₂ + 2) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂} : Set ℕ)) 3 =
      AddSubmonoid.closure ({a₁, a₂, (2 * a₁ + a₂) / 3, (2 * a₂ + a₁) / 3} : Set ℕ) :=
  cor_rosales_three_uniform ha₁ ha₂ (Or.inr rfl)

/-- Corollary 3.3 (Rosales and Urbano-Blanco, Corollary 19), case `(t₁, t₂) = (1, 2)`:
if `a₁ = 3 * k₁ + 1` and `a₂ = 3 * k₂ + 2`, then
`⟨a₁, a₂⟩ / 3 = ⟨a₁, a₂, (a₁ + a₂) / 3⟩`. -/
theorem cor_rosales_three_one_two {a₁ a₂ k₁ k₂ : ℕ}
    (ha₁ : a₁ = 3 * k₁ + 1) (ha₂ : a₂ = 3 * k₂ + 2) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂} : Set ℕ)) 3 =
      AddSubmonoid.closure ({a₁, a₂, (a₁ + a₂) / 3} : Set ℕ) := by
  refine closure_quotientGeneratorSet_two_eq (by decide) ha₁ ha₂ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (by simp) (by simp) ?_ ?_
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨1, 1, by omega, by omega, by omega, by omega, by simp⟩)
  · intro x₁ x₂ hx₁ hx₂ hdvd hne
    interval_cases x₁ <;> interval_cases x₂ <;> try omega
    · simp only [one_mul]
      exact subset_closure_tauto
    · have hdbl : (2 * a₁ + 2 * a₂) / 3 = 2 * ((a₁ + a₂) / 3) := by omega
      rw [hdbl, ← smul_eq_mul]
      exact (AddSubmonoid.closure ({a₁, a₂, (a₁ + a₂) / 3} : Set ℕ)).nsmul_mem
        subset_closure_tauto 2

/-! ### Table 1 (, `p = 2, 3`, `n = 3`) -/

/-- Table 1, row 1 (`p = 2`, `(t₁, t₂, t₃) = (0, 0, 1)`):
`⟨a₁, a₂, a₃⟩ / 2 = ⟨a₁ / 2, a₂ / 2, a₃⟩`. -/
theorem table1_p2_001 {a₁ a₂ a₃ k₁ k₂ k₃ : ℕ}
    (ha₁ : a₁ = 2 * k₁) (ha₂ : a₂ = 2 * k₂) (ha₃ : a₃ = 2 * k₃ + 1) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) 2 =
      AddSubmonoid.closure ({a₁ / 2, a₂ / 2, a₃} : Set ℕ) := by
  have hcp : Nat.Coprime 2 a₃ := Nat.coprime_two_left.mpr ⟨k₃, ha₃⟩
  have h := split_triple_dvd_two (by decide) ⟨k₁, ha₁⟩ ⟨k₂, ha₂⟩
    (quotientBy_closure_singleton_of_coprime (by decide) hcp).symm
  convert h using 2
  ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Table 1, row 2 (`p = 2`, `(t₁, t₂, t₃) = (0, 1, 1)`):
`⟨a₁, a₂, a₃⟩ / 2 = ⟨a₁ / 2, a₂, a₃, (a₂ + a₃) / 2⟩`. -/
theorem table1_p2_011 {a₁ a₂ a₃ k₁ k₂ k₃ : ℕ}
    (ha₁ : a₁ = 2 * k₁) (ha₂ : a₂ = 2 * k₂ + 1) (ha₃ : a₃ = 2 * k₃ + 1) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) 2 =
      AddSubmonoid.closure ({a₁ / 2, a₂, a₃, (a₂ + a₃) / 2} : Set ℕ) :=
  split_triple_dvd_one (by decide) ⟨k₁, ha₁⟩ (cor_rosales_two_odd_odd ha₂ ha₃).symm

/-- Table 1, row 3 (`p = 2`, `(t₁, t₂, t₃) = (1, 1, 1)`):
`⟨a₁, a₂, a₃⟩ / 2 = ⟨a₁, a₂, a₃, (a₁ + a₂) / 2, (a₁ + a₃) / 2, (a₂ + a₃) / 2⟩`. -/
theorem table1_p2_111 {a₁ a₂ a₃ k₁ k₂ k₃ : ℕ}
    (ha₁ : a₁ = 2 * k₁ + 1) (ha₂ : a₂ = 2 * k₂ + 1) (ha₃ : a₃ = 2 * k₃ + 1) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) 2 =
      AddSubmonoid.closure
        ({a₁, a₂, a₃, (a₁ + a₂) / 2, (a₁ + a₃) / 2, (a₂ + a₃) / 2} : Set ℕ) := by
  refine closure_quotientGeneratorSet_three_eq (by decide) ha₁ ha₂ ha₃
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by simp) (by simp) (by simp) ?_ ?_
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨1, 1, 0, by omega, by omega, by omega,
        by omega, by omega, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨1, 0, 1, by omega, by omega, by omega,
        by omega, by omega, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨0, 1, 1, by omega, by omega, by omega,
        by omega, by omega, by simp⟩))
  · intro x₁ x₂ x₃ hx₁ hx₂ hx₃ hdvd hne
    interval_cases x₁ <;> interval_cases x₂ <;> interval_cases x₃ <;>
      simp only [zero_mul, one_mul, add_zero, zero_add] at hdvd hne ⊢ <;>
      try omega
    · exact subset_closure_tauto
    · exact subset_closure_tauto
    · exact subset_closure_tauto

/-- Table 1, row 4 (`p = 3`, `(t₁, t₂, t₃) = (0, 0, 1)`):
`⟨a₁, a₂, a₃⟩ / 3 = ⟨a₁ / 3, a₂ / 3, a₃⟩`. -/
theorem table1_p3_001 {a₁ a₂ a₃ k₁ k₂ k₃ : ℕ}
    (ha₁ : a₁ = 3 * k₁) (ha₂ : a₂ = 3 * k₂) (ha₃ : a₃ = 3 * k₃ + 1) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) 3 =
      AddSubmonoid.closure ({a₁ / 3, a₂ / 3, a₃} : Set ℕ) := by
  have hcp : Nat.Coprime 3 a₃ := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have h := split_triple_dvd_two (by decide) ⟨k₁, ha₁⟩ ⟨k₂, ha₂⟩
    (quotientBy_closure_singleton_of_coprime (by decide) hcp).symm
  convert h using 2
  ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Table 1, row 5 (`p = 3`, `(t₁, t₂, t₃) = (0, 0, 2)`):
`⟨a₁, a₂, a₃⟩ / 3 = ⟨a₁ / 3, a₂ / 3, a₃⟩`. -/
theorem table1_p3_002 {a₁ a₂ a₃ k₁ k₂ k₃ : ℕ}
    (ha₁ : a₁ = 3 * k₁) (ha₂ : a₂ = 3 * k₂) (ha₃ : a₃ = 3 * k₃ + 2) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) 3 =
      AddSubmonoid.closure ({a₁ / 3, a₂ / 3, a₃} : Set ℕ) := by
  have hcp : Nat.Coprime 3 a₃ := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have h := split_triple_dvd_two (by decide) ⟨k₁, ha₁⟩ ⟨k₂, ha₂⟩
    (quotientBy_closure_singleton_of_coprime (by decide) hcp).symm
  convert h using 2
  ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Table 1, row 6 (`p = 3`, `(t₁, t₂, t₃) = (0, 1, 1)`):
`⟨a₁, a₂, a₃⟩ / 3 = ⟨a₁ / 3, a₂, a₃, (2 * a₃ + a₂) / 3, (2 * a₂ + a₃) / 3⟩`. -/
theorem table1_p3_011 {a₁ a₂ a₃ k₁ k₂ k₃ : ℕ}
    (ha₁ : a₁ = 3 * k₁) (ha₂ : a₂ = 3 * k₂ + 1) (ha₃ : a₃ = 3 * k₃ + 1) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) 3 =
      AddSubmonoid.closure ({a₁ / 3, a₂, a₃, (2 * a₃ + a₂) / 3, (2 * a₂ + a₃) / 3} : Set ℕ) := by
  have h := split_triple_dvd_one (by decide) ⟨k₁, ha₁⟩ (cor_rosales_three_one_one ha₂ ha₃).symm
  have hset : insert (a₁ / 3) ({a₂, a₃, (2 * a₂ + a₃) / 3, (2 * a₃ + a₂) / 3} : Set ℕ) =
      {a₁ / 3, a₂, a₃, (2 * a₃ + a₂) / 3, (2 * a₂ + a₃) / 3} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rwa [hset] at h

/-- Table 1, row 7 (`p = 3`, `(t₁, t₂, t₃) = (0, 1, 2)`):
`⟨a₁, a₂, a₃⟩ / 3 = ⟨a₁ / 3, a₂, a₃, (a₂ + a₃) / 3⟩`. -/
theorem table1_p3_012 {a₁ a₂ a₃ k₁ k₂ k₃ : ℕ}
    (ha₁ : a₁ = 3 * k₁) (ha₂ : a₂ = 3 * k₂ + 1) (ha₃ : a₃ = 3 * k₃ + 2) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) 3 =
      AddSubmonoid.closure ({a₁ / 3, a₂, a₃, (a₂ + a₃) / 3} : Set ℕ) :=
  split_triple_dvd_one (by decide) ⟨k₁, ha₁⟩ (cor_rosales_three_one_two ha₂ ha₃).symm

/-- Table 1, row 8 (`p = 3`, `(t₁, t₂, t₃) = (0, 2, 2)`):
`⟨a₁, a₂, a₃⟩ / 3 = ⟨a₁ / 3, a₂, a₃, (2 * a₂ + a₃) / 3, (a₂ + 2 * a₃) / 3⟩`. -/
theorem table1_p3_022 {a₁ a₂ a₃ k₁ k₂ k₃ : ℕ}
    (ha₁ : a₁ = 3 * k₁) (ha₂ : a₂ = 3 * k₂ + 2) (ha₃ : a₃ = 3 * k₃ + 2) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) 3 =
      AddSubmonoid.closure ({a₁ / 3, a₂, a₃, (2 * a₂ + a₃) / 3, (a₂ + 2 * a₃) / 3} : Set ℕ) := by
  have h := split_triple_dvd_one (by decide) ⟨k₁, ha₁⟩ (cor_rosales_three_two_two ha₂ ha₃).symm
  have hcomm : (2 * a₃ + a₂) / 3 = (a₂ + 2 * a₃) / 3 := by congr 1; ring
  rwa [hcomm] at h

/-- Shared solver for rows 9 and 12 of Table 1 (`(t₁, t₂, t₃) = (1, 1, 1)` and `(2, 2, 2)`). -/
private lemma table1_p3_uniform {a₁ a₂ a₃ k₁ k₂ k₃ t : ℕ}
    (ha₁ : a₁ = 3 * k₁ + t) (ha₂ : a₂ = 3 * k₂ + t) (ha₃ : a₃ = 3 * k₃ + t)
    (ht : t = 1 ∨ t = 2) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) 3 =
      AddSubmonoid.closure
        ({a₁, a₂, a₃, (2 * a₁ + a₂) / 3, (2 * a₁ + a₃) / 3, (2 * a₂ + a₁) / 3,
          (2 * a₂ + a₃) / 3, (2 * a₃ + a₁) / 3, (2 * a₃ + a₂) / 3,
          (a₁ + a₂ + a₃) / 3} : Set ℕ) := by
  refine closure_quotientGeneratorSet_three_eq (by decide) ha₁ ha₂ ha₃
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by simp) (by simp) (by simp) ?_ ?_
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨2, 1, 0, by omega, by omega, by omega,
        by omega, by omega, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨2, 0, 1, by omega, by omega, by omega,
        by omega, by omega, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨1, 2, 0, by omega, by omega, by omega,
        by omega, by omega, by congr 1; ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨0, 2, 1, by omega, by omega, by omega,
        by omega, by omega, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨1, 0, 2, by omega, by omega, by omega,
        by omega, by omega, by congr 1; ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨0, 1, 2, by omega, by omega, by omega,
        by omega, by omega, by congr 1; ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨1, 1, 1, by omega, by omega, by omega,
        by omega, by omega, by simp⟩))
  · intro x₁ x₂ x₃ hx₁ hx₂ hx₃ hdvd hne
    have hcases : (x₁, x₂, x₃) ∈
        ({(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 1, 1),
          (1, 2, 0), (2, 0, 1), (2, 1, 0), (2, 2, 2)} : Finset (ℕ × ℕ × ℕ)) := by
      rcases ht with rfl | rfl <;>
      · interval_cases x₁ <;> interval_cases x₂ <;> interval_cases x₃ <;> try omega
        all_goals decide
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hcases
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [zero_mul, one_mul, zero_add]
      have hcomm : (a₂ + 2 * a₃) / 3 = (2 * a₃ + a₂) / 3 := by congr 1; ring
      rw [hcomm]; exact subset_closure_tauto
    · simp only [zero_mul, one_mul, zero_add]
      exact subset_closure_tauto
    · simp only [zero_mul, one_mul, add_zero]
      have hcomm : (a₁ + 2 * a₃) / 3 = (2 * a₃ + a₁) / 3 := by congr 1; ring
      rw [hcomm]; exact subset_closure_tauto
    · simp only [one_mul]
      exact subset_closure_tauto
    · simp only [zero_mul, one_mul, add_zero]
      have hcomm : (a₁ + 2 * a₂) / 3 = (2 * a₂ + a₁) / 3 := by congr 1; ring
      rw [hcomm]; exact subset_closure_tauto
    · simp only [zero_mul, one_mul, add_zero]
      exact subset_closure_tauto
    · simp only [zero_mul, one_mul, add_zero]
      exact subset_closure_tauto
    · have hdbl : (2 * a₁ + 2 * a₂ + 2 * a₃) / 3 = 2 * ((a₁ + a₂ + a₃) / 3) := by omega
      rw [hdbl, ← smul_eq_mul]
      exact AddSubmonoid.nsmul_mem _ subset_closure_tauto 2

/-- Table 1, row 9 (`p = 3`, `(t₁, t₂, t₃) = (1, 1, 1)`):
`⟨a₁, a₂, a₃⟩ / 3` generated by `{a₁, a₂, a₃, (2aᵢ + aⱼ)/3 (i ≠ j), (a₁ + a₂ + a₃)/3}`. -/
theorem table1_p3_111 {a₁ a₂ a₃ k₁ k₂ k₃ : ℕ}
    (ha₁ : a₁ = 3 * k₁ + 1) (ha₂ : a₂ = 3 * k₂ + 1) (ha₃ : a₃ = 3 * k₃ + 1) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) 3 =
      AddSubmonoid.closure
        ({a₁, a₂, a₃, (2 * a₁ + a₂) / 3, (2 * a₁ + a₃) / 3, (2 * a₂ + a₁) / 3,
          (2 * a₂ + a₃) / 3, (2 * a₃ + a₁) / 3, (2 * a₃ + a₂) / 3,
          (a₁ + a₂ + a₃) / 3} : Set ℕ) :=
  table1_p3_uniform ha₁ ha₂ ha₃ (Or.inl rfl)

/-- Table 1, row 10 (`p = 3`, `(t₁, t₂, t₃) = (1, 1, 2)`):
`⟨a₁, a₂, a₃⟩ / 3 = ⟨a₁, a₂, a₃, (a₁ + a₃) / 3, (a₂ + a₃) / 3, (2 * a₁ + a₂) / 3,
(2 * a₂ + a₁) / 3⟩`. -/
theorem table1_p3_112 {a₁ a₂ a₃ k₁ k₂ k₃ : ℕ}
    (ha₁ : a₁ = 3 * k₁ + 1) (ha₂ : a₂ = 3 * k₂ + 1) (ha₃ : a₃ = 3 * k₃ + 2) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) 3 =
      AddSubmonoid.closure
        ({a₁, a₂, a₃, (a₁ + a₃) / 3, (a₂ + a₃) / 3,
          (2 * a₁ + a₂) / 3, (2 * a₂ + a₁) / 3} : Set ℕ) := by
  refine closure_quotientGeneratorSet_three_eq (by decide) ha₁ ha₂ ha₃
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by simp) (by simp) (by simp) ?_ ?_
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨1, 0, 1, by omega, by omega, by omega,
        by omega, by omega, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨0, 1, 1, by omega, by omega, by omega,
        by omega, by omega, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨2, 1, 0, by omega, by omega, by omega,
        by omega, by omega, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨1, 2, 0, by omega, by omega, by omega,
        by omega, by omega, by congr 1; ring⟩))
  · intro x₁ x₂ x₃ hx₁ hx₂ hx₃ hdvd hne
    interval_cases x₁ <;> interval_cases x₂ <;> interval_cases x₃ <;> try omega
    · simp only [zero_mul, one_mul, zero_add]
      exact subset_closure_tauto
    · simp only [zero_mul, zero_add]
      have hdbl : (2 * a₂ + 2 * a₃) / 3 = 2 * ((a₂ + a₃) / 3) := by omega
      rw [hdbl, ← smul_eq_mul]
      exact AddSubmonoid.nsmul_mem _ subset_closure_tauto 2
    · simp only [zero_mul, one_mul, add_zero]
      exact subset_closure_tauto
    · simp only [one_mul]
      have hsum : (a₁ + a₂ + 2 * a₃) / 3 = (a₁ + a₃) / 3 + (a₂ + a₃) / 3 := by omega
      rw [hsum]
      exact (AddSubmonoid.closure _).add_mem subset_closure_tauto subset_closure_tauto
    · simp only [zero_mul, one_mul, add_zero]
      have hcomm : (a₁ + 2 * a₂) / 3 = (2 * a₂ + a₁) / 3 := by congr 1; ring
      rw [hcomm]; exact subset_closure_tauto
    · simp only [zero_mul, add_zero]
      have hdbl : (2 * a₁ + 2 * a₃) / 3 = 2 * ((a₁ + a₃) / 3) := by omega
      rw [hdbl, ← smul_eq_mul]
      exact AddSubmonoid.nsmul_mem _ subset_closure_tauto 2
    · simp only [zero_mul, one_mul, add_zero]
      exact subset_closure_tauto
    · simp only [one_mul]
      have hsum : (2 * a₁ + 2 * a₂ + a₃) / 3 = (2 * a₁ + a₂) / 3 + (a₂ + a₃) / 3 := by omega
      rw [hsum]
      exact (AddSubmonoid.closure _).add_mem subset_closure_tauto subset_closure_tauto

/-- Table 1, row 11 (`p = 3`, `(t₁, t₂, t₃) = (1, 2, 2)`):
`⟨a₁, a₂, a₃⟩ / 3 = ⟨a₁, a₂, a₃, (a₁ + a₂) / 3, (a₁ + a₃) / 3, (2 * a₂ + a₃) / 3,
(2 * a₃ + a₂) / 3⟩`. -/
theorem table1_p3_122 {a₁ a₂ a₃ k₁ k₂ k₃ : ℕ}
    (ha₁ : a₁ = 3 * k₁ + 1) (ha₂ : a₂ = 3 * k₂ + 2) (ha₃ : a₃ = 3 * k₃ + 2) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) 3 =
      AddSubmonoid.closure
        ({a₁, a₂, a₃, (a₁ + a₂) / 3, (a₁ + a₃) / 3,
          (2 * a₂ + a₃) / 3, (2 * a₃ + a₂) / 3} : Set ℕ) := by
  refine closure_quotientGeneratorSet_three_eq (by decide) ha₁ ha₂ ha₃
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by simp) (by simp) (by simp) ?_ ?_
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨1, 1, 0, by omega, by omega, by omega,
        by omega, by omega, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨1, 0, 1, by omega, by omega, by omega,
        by omega, by omega, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨0, 2, 1, by omega, by omega, by omega,
        by omega, by omega, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨0, 1, 2, by omega, by omega, by omega,
        by omega, by omega, by congr 1; ring⟩))
  · intro x₁ x₂ x₃ hx₁ hx₂ hx₃ hdvd hne
    interval_cases x₁ <;> interval_cases x₂ <;> interval_cases x₃ <;> try omega
    · simp only [zero_mul, one_mul, zero_add]
      have hcomm : (a₂ + 2 * a₃) / 3 = (2 * a₃ + a₂) / 3 := by congr 1; ring
      rw [hcomm]; exact subset_closure_tauto
    · simp only [zero_mul, one_mul, zero_add]
      exact subset_closure_tauto
    · simp only [zero_mul, one_mul, add_zero]
      exact subset_closure_tauto
    · simp only [zero_mul, one_mul, add_zero]
      exact subset_closure_tauto
    · simp only [one_mul]
      have hsum : (a₁ + 2 * a₂ + 2 * a₃) / 3 = (a₁ + a₂) / 3 + (2 * a₃ + a₂) / 3 := by omega
      rw [hsum]
      exact (AddSubmonoid.closure _).add_mem subset_closure_tauto subset_closure_tauto
    · simp only [zero_mul, add_zero]
      have hdbl : (2 * a₁ + 2 * a₃) / 3 = 2 * ((a₁ + a₃) / 3) := by omega
      rw [hdbl, ← smul_eq_mul]
      exact AddSubmonoid.nsmul_mem _ subset_closure_tauto 2
    · simp only [one_mul]
      have hsum : (2 * a₁ + a₂ + a₃) / 3 = (a₁ + a₂) / 3 + (a₁ + a₃) / 3 := by omega
      rw [hsum]
      exact (AddSubmonoid.closure _).add_mem subset_closure_tauto subset_closure_tauto
    · simp only [zero_mul, add_zero]
      have hdbl : (2 * a₁ + 2 * a₂) / 3 = 2 * ((a₁ + a₂) / 3) := by omega
      rw [hdbl, ← smul_eq_mul]
      exact AddSubmonoid.nsmul_mem _ subset_closure_tauto 2

/-- Table 1, row 12 (`p = 3`, `(t₁, t₂, t₃) = (2, 2, 2)`):
`⟨a₁, a₂, a₃⟩ / 3` generated by `{a₁, a₂, a₃, (2aᵢ + aⱼ)/3 (i ≠ j), (a₁ + a₂ + a₃)/3}`. -/
theorem table1_p3_222 {a₁ a₂ a₃ k₁ k₂ k₃ : ℕ}
    (ha₁ : a₁ = 3 * k₁ + 2) (ha₂ : a₂ = 3 * k₂ + 2) (ha₃ : a₃ = 3 * k₃ + 2) :
    quotientBy (AddSubmonoid.closure ({a₁, a₂, a₃} : Set ℕ)) 3 =
      AddSubmonoid.closure
        ({a₁, a₂, a₃, (2 * a₁ + a₂) / 3, (2 * a₁ + a₃) / 3, (2 * a₂ + a₁) / 3,
          (2 * a₂ + a₃) / 3, (2 * a₃ + a₁) / 3, (2 * a₃ + a₂) / 3,
          (a₁ + a₂ + a₃) / 3} : Set ℕ) :=
  table1_p3_uniform ha₁ ha₂ ha₃ (Or.inr rfl)

end Papers.arxiv_2312_10889
