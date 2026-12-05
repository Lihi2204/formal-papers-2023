module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoichi Kamada, "On the construction of a family of sets of positive integers closed under taking
subsets", arXiv:2306.10895v2, https://arxiv.org/abs/2306.10895. Original paper copyright (c) 2023
Shoichi Kamada, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2306_10895.LinearEquations
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Single

/-!
# Norm $k$ Mappings, Family $\mathcal{A}_k$, and Fixed Points of $\mathcal{F}_k$

This module formalizes the norm-$k$ operator $\mathcal{J}^{(k)}$, the forbidden-structure family
$\mathcal{A}_k$, its Cantor-space homeomorphism, and fixed-point bounds for $\mathcal{F}_k$ from
Subsection 5.3 (`\label{subsec:norm_k}`, Eq. `(5.2)`–`(5.3)`) and Subsection 5.1
(`prop:fixed_point`, Eq. `(5.1)`) of Shoichi Kamada, *On the construction of a family of sets of
positive integers closed under taking subsets* (`arXiv:2306.10895v2`).

## Main declarations

- `Papers.arxiv_2306_10895.normKOp`, `Papers.arxiv_2306_10895.normKOp_def`,
  `Papers.arxiv_2306_10895.mem_normKOp_iff`, `Papers.arxiv_2306_10895.normKOp_empty`,
  `Papers.arxiv_2306_10895.normKOp_mono`,
  `Papers.arxiv_2306_10895.normKOp_finite_of_finite`,
  `Papers.arxiv_2306_10895.coInfiniteOnFinset_normKOp`,
  `Papers.arxiv_2306_10895.mem_normKOp_iff_of_notMem`,
  `Papers.arxiv_2306_10895.two_mul_mem_normKOp`: the norm-$k$ operator $\mathcal{J}^{(k)}$,
  its bridge characterization outside `A`, and `2 * a ∈ normKOp k A` for `k ≥ 7`.
- `Papers.arxiv_2306_10895.normKFamily`, `Papers.arxiv_2306_10895.normKFamily_def`,
  `Papers.arxiv_2306_10895.normKFamily_eq_disjoint_plusOp`,
  `Papers.arxiv_2306_10895.mem_normKFamily_iff`,
  `Papers.arxiv_2306_10895.normKFamily_antitone`,
  `Papers.arxiv_2306_10895.isLowerSet_normKFamily`,
  `Papers.arxiv_2306_10895.perfect_normKFamily`,
  `Papers.arxiv_2306_10895.normKHomeomorph`,
  `Papers.arxiv_2306_10895.normKHomeomorph_def`,
  `Papers.arxiv_2306_10895.normKHomeomorph_apply`,
  `Papers.arxiv_2306_10895.normKHomeomorph_symm_apply`,
  `Papers.arxiv_2306_10895.isCantorSpace_normKFamily`: forbidden-structure family
  $\mathcal{A}_k = \{A \subseteq \mathbb{N}_+ \mid A \cap \mathcal{J}^{(k)+}(A) = \emptyset\}$
  and Cantor-space homeomorphism `(ℕ+ → Fin 2) ≃ₜ normKFamily k`.
- `Papers.arxiv_2306_10895.fixedPoint_finite_and_lt_two_mul`,
  `Papers.arxiv_2306_10895.greedyF_normKOp_two_mul_last_ge`,
  `Papers.arxiv_2306_10895.greedyF_normKOp_singleton`: finiteness and `< 2 * a₁` bound for fixed
  points of $\mathcal{F}_k$ ($k \ge 7$), `2 * a₁ + 1 ≤ max (ℱ_k(S))`, and singleton invariance
  $\mathcal{F}_k(\{a_1\}) = \{a_1\}$.

## Source correspondence

- `Construction2025.tex`:
  - Subsection `5.3` (`\label{subsec:norm_k}`, lines 809–860), Eq. `(5.2)`–`(5.3)`:
    `Papers.arxiv_2306_10895.normKOp`, `Papers.arxiv_2306_10895.normKFamily`,
    `Papers.arxiv_2306_10895.normKFamily_eq_disjoint_plusOp`,
    `Papers.arxiv_2306_10895.normKFamily_antitone`,
    `Papers.arxiv_2306_10895.normKHomeomorph`,
    `Papers.arxiv_2306_10895.isCantorSpace_normKFamily`.
  - Subsection `5.1`, Proposition (`\label{prop:fixed_point}`, lines 746–755) and Eq. `(5.1)`
    (`\label{eq:two_el_ex}`, lines 767–769):
    `Papers.arxiv_2306_10895.fixedPoint_finite_and_lt_two_mul`,
    `Papers.arxiv_2306_10895.greedyF_normKOp_two_mul_last_ge`,
    `Papers.arxiv_2306_10895.greedyF_normKOp_singleton`.

## Formalization notes

- In `arXiv:2306.10895v2` (`Construction2025.tex`), Proposition `\label{prop:fixed_point}` moved to
  Subsection `5.1` (lines 746–755) and Eq. `(5.1)` (`\label{eq:two_el_ex}`, lines 767–769) changed
  to `b ≥ 2a₁ + 1`, proved for `normKOp k` with `k ≥ 7` in
  `Papers.arxiv_2306_10895.fixedPoint_finite_and_lt_two_mul` and
  `Papers.arxiv_2306_10895.greedyF_normKOp_two_mul_last_ge`.
- Eq. `(5.3)` (`\label{eq:norm_k_J_condition}`, line 852) uses `𝒥^{(k)+}` (`plusOp (normKOp k)`),
  matching `forbFamily (normKOp k)` via
  `Papers.arxiv_2306_10895.normKFamily_eq_disjoint_plusOp`. In Eq. `(5.2)`
  (`\label{eq:cont_ext1}`, line 827), `w_{a,i} ≠ 0` is formalized as `w ≠ 0` for
  `((y_b)_{b ∈ A}, w) ∈ ℤ^A × ℤ` (with finite support `y : ℕ+ →₀ ℤ`).
-/

@[expose] public section

namespace Papers.arxiv_2306_10895

open Filter PaperLib Set Topology

private theorem finite_Iic_pnat (n : ℕ+) : (Set.Iic n).Finite :=
  (Set.finite_Iic (n : ℕ)).preimage PNat.coe_injective.injOn

/-! ### 1. The Norm-$k$ Operator `normKOp` -/

/-- The norm-$k$ forbidden-extension operator $\mathcal{J}^{(k)}$ on `Set ℕ+`
(`Construction2025.tex`, Eq. `(5.2)`). -/
def normKOp (k : ℕ) (A : Set ℕ+) : Set ℕ+ :=
  {a : ℕ+ | ∃ (y : ℕ+ →₀ ℤ) (w : ℤ), (y.support : Set ℕ+) ⊆ A ∧
    (∑ b ∈ y.support, (y b) ^ 2) + w ^ 2 < (k : ℤ) ∧
    (∑ b ∈ y.support, y b * (b : ℤ)) + w * (a : ℤ) = 0 ∧ w ≠ 0}

/-- Definitional equality for `Papers.arxiv_2306_10895.normKOp`. -/
theorem normKOp_def (k : ℕ) (A : Set ℕ+) :
    normKOp k A = {a : ℕ+ | ∃ (y : ℕ+ →₀ ℤ) (w : ℤ), (y.support : Set ℕ+) ⊆ A ∧
      (∑ b ∈ y.support, (y b) ^ 2) + w ^ 2 < (k : ℤ) ∧
      (∑ b ∈ y.support, y b * (b : ℤ)) + w * (a : ℤ) = 0 ∧ w ≠ 0} := rfl

/-- Membership characterization for `Papers.arxiv_2306_10895.normKOp`. -/
theorem mem_normKOp_iff {k : ℕ} {A : Set ℕ+} {a : ℕ+} :
    a ∈ normKOp k A ↔ ∃ (y : ℕ+ →₀ ℤ) (w : ℤ),
      (y.support : Set ℕ+) ⊆ A ∧
      (∑ b ∈ y.support, (y b) ^ 2) + w ^ 2 < (k : ℤ) ∧
      (∑ b ∈ y.support, y b * (b : ℤ)) + w * (a : ℤ) = 0 ∧
      w ≠ 0 :=
  Iff.rfl

@[simp]
theorem normKOp_empty (k : ℕ) : normKOp k ∅ = ∅ := by
  ext a
  simp only [mem_normKOp_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro y w hsupp _ hsum hw
  have hy0 : y.support = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hsupp)
  rw [hy0, Finset.sum_empty, zero_add] at hsum
  exact mul_ne_zero hw (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt a.2)) hsum

/-- Monotonicity of `Papers.arxiv_2306_10895.normKOp k`. -/
theorem normKOp_mono (k : ℕ) : Monotone (normKOp k) := by
  intro A B hAB a ha
  rw [mem_normKOp_iff] at ha ⊢
  obtain ⟨y, w, hsupp, hnorm, hsum, hw⟩ := ha
  exact ⟨y, w, hsupp.trans hAB, hnorm, hsum, hw⟩

/-- Finiteness of `normKOp k A` whenever `A` is finite. -/
theorem normKOp_finite_of_finite (k : ℕ) {A : Set ℕ+} (hA : A.Finite) : (normKOp k A).Finite := by
  let S : Finset ℕ+ := hA.toFinset
  let N : ℕ+ := ⟨∑ b ∈ S, k * (b : ℕ) + 1, Nat.succ_pos _⟩
  refine (finite_Iic_pnat N).subset fun a ha ↦ ?_
  rw [mem_normKOp_iff] at ha
  obtain ⟨y, w, hsupp, hnorm, hsum, hw⟩ := ha
  have hTS : y.support ⊆ S := fun b hb ↦ hA.mem_toFinset.mpr (hsupp (Finset.mem_coe.mpr hb))
  have hw_eq : w * (a : ℤ) = - ∑ b ∈ y.support, y b * (b : ℤ) :=
    eq_neg_of_add_eq_zero_right hsum
  have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg (a : ℕ)
  have h1 : 1 ≤ |w| := Int.one_le_abs hw
  have hnorm_y : (∑ b ∈ y.support, (y b) ^ 2) < (k : ℤ) :=
    lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg w)) hnorm
  have htot : (a : ℤ) ≤ ∑ b ∈ S, (k : ℤ) * (b : ℤ) := calc
    (a : ℤ) ≤ |w| * (a : ℤ) := by nlinarith
    _ = |w * (a : ℤ)| := by rw [abs_mul, abs_of_nonneg ha0]
    _ = |∑ b ∈ y.support, y b * (b : ℤ)| := by rw [hw_eq, abs_neg]
    _ ≤ ∑ b ∈ y.support, |y b| * (b : ℤ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun b _ ↦ ?_)
      rw [abs_mul, show |(b : ℤ)| = (b : ℤ) from abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ b ∈ y.support, (k : ℤ) * (b : ℤ) := Finset.sum_le_sum fun b hb ↦ by
      have hsq : (y b) ^ 2 ≤ ∑ c ∈ y.support, (y c) ^ 2 :=
        Finset.single_le_sum (fun c _ ↦ sq_nonneg (y c)) hb
      have habs_sq : |y b| ≤ (y b) ^ 2 := by rcases abs_choice (y b) with h | h <;> nlinarith
      exact mul_le_mul_of_nonneg_right ((habs_sq.trans_lt (hsq.trans_lt hnorm_y)).le)
        (Nat.cast_nonneg _)
    _ ≤ ∑ b ∈ S, (k : ℤ) * (b : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hTS fun b _ _ ↦ by positivity
  have hnat : (a : ℕ) ≤ ∑ b ∈ S, k * (b : ℕ) := by exact_mod_cast htot
  exact hnat.trans (Nat.le_succ _)

/-- Co-infiniteness of `normKOp k` on every finite subset of `ℕ+`. -/
theorem coInfiniteOnFinset_normKOp (k : ℕ) : CoInfiniteOnFinset (normKOp k) :=
  fun S ↦ (normKOp_finite_of_finite k S.finite_toSet).infinite_compl

/-- Bridge characterization of `a ∈ normKOp k A` for `a ∉ A` as a single relation `z` supported on
`insert a A` with `z a ≠ 0`. -/
theorem mem_normKOp_iff_of_notMem {k : ℕ} {A : Set ℕ+} {a : ℕ+} (ha : a ∉ A) :
    a ∈ normKOp k A ↔ ∃ z : ℕ+ →₀ ℤ, (z.support : Set ℕ+) ⊆ insert a A ∧
      (∑ b ∈ z.support, (z b) ^ 2) < (k : ℤ) ∧
      (∑ b ∈ z.support, z b * (b : ℤ)) = 0 ∧ z a ≠ 0 := by
  rw [mem_normKOp_iff]
  constructor
  · rintro ⟨y, w, hsupp, hnorm, hsum, hw⟩
    let z : ℕ+ →₀ ℤ := y + Finsupp.single a w
    have ha_not_y : a ∉ y.support := fun h ↦ ha (hsupp (Finset.mem_coe.mpr h))
    have hya : y a = 0 := Finsupp.notMem_support_iff.mp ha_not_y
    have hz_supp_eq : z.support = insert a y.support := by
      ext b
      simp only [z, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
        Finset.mem_insert]
      by_cases hba : a = b
      · subst hba; simp [hya, hw]
      · simp [hba, Ne.symm hba]
    have hza : z a = w := by simp [z, hya]
    have hzb : ∀ b ∈ y.support, z b = y b := fun b hb ↦ by
      have hne : a ≠ b := fun h ↦ ha_not_y (h ▸ hb)
      simp [z, hne]
    refine ⟨z, ?_, ?_, ?_, hza ▸ hw⟩
    · intro b hb
      rw [Finset.mem_coe, hz_supp_eq, Finset.mem_insert] at hb
      rcases hb with rfl | hby
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hsupp (Finset.mem_coe.mpr hby))
    · rw [hz_supp_eq, Finset.sum_insert ha_not_y, hza,
        Finset.sum_congr rfl fun b hb ↦ by rw [hzb b hb]]
      linarith
    · rw [hz_supp_eq, Finset.sum_insert ha_not_y, hza,
        Finset.sum_congr rfl fun b hb ↦ by rw [hzb b hb]]
      linarith
  · rintro ⟨z, hsupp, hnorm, hsum, hza⟩
    let y : ℕ+ →₀ ℤ := z - Finsupp.single a (z a)
    have ha_not_y : a ∉ y.support := by simp [y]
    have hy_supp_eq : y.support = z.support.erase a := by
      ext b
      simp only [y, Finsupp.mem_support_iff, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply,
        Finset.mem_erase]
      by_cases hba : a = b
      · subst hba; simp
      · simp [Ne.symm hba, hba]
    have hz_supp_eq : z.support = insert a y.support := by
      rw [hy_supp_eq, Finset.insert_erase (Finsupp.mem_support_iff.mpr hza)]
    have hyb : ∀ b ∈ y.support, z b = y b := fun b hb ↦ by
      have hne : a ≠ b := fun h ↦ ha_not_y (h ▸ hb)
      simp [y, hne]
    refine ⟨y, z a, ?_, ?_, ?_, hza⟩
    · intro b hb
      rw [Finset.mem_coe, hy_supp_eq, Finset.mem_erase] at hb
      exact (Set.mem_insert_iff.mp (hsupp (Finset.mem_coe.mpr hb.2))).resolve_left hb.1
    · rw [hz_supp_eq, Finset.sum_insert ha_not_y,
        Finset.sum_congr rfl fun b hb ↦ by rw [hyb b hb]] at hnorm
      linarith
    · rw [hz_supp_eq, Finset.sum_insert ha_not_y,
        Finset.sum_congr rfl fun b hb ↦ by rw [hyb b hb]] at hsum
      linarith

/-- For `k ≥ 7`, `a ∈ A` implies `2 * a ∈ normKOp k A`. -/
theorem two_mul_mem_normKOp {k : ℕ} (hk : 7 ≤ k) {a : ℕ+} {A : Set ℕ+} (ha : a ∈ A) :
    2 * a ∈ normKOp k A := by
  rw [mem_normKOp_iff]
  have hsupp : (Finsupp.single a (2 : ℤ)).support = {a} :=
    Finsupp.support_single a (by norm_num)
  refine ⟨Finsupp.single a 2, -1, ?_, ?_, ?_, by norm_num⟩
  · intro b hb
    rw [Finset.mem_coe, hsupp, Finset.mem_singleton] at hb
    exact hb ▸ ha
  · rw [hsupp, Finset.sum_singleton, Finsupp.single_eq_same]
    have hk' : (7 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    linarith
  · rw [hsupp, Finset.sum_singleton, Finsupp.single_eq_same]
    push_cast; ring

/-! ### 2. The Norm-$k$ Family `normKFamily` and Homeomorphism -/

/-- The family $\mathcal{A}_k$ of subsets of `ℕ+` having norm at least $k$. -/
def normKFamily (k : ℕ) : Set (Set ℕ+) :=
  forbFamily (normKOp k)

/-- Definitional equality for `Papers.arxiv_2306_10895.normKFamily`. -/
theorem normKFamily_def (k : ℕ) : normKFamily k = forbFamily (normKOp k) :=
  rfl

/-- Eq. `(5.3)`: `normKFamily k` equals
`{A : Set ℕ+ | A ∩ plusOp (normKOp k) A = ∅}`. -/
theorem normKFamily_eq_disjoint_plusOp (k : ℕ) :
    normKFamily k = {A : Set ℕ+ | A ∩ plusOp (normKOp k) A = ∅} := by
  ext A
  exact (disjoint_plusOp_iff_mem_forbFamily (normKOp_empty k) (normKOp_mono k)).symm

/-- Characterization of `normKFamily k`: `A` has no nonzero integer linear relation supported in
`A` of squared Euclidean norm strictly less than `k`. -/
theorem mem_normKFamily_iff {k : ℕ} {A : Set ℕ+} :
    A ∈ normKFamily k ↔
      ¬ ∃ y : ℕ+ →₀ ℤ, y ≠ 0 ∧ (y.support : Set ℕ+) ⊆ A ∧
        (∑ b ∈ y.support, (y b) ^ 2) < (k : ℤ) ∧
        (∑ b ∈ y.support, y b * (b : ℤ)) = 0 := by
  rw [normKFamily_def, mem_forbFamily_iff]
  constructor
  · rintro hA ⟨z, hz0, hsupp, hnorm, hsum⟩
    have hne : z.support.Nonempty := Finsupp.support_nonempty_iff.mpr hz0
    let x : ℕ+ := z.support.max' hne
    have hx_supp : x ∈ z.support := Finset.max'_mem z.support hne
    have hxA : x ∈ A := hsupp (Finset.mem_coe.mpr hx_supp)
    have hx_not : x ∉ A ∩ Set.Iio x := fun h ↦ (lt_irrefl x) h.2
    refine hA x hxA ((mem_normKOp_iff_of_notMem hx_not).mpr ⟨z, fun b hb ↦ ?_,
      hnorm, hsum, Finsupp.mem_support_iff.mp hx_supp⟩)
    rcases (Finset.le_max' z.support b (Finset.mem_coe.mp hb)).eq_or_lt with heq | hblt
    · exact heq ▸ Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨hsupp hb, hblt⟩
  · intro hno x hxA hx_op
    have hx_not : x ∉ A ∩ Set.Iio x := fun h ↦ (lt_irrefl x) h.2
    obtain ⟨z, hsupp, hnorm, hsum, hzx⟩ := (mem_normKOp_iff_of_notMem hx_not).mp hx_op
    exact hno ⟨z, fun h0 ↦ hzx (by simp [h0]),
      hsupp.trans (Set.insert_subset_iff.mpr ⟨hxA, Set.inter_subset_left⟩), hnorm, hsum⟩

/-- `normKFamily k` is antitone in `k` ($\mathcal{A}_k \supseteq \mathcal{A}_{k+1}$). -/
theorem normKFamily_antitone : Antitone normKFamily := by
  intro k₁ k₂ hk A hA
  rw [mem_normKFamily_iff] at hA ⊢
  rintro ⟨y, hy0, hsupp, hnorm, hsum⟩
  exact hA ⟨y, hy0, hsupp, hnorm.trans_le (by exact_mod_cast hk), hsum⟩

/-- `normKFamily k` satisfies Condition (I) (is a lower set, closed under taking subsets). -/
theorem isLowerSet_normKFamily (k : ℕ) : IsLowerSet (normKFamily k) :=
  normKFamily_def k ▸ isLowerSet_forbFamily (normKOp_mono k)

/-- `normKFamily k` is a perfect subset of `(Set ℕ+, ρ)`. -/
theorem perfect_normKFamily (k : ℕ) : Perfect (normKFamily k) :=
  normKFamily_def k ▸ perfect_forbFamily (normKOp_mono k) (coInfiniteOnFinset_normKOp k)

/-- Homeomorphism `(ℕ+ → Fin 2) ≃ₜ normKFamily k` for `normKOp k`. -/
noncomputable def normKHomeomorph (k : ℕ) : (ℕ+ → Fin 2) ≃ₜ normKFamily k :=
  forbFamilyHomeomorph (normKOp_empty k) (normKOp_mono k) (coInfiniteOnFinset_normKOp k)

/-- Definitional equality for `Papers.arxiv_2306_10895.normKHomeomorph`. -/
theorem normKHomeomorph_def (k : ℕ) :
    normKHomeomorph k =
      forbFamilyHomeomorph (normKOp_empty k) (normKOp_mono k) (coInfiniteOnFinset_normKOp k) :=
  rfl

@[simp]
theorem normKHomeomorph_apply (k : ℕ) (σ : ℕ+ → Fin 2) :
    (normKHomeomorph k σ : Set ℕ+) = greedyF (normKOp k) σ :=
  forbFamilyHomeomorph_apply _ _ _ σ

@[simp]
theorem normKHomeomorph_symm_apply (k : ℕ) (A : normKFamily k) :
    (normKHomeomorph k).symm A = greedyG (normKOp k) A.1 :=
  forbFamilyHomeomorph_symm_apply _ _ _ A

/-- `normKFamily k` is a Cantor space. -/
theorem isCantorSpace_normKFamily (k : ℕ) : IsCantorSpace (normKFamily k) :=
  normKFamily_def k ▸
    isCantorSpace_forbFamily (normKOp_empty k) (normKOp_mono k) (coInfiniteOnFinset_normKOp k)

/-! ### 3. Fixed Points of $\mathcal{F}_k$ and Eq. `(5.1)` -/

/-- For `k ≥ 7`, every nonempty fixed point `A ∈ normKFamily k` of `greedyF (normKOp k)` with
minimum element `a₁` is finite and contained in `Set.Iio (2 * a₁)`. -/
theorem fixedPoint_finite_and_lt_two_mul {k : ℕ} (hk : 7 ≤ k) {A : Set ℕ+}
    (hAk : A ∈ normKFamily k) {a₁ : ℕ+} (ha₁ : IsLeast A a₁)
    (hfix : greedyF (normKOp k) (charEquiv A) = A) :
    A.Finite ∧ ∀ a ∈ A, a < 2 * a₁ :=
  fixedPoint_finite_and_lt_two_mul_of_two_mul (normKOp_mono k) (coInfiniteOnFinset_normKOp k)
    (fun ha ↦ two_mul_mem_normKOp hk ha) hAk ha₁ hfix

/-- Version 2 Eq. `(5.1)` for `normKOp k` (`k ≥ 7`): if `S` has
minimum `a₁` and maximum `2 * a₁`, then `greedyF (normKOp k) (charEquiv S)` has minimum `a₁`
and maximum `b ≥ 2 * a₁ + 1`. -/
theorem greedyF_normKOp_two_mul_last_ge {k : ℕ} (hk : 7 ≤ k) {S : Set ℕ+} {a₁ : ℕ+}
    (hmin : IsLeast S a₁) (hmax : IsGreatest S (2 * a₁)) :
    ∃ b : ℕ+, 2 * a₁ + 1 ≤ b ∧
      IsLeast (greedyF (normKOp k) (charEquiv S)) a₁ ∧
      IsGreatest (greedyF (normKOp k) (charEquiv S)) b :=
  greedyF_two_mul_last_ge (normKOp_empty k) (normKOp_mono k) (coInfiniteOnFinset_normKOp k)
    (fun ha ↦ two_mul_mem_normKOp hk ha) hmin hmax

private lemma greedyNext_eq_of_cover {k : ℕ} {A B : Finset ℕ+} {c : ℕ+}
    (hcov : ∀ x < c, x ∈ (A : Set ℕ+) ∪ normKOp k (A : Set ℕ+) ∪ (B : Set ℕ+))
    (hcA : c ∉ A) (hcB : c ∉ B) (hcJ : c ∉ normKOp k (A : Set ℕ+)) :
    greedyNext (normKOp k) A B = c := by
  apply le_antisymm
  · refine (isLeast_greedyNext (coInfiniteOnFinset_normKOp k) A B).2 ?_
    rintro ((h | h) | h)
    · exact hcA h
    · exact hcJ h
    · exact hcB h
  · by_contra! hlt
    exact greedyNext_notMem (coInfiniteOnFinset_normKOp k) A B (hcov _ hlt)

private lemma greedyPairs_prefix_empty (k : ℕ) {σ : ℕ+ → Fin 2} {a₁ : ℕ+}
    (hlt : ∀ n < a₁, σ n ≠ 1) :
    ∀ m < (a₁ : ℕ),
      greedyA (normKOp k) σ m = ∅ ∧
      (greedyB (normKOp k) σ m : Set ℕ+) = {x : ℕ+ | (x : ℕ) ≤ m} := by
  intro m hm
  induction m with
  | zero =>
    simp only [greedyA_zero, greedyB_zero, Finset.coe_empty, true_and]
    ext x; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_le]; exact x.2
  | succ m ih =>
    obtain ⟨ihA, ihB⟩ := ih (Nat.lt_of_succ_lt hm)
    have helem : greedyElem (normKOp k) σ m.succPNat = m.succPNat := by
      rw [greedyElem_def, Nat.natPred_succPNat]
      refine greedyNext_eq_of_cover (fun x hx ↦ Or.inr (by
        rw [ihB, Set.mem_ofPred_eq]; change (x : ℕ) < m + 1 at hx; omega)) ?_ ?_ ?_
      · rw [ihA]; exact Finset.notMem_empty _
      · rw [← Finset.mem_coe, ihB, Set.mem_ofPred_eq, Nat.succPNat_coe]; omega
      · rw [ihA, Finset.coe_empty, normKOp_empty]; exact id
    have hnot1 : σ m.succPNat ≠ 1 := hlt m.succPNat hm
    rw [greedyA_succ, greedyB_succ, helem, ite_eq_right hnot1, ite_eq_right hnot1, ihA,
      Finset.coe_insert, ihB]
    refine ⟨rfl, ?_⟩
    ext x; simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ le_rfl) Nat.le_succ_of_le, fun h ↦
      (Nat.lt_or_eq_of_le h).elim (fun h' ↦ Or.inr (Nat.lt_succ_iff.mp h'))
        (fun h' ↦ Or.inl (PNat.coe_injective h'))⟩

private lemma greedyElem_at_least_eq_self (k : ℕ) {σ : ℕ+ → Fin 2} {a₁ : ℕ+}
    (hlt : ∀ n < a₁, σ n ≠ 1) :
    greedyElem (normKOp k) σ a₁ = a₁ := by
  have h1 : 1 ≤ (a₁ : ℕ) := a₁.2
  have hpre := greedyPairs_prefix_empty k hlt a₁.natPred (by rw [PNat.natPred]; omega)
  rw [greedyElem_def]
  refine greedyNext_eq_of_cover (fun x hx ↦ Or.inr (by
    rw [hpre.2, Set.mem_ofPred_eq, PNat.natPred]; change (x : ℕ) < (a₁ : ℕ) at hx; omega)) ?_ ?_ ?_
  · rw [hpre.1]; exact Finset.notMem_empty _
  · rw [← Finset.mem_coe, hpre.2, Set.mem_ofPred_eq, PNat.natPred]; omega
  · rw [hpre.1, Finset.coe_empty, normKOp_empty]; exact id

/-- Every singleton `{a₁}` is a fixed point of $\mathcal{F}_k$ (`greedyF (normKOp k)`). -/
theorem greedyF_normKOp_singleton (k : ℕ) (a₁ : ℕ+) :
    greedyF (normKOp k) (charEquiv ({a₁} : Set ℕ+)) = {a₁} := by
  let σ := charEquiv ({a₁} : Set ℕ+)
  have hlt : ∀ n < a₁, σ n ≠ 1 := fun n hn h1 ↦
    (ne_of_lt hn) (Set.mem_singleton_iff.mp ((charEquiv_eq_one_iff ({a₁} : Set ℕ+) n).mp h1))
  have he1 : greedyElem (normKOp k) σ a₁ = a₁ := greedyElem_at_least_eq_self k hlt
  ext x
  rw [mem_greedyF_iff]
  simp only [charEquiv_eq_one_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hnx, hn1⟩; rw [← hnx, hn1]; exact he1
  · intro hx; exact ⟨a₁, he1.trans hx.symm, rfl⟩

end Papers.arxiv_2306_10895
