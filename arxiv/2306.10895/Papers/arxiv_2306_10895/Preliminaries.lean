module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoichi Kamada, "On the construction of a family of sets of positive integers closed under taking
subsets", arXiv:2306.10895v2, https://arxiv.org/abs/2306.10895. Original paper copyright (c) 2023
Shoichi Kamada, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Find
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Perfect

import Mathlib.Data.Nat.Count
import Mathlib.Topology.MetricSpace.Basic

/-!
# Preliminaries: Positive-Integer Subsets, Binary Sequences, and the Cantor Metric

This module formalizes the foundational spaces and metric topology of Section 1 (Condition (I))
and Section 2 of Shoichi Kamada, *On the construction of a family of sets of positive integers
closed under taking subsets* (`arXiv:2306.10895v2`).

## Main declarations

- `Papers.arxiv_2306_10895.charEquiv`, `Papers.arxiv_2306_10895.charEquiv_def`,
  `Papers.arxiv_2306_10895.charEquiv_apply`,
  `Papers.arxiv_2306_10895.mem_charEquiv_symm_iff`: canonical bijection
  `Set ℕ+ ≃ (ℕ+ → Fin 2)` identifying each subset of positive integers with its `{0, 1}`-valued
  characteristic sequence.
- `Papers.arxiv_2306_10895.toNatEquiv`, `Papers.arxiv_2306_10895.setToNatEquiv`: transport
  equivalences connecting `(ℕ+ → Fin 2)` and `Set ℕ+` with `0`-indexed binary sequences
  `ℕ → Fin 2`.
- `Papers.arxiv_2306_10895.firstDiffPos`, `Papers.arxiv_2306_10895.firstDiffPos_def`,
  `Papers.arxiv_2306_10895.firstDiffPos_spec`,
  `Papers.arxiv_2306_10895.isLeast_firstDiffPos_char`,
  `Papers.arxiv_2306_10895.firstDiffPos_natPred_eq_piNat_firstDiff`: smallest positive integer
  `N₀` where two distinct subsets `A, B ⊆ ℕ+` differ (on initial segments `A ∩ Set.Iic a` or
  pointwise).
- `Papers.arxiv_2306_10895.rho`, `Papers.arxiv_2306_10895.rho_def`,
  `Papers.arxiv_2306_10895.binRho`, `Papers.arxiv_2306_10895.binRho_def`,
  `Papers.arxiv_2306_10895.rho_eq_piNat_dist`, `Papers.arxiv_2306_10895.rho_eq_half_pow`: the
  ultrametric `ρ(A, B) = 2 ^ (-(N₀ : ℤ) + 1)` on `Set ℕ+` and `(ℕ+ → Fin 2)`.
- `Papers.arxiv_2306_10895.instMetricSpaceBinSeq`,
  `Papers.arxiv_2306_10895.instMetricSpaceSetPNat`,
  `Papers.arxiv_2306_10895.compactSpace_setPNat`,
  `Papers.arxiv_2306_10895.charEquivHomeomorph`,
  `Papers.arxiv_2306_10895.charEquivHomeomorph_apply`,
  `Papers.arxiv_2306_10895.charEquivHomeomorph_symm_apply`,
  `Papers.arxiv_2306_10895.isometry_charEquiv`: scoped metric and compact Hausdorff topological
  structures matching the product topology on `ℕ+ → Fin 2`.
- `Papers.arxiv_2306_10895.tendsto_iff_eventually_inter_Iic`,
  `Papers.arxiv_2306_10895.seq_tendsto_iff_eventually_eq`,
  `Papers.arxiv_2306_10895.perfect_iff_no_isolated`,
  `Papers.arxiv_2306_10895.perfect_univ_setPNat`: convergence and perfect-set characterizations
  in `(Set ℕ+, ρ)`.
- `Papers.arxiv_2306_10895.isLowerSet_setPNat_iff`: Condition (I) (closure of a family
  `𝒜 : Set (Set ℕ+)` under taking subsets) expressed via Mathlib's `IsLowerSet`.
- `Papers.arxiv_2306_10895.nthPos`, `Papers.arxiv_2306_10895.nthPos_def`,
  `Papers.arxiv_2306_10895.strictMono_nthPos`, `Papers.arxiv_2306_10895.nthPos_mem`,
  `Papers.arxiv_2306_10895.mem_iff_exists_nthPos`, `Papers.arxiv_2306_10895.le_nthPos`,
  `Papers.arxiv_2306_10895.nthPos_prefix_eq`: order-preserving `ℕ+`-indexed enumeration of
  infinite subsets of `ℕ+`.

## Source correspondence

- `Construction2025.tex`:
  - Section 1, Condition `(I)`: `IsLowerSet`,
    `Papers.arxiv_2306_10895.isLowerSet_setPNat_iff`.
  - Section 2 (Preliminaries): `Papers.arxiv_2306_10895.charEquiv`,
    `Papers.arxiv_2306_10895.firstDiffPos`, `Papers.arxiv_2306_10895.rho`,
    `Papers.arxiv_2306_10895.instMetricSpaceSetPNat`,
    `Papers.arxiv_2306_10895.charEquivHomeomorph`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_10895

open Filter Set Topology

/-! ### 1. Characteristic Equivalence and `ℕ`-Index Transport -/

/-- Canonical equivalence identifying each subset `A : Set ℕ+` with its characteristic function
`ℕ+ → Fin 2` (`1` on `A`, `0` off `A`). -/
noncomputable def charEquiv : Set ℕ+ ≃ (ℕ+ → Fin 2) where
  toFun A a := by classical exact if a ∈ A then 1 else 0
  invFun σ := {a : ℕ+ | σ a = 1}
  left_inv A := by
    ext a
    classical
    simp
  right_inv σ := by
    ext a
    classical
    simp only [Set.mem_ofPred_eq]
    have hv : (σ a).val = 0 ∨ (σ a).val = 1 := by omega
    rcases hv with hv | hv
    · have h0 : σ a = 0 := Fin.ext hv
      simp [h0]
    · have h1 : σ a = 1 := Fin.ext hv
      simp [h1]

/-- Definitional formula for `Papers.arxiv_2306_10895.charEquiv`. -/
theorem charEquiv_def (A : Set ℕ+) (a : ℕ+) :
    charEquiv A a = by classical exact if a ∈ A then 1 else 0 :=
  rfl

@[simp]
theorem charEquiv_apply (A : Set ℕ+) (a : ℕ+) [Decidable (a ∈ A)] :
    charEquiv A a = if a ∈ A then 1 else 0 := by
  classical
  simp only [charEquiv_def]
  split_ifs <;> simp_all

@[simp]
theorem mem_charEquiv_symm_iff (σ : ℕ+ → Fin 2) (a : ℕ+) :
    a ∈ charEquiv.symm σ ↔ σ a = 1 :=
  Iff.rfl

@[simp]
theorem charEquiv_eq_one_iff (A : Set ℕ+) (a : ℕ+) : charEquiv A a = 1 ↔ a ∈ A := by
  classical
  simp

@[simp]
theorem charEquiv_eq_zero_iff (A : Set ℕ+) (a : ℕ+) : charEquiv A a = 0 ↔ a ∉ A := by
  classical
  simp

/-- Order-preserving index shift identifying `(ℕ+ → Fin 2)` with `(ℕ → Fin 2)`. -/
def toNatEquiv : (ℕ+ → Fin 2) ≃ (ℕ → Fin 2) where
  toFun σ n := σ n.succPNat
  invFun τ a := τ a.natPred
  left_inv σ := funext fun a ↦ by simp [PNat.succPNat_natPred]
  right_inv τ := funext fun n ↦ by simp [Nat.natPred_succPNat]

/-- Definitional formula for `Papers.arxiv_2306_10895.toNatEquiv`. -/
theorem toNatEquiv_def (σ : ℕ+ → Fin 2) (n : ℕ) :
    toNatEquiv σ n = σ n.succPNat :=
  rfl

@[simp]
theorem toNatEquiv_apply (σ : ℕ+ → Fin 2) (n : ℕ) :
    toNatEquiv σ n = σ n.succPNat :=
  rfl

@[simp]
theorem toNatEquiv_symm_apply (τ : ℕ → Fin 2) (a : ℕ+) :
    toNatEquiv.symm τ a = τ a.natPred :=
  rfl

/-- Equivalence identifying `Set ℕ+` with `0`-indexed binary sequences `ℕ → Fin 2`. -/
noncomputable def setToNatEquiv : Set ℕ+ ≃ (ℕ → Fin 2) :=
  charEquiv.trans toNatEquiv

/-- Definitional formula for `Papers.arxiv_2306_10895.setToNatEquiv`. -/
theorem setToNatEquiv_def (A : Set ℕ+) :
    setToNatEquiv A = toNatEquiv (charEquiv A) :=
  rfl

@[simp]
theorem setToNatEquiv_apply (A : Set ℕ+) (n : ℕ) :
    setToNatEquiv A n = charEquiv A n.succPNat :=
  rfl

@[simp]
theorem mem_setToNatEquiv_symm_iff (τ : ℕ → Fin 2) (a : ℕ+) :
    a ∈ setToNatEquiv.symm τ ↔ τ a.natPred = 1 :=
  Iff.rfl

/-- Homeomorphism between `ℕ+ → Fin 2` and `ℕ → Fin 2` equipped with product topologies. -/
def toNatHomeomorph : (ℕ+ → Fin 2) ≃ₜ (ℕ → Fin 2) where
  toEquiv := toNatEquiv
  continuous_toFun := continuous_pi fun n ↦ continuous_apply n.succPNat
  continuous_invFun := continuous_pi fun a ↦ continuous_apply a.natPred

@[simp]
theorem toNatHomeomorph_coe : (toNatHomeomorph : (ℕ+ → Fin 2) → (ℕ → Fin 2)) = toNatEquiv :=
  rfl

@[simp]
theorem toNatHomeomorph_symm_coe :
    (toNatHomeomorph.symm : (ℕ → Fin 2) → (ℕ+ → Fin 2)) = toNatEquiv.symm :=
  rfl

/-! ### 2. First Difference and the Metric `ρ` -/

private theorem exists_elem_xor {A B : Set ℕ+} (h : A ≠ B) :
    ∃ a : ℕ+, (a ∈ A) ≠ (a ∈ B) := by
  by_contra hall
  push Not at hall
  exact h (Set.ext fun a ↦ iff_of_eq (hall a))

/-- The smallest positive integer `N₀` where `A ∩ Set.Iic N₀ ≠ B ∩ Set.Iic N₀` when `A ≠ B`,
and `1` by default when `A = B`. -/
noncomputable def firstDiffPos (A B : Set ℕ+) : ℕ+ := by
  classical
  exact if h : A ≠ B then PNat.find (show ∃ a : ℕ+, A ∩ Set.Iic a ≠ B ∩ Set.Iic a by
    by_contra hall
    push Not at hall
    apply h
    ext a
    have hm := Set.ext_iff.mp (hall a) a
    simpa only [Set.mem_inter_iff, Set.mem_Iic, le_rfl, and_true] using hm)
  else 1

/-- Definitional formula for `Papers.arxiv_2306_10895.firstDiffPos`. -/
theorem firstDiffPos_def (A B : Set ℕ+) :
    firstDiffPos A B = by
      classical
      exact if h : A ≠ B then PNat.find (show ∃ a : ℕ+, A ∩ Set.Iic a ≠ B ∩ Set.Iic a by
        by_contra hall
        push Not at hall
        apply h
        ext a
        have hm := Set.ext_iff.mp (hall a) a
        simpa only [Set.mem_inter_iff, Set.mem_Iic, le_rfl, and_true] using hm)
      else 1 :=
  rfl

/-- Definitional equality for `Papers.arxiv_2306_10895.firstDiffPos` when `A = B`. -/
@[simp]
theorem firstDiffPos_self (A : Set ℕ+) : firstDiffPos A A = 1 := by
  classical
  simp [firstDiffPos]

private theorem inter_Iic_eq_iff_forall_le (A B : Set ℕ+) (a : ℕ+) :
    A ∩ Set.Iic a = B ∩ Set.Iic a ↔ ∀ x ≤ a, (x ∈ A ↔ x ∈ B) := by
  simp only [Set.ext_iff, Set.mem_inter_iff, Set.mem_Iic]
  exact ⟨fun h x hx ↦ by simpa [hx] using h x, fun h x ↦ ⟨fun ⟨hA, hx⟩ ↦ ⟨(h x hx).mp hA, hx⟩,
    fun ⟨hB, hx⟩ ↦ ⟨(h x hx).mpr hB, hx⟩⟩⟩

private theorem inter_Iic_ne_iff_exists_le (A B : Set ℕ+) (a : ℕ+) :
    A ∩ Set.Iic a ≠ B ∩ Set.Iic a ↔ ∃ x ≤ a, (x ∈ A) ≠ (x ∈ B) := by
  rw [ne_eq, inter_Iic_eq_iff_forall_le]
  push Not
  constructor
  · rintro ⟨x, hx, hne⟩
    refine ⟨x, hx, ?_⟩
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp_all
  · rintro ⟨x, hx, hne⟩
    refine ⟨x, hx, ?_⟩
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp_all

/-- Characterization of `firstDiffPos` for distinct sets: initial-segment disagreement at
`firstDiffPos A B` and full agreement strictly below `firstDiffPos A B`. -/
theorem firstDiffPos_spec {A B : Set ℕ+} (h : A ≠ B) :
    (A ∩ Set.Iic (firstDiffPos A B) ≠ B ∩ Set.Iic (firstDiffPos A B)) ∧
      ∀ x < firstDiffPos A B, (x ∈ A ↔ x ∈ B) := by
  classical
  let hex : ∃ a : ℕ+, A ∩ Set.Iic a ≠ B ∩ Set.Iic a := by
    obtain ⟨a, ha⟩ := exists_elem_xor h
    refine ⟨a, fun heq ↦ ha ?_⟩
    have hm := Set.ext_iff.mp heq a
    simpa only [Set.mem_inter_iff, Set.mem_Iic, le_rfl, and_true, eq_iff_iff] using hm
  have hdif : firstDiffPos A B = PNat.find hex := by
    rw [firstDiffPos]
    split_ifs
    rfl
  rw [hdif]
  refine ⟨PNat.find_spec hex, fun x hx ↦ ?_⟩
  have hmin := PNat.find_min hex hx
  rw [not_not, inter_Iic_eq_iff_forall_le] at hmin
  exact hmin x le_rfl

/-- Any element strictly smaller than `firstDiffPos A B` belongs to `A` iff it belongs to `B`. -/
theorem mem_iff_mem_of_lt_firstDiffPos {A B : Set ℕ+} {x : ℕ+} (hx : x < firstDiffPos A B) :
    x ∈ A ↔ x ∈ B := by
  rcases eq_or_ne A B with rfl | h
  · rfl
  exact (firstDiffPos_spec h).2 x hx

/-- Distinct sets `A ≠ B` disagree at `firstDiffPos A B`. -/
theorem firstDiffPos_mem_xor {A B : Set ℕ+} (h : A ≠ B) :
    (firstDiffPos A B ∈ A) ≠ (firstDiffPos A B ∈ B) := by
  have ⟨hne, hlt⟩ := firstDiffPos_spec h
  rw [inter_Iic_ne_iff_exists_le] at hne
  obtain ⟨x, hxle, hxne⟩ := hne
  rcases hxle.eq_or_lt with rfl | hlt'
  · exact hxne
  · exact absurd (propext (hlt x hlt')) hxne

/-- `firstDiffPos` is symmetric in its two set arguments. -/
theorem firstDiffPos_comm (A B : Set ℕ+) : firstDiffPos A B = firstDiffPos B A := by
  classical
  rcases eq_or_ne A B with rfl | h
  · rfl
  have hba : B ≠ A := Ne.symm h
  apply le_antisymm
  · rw [firstDiffPos]
    split_ifs
    refine PNat.find_min' (p := fun a : ℕ+ ↦ A ∩ Set.Iic a ≠ B ∩ Set.Iic a) _ ?_
    simpa only [ne_comm] using (firstDiffPos_spec hba).1
  · rw [firstDiffPos]
    split_ifs
    refine PNat.find_min' (p := fun a : ℕ+ ↦ B ∩ Set.Iic a ≠ A ∩ Set.Iic a) _ ?_
    simpa only [ne_comm] using (firstDiffPos_spec h).1

/-- For `A ≠ B`, `firstDiffPos A B` is the smallest `a : ℕ+` where
`charEquiv A a ≠ charEquiv B a`. -/
theorem isLeast_firstDiffPos_char {A B : Set ℕ+} (h : A ≠ B) :
    IsLeast {a : ℕ+ | charEquiv A a ≠ charEquiv B a} (firstDiffPos A B) := by
  classical
  refine ⟨fun heq ↦ firstDiffPos_mem_xor h ?_, fun a ha ↦ ?_⟩
  · have h1 := congrArg (· = 1) heq
    simpa [charEquiv_eq_one_iff] using h1
  · by_contra! hlt
    exact ha (by simp [mem_iff_mem_of_lt_firstDiffPos hlt])

/-- `(firstDiffPos A B).natPred` equals `PiNat.firstDiff` on the `0`-indexed transport
`setToNatEquiv`. -/
theorem firstDiffPos_natPred_eq_piNat_firstDiff (A B : Set ℕ+) :
    (firstDiffPos A B).natPred =
      PiNat.firstDiff (setToNatEquiv A) (setToNatEquiv B) := by
  classical
  rcases eq_or_ne A B with rfl | h
  · simp [PiNat.firstDiff_def, PNat.natPred]
  have hne : setToNatEquiv A ≠ setToNatEquiv B := setToNatEquiv.injective.ne h
  apply le_antisymm
  · have hspec := PiNat.apply_firstDiff_ne hne
    have hle : firstDiffPos A B ≤
        (PiNat.firstDiff (setToNatEquiv A) (setToNatEquiv B)).succPNat := by
      by_contra! hlt
      have hagree := mem_iff_mem_of_lt_firstDiffPos hlt
      apply hspec
      simp only [setToNatEquiv_apply, charEquiv_def]
      simp [hagree]
    exact (PNat.natPred_le_natPred.mpr hle).trans_eq (Nat.natPred_succPNat _)
  · by_contra! hlt
    have hne_at : setToNatEquiv A (firstDiffPos A B).natPred ≠
        setToNatEquiv B (firstDiffPos A B).natPred := by
      intro heq
      apply firstDiffPos_mem_xor h
      have h1 := congrArg (· = 1) heq
      simpa [setToNatEquiv_apply, PNat.succPNat_natPred, charEquiv_eq_one_iff] using h1
    exact hne_at (PiNat.apply_eq_of_lt_firstDiff hlt)

/-- Metric `ρ(A, B)` on `Set ℕ+`: `2 ^ (-N₀ + 1)` if `A ≠ B`, and `0` if `A = B`. -/
noncomputable def rho (A B : Set ℕ+) : ℝ :=
  if A ≠ B then (2 : ℝ) ^ (-(firstDiffPos A B : ℤ) + 1) else 0

/-- Definitional formula for `Papers.arxiv_2306_10895.rho`. -/
theorem rho_def (A B : Set ℕ+) :
    rho A B = if A ≠ B then (2 : ℝ) ^ (-(firstDiffPos A B : ℤ) + 1) else 0 :=
  rfl

@[simp]
theorem rho_self (A : Set ℕ+) : rho A A = 0 := by
  simp [rho]

/-- For distinct sets `A ≠ B`, `rho A B = (1 / 2) ^ (firstDiffPos A B).natPred`. -/
theorem rho_eq_half_pow {A B : Set ℕ+} (h : A ≠ B) :
    rho A B = (1 / 2 : ℝ) ^ (firstDiffPos A B).natPred := by
  rw [rho, ite_eq_left h, PNat.natPred]
  have hcast : (-(firstDiffPos A B : ℤ) + 1) = -(((firstDiffPos A B : ℕ) - 1 : ℕ) : ℤ) := by
    have hpos : 1 ≤ (firstDiffPos A B : ℕ) := (firstDiffPos A B).2
    omega
  rw [hcast, zpow_neg, zpow_natCast, one_div, inv_pow]

/-- `rho A B` equals the Mathlib `PiNat.dist` distance under `setToNatEquiv`. -/
theorem rho_eq_piNat_dist (A B : Set ℕ+) :
    rho A B = @dist _ PiNat.dist (setToNatEquiv A) (setToNatEquiv B) := by
  rcases eq_or_ne A B with rfl | h
  · simp [PiNat.dist_self]
  have hne : setToNatEquiv A ≠ setToNatEquiv B := setToNatEquiv.injective.ne h
  rw [rho_eq_half_pow h, PiNat.dist_eq_of_ne hne, firstDiffPos_natPred_eq_piNat_firstDiff]

/-- Symmetry of `Papers.arxiv_2306_10895.rho`. -/
theorem rho_comm (A B : Set ℕ+) : rho A B = rho B A := by
  rw [rho_eq_piNat_dist, rho_eq_piNat_dist, PiNat.dist_comm]

/-- Nonnegativity of `Papers.arxiv_2306_10895.rho`. -/
theorem rho_nonneg (A B : Set ℕ+) : 0 ≤ rho A B := by
  rw [rho_eq_piNat_dist]
  exact PiNat.dist_nonneg _ _

/-- Nonarchimedean (ultrametric) triangle inequality for `Papers.arxiv_2306_10895.rho`. -/
theorem rho_triangle_nonarch (A B C : Set ℕ+) : rho A C ≤ max (rho A B) (rho B C) := by
  simp only [rho_eq_piNat_dist]
  exact PiNat.dist_triangle_nonarch _ _ _

/-- Triangle inequality for `Papers.arxiv_2306_10895.rho`. -/
theorem rho_triangle (A B C : Set ℕ+) : rho A C ≤ rho A B + rho B C := by
  simp only [rho_eq_piNat_dist]
  exact PiNat.dist_triangle _ _ _

/-- Two sets at `rho`-distance zero are equal. -/
theorem eq_of_rho_eq_zero {A B : Set ℕ+} (h : rho A B = 0) : A = B := by
  rw [rho_eq_piNat_dist] at h
  exact setToNatEquiv.injective (PiNat.eq_of_dist_eq_zero _ _ h)

/-- For distinct `A ≠ B`, `rho A B ≤ (1 / 2) ^ N` if and only if `A` and `B` agree on
`Set.Iic N`. -/
theorem rho_le_inv_pow_iff {A B : Set ℕ+} {N : ℕ+} (h : A ≠ B) :
    rho A B ≤ (1 / 2 : ℝ) ^ (N : ℕ) ↔ A ∩ Set.Iic N = B ∩ Set.Iic N := by
  rw [rho_eq_half_pow h, one_div, inv_pow, inv_pow,
    inv_le_inv₀ (by positivity) (by positivity),
    pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
  have hpos1 : 1 ≤ (firstDiffPos A B : ℕ) := (firstDiffPos A B).2
  have hpos2 : 1 ≤ (N : ℕ) := N.2
  have h1 : (N : ℕ) ≤ (firstDiffPos A B).natPred ↔ N < firstDiffPos A B := by
    rw [PNat.natPred]
    change (N : ℕ) ≤ (firstDiffPos A B : ℕ) - 1 ↔ (N : ℕ) < (firstDiffPos A B : ℕ)
    omega
  rw [h1, inter_Iic_eq_iff_forall_le]
  constructor
  · intro hlt x hx
    exact mem_iff_mem_of_lt_firstDiffPos (lt_of_le_of_lt hx hlt)
  · intro hagree
    by_contra! hle
    exact firstDiffPos_mem_xor h (propext (hagree _ hle))

/-- For arbitrary `A, B : Set ℕ+`, `rho A B ≤ (1 / 2) ^ N` if and only if `A` and `B` agree on
`Set.Iic N`. -/
theorem rho_le_inv_pow_iff_all {A B : Set ℕ+} (N : ℕ+) :
    rho A B ≤ (1 / 2 : ℝ) ^ (N : ℕ) ↔ A ∩ Set.Iic N = B ∩ Set.Iic N := by
  rcases eq_or_ne A B with rfl | h
  · simp only [rho_self]
    exact ⟨fun _ ↦ trivial, fun _ ↦ by positivity⟩
  · exact rho_le_inv_pow_iff h

/-- The metric `ρ` transported to `(ℕ+ → Fin 2)` via `charEquiv`. -/
noncomputable def binRho (σ τ : ℕ+ → Fin 2) : ℝ :=
  rho (charEquiv.symm σ) (charEquiv.symm τ)

/-- Definitional formula for `Papers.arxiv_2306_10895.binRho`. -/
theorem binRho_def (σ τ : ℕ+ → Fin 2) :
    binRho σ τ = rho (charEquiv.symm σ) (charEquiv.symm τ) :=
  rfl

/-- `binRho σ τ` equals `PiNat.dist` under `toNatEquiv`. -/
theorem binRho_eq_piNat_dist (σ τ : ℕ+ → Fin 2) :
    binRho σ τ = @dist _ PiNat.dist (toNatEquiv σ) (toNatEquiv τ) := by
  rw [binRho, rho_eq_piNat_dist]
  have h1 : setToNatEquiv (charEquiv.symm σ) = toNatEquiv σ := by
    rw [setToNatEquiv_def, charEquiv.apply_symm_apply]
  have h2 : setToNatEquiv (charEquiv.symm τ) = toNatEquiv τ := by
    rw [setToNatEquiv_def, charEquiv.apply_symm_apply]
  rw [h1, h2]

/-! ### 3. Metric and Topological Space Instances -/

/-- Scoped `MetricSpace` on `ℕ+ → Fin 2` inducing the product topology with distance `binRho`. -/
@[instance_reducible]
noncomputable scoped instance instMetricSpaceBinSeq : MetricSpace (ℕ+ → Fin 2) :=
  MetricSpace.ofDistTopology binRho
    (fun σ ↦ by simp [binRho])
    (fun σ τ ↦ rho_comm _ _)
    (fun σ τ υ ↦ rho_triangle _ _ _)
    (fun s ↦ by
      have hpi : IsOpen s ↔ IsOpen (toNatHomeomorph.symm ⁻¹' s) :=
        ⟨fun hs ↦ hs.preimage toNatHomeomorph.symm.continuous,
          fun hs ↦ by simpa [Homeomorph.preimage_symm] using hs.preimage toNatHomeomorph.continuous⟩
      rw [hpi, PiNat.isOpen_iff_dist (E := fun _ ↦ Fin 2)]
      constructor
      · intro h σ hσ
        obtain ⟨ε, hε, hball⟩ := h (toNatEquiv σ) (by simpa using hσ)
        refine ⟨ε, hε, fun τ hτ ↦ ?_⟩
        rw [binRho_eq_piNat_dist] at hτ
        simpa using hball (toNatEquiv τ) hτ
      · intro h x hx
        obtain ⟨ε, hε, hball⟩ := h (toNatEquiv.symm x) (by simpa using hx)
        refine ⟨ε, hε, fun y hy ↦ ?_⟩
        have hτ := hball (toNatEquiv.symm y) (by simpa [binRho_eq_piNat_dist] using hy)
        simpa using hτ)
    (fun {σ τ} h ↦ charEquiv.symm.injective (eq_of_rho_eq_zero h))

/-- Scoped `MetricSpace` on `Set ℕ+` with `dist = rho`, induced by `charEquiv` from
`instMetricSpaceBinSeq`. -/
@[instance_reducible]
noncomputable scoped instance instMetricSpaceSetPNat : MetricSpace (Set ℕ+) :=
  (MetricSpace.induced charEquiv charEquiv.injective instMetricSpaceBinSeq).replaceDist rho
    (funext fun A ↦ funext fun B ↦ by
      change rho A B = binRho (charEquiv A) (charEquiv B)
      simp [binRho])

/-- Under `instMetricSpaceSetPNat`, metric distance `dist A B` equals `rho A B`. -/
theorem dist_eq_rho (A B : Set ℕ+) : dist A B = rho A B :=
  rfl

/-- Under `instMetricSpaceBinSeq`, metric distance `dist σ τ` equals `binRho σ τ`. -/
theorem dist_binSeq_eq_binRho (σ τ : ℕ+ → Fin 2) : dist σ τ = binRho σ τ :=
  rfl

/-- Isometry `charEquiv` from `(Set ℕ+, ρ)` to `(ℕ+ → Fin 2, binRho)`. -/
theorem isometry_charEquiv : Isometry (charEquiv : Set ℕ+ → (ℕ+ → Fin 2)) :=
  Isometry.of_dist_eq fun A B ↦ by
    rw [dist_binSeq_eq_binRho, dist_eq_rho, binRho_def, charEquiv.symm_apply_apply,
      charEquiv.symm_apply_apply]

/-- Isometry `charEquiv.symm` from `(ℕ+ → Fin 2, binRho)` to `(Set ℕ+, ρ)`. -/
theorem isometry_charEquiv_symm : Isometry (charEquiv.symm : (ℕ+ → Fin 2) → Set ℕ+) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Homeomorphism between `(Set ℕ+, ρ)` and `(ℕ+ → Fin 2)` with the product topology. -/
noncomputable def charEquivHomeomorph : Set ℕ+ ≃ₜ (ℕ+ → Fin 2) where
  toEquiv := charEquiv
  continuous_toFun := isometry_charEquiv.continuous
  continuous_invFun := isometry_charEquiv_symm.continuous

/-- Underlying function equality for `Papers.arxiv_2306_10895.charEquivHomeomorph`. -/
theorem charEquivHomeomorph_coe :
    (charEquivHomeomorph : Set ℕ+ → (ℕ+ → Fin 2)) = charEquiv :=
  rfl

/-- Underlying inverse-function equality for `Papers.arxiv_2306_10895.charEquivHomeomorph`. -/
theorem charEquivHomeomorph_symm_coe :
    (charEquivHomeomorph.symm : (ℕ+ → Fin 2) → Set ℕ+) = charEquiv.symm :=
  rfl

@[simp]
theorem charEquivHomeomorph_apply (A : Set ℕ+) : charEquivHomeomorph A = charEquiv A :=
  rfl

@[simp]
theorem charEquivHomeomorph_symm_apply (σ : ℕ+ → Fin 2) :
    charEquivHomeomorph.symm σ = charEquiv.symm σ :=
  rfl

/-- `(Set ℕ+, ρ)` is a compact Hausdorff metric space. -/
theorem compactSpace_setPNat : CompactSpace (Set ℕ+) :=
  charEquivHomeomorph.symm.compactSpace

/-! ### 4. Convergence, Closedness, and Perfect Sets -/

/-- A sequence of subsets `u : ℕ → Set ℕ+` converges to `A` in `(Set ℕ+, ρ)` if and only if
every initial segment `u n ∩ Set.Iic N` eventually equals `A ∩ Set.Iic N`. -/
theorem tendsto_iff_eventually_inter_Iic {u : ℕ → Set ℕ+} {A : Set ℕ+} :
    Tendsto u atTop (𝓝 A) ↔ ∀ N : ℕ+, ∀ᶠ n in atTop, u n ∩ Set.Iic N = A ∩ Set.Iic N := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h N
    obtain ⟨M, hM⟩ := h ((1 / 2 : ℝ) ^ (N : ℕ)) (by positivity)
    refine eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩
    exact (rho_le_inv_pow_iff_all N).mp (le_of_lt (by simpa [dist_eq_rho] using hM n hn))
  · intro h ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (h m.succPNat)
    refine ⟨M, fun n hn ↦ ?_⟩
    have hle : rho (u n) A ≤ (1 / 2 : ℝ) ^ ((m.succPNat : ℕ)) :=
      (rho_le_inv_pow_iff_all m.succPNat).mpr (hM n hn)
    have hpow : (1 / 2 : ℝ) ^ ((m.succPNat : ℕ)) ≤ (1 / 2 : ℝ) ^ m := by
      simp only [one_div, inv_pow, Nat.succPNat_coe]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ _))
    rw [dist_eq_rho]
    exact lt_of_le_of_lt (hle.trans hpow) hm

/-- A sequence `(σ_n)` in `(ℕ+ → Fin 2)` converges to `σ` iff it converges coordinatewise. -/
theorem seq_tendsto_iff_eventually_eq {u : ℕ → (ℕ+ → Fin 2)} {σ : ℕ+ → Fin 2} :
    Tendsto u atTop (𝓝 σ) ↔ ∀ a : ℕ+, ∀ᶠ n in atTop, u n a = σ a := by
  rw [tendsto_pi_nhds]
  exact forall_congr' fun a ↦ by simp [nhds_discrete]

/-- Characterization of closedness in `(Set ℕ+, ρ)` via initial-segment approximations. -/
theorem isClosed_setPNat_iff {𝒜 : Set (Set ℕ+)} :
    IsClosed 𝒜 ↔
      ∀ A : Set ℕ+, (∀ N : ℕ+, ∃ B ∈ 𝒜, B ∩ Set.Iic N = A ∩ Set.Iic N) → A ∈ 𝒜 := by
  rw [← closure_eq_iff_isClosed, Set.Subset.antisymm_iff]
  refine ⟨fun ⟨hc, _⟩ A hA ↦ hc ?_, fun h ↦ ⟨fun A hA ↦ h A fun N ↦ ?_, subset_closure⟩⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨B, hB, hBI⟩ := hA m.succPNat
    refine ⟨B, hB, ?_⟩
    rw [dist_comm, dist_eq_rho]
    have hle : rho B A ≤ (1 / 2 : ℝ) ^ ((m.succPNat : ℕ)) :=
      (rho_le_inv_pow_iff_all m.succPNat).mpr hBI
    have hpow : (1 / 2 : ℝ) ^ ((m.succPNat : ℕ)) ≤ (1 / 2 : ℝ) ^ m := by
      simp only [one_div, inv_pow, Nat.succPNat_coe]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ _))
    exact lt_of_le_of_lt (hle.trans hpow) hm
  · rw [Metric.mem_closure_iff] at hA
    obtain ⟨B, hB, hBA⟩ := hA ((1 / 2 : ℝ) ^ (N : ℕ)) (by positivity)
    rw [dist_comm, dist_eq_rho] at hBA
    exact ⟨B, hB, (rho_le_inv_pow_iff_all N).mp hBA.le⟩

/-- A closed set `𝒜 : Set (Set ℕ+)` is perfect if and only if every `A ∈ 𝒜` admits a distinct
`B ∈ 𝒜` matching `A` on `Set.Iic N` for each `N : ℕ+`. -/
theorem perfect_iff_no_isolated {𝒜 : Set (Set ℕ+)} :
    Perfect 𝒜 ↔
      IsClosed 𝒜 ∧ ∀ A ∈ 𝒜, ∀ N : ℕ+, ∃ B ∈ 𝒜, B ≠ A ∧ B ∩ Set.Iic N = A ∩ Set.Iic N := by
  rw [perfect_def, preperfect_iff_nhds]
  refine and_congr_right fun _ ↦ ⟨fun h A hA N ↦ ?_, fun h A hA U hU ↦ ?_⟩
  · obtain ⟨B, ⟨hBU, hB⟩, hBA⟩ := h A hA (Metric.ball A ((1 / 2 : ℝ) ^ (N : ℕ)))
      (Metric.ball_mem_nhds A (by positivity))
    rw [Metric.mem_ball, dist_eq_rho] at hBU
    exact ⟨B, hB, hBA, (rho_le_inv_pow_iff_all N).mp hBU.le⟩
  · obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨B, hB, hBA, hBI⟩ := h A hA m.succPNat
    refine ⟨B, ⟨hεU ?_, hB⟩, hBA⟩
    rw [Metric.mem_ball, dist_eq_rho]
    have hle : rho B A ≤ (1 / 2 : ℝ) ^ ((m.succPNat : ℕ)) :=
      (rho_le_inv_pow_iff_all m.succPNat).mpr hBI
    have hpow : (1 / 2 : ℝ) ^ ((m.succPNat : ℕ)) ≤ (1 / 2 : ℝ) ^ m := by
      simp only [one_div, inv_pow, Nat.succPNat_coe]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ _))
    exact lt_of_le_of_lt (hle.trans hpow) hm

/-- The full power set `Set.univ : Set (Set ℕ+)` is perfect in `(Set ℕ+, ρ)`. -/
theorem perfect_univ_setPNat : Perfect (Set.univ : Set (Set ℕ+)) := by
  classical
  rw [perfect_iff_no_isolated]
  refine ⟨isClosed_univ, fun A _ N ↦ ?_⟩
  let x : ℕ+ := N + 1
  let B : Set ℕ+ := if x ∈ A then A \ {x} else insert x A
  refine ⟨B, Set.mem_univ _, ?_, ?_⟩
  · intro heq
    have hx := Set.ext_iff.mp heq x
    by_cases hA : x ∈ A <;> simp [B, hA] at hx
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic]
    refine and_congr_left fun hy ↦ ?_
    have hne : y ≠ x := ne_of_lt (lt_of_le_of_lt hy (PNat.lt_add_right N 1))
    by_cases hA : x ∈ A <;> simp [B, hA, hne]

/-! ### 5. Condition `(I)`: Hereditary Families -/

/-- Condition `(I)`: a family `𝒜 : Set (Set ℕ+)` is a lower set (`IsLowerSet 𝒜`) if and only if
it is closed under taking subsets. -/
theorem isLowerSet_setPNat_iff (𝒜 : Set (Set ℕ+)) :
    IsLowerSet 𝒜 ↔ ∀ ⦃A : Set ℕ+⦄, A ∈ 𝒜 → ∀ ⦃B : Set ℕ+⦄, B ⊆ A → B ∈ 𝒜 :=
  ⟨fun h _ hA _ hBA ↦ h hBA hA, fun h _ _ hBA hA ↦ h hA hBA⟩

/-! ### 6. Order Enumeration of Infinite Subsets of `ℕ+` -/

/-- The `n`-th element (`1`-indexed via `ℕ+`) of a set `S : Set ℕ+` in increasing order
(defaulting to `1` if `S` has fewer than `n` elements). -/
noncomputable def nthPos (S : Set ℕ+) (n : ℕ+) : ℕ+ :=
  (Nat.nth (fun k : ℕ ↦ k.succPNat ∈ S) n.natPred).succPNat

/-- Definitional formula for `Papers.arxiv_2306_10895.nthPos`. -/
theorem nthPos_def (S : Set ℕ+) (n : ℕ+) :
    nthPos S n = (Nat.nth (fun k : ℕ ↦ k.succPNat ∈ S) n.natPred).succPNat :=
  rfl

private theorem pred_infinite_of_infinite {S : Set ℕ+} (hS : S.Infinite) :
    (Set.ofPred (fun k : ℕ ↦ k.succPNat ∈ S)).Infinite := by
  have hmap : Set.ofPred (fun k : ℕ ↦ k.succPNat ∈ S) = PNat.natPred '' S := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hk ↦ ⟨k.succPNat, hk, Nat.natPred_succPNat k⟩,
      fun ⟨a, ha, hka⟩ ↦ by rwa [← hka, PNat.succPNat_natPred]⟩
  rw [hmap]
  exact hS.image PNat.natPred_injective.injOn

/-- The order enumeration `nthPos S` of an infinite subset `S : Set ℕ+` is strictly monotone. -/
theorem strictMono_nthPos {S : Set ℕ+} (hS : S.Infinite) : StrictMono (nthPos S) := by
  intro m n hmn
  simp only [nthPos_def, Nat.succPNat_lt_succPNat]
  exact Nat.nth_strictMono (pred_infinite_of_infinite hS) (PNat.natPred_lt_natPred.mpr hmn)

/-- The order enumeration `nthPos S` of an infinite subset `S : Set ℕ+` is injective. -/
theorem nthPos_injective {S : Set ℕ+} (hS : S.Infinite) : Function.Injective (nthPos S) :=
  (strictMono_nthPos hS).injective

@[simp]
theorem nthPos_lt_nthPos_iff {S : Set ℕ+} (hS : S.Infinite) {m n : ℕ+} :
    nthPos S m < nthPos S n ↔ m < n :=
  (strictMono_nthPos hS).lt_iff_lt

@[simp]
theorem nthPos_le_nthPos_iff {S : Set ℕ+} (hS : S.Infinite) {m n : ℕ+} :
    nthPos S m ≤ nthPos S n ↔ m ≤ n :=
  (strictMono_nthPos hS).le_iff_le

/-- Every value `nthPos S n` of an infinite subset `S : Set ℕ+` belongs to `S`. -/
theorem nthPos_mem {S : Set ℕ+} (hS : S.Infinite) (n : ℕ+) : nthPos S n ∈ S :=
  Nat.nth_mem_of_infinite (pred_infinite_of_infinite hS) n.natPred

/-- An element `a : ℕ+` belongs to an infinite subset `S : Set ℕ+` if and only if it equals
`nthPos S n` for some `n : ℕ+`. -/
theorem mem_iff_exists_nthPos {S : Set ℕ+} (hS : S.Infinite) {a : ℕ+} :
    a ∈ S ↔ ∃ n : ℕ+, nthPos S n = a := by
  constructor
  · intro ha
    have ha' : a.natPred ∈ Set.ofPred (fun k : ℕ ↦ k.succPNat ∈ S) := by
      simp [PNat.succPNat_natPred, ha]
    rw [← Nat.range_nth_of_infinite (pred_infinite_of_infinite hS)] at ha'
    obtain ⟨k, hk⟩ := ha'
    refine ⟨k.succPNat, ?_⟩
    simp [nthPos_def, hk]
  · rintro ⟨n, rfl⟩
    exact nthPos_mem hS n

/-- The `n`-th element of an infinite subset `S : Set ℕ+` satisfies `n ≤ nthPos S n`. -/
theorem le_nthPos {S : Set ℕ+} (hS : S.Infinite) (n : ℕ+) : n ≤ nthPos S n := by
  have hle : n.natPred ≤ Nat.nth (fun k : ℕ ↦ k.succPNat ∈ S) n.natPred :=
    (Nat.nth_strictMono (pred_infinite_of_infinite hS)).id_le _
  rw [← PNat.natPred_le_natPred, nthPos_def, Nat.natPred_succPNat]
  exact hle

/-- Characterization of `nthPos S n = x` in terms of `Nat.count` below `x`. -/
theorem nthPos_eq_iff_count {S : Set ℕ+} (hS : S.Infinite) {n x : ℕ+}
    [DecidablePred (fun k : ℕ ↦ k.succPNat ∈ S)] :
    nthPos S n = x ↔ x ∈ S ∧ Nat.count (fun k : ℕ ↦ k.succPNat ∈ S) x.natPred = n.natPred := by
  have hpi := pred_infinite_of_infinite hS
  constructor
  · rintro rfl
    refine ⟨nthPos_mem hS n, ?_⟩
    rw [nthPos_def, Nat.natPred_succPNat]
    exact Nat.count_nth (fun hf ↦ absurd hf hpi)
  · rintro ⟨hx, hc⟩
    have hx' : x.natPred = Nat.nth (fun k : ℕ ↦ k.succPNat ∈ S) n.natPred := by
      rw [← hc]
      exact (Nat.nth_count (by simpa [PNat.succPNat_natPred] using hx)).symm
    rw [nthPos_def, ← hx', PNat.succPNat_natPred]

private theorem count_eq_of_forall_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (m : ℕ) (h : ∀ j < m, p j ↔ q j) : Nat.count p m = Nat.count q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.count_succ, Nat.count_succ, ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]
    simp [h m (Nat.lt_succ_self m)]

/-- If `S` and `T` are infinite and agree on `Set.Iic (nthPos S n)`, then their first `n`
elements coincide. -/
theorem nthPos_prefix_eq {S T : Set ℕ+} (hS : S.Infinite) (hT : T.Infinite) (n : ℕ+)
    (hagree : S ∩ Set.Iic (nthPos S n) = T ∩ Set.Iic (nthPos S n)) :
    ∀ k ≤ n, nthPos S k = nthPos T k := by
  classical
  intro k hkn
  have hle : nthPos S k ≤ nthPos S n := (nthPos_le_nthPos_iff hS).mpr hkn
  have hsub : ∀ x ≤ nthPos S n, (x ∈ S ↔ x ∈ T) := by
    rw [← inter_Iic_eq_iff_forall_le]
    exact hagree
  have hk_mem : nthPos S k ∈ T := (hsub (nthPos S k) hle).mp (nthPos_mem hS k)
  rw [eq_comm, nthPos_eq_iff_count hT]
  refine ⟨hk_mem, ?_⟩
  have hcount : Nat.count (fun j : ℕ ↦ j.succPNat ∈ T) (nthPos S k).natPred =
      Nat.count (fun j : ℕ ↦ j.succPNat ∈ S) (nthPos S k).natPred := by
    refine count_eq_of_forall_lt _ fun j hj ↦ ?_
    have hjle : j.succPNat ≤ nthPos S n := by
      refine le_trans (le_of_lt ?_) hle
      rw [← PNat.natPred_lt_natPred, Nat.natPred_succPNat]
      exact hj
    exact (hsub j.succPNat hjle).symm
  rw [hcount]
  exact ((nthPos_eq_iff_count hS).mp rfl).2

end Papers.arxiv_2306_10895
