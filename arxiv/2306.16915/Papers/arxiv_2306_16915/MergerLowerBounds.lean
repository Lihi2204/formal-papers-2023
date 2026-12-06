module

/- Source paper attribution (adapted work):
   Adapted from: Swastik Kopparty and Vishvajeet N, "Extracting Mergers and Projections of
   Partitions", arXiv:2306.16915v1, https://arxiv.org/abs/2306.16915v1. Copyright (c) 2023
   Swastik Kopparty and Vishvajeet N, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2306_16915.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2306_16915.MergerUpperBounds

/-!
# Seed-Length Lower Bounds for Extracting Mergers

Formalization of Section 4 (`mergerlowerbound.tex`) of Kopparty and
Vishvajeet N, *Extracting Mergers and Projections of Partitions* (`arXiv:2306.16915v1`):
1. **Abnormal conductors** (Section 4.1): `totallyMisses`, `mostlyMisses`,
   `IsAbnormalConductorWithSize`, and `IsAbnormalConductor` (measuring subset size
   `Nat.ceil (λ * M)` in `\binom{[M]}{k}`), together with `exists_slice_isAbnormalConductor` and
   `exists_slice_isAbnormalConductor_of_strong` (Lemma 1).
2. **Structure of abnormal conductors** (Section 4.2): pruning high-degree right vertices,
   second-moment lower bound via disjoint-neighborhood negative correlation, and
   `conductor_seed_lower_bound_of_isAbnormalConductor` (Lemma 2) yielding
   `D ≥ min ((1 / (40 * λ)) * logb 2 (λ * γ * M)) ((1 / 7) * (λ * γ * M) ^ (1 / 4 : ℝ))` (and
   the natural-logarithm form with `1 / (20 * λ)`).
3. **Seed-length lower bound** (Section 4.3, Theorem 4): both weak and
   strong `ε`-extracting mergers (`0 < ε < 1 / 40`) on `2` or `t ≥ 2` sources satisfy
   `d ≥ Real.logb 2 m + Real.logb 2 (1 / ε) - 10` for `ε ≥ 2 ^ (-(m : ℝ) / 10)` and
   `d ≥ (1 / 100 : ℝ) * m` for `ε < 2 ^ (-(m : ℝ) / 10)`.
4. **Section 4 proof-step notes and witnesses**: disproofs of the reversed inequalities in the
   line 162 footnote (`not_footnote_one_sub_lt_exp_neg_two`, `not_footnote_exp_lt_exp`) and of the
   unsplit `Pr[A_x] ≥ exp (-4 λ D)` step when `D > (1 - λ) M`
   (`exists_abnormal_conductor_prob_miss_lt_exp`), plus joint non-vacuity witnesses linking
   Section 3 constructions to Section 4 bounds (`exists_nontrivial_merger_lower_bound_witness`).

## Main declarations

- **Conductors & abnormality**: `totallyMisses`, `mostlyMisses`, `IsAbnormalConductorWithSize`,
  `isAbnormalConductorWithSize_iff_measureReal`, `IsAbnormalConductor`,
  `exists_slice_isAbnormalConductor`, `exists_slice_isAbnormalConductor_of_strong`.
- **Structural lower bound**: `one_sub_ge_exp_neg_two`,
  `conductor_seed_lower_bound_of_isAbnormalConductor_log`,
  `conductor_seed_lower_bound_of_isAbnormalConductor`.
- **Main lower bounds**: `alphabet_merger_lower_bound_weak`, `merger_lower_bound_weak`,
  `merger_lower_bound_strong`, `merger_lower_bound_weak_of_two_le`,
  `merger_lower_bound_strong_of_two_le`.
- **Counterexamples & witnesses**: `not_footnote_one_sub_lt_exp_neg_two`, `not_footnote_exp_lt_exp`,
  `exists_abnormal_conductor_prob_miss_lt_exp`, `exists_nontrivial_isAbnormalConductor_and_not`,
  `exists_nontrivial_merger_lower_bound_witness`.

## Source correspondence

- `mergerlowerbound.tex`:
  - Section 4.1 (lines 53–107): `totallyMisses`, `mostlyMisses`,
    `IsAbnormalConductorWithSize`, `IsAbnormalConductor`, `exists_slice_isAbnormalConductor`
    (Lemma 1), `exists_slice_isAbnormalConductor_of_strong`.
  - Section 4.2 (lines 113–217): `conductor_seed_lower_bound_of_isAbnormalConductor_log`,
    `conductor_seed_lower_bound_of_isAbnormalConductor` (Lemma 2).
  - Section 4.3, Theorem 4 (lines 10–39, 219–239):
    `alphabet_merger_lower_bound_weak`, `merger_lower_bound_weak`, `merger_lower_bound_strong`,
    `merger_lower_bound_weak_of_two_le`, `merger_lower_bound_strong_of_two_le`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2306_16915

/-! ### Conductors and abnormality (Section 4.1) -/

section Conductors

/-- A vertex `x : Fin N` totally misses `S : Finset (Fin M)` under `C : Fin N → Fin D → Fin M`
if zero edges from `x` land in `S`. -/
@[expose, nolint defsWithUnderscore]
def totallyMisses {N D M : ℕ} (C : Fin N → Fin D → Fin M) (S : Finset (Fin M)) (x : Fin N) :
    Prop :=
  (Finset.univ.filter fun j : Fin D ↦ C x j ∈ S).card = 0

/-- Definitional unfolding of `totallyMisses`. -/
theorem totallyMisses_def {N D M : ℕ} (C : Fin N → Fin D → Fin M) (S : Finset (Fin M))
    (x : Fin N) :
    totallyMisses C S x = ((Finset.univ.filter fun j : Fin D ↦ C x j ∈ S).card = 0) := rfl

/-- Characterization of `totallyMisses`: every seed `j : Fin D` maps `x` outside `S`. -/
@[simp, grind =] theorem totallyMisses_iff {N D M : ℕ} {C : Fin N → Fin D → Fin M}
    {S : Finset (Fin M)} {x : Fin N} :
    totallyMisses C S x ↔ ∀ j : Fin D, C x j ∉ S := by
  simp [totallyMisses, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- A vertex `x : Fin N` mostly misses `S : Finset (Fin M)` under `C : Fin N → Fin D → Fin M`
if fewer than `(1 / 2) * (|S| / M) * D` edges from `x` land in `S`. -/
@[expose, nolint defsWithUnderscore]
def mostlyMisses {N D M : ℕ} (C : Fin N → Fin D → Fin M) (S : Finset (Fin M)) (x : Fin N) :
    Prop :=
  ((Finset.univ.filter fun j : Fin D ↦ C x j ∈ S).card : ℝ) <
    (1 / 2 : ℝ) * ((S.card : ℝ) / (M : ℝ)) * (D : ℝ)

/-- Definitional unfolding of `mostlyMisses`. -/
theorem mostlyMisses_def {N D M : ℕ} (C : Fin N → Fin D → Fin M) (S : Finset (Fin M))
    (x : Fin N) :
    mostlyMisses C S x = (((Finset.univ.filter fun j : Fin D ↦ C x j ∈ S).card : ℝ) <
      (1 / 2 : ℝ) * ((S.card : ℝ) / (M : ℝ)) * (D : ℝ)) := rfl

/-- Characterization of `mostlyMisses`. -/
@[simp, grind =] theorem mostlyMisses_iff {N D M : ℕ} {C : Fin N → Fin D → Fin M}
    {S : Finset (Fin M)} {x : Fin N} :
    mostlyMisses C S x ↔ ((Finset.univ.filter fun j : Fin D ↦ C x j ∈ S).card : ℝ) <
      (1 / 2 : ℝ) * ((S.card : ℝ) / (M : ℝ)) * (D : ℝ) := Iff.rfl

/-- A conductor `C : Fin N → Fin D → Fin M` is `(γ, k)`-abnormal with subset size `k` if fewer
than `(1 - γ)` fraction of `k`-element subsets `S ⊆ Fin M` have a left vertex `x` that mostly
misses `S`. -/
@[expose, nolint defsWithUnderscore]
def IsAbnormalConductorWithSize {N D M : ℕ} (γ : ℝ) (k : ℕ) (C : Fin N → Fin D → Fin M) :
    Prop := by
  classical
  exact (((Finset.univ : Finset (Fin M)).powersetCard k |>.filter
    fun S ↦ ∃ x : Fin N, mostlyMisses C S x).card : ℝ) <
    (1 - γ) * (((Finset.univ : Finset (Fin M)).powersetCard k).card : ℝ)

/-- Definitional unfolding of `IsAbnormalConductorWithSize`. -/
theorem isAbnormalConductorWithSize_def {N D M : ℕ} (γ : ℝ) (k : ℕ)
    (C : Fin N → Fin D → Fin M) :
    IsAbnormalConductorWithSize γ k C = by
      classical
      exact (((Finset.univ : Finset (Fin M)).powersetCard k |>.filter
        fun S ↦ ∃ x : Fin N, mostlyMisses C S x).card : ℝ) <
        (1 - γ) * (((Finset.univ : Finset (Fin M)).powersetCard k).card : ℝ) := rfl

/-- Characterization of `IsAbnormalConductorWithSize`. -/
@[simp, grind =] theorem isAbnormalConductorWithSize_iff {N D M : ℕ} {γ : ℝ} {k : ℕ}
    {C : Fin N → Fin D → Fin M} :
    IsAbnormalConductorWithSize γ k C ↔ by
      classical
      exact (((Finset.univ : Finset (Fin M)).powersetCard k |>.filter
        fun S ↦ ∃ x : Fin N, mostlyMisses C S x).card : ℝ) <
        (1 - γ) * (((Finset.univ : Finset (Fin M)).powersetCard k).card : ℝ) := Iff.rfl

/-- Measure-theoretic characterization of `IsAbnormalConductorWithSize` under
`MeasureTheory.Measure.uniformOfFinset ((Finset.univ : Finset (Fin M)).powersetCard k)` when
`k ≤ M`. -/
theorem isAbnormalConductorWithSize_iff_measureReal {N D M : ℕ} {γ : ℝ} {k : ℕ}
    (hk : k ≤ M) (C : Fin N → Fin D → Fin M) :
    IsAbnormalConductorWithSize γ k C ↔
      (MeasureTheory.Measure.uniformOfFinset
        ((Finset.univ : Finset (Fin M)).powersetCard k)).real
        {S : Finset (Fin M) | ∃ x : Fin N, mostlyMisses C S x} < 1 - γ := by
  classical
  let Ω : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard k
  let E : Set (Finset (Fin M)) := {S | ∃ x : Fin N, mostlyMisses C S x}
  have hΩ_ne : Ω.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hk
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr hΩ_ne.card_pos
  have hmeas : (MeasureTheory.Measure.uniformOfFinset Ω).real E =
      ((Ω.filter fun S ↦ ∃ x : Fin N, mostlyMisses C S x).card : ℝ) / (Ω.card : ℝ) := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.uniformOfFinset_apply,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    congr 1
    exact_mod_cast Finset.card_bij (fun S _ ↦ S) (fun S hS ↦ by simpa [E] using hS)
      (fun _ _ _ _ h ↦ h) (fun S hS ↦ ⟨S, by simpa [E] using hS, rfl⟩)
  rw [isAbnormalConductorWithSize_def, hmeas, div_lt_iff₀ hΩ_pos]

/-- A conductor `C : Fin N → Fin D → Fin M` is `(γ, lam)`-abnormal if it is
`(γ, ⌈lam * M⌉₊)`-abnormal over uniform subsets of size `⌈lam * M⌉₊` (equal to `lam * M`
whenever `lam * M ∈ ℕ`). -/
@[expose, nolint defsWithUnderscore]
def IsAbnormalConductor {N D M : ℕ} (γ lam : ℝ) (C : Fin N → Fin D → Fin M) : Prop :=
  IsAbnormalConductorWithSize γ (Nat.ceil (lam * (M : ℝ))) C

/-- Definitional unfolding of `IsAbnormalConductor`. -/
theorem isAbnormalConductor_def {N D M : ℕ} (γ lam : ℝ) (C : Fin N → Fin D → Fin M) :
    IsAbnormalConductor γ lam C =
      IsAbnormalConductorWithSize γ (Nat.ceil (lam * (M : ℝ))) C := rfl

/-- Characterization of `IsAbnormalConductor`. -/
@[simp, grind =] theorem isAbnormalConductor_iff {N D M : ℕ} {γ lam : ℝ}
    {C : Fin N → Fin D → Fin M} :
    IsAbnormalConductor γ lam C ↔
      IsAbnormalConductorWithSize γ (Nat.ceil (lam * (M : ℝ))) C := Iff.rfl

end Conductors

/-! ### Statistical-distance helpers, strong-to-weak bounds, and `lem:findabnormal` -/

section FindAbnormal

private lemma abs_sum_toReal_sub_le_statisticalDistance {α : Type*} [Fintype α]
    (P Q : PMF α) (T : Finset α) :
    |∑ z ∈ T, (P z).toReal - ∑ z ∈ T, (Q z).toReal| ≤
      Computability.statisticalDistance P Q := by
  classical
  let D_T : α → PMF Bool := fun z ↦ PMF.pure (decide (z ∈ T))
  have hbind : ∀ R : PMF α, (R.bind D_T true).toReal = ∑ z ∈ T, (R z).toReal := fun R ↦ by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
      (fun z _ ↦ ENNReal.mul_ne_top (R.apply_ne_top z) ((D_T z).apply_ne_top true))]
    have hterm : ∀ z : α, (R z * D_T z true).toReal = if z ∈ T then (R z).toReal else 0 :=
      fun z ↦ by
        by_cases hz : z ∈ T <;> simp [D_T, PMF.pure_apply, hz]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  have hdist := Computability.distinguishing_advantage_le_statisticalDistance P Q D_T true
  rwa [hbind P, hbind Q] at hdist

private lemma sum_toReal_map_uniformFintype {α γ : Type*} [Fintype α] [Nonempty α]
    [DecidableEq γ] (f : α → γ) (T : Finset γ) :
    ∑ z ∈ T, (((PMF.uniformFintype α).map f) z).toReal =
      ((Finset.univ.filter fun a : α ↦ f a ∈ T).card : ℝ) / (Fintype.card α : ℝ) := by
  have hpt : ∀ z : γ, (((PMF.uniformFintype α).map f) z).toReal =
      ∑ a : α, if z = f a then (Fintype.card α : ℝ)⁻¹ else 0 := fun z ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum
      (fun _ _ ↦ by split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    exact Finset.sum_congr rfl fun a _ ↦ by
      split_ifs <;> simp [PMF.uniformFintype_apply]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  have hinner : ∀ a : α, (∑ z ∈ T, if z = f a then (Fintype.card α : ℝ)⁻¹ else 0) =
      if f a ∈ T then (Fintype.card α : ℝ)⁻¹ else 0 := fun a ↦ by
    by_cases ha : f a ∈ T
    · rw [ite_eq_left ha, Finset.sum_eq_single (f a) (fun _ _ hz ↦ ite_eq_right hz)
        (fun h ↦ absurd ha h), ite_eq_left rfl]
    · rw [ite_eq_right ha, Finset.sum_eq_zero fun z hz ↦
        ite_eq_right (c := z = f a) fun h ↦ ha (h ▸ hz)]
  simp_rw [hinner]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private lemma sum_toReal_uniformFintype {M : ℕ} [NeZero M] (T : Finset (Fin M)) :
    ∑ z ∈ T, (PMF.uniformFintype (Fin M) z).toReal = (T.card : ℝ) / (M : ℝ) := by
  simp [PMF.uniformFintype_apply, div_eq_mul_inv]

private lemma bind_uniform_prod_eq_map {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (g : α → β → γ) :
    ((PMF.uniformFintype α).bind fun a ↦ (PMF.uniformFintype β).map fun b ↦ g a b) =
      (PMF.uniformFintype (α × β)).map fun p ↦ g p.1 p.2 := by
  ext z
  rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only; split_ifs with h
  · simp [PMF.uniformFintype_apply, Fintype.card_prod, ENNReal.mul_inv
      (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  · simp

/-- Sharp strong-to-weak merger conversion for `ε ≤ 1`: every strong `ε`-extracting merger on
`A, B, C` with `ε ≤ 1` is a weak `(2 * ε - ε ^ 2)`-extracting merger. -/
theorem IsStrongExtractingMergerOn.isWeakExtractingMergerOn_tight
    {A B C : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    {t : ℕ} {ε : ℝ} (hε1 : ε ≤ 1) {E : (Fin t → A) → B → C}
    (hE : IsStrongExtractingMergerOn ε E) :
    IsWeakExtractingMergerOn (2 * ε - ε ^ 2) E := by
  classical
  intro X hX
  obtain ⟨S, hScard, hSdist⟩ := hE X hX
  rw [bind_uniformFintype_map_comm]
  have hle := statisticalDistance_bind_le_sum (PMF.uniformFintype B)
    (fun j ↦ X.map fun x ↦ E x j) (PMF.uniformFintype C)
  simp_rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum] at hle
  let d : B → ℝ := fun j ↦
    Computability.statisticalDistance (X.map fun x ↦ E x j) (PMF.uniformFintype C)
  have hsplit := (Finset.sum_add_sum_compl S d).symm
  have hS : ∑ j ∈ S, d j ≤ (S.card : ℝ) * ε :=
    (Finset.sum_le_sum fun j hj ↦ hSdist j hj).trans_eq (by simp [nsmul_eq_mul])
  have hSc : ∑ j ∈ Sᶜ, d j ≤ (Sᶜ.card : ℝ) :=
    (Finset.sum_le_sum fun _ _ ↦ Computability.statisticalDistance_le_one _ _).trans_eq (by simp)
  have hcard : (S.card : ℝ) + (Sᶜ.card : ℝ) = (Fintype.card B : ℝ) := by
    exact_mod_cast Finset.card_add_card_compl S
  have hBpos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have hSc_le : (Sᶜ.card : ℝ) ≤ ε * (Fintype.card B : ℝ) := by linarith
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hsum_le : ∑ j : B, d j ≤ (2 * ε - ε ^ 2) * (Fintype.card B : ℝ) := by
    have hcalc : (S.card : ℝ) * ε + (Sᶜ.card : ℝ) =
        ε * (Fintype.card B : ℝ) + (1 - ε) * (Sᶜ.card : ℝ) := by
      rw [← hcard]; ring
    have hmul : (1 - ε) * (Sᶜ.card : ℝ) ≤ (1 - ε) * (ε * (Fintype.card B : ℝ)) :=
      mul_le_mul_of_nonneg_left hSc_le h1ε
    linarith
  exact hle.trans ((mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hBpos.le)).trans_eq (by
    rw [mul_comm (2 * ε - ε ^ 2), ← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul]))

/-- Monotonicity of `IsWeakExtractingMergerOn` in the error parameter `ε`. -/
theorem IsWeakExtractingMergerOn.mono {A B C : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] {t : ℕ} {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂)
    {E : (Fin t → A) → B → C} (hE : IsWeakExtractingMergerOn ε₁ E) :
    IsWeakExtractingMergerOn ε₂ E := fun X hX ↦ (hE X hX).trans hle

/-- Monotonicity of `IsWeakExtractingMerger` in the error parameter `ε`. -/
theorem IsWeakExtractingMerger.mono {n t d m : ℕ} {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂)
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hE : IsWeakExtractingMerger ε₁ E) : IsWeakExtractingMerger ε₂ E :=
  IsWeakExtractingMergerOn.mono hle hE

/-- Monotonicity of `IsStrongExtractingMerger` in the error parameter `ε`. -/
theorem IsStrongExtractingMerger.mono {n t d m : ℕ} {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂)
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hE : IsStrongExtractingMerger ε₁ E) : IsStrongExtractingMerger ε₂ E := fun X hX ↦ by
  obtain ⟨S, hSc, hSd⟩ := hE X hX
  have h2d : (0 : ℝ) ≤ Fintype.card (Fin d → Bool) := Nat.cast_nonneg _
  exact ⟨S, (mul_le_mul_of_nonneg_right (sub_le_sub_left hle 1) h2d).trans hSc,
    fun j hj ↦ (hSd j hj).trans hle⟩

/-- **Lemma 1 (`mergerlowerbound.tex`, lines 80–85, weak extracting mergers contain abnormal
conductors)**: if `0 < γ < λ / 2 - ε`, `λ ≤ 1`, and `E : (Fin 2 → Fin N) → Fin D → Fin M` is a
weak `ε`-extracting merger, then some slice `E_y x j := E ![x, y] j` is `(γ, λ)`-abnormal. -/
theorem exists_slice_isAbnormalConductor {N D M : ℕ} [NeZero N] [NeZero D] [NeZero M]
    {ε γ lam : ℝ} (hγ : 0 < γ) (hlamε : γ < lam / 2 - ε) (hlam1 : lam ≤ 1)
    {E : (Fin 2 → Fin N) → Fin D → Fin M} (hE : IsWeakExtractingMergerOn ε E) :
    ∃ y : Fin N, IsAbnormalConductor γ lam (fun x j ↦ E ![x, y] j) := by
  classical
  have hε0 : 0 ≤ ε := (Computability.statisticalDistance_nonneg _ _).trans
    (hE (pairFirstSource fun _ ↦ 0) (isSomewhereRandomSource_pairFirstSource _))
  have hlam0 : 0 < lam := by linarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  set k : ℕ := Nat.ceil (lam * (M : ℝ))
  have hk_ge : lam * (M : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_le : k ≤ M := Nat.ceil_le.mpr (by nlinarith)
  let Ω : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard k
  have hΩ_ne : Ω.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hk_le
  by_contra hnone; push Not at hnone
  have hy_ge : ∀ y : Fin N, (1 - γ) * (Ω.card : ℝ) ≤
      ((Ω.filter fun S ↦ ∃ x : Fin N, mostlyMisses (fun x j ↦ E ![x, y] j) S x).card : ℝ) :=
    fun y ↦ le_of_not_gt (hnone y)
  have hsum_ge : (1 - γ) * (N : ℝ) * (Ω.card : ℝ) ≤
      ∑ S ∈ Ω, ((Finset.univ.filter fun y : Fin N ↦
        ∃ x : Fin N, mostlyMisses (fun x j ↦ E ![x, y] j) S x).card : ℝ) := by
    have h1 : (1 - γ) * (N : ℝ) * (Ω.card : ℝ) ≤ ∑ y : Fin N,
        ((Ω.filter fun S ↦ ∃ x : Fin N, mostlyMisses (fun x j ↦ E ![x, y] j) S x).card : ℝ) := by
      calc (1 - γ) * (N : ℝ) * (Ω.card : ℝ)
          = ∑ _y : Fin N, (1 - γ) * (Ω.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun y _ ↦ hy_ge y
    refine h1.trans_eq ?_
    simp_rw [Finset.card_filter, Nat.cast_sum]; rw [Finset.sum_comm]
  have hex : ∃ S₀ ∈ Ω, (1 - γ) * (N : ℝ) ≤ ((Finset.univ.filter fun y : Fin N ↦
      ∃ x : Fin N, mostlyMisses (fun x j ↦ E ![x, y] j) S₀ x).card : ℝ) := by
    by_contra hlt; push Not at hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hΩ_ne hlt
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum_lt; linarith
  obtain ⟨S₀, hS₀_mem, hS₀_ge⟩ := hex
  have hS₀_card : S₀.card = k := (Finset.mem_powersetCard.mp hS₀_mem).2
  let lamk : ℝ := (k : ℝ) / (M : ℝ)
  have hlam_le : lam ≤ lamk := (le_div_iff₀ hMpos).mpr hk_ge
  let goodY : Finset (Fin N) := Finset.univ.filter fun y : Fin N ↦
    ∃ x : Fin N, mostlyMisses (fun x j ↦ E ![x, y] j) S₀ x
  have hγ_lt : γ < 1 / 2 := by linarith
  have hgoodY_ne : goodY.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    ((mul_pos (by linarith) hNpos).trans_le hS₀_ge))
  let f : Fin N → Fin N := fun y ↦
    if h : ∃ x : Fin N, mostlyMisses (fun x j ↦ E ![x, y] j) S₀ x then Classical.choose h else 0
  have hf_miss : ∀ y ∈ goodY, mostlyMisses (fun x j ↦ E ![x, y] j) S₀ (f y) := fun y hy ↦ by
    have hex_y := (Finset.mem_filter.mp hy).2
    dsimp only [f]; rw [dite_eq_left hex_y]; exact Classical.choose_spec hex_y
  let cnt : Fin N → ℝ := fun y ↦
    ((Finset.univ.filter fun j : Fin D ↦ E ![f y, y] j ∈ S₀).card : ℝ)
  have hcnt_good : ∑ y ∈ goodY, cnt y < (goodY.card : ℝ) * ((1 / 2 : ℝ) * lamk * (D : ℝ)) := by
    have hlt := Finset.sum_lt_sum_of_nonempty hgoodY_ne fun y hy ↦ by
      have hm := hf_miss y hy; rwa [mostlyMisses_iff, hS₀_card] at hm
    simpa [Finset.sum_const, nsmul_eq_mul, lamk] using hlt
  have hcnt_bad : ∑ y ∈ goodYᶜ, cnt y ≤ (goodYᶜ.card : ℝ) * (D : ℝ) :=
    calc ∑ y ∈ goodYᶜ, cnt y
        ≤ ∑ _y ∈ goodYᶜ, (D : ℝ) := Finset.sum_le_sum fun y _ ↦ by
          dsimp only [cnt]
          exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin D)
      _ = (goodYᶜ.card : ℝ) * (D : ℝ) := by simp
  have hcard_compl : (goodY.card : ℝ) + (goodYᶜ.card : ℝ) = (N : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl goodY).trans (Fintype.card_fin N)
  have hsum_all : ∑ y : Fin N, cnt y =
      ((Finset.univ.filter fun p : Fin N × Fin D ↦ E ![f p.1, p.1] p.2 ∈ S₀).card : ℝ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Nat.cast_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by dsimp only [cnt]; rw [Finset.card_filter, Nat.cast_sum]
  have hsum_split : ∑ y : Fin N, cnt y = (∑ y ∈ goodY, cnt y) + ∑ y ∈ goodYᶜ, cnt y :=
    (Finset.sum_add_sum_compl goodY cnt).symm
  have hprob_lt : ((Finset.univ.filter fun p : Fin N × Fin D ↦
      E ![f p.1, p.1] p.2 ∈ S₀).card : ℝ) < (lamk - ε) * ((N : ℝ) * (D : ℝ)) := by
    have h1 : ∑ y : Fin N, cnt y <
        (goodY.card : ℝ) * ((1 / 2 : ℝ) * lamk * (D : ℝ)) + (goodYᶜ.card : ℝ) * (D : ℝ) := by
      linarith
    have h2 : (goodY.card : ℝ) * ((1 / 2 : ℝ) * lamk * (D : ℝ)) + (goodYᶜ.card : ℝ) * (D : ℝ) =
        (N : ℝ) * (D : ℝ) - (goodY.card : ℝ) * ((1 - (1 / 2 : ℝ) * lamk) * (D : ℝ)) := by
      rw [← hcard_compl]; ring
    have hlamk_le : lamk ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast hk_le)
    have h3 : (1 - γ) * (N : ℝ) * ((1 - (1 / 2 : ℝ) * lamk) * (D : ℝ)) ≤
        (goodY.card : ℝ) * ((1 - (1 / 2 : ℝ) * lamk) * (D : ℝ)) :=
      mul_le_mul_of_nonneg_right hS₀_ge (mul_nonneg (by linarith) hDpos.le)
    have h4 : (N : ℝ) * (D : ℝ) - (1 - γ) * (N : ℝ) * ((1 - (1 / 2 : ℝ) * lamk) * (D : ℝ)) =
        ((1 / 2 : ℝ) * lamk * (1 - γ) + γ) * ((N : ℝ) * (D : ℝ)) := by ring
    have h5 : ((1 / 2 : ℝ) * lamk * (1 - γ) + γ) * ((N : ℝ) * (D : ℝ)) ≤
        ((1 / 2 : ℝ) * lamk + γ) * ((N : ℝ) * (D : ℝ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hNpos.le hDpos.le)
    have h6 : (1 / 2 : ℝ) * lamk + γ < lamk - ε := by linarith
    have h7 : ((1 / 2 : ℝ) * lamk + γ) * ((N : ℝ) * (D : ℝ)) <
        (lamk - ε) * ((N : ℝ) * (D : ℝ)) :=
      mul_lt_mul_of_pos_right h6 (mul_pos hNpos hDpos)
    linarith
  have hdist := (isWeakExtractingMergerOn_iff.mp hE) (pairSecondSource f)
    (isSomewhereRandomSource_pairSecondSource f)
  have hmap_eq : ((pairSecondSource f).bind fun x ↦
      (PMF.uniformFintype (Fin D)).map fun j ↦ E x j) =
      (PMF.uniformFintype (Fin N × Fin D)).map fun p : Fin N × Fin D ↦ E ![f p.1, p.1] p.2 := by
    rw [pairSecondSource_def, PMF.bind_map]
    change (PMF.uniformFintype (Fin N)).bind
      (fun y ↦ (PMF.uniformFintype (Fin D)).map fun j ↦ E ![f y, y] j) = _
    exact bind_uniform_prod_eq_map fun y j ↦ E ![f y, y] j
  rw [hmap_eq] at hdist
  have hbound := (abs_sum_toReal_sub_le_statisticalDistance _ (PMF.uniformFintype (Fin M)) S₀).trans
    hdist
  rw [sum_toReal_map_uniformFintype, sum_toReal_uniformFintype, hS₀_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at hbound
  have hdiv_lt : ((Finset.univ.filter fun p : Fin N × Fin D ↦
      E ![f p.1, p.1] p.2 ∈ S₀).card : ℝ) / ((N : ℝ) * (D : ℝ)) < lamk - ε :=
    (div_lt_iff₀ (mul_pos hNpos hDpos)).mpr hprob_lt
  linarith [(abs_le.mp hbound).1]

/-- Strong-merger variant of Lemma 1 (`mergerlowerbound.tex`, lines 80–85): if `ε ≤ 1`,
`0 < γ < λ / 2 - (2ε - ε^2)`, `λ ≤ 1`, and `E` is a strong `ε`-extracting merger, then some slice
`E_y` is `(γ, λ)`-abnormal. -/
theorem exists_slice_isAbnormalConductor_of_strong {N D M : ℕ} [NeZero N] [NeZero D] [NeZero M]
    {ε γ lam : ℝ} (hε1 : ε ≤ 1) (hγ : 0 < γ) (hlamε : γ < lam / 2 - (2 * ε - ε ^ 2))
    (hlam1 : lam ≤ 1) {E : (Fin 2 → Fin N) → Fin D → Fin M} (hE : IsStrongExtractingMergerOn ε E) :
    ∃ y : Fin N, IsAbnormalConductor γ lam (fun x j ↦ E ![x, y] j) :=
  exists_slice_isAbnormalConductor hγ hlamε hlam1 (hE.isWeakExtractingMergerOn_tight hε1)

end FindAbnormal

/-! ### Structure of abnormal conductors (Section 4.2, `mergerlowerbound.tex`) -/

section AbnormalStructure

/-- Elementary lower bound `exp (-2 * x) ≤ 1 - x` on `[0, 1 / 2]`. -/
theorem one_sub_ge_exp_neg_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hpos : 0 < 1 + 2 * x := by linarith
  have hprod : 1 ≤ (1 + 2 * x) * (1 - x) := by
    nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - 2 * x)]
  have hinv : (1 + 2 * x)⁻¹ ≤ 1 - x := (inv_le_iff_one_le_mul₀' hpos).mpr hprod
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  exact ((inv_le_inv₀ (Real.exp_pos _) hpos).mpr hexp).trans hinv

private lemma choose_mul_choose_sub_add_le (M a b k : ℕ) :
    (M.choose k) * ((M - (a + b)).choose k) ≤ ((M - a).choose k) * ((M - b).choose k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · by_cases hkab : a + b + k ≤ M
    · have hdesc : M.descFactorial k * (M - (a + b)).descFactorial k ≤
          (M - a).descFactorial k * (M - b).descFactorial k := by
        simp_rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        zify [show i ≤ M by omega, show a + b ≤ M by omega, show i ≤ M - (a + b) by omega,
          show a ≤ M by omega, show i ≤ M - a by omega, show b ≤ M by omega,
          show i ≤ M - b by omega]
        nlinarith
      have hfac : (k.factorial * M.choose k) * (k.factorial * (M - (a + b)).choose k) ≤
          (k.factorial * (M - a).choose k) * (k.factorial * (M - b).choose k) := by
        simp only [← Nat.descFactorial_eq_factorial_mul_choose]; exact hdesc
      have hfac' : k.factorial * k.factorial * ((M.choose k) * ((M - (a + b)).choose k)) ≤
          k.factorial * k.factorial * (((M - a).choose k) * ((M - b).choose k)) := by
        linarith
      exact Nat.le_of_mul_le_mul_left hfac' (mul_pos k.factorial_pos k.factorial_pos)
    · simp [Nat.choose_eq_zero_of_lt (by omega : M - (a + b) < k)]

private lemma choose_sub_div_choose_ge_exp {M D k : ℕ} (hM : 0 < M) (hk : k ≤ M)
    (hD : (D : ℝ) ≤ (M : ℝ) / 4) (hi_half : ∀ i : ℕ, i < k → (M : ℝ) / 2 < (M : ℝ) - i) :
    Real.exp (-4 * (k : ℝ) * (D : ℝ) / (M : ℝ)) ≤
      (((M - D).choose k : ℝ) / (M.choose k : ℝ)) := by
  have hkD : k ≤ M - D := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact Nat.zero_le _
    · have hi := hi_half (k - 1) (Nat.sub_lt hkpos zero_lt_one)
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hkpos, Nat.cast_one]
      have hnat : k + D < M + 1 := by exact_mod_cast (by linarith : (k : ℝ) + (D : ℝ) < (M : ℝ) + 1)
      omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hprod_eq : (((M - D).choose k : ℝ) / (M.choose k : ℝ)) =
      ∏ i ∈ Finset.range k, (1 - (D : ℝ) / ((M : ℝ) - i)) := by
    have hfac : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h1 : (((M - D).choose k : ℝ) / (M.choose k : ℝ)) =
        (((M - D).descFactorial k : ℕ) : ℝ) / ((M.descFactorial k : ℕ) : ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; field_simp [hfac]
    rw [h1, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    push_cast [Finset.prod_div_distrib]; rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hMi_pos : (0 : ℝ) < (M : ℝ) - i := by linarith [hi_half i hik]
    rw [Nat.cast_sub (by omega : i ≤ M - D), Nat.cast_sub (by omega : D ≤ M),
      Nat.cast_sub (hik.le.trans hk)]
    field_simp [hMi_pos.ne']; ring
  rw [hprod_eq]
  have hterm : ∀ i ∈ Finset.range k, Real.exp (-4 * (D : ℝ) / (M : ℝ)) ≤
      1 - (D : ℝ) / ((M : ℝ) - i) := fun i hi ↦ by
    have hMi : (M : ℝ) / 2 < (M : ℝ) - i := hi_half i (Finset.mem_range.mp hi)
    have hMi_pos : (0 : ℝ) < (M : ℝ) - i := by linarith
    have hx0 : 0 ≤ (D : ℝ) / ((M : ℝ) - i) := div_nonneg (Nat.cast_nonneg _) hMi_pos.le
    have hx_le : (D : ℝ) / ((M : ℝ) - i) ≤ 1 / 2 := (div_le_iff₀ hMi_pos).mpr (by linarith)
    have hexp_le : -4 * (D : ℝ) / (M : ℝ) ≤ -2 * ((D : ℝ) / ((M : ℝ) - i)) := by
      have hsub : 2 * ((D : ℝ) / ((M : ℝ) - i)) ≤ 4 * (D : ℝ) / (M : ℝ) := by
        have : 2 * (D : ℝ) * (M : ℝ) ≤ 4 * (D : ℝ) * ((M : ℝ) - i) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) D]
        rw [mul_div_assoc', div_le_div_iff₀ hMi_pos hMpos]; linarith
      rw [neg_mul, neg_mul, neg_div, neg_le_neg_iff]; exact hsub
    exact (Real.exp_le_exp.mpr hexp_le).trans (one_sub_ge_exp_neg_two hx0 hx_le)
  calc Real.exp (-4 * (k : ℝ) * (D : ℝ) / (M : ℝ))
      = Real.exp (∑ _i ∈ Finset.range k, (-4 * (D : ℝ) / (M : ℝ))) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring_nf
    _ = ∏ _i ∈ Finset.range k, Real.exp (-4 * (D : ℝ) / (M : ℝ)) := by rw [Real.exp_sum]
    _ ≤ ∏ i ∈ Finset.range k, (1 - (D : ℝ) / ((M : ℝ) - i)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hterm

private lemma second_moment_zero_prob_le {α ι : Type*} (Ω : Finset α) (hΩ : Ω.Nonempty)
    (G : Finset ι) (P : ι → α → Prop) [∀ x, DecidablePred (P x)] :
    let ind : ι → α → ℝ := fun x S ↦ if P x S then 1 else 0
    let A : α → ℝ := fun S ↦ ∑ x ∈ G, ind x S
    let pr : ι → ℝ := fun x ↦ ((Ω.filter (P x)).card : ℝ) / (Ω.card : ℝ)
    let μ : ℝ := ∑ x ∈ G, pr x
    ((Ω.filter fun S ↦ A S = 0).card : ℝ) / (Ω.card : ℝ) * μ ^ 2 ≤
      ∑ x ∈ G, ∑ x' ∈ G, (((Ω.filter fun S ↦ P x S ∧ P x' S).card : ℝ) / (Ω.card : ℝ) -
        pr x * pr x') := by
  classical
  intro ind A pr μ
  have hΩpos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩ.card_pos
  have hsumA : ∑ S ∈ Ω, A S = (Ω.card : ℝ) * μ := by
    simp only [A, ind]; rw [Finset.sum_comm]
    have hterm : ∀ x ∈ G, ∑ S ∈ Ω, (if P x S then (1 : ℝ) else 0) =
        ((Ω.filter (P x)).card : ℝ) := fun x _ ↦ by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]; simp only [μ, pr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by field_simp [hΩpos.ne']
  have hsumA2 : ∑ S ∈ Ω, (A S) ^ 2 = ∑ x ∈ G, ∑ x' ∈ G,
      ((Ω.filter fun S ↦ P x S ∧ P x' S).card : ℝ) := by
    have hsq : ∀ S : α, (A S) ^ 2 = ∑ x ∈ G, ∑ x' ∈ G, ind x S * ind x' S := fun S ↦ by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum G _ _
    simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
    have hpair : ∀ S : α, ind x S * ind x' S = if P x S ∧ P x' S then (1 : ℝ) else 0 :=
      fun S ↦ by simp only [ind]; split_ifs <;> simp_all
    simp_rw [hpair, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
  have hvar_eq : ∑ S ∈ Ω, (A S - μ) ^ 2 = (Ω.card : ℝ) *
      ∑ x ∈ G, ∑ x' ∈ G, (((Ω.filter fun S ↦ P x S ∧ P x' S).card : ℝ) / (Ω.card : ℝ) -
        pr x * pr x') := by
    have hexp : ∑ S ∈ Ω, (A S - μ) ^ 2 =
        (∑ S ∈ Ω, (A S) ^ 2) - 2 * μ * (∑ S ∈ Ω, A S) + (Ω.card : ℝ) * μ ^ 2 := by
      have hmid : ∑ S ∈ Ω, 2 * A S * μ = 2 * μ * ∑ S ∈ Ω, A S := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, hmid]
    have hμ2 : (Ω.card : ℝ) * μ ^ 2 = ∑ x ∈ G, ∑ x' ∈ G, (Ω.card : ℝ) * (pr x * pr x') := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have hRHS : (Ω.card : ℝ) * ∑ x ∈ G, ∑ x' ∈ G,
        (((Ω.filter fun S ↦ P x S ∧ P x' S).card : ℝ) / (Ω.card : ℝ) - pr x * pr x') =
        (∑ S ∈ Ω, (A S) ^ 2) - (Ω.card : ℝ) * μ ^ 2 := by
      simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_div_cancel₀ _ hΩpos.ne']
      rw [hsumA2, hμ2]
    rw [hexp, hsumA, hRHS]; ring
  have hzero_le : ((Ω.filter fun S ↦ A S = 0).card : ℝ) * μ ^ 2 ≤ ∑ S ∈ Ω, (A S - μ) ^ 2 := by
    have h1 : ((Ω.filter fun S ↦ A S = 0).card : ℝ) * μ ^ 2 =
        ∑ S ∈ Ω.filter (fun S ↦ A S = 0), (A S - μ) ^ 2 := by
      have hterm : ∀ S ∈ Ω.filter (fun S ↦ A S = 0), (A S - μ) ^ 2 = μ ^ 2 := fun S hS ↦ by
        rw [(Finset.mem_filter.mp hS).2]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    exact h1.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Ω)
      fun _ _ _ ↦ sq_nonneg _)
  rw [hvar_eq] at hzero_le
  rw [div_mul_eq_mul_div, div_le_iff₀ hΩpos]; linarith

private lemma filter_powersetCard_disjoint_card {M k : ℕ} (W : Finset (Fin M)) :
    ((Finset.univ : Finset (Fin M)).powersetCard k |>.filter fun S ↦ Disjoint W S).card =
      (M - W.card).choose k := by
  classical
  have heq : ((Finset.univ : Finset (Fin M)).powersetCard k).filter (fun S ↦ Disjoint W S) =
      (Finset.univ \ W).powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_sdiff]
    exact ⟨fun ⟨hc, hd⟩ ↦ ⟨hd.symm, hc⟩, fun ⟨hd, hc⟩ ↦ ⟨hc, hd.symm⟩⟩
  rw [heq, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin]

private lemma abnormal_pruned_pair {N D M : ℕ} [NeZero N] [NeZero D] [NeZero M]
    {ε γ lam : ℝ} (hε : 10 * ε < lam)
    {C : Fin N → Fin D → Fin M} (hC : IsAbnormalConductor γ lam C)
    (hUnif : Computability.statisticalDistance
      ((PMF.uniformFintype (Fin N × Fin D)).map (fun p ↦ C p.1 p.2))
      (PMF.uniformFintype (Fin M)) ≤ ε) :
    let β : ℝ := lam / 5 - ε
    let k : ℕ := Nat.ceil (lam * (M : ℝ))
    let Ω : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard k
    ∃ (B : Finset (Fin M)) (G : Finset (Fin N)), (N : ℝ) / 2 ≤ (G.card : ℝ) ∧
      (∀ z ∉ B, ((Finset.univ.filter fun p : Fin N × Fin D ↦ C p.1 p.2 = z).card : ℝ) <
        (N : ℝ) * (D : ℝ) / (β * (M : ℝ))) ∧
      γ * (Ω.card : ℝ) <
        ((Ω.filter fun S ↦ ∀ x ∈ G, ∃ j : Fin D, C x j ∈ S \ B).card : ℝ) := by
  classical
  have hε0 : 0 ≤ ε := (Computability.statisticalDistance_nonneg _ _).trans hUnif
  have hlam0 : 0 < lam := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  let β : ℝ := lam / 5 - ε
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  let degRight : Fin M → ℕ := fun z ↦
    (Finset.univ.filter fun p : Fin N × Fin D ↦ C p.1 p.2 = z).card
  let B : Finset (Fin M) := Finset.univ.filter fun z : Fin M ↦
    ((N : ℝ) * (D : ℝ)) / (β * (M : ℝ)) ≤ (degRight z : ℝ)
  have hB_card : (B.card : ℝ) ≤ β * (M : ℝ) := by
    have hsum_all : ∑ z : Fin M, degRight z = N * D := by
      simp_rw [degRight, Finset.card_filter]; rw [Finset.sum_comm]; simp [Fintype.card_prod]
    have hsum_B : ∑ z ∈ B, (degRight z : ℝ) ≤ (N : ℝ) * (D : ℝ) := by
      have hle : ∑ z ∈ B, degRight z ≤ ∑ z : Fin M, degRight z :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ B)
      exact_mod_cast (hle.trans_eq hsum_all)
    have hlow_B : (B.card : ℝ) * (((N : ℝ) * (D : ℝ)) / (β * (M : ℝ))) ≤
        ∑ z ∈ B, (degRight z : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun z hz ↦ (Finset.mem_filter.mp hz).2
    have hle1 : (B.card : ℝ) * (((N : ℝ) * (D : ℝ)) / (β * (M : ℝ))) ≤
        (β * (M : ℝ)) * (((N : ℝ) * (D : ℝ)) / (β * (M : ℝ))) := by
      refine hlow_B.trans (hsum_B.trans_eq ?_)
      field_simp [(mul_pos hβ_pos hMpos).ne']
    exact le_of_mul_le_mul_right hle1 (by positivity)
  have hprobB : ((Finset.univ.filter fun p : Fin N × Fin D ↦ C p.1 p.2 ∈ B).card : ℝ) /
      ((N : ℝ) * (D : ℝ)) ≤ lam / 5 := by
    have hsub := abs_sum_toReal_sub_le_statisticalDistance
      ((PMF.uniformFintype (Fin N × Fin D)).map fun p ↦ C p.1 p.2)
      (PMF.uniformFintype (Fin M)) B
    rw [sum_toReal_map_uniformFintype, sum_toReal_uniformFintype, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at hsub
    have hle := (abs_le.mp (hsub.trans hUnif)).2
    have hBM : (B.card : ℝ) / (M : ℝ) ≤ β := (div_le_iff₀ hMpos).mpr hB_card
    dsimp only [β] at hBM; linarith
  let degB : Fin N → ℕ := fun x ↦ (Finset.univ.filter fun j : Fin D ↦ C x j ∈ B).card
  have hsum_degB : ∑ x : Fin N, (degB x : ℝ) ≤ (lam / 5) * ((N : ℝ) * (D : ℝ)) := by
    have heq : ∑ x : Fin N, degB x =
        (Finset.univ.filter fun p : Fin N × Fin D ↦ C p.1 p.2 ∈ B).card := by
      simp_rw [degB, Finset.card_filter, Fintype.sum_prod_type]
    calc ∑ x : Fin N, (degB x : ℝ)
        = ((∑ x : Fin N, degB x : ℕ) : ℝ) := by push_cast; rfl
      _ = ((Finset.univ.filter fun p : Fin N × Fin D ↦ C p.1 p.2 ∈ B).card : ℝ) := by rw [heq]
      _ ≤ (lam / 5) * ((N : ℝ) * (D : ℝ)) := (div_le_iff₀ (mul_pos hNpos hDpos)).mp hprobB
  let G : Finset (Fin N) := Finset.univ.filter fun x : Fin N ↦
    (degB x : ℝ) ≤ 2 * (lam / 5) * (D : ℝ)
  have hG_ge : (N : ℝ) / 2 ≤ (G.card : ℝ) := by
    by_cases hGc : Gᶜ.Nonempty
    · have hlt : (Gᶜ.card : ℝ) * (2 * (lam / 5) * (D : ℝ)) < ∑ x ∈ Gᶜ, (degB x : ℝ) := by
        have := Finset.sum_lt_sum_of_nonempty hGc fun x hx ↦ lt_of_not_ge fun h ↦
          (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simpa [Finset.sum_const, nsmul_eq_mul] using this
      have hsub : ∑ x ∈ Gᶜ, (degB x : ℝ) ≤ ∑ x : Fin N, (degB x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
      have hcard : (G.card : ℝ) + (Gᶜ.card : ℝ) = (N : ℝ) := by
        exact_mod_cast (Finset.card_add_card_compl G).trans (Fintype.card_fin N)
      have hlt3 := lt_of_mul_lt_mul_right (by linarith :
        (2 * (Gᶜ.card : ℝ)) * ((lam / 5) * (D : ℝ)) < (N : ℝ) * ((lam / 5) * (D : ℝ)))
        (by positivity)
      linarith
    · have hGu : G = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by_contra fun hx ↦
        hGc ⟨x, Finset.mem_compl.mpr hx⟩
      rw [hGu, Finset.card_univ, Fintype.card_fin]; linarith
  set k : ℕ := Nat.ceil (lam * (M : ℝ))
  let Ω : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard k
  have hAbn := isAbnormalConductor_iff.mp hC
  change ((Ω.filter fun S ↦ ∃ x : Fin N, mostlyMisses C S x).card : ℝ) <
    (1 - γ) * (Ω.card : ℝ) at hAbn
  have hsub_miss : Ω.filter (fun S ↦ ∃ x ∈ G, totallyMisses C (S \ B) x) ⊆
      Ω.filter (fun S ↦ ∃ x : Fin N, mostlyMisses C S x) := by
    intro S hS; obtain ⟨hSΩ, x, hxG, hxmiss⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨hSΩ, x, ?_⟩; rw [mostlyMisses_iff]
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hSΩ).2
    have hxB : (degB x : ℝ) ≤ 2 * (lam / 5) * (D : ℝ) := (Finset.mem_filter.mp hxG).2
    have hsub_j : (Finset.univ.filter fun j : Fin D ↦ C x j ∈ S) ⊆
        (Finset.univ.filter fun j : Fin D ↦ C x j ∈ B) := fun j hj ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; by_contra hjB
      exact (totallyMisses_iff.mp hxmiss j)
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj).2, hjB⟩)
    have hle_j : ((Finset.univ.filter fun j : Fin D ↦ C x j ∈ S).card : ℝ) ≤ (degB x : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_j
    have hlam_le_k : lam ≤ (S.card : ℝ) / (M : ℝ) := by
      rw [hScard, le_div_iff₀ hMpos]; exact Nat.le_ceil _
    nlinarith
  have hcomp : ((Ω.filter fun S ↦ ∃ x ∈ G, totallyMisses C (S \ B) x).card : ℝ) +
      ((Ω.filter fun S ↦ ∀ x ∈ G, ∃ j : Fin D, C x j ∈ S \ B).card : ℝ) = (Ω.card : ℝ) := by
    have heq : Ω.filter (fun S ↦ ∀ x ∈ G, ∃ j : Fin D, C x j ∈ S \ B) =
        Ω.filter fun S ↦ ¬ ∃ x ∈ G, totallyMisses C (S \ B) x := by
      ext S; simp [totallyMisses_iff]
    rw [heq]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Ω)
      (p := fun S ↦ ∃ x ∈ G, totallyMisses C (S \ B) x)
  have hle1 : ((Ω.filter fun S ↦ ∃ x ∈ G, totallyMisses C (S \ B) x).card : ℝ) ≤
      ((Ω.filter fun S ↦ ∃ x : Fin N, mostlyMisses C S x).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_miss
  refine ⟨B, G, hG_ge, fun z hzB ↦ ?_, by linarith⟩
  by_contra hge; push Not at hge
  exact hzB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)

private lemma bad_pairs_card_le {N D M : ℕ} [NeZero D] {β : ℝ} (hβ_pos : 0 < β)
    (hMpos : (0 : ℝ) < M) (C : Fin N → Fin D → Fin M) (B : Finset (Fin M)) (G : Finset (Fin N))
    (hB_deg : ∀ z ∉ B, ((Finset.univ.filter fun p : Fin N × Fin D ↦ C p.1 p.2 = z).card : ℝ) <
      (N : ℝ) * (D : ℝ) / (β * (M : ℝ))) :
    let U : Fin N → Finset (Fin M) := fun x ↦ (Finset.univ.image (C x)) \ B
    (((G ×ˢ G).filter fun xx' : Fin N × Fin N ↦ ¬ Disjoint (U xx'.1) (U xx'.2)).card : ℝ) ≤
      (N : ℝ) ^ 2 * (D : ℝ) ^ 2 / (β * (M : ℝ)) := by
  classical
  intro U
  have hU_card : ∀ x : Fin N, (U x).card ≤ D := fun x ↦
    (Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_image_le).trans_eq (by simp))
  have hrow : ∀ x : Fin N, ((G.filter fun x' ↦ ¬ Disjoint (U x) (U x')).card : ℝ) ≤
      (D : ℝ) * ((N : ℝ) * (D : ℝ) / (β * (M : ℝ))) := fun x ↦ by
    have hsub : G.filter (fun x' ↦ ¬ Disjoint (U x) (U x')) ⊆
        (U x).biUnion fun z ↦ Finset.univ.filter fun x' : Fin N ↦ ∃ j' : Fin D, C x' j' = z := by
      intro x' hx'
      obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hx').2
      rw [Finset.mem_biUnion]; refine ⟨z, hz1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hz2).1
      exact ⟨j', hj'⟩
    have hz_le : ∀ z ∈ U x, ((Finset.univ.filter fun x' : Fin N ↦
        ∃ j' : Fin D, C x' j' = z).card : ℝ) ≤ (N : ℝ) * (D : ℝ) / (β * (M : ℝ)) := fun z hz ↦ by
      have hinj : (Finset.univ.filter fun x' : Fin N ↦ ∃ j' : Fin D, C x' j' = z).card ≤
          (Finset.univ.filter fun p : Fin N × Fin D ↦ C p.1 p.2 = z).card := by
        refine Finset.card_le_card_of_injOn
          (fun x' ↦ (x', if h : ∃ j' : Fin D, C x' j' = z then Classical.choose h else 0))
          (fun x' hx' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hex := (Finset.mem_filter.mp hx').2
            dsimp only; rw [dite_eq_left hex]; exact Classical.choose_spec hex⟩)
          (fun a _ b _ hab ↦ (Prod.ext_iff.mp hab).1)
      exact (Nat.cast_le (α := ℝ).mpr hinj).trans (hB_deg z (Finset.mem_sdiff.mp hz).2).le
    have hcard_le : ((G.filter fun x' ↦ ¬ Disjoint (U x) (U x')).card : ℝ) ≤
        ∑ z ∈ U x, ((Finset.univ.filter fun x' : Fin N ↦ ∃ j' : Fin D, C x' j' = z).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine hcard_le.trans ?_
    calc ∑ z ∈ U x, ((Finset.univ.filter fun x' : Fin N ↦ ∃ j' : Fin D, C x' j' = z).card : ℝ)
        ≤ ∑ _z ∈ U x, ((N : ℝ) * (D : ℝ) / (β * (M : ℝ))) := Finset.sum_le_sum hz_le
      _ = ((U x).card : ℝ) * ((N : ℝ) * (D : ℝ) / (β * (M : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * ((N : ℝ) * (D : ℝ) / (β * (M : ℝ))) := by
          gcongr; exact_mod_cast hU_card x
  have hsum_rows : (((G ×ˢ G).filter fun xx' : Fin N × Fin N ↦
      ¬ Disjoint (U xx'.1) (U xx'.2)).card : ℝ) =
      ∑ x ∈ G, ((G.filter fun x' ↦ ¬ Disjoint (U x) (U x')).card : ℝ) := by
    rw [Finset.card_filter, Finset.sum_product, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.card_filter, Nat.cast_sum]
  rw [hsum_rows]
  calc ∑ x ∈ G, ((G.filter fun x' ↦ ¬ Disjoint (U x) (U x')).card : ℝ)
      ≤ ∑ _x ∈ G, (D : ℝ) * ((N : ℝ) * (D : ℝ) / (β * (M : ℝ))) :=
        Finset.sum_le_sum fun x _ ↦ hrow x
    _ = (G.card : ℝ) * ((D : ℝ) * ((N : ℝ) * (D : ℝ) / (β * (M : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * ((D : ℝ) * ((N : ℝ) * (D : ℝ) / (β * (M : ℝ)))) := by
        gcongr; exact_mod_cast (G.card_le_univ.trans_eq (Fintype.card_fin N))
    _ = (N : ℝ) ^ 2 * (D : ℝ) ^ 2 / (β * (M : ℝ)) := by ring

private lemma abnormal_exp_bound_of_pruned {N D M : ℕ} [NeZero N] [NeZero D] [NeZero M]
    {ε γ lam : ℝ} (hε0 : 0 ≤ ε) (hε : 10 * ε < lam) (hlam : lam < 1 / 2) (hγ : 0 < γ)
    (hlamM : 16 < lam * (M : ℝ)) (hDbig : (D : ℝ) ≤ (M : ℝ) / 4)
    (C : Fin N → Fin D → Fin M) (B : Finset (Fin M)) (G : Finset (Fin N))
    (hG_ge : (N : ℝ) / 2 ≤ (G.card : ℝ))
    (hB_deg : ∀ z ∉ B, ((Finset.univ.filter fun p : Fin N × Fin D ↦ C p.1 p.2 = z).card : ℝ) <
      (N : ℝ) * (D : ℝ) / ((lam / 5 - ε) * (M : ℝ)))
    (hpr_zero_gt : γ * (((Finset.univ : Finset (Fin M)).powersetCard
        (Nat.ceil (lam * (M : ℝ)))).card : ℝ) <
      ((((Finset.univ : Finset (Fin M)).powersetCard (Nat.ceil (lam * (M : ℝ)))).filter
        fun S ↦ ∀ x ∈ G, ∃ j : Fin D, C x j ∈ S \ B).card : ℝ)) :
    lam * γ * (M : ℝ) ≤ 40 * (D : ℝ) ^ 2 * Real.exp (10 * lam * (D : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  let β : ℝ := lam / 5 - ε
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  set k : ℕ := Nat.ceil (lam * (M : ℝ))
  have hk_le : k ≤ M := Nat.ceil_le.mpr (by nlinarith)
  let Ω : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard k
  have hΩ_ne : Ω.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hk_le
  have hΩ_pos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hΩ_ne.card_pos
  have hΩ_eq : Ω.card = M.choose k := by
    simp [Ω, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let U : Fin N → Finset (Fin M) := fun x ↦ (Finset.univ.image (C x)) \ B
  have hU_card : ∀ x : Fin N, (U x).card ≤ D := fun x ↦
    (Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_image_le).trans_eq (by simp))
  have hmiss_iff : ∀ (x : Fin N) (S : Finset (Fin M)),
      totallyMisses C (S \ B) x ↔ Disjoint (U x) S := fun x S ↦ by
    rw [totallyMisses_iff, Finset.disjoint_left]
    refine ⟨fun h z hzU hzS ↦ ?_, fun h j hjSB ↦ ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hzU).1
      exact h j (Finset.mem_sdiff.mpr ⟨hzS, (Finset.mem_sdiff.mp hzU).2⟩)
    · obtain ⟨hjS, hjB⟩ := Finset.mem_sdiff.mp hjSB
      exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hjB⟩) hjS
  have hfx_eq : ∀ x : Fin N, (Ω.filter fun S ↦ totallyMisses C (S \ B) x).card =
      (M - (U x).card).choose k := fun x ↦ by
    rw [← filter_powersetCard_disjoint_card (U x)]; congr 1; ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Ω,
      hmiss_iff x S]
  let p : ℝ := Real.exp (-5 * lam * (D : ℝ))
  have hp_pos : 0 < p := Real.exp_pos _
  have hi_half : ∀ i : ℕ, i < k → (M : ℝ) / 2 < (M : ℝ) - i := fun i hik ↦ by
    nlinarith [Nat.lt_ceil.mp hik]
  have hchoose_ge : ∀ W : Finset (Fin M), W.card ≤ D →
      p ≤ ((M - W.card).choose k : ℝ) / (M.choose k : ℝ) := fun W hW ↦ by
    have hk_lt : (k : ℝ) < lam * (M : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
    have h4k_le : 4 * (k : ℝ) / (M : ℝ) ≤ 5 * lam := (div_le_iff₀ hMpos).mpr (by linarith)
    have hexp_le : p ≤ Real.exp (-4 * (k : ℝ) * (D : ℝ) / (M : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right h4k_le (Nat.cast_nonneg D)
      rw [show -5 * lam * (D : ℝ) = -(5 * lam * (D : ℝ)) by ring,
        show -4 * (k : ℝ) * (D : ℝ) / (M : ℝ) = -(4 * (k : ℝ) * (D : ℝ) / (M : ℝ)) by ring,
        neg_le_neg_iff]
      linarith [show 4 * (k : ℝ) / (M : ℝ) * (D : ℝ) = 4 * (k : ℝ) * (D : ℝ) / (M : ℝ) by ring]
    have hch : (M - D).choose k ≤ (M - W.card).choose k :=
      Nat.choose_le_choose k (Nat.sub_le_sub_left hW M)
    exact hexp_le.trans ((choose_sub_div_choose_ge_exp (NeZero.pos M) hk_le hDbig hi_half).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hch) (Nat.cast_nonneg _)))
  have h2m := second_moment_zero_prob_le Ω hΩ_ne G (fun x S ↦ totallyMisses C (S \ B) x)
  dsimp only at h2m
  have hfilt_zero : (Ω.filter fun S ↦
      ∑ x ∈ G, (if totallyMisses C (S \ B) x then (1 : ℝ) else 0) = 0) =
      Ω.filter fun S ↦ ∀ x ∈ G, ∃ j : Fin D, C x j ∈ S \ B := by
    ext S; simp only [Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ by split_ifs <;> norm_num)]
    refine forall₂_congr fun x _ ↦ ?_
    by_cases h : totallyMisses C (S \ B) x
    · have h' := h; rw [totallyMisses_iff] at h'
      simp only [h, ↓reduceIte, one_ne_zero, false_iff, not_exists]; exact h'
    · have h' := h; rw [totallyMisses_iff] at h'; push Not at h'
      simp only [h, ↓reduceIte, true_iff]; exact h'
  have hμ_ge : (G.card : ℝ) * p ≤
      ∑ x ∈ G, ((Ω.filter fun S ↦ totallyMisses C (S \ B) x).card : ℝ) / (Ω.card : ℝ) := by
    calc (G.card : ℝ) * p = ∑ _x ∈ G, p := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ ↦ by
          rw [hfx_eq, hΩ_eq]; exact hchoose_ge (U x) (hU_card x)
  have hG_ne : G.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ).mp (by linarith))
  have hGp_pos : 0 < ((G.card : ℝ) * p) ^ 2 :=
    pow_pos (mul_pos (Nat.cast_pos.mpr hG_ne.card_pos) hp_pos) 2
  have hLHS_gt : γ * ((G.card : ℝ) * p) ^ 2 <
      ((Ω.filter fun S ↦
        ∑ x ∈ G, (if totallyMisses C (S \ B) x then (1 : ℝ) else 0) = 0).card : ℝ) / (Ω.card : ℝ) *
        (∑ x ∈ G, ((Ω.filter fun S ↦ totallyMisses C (S \ B) x).card : ℝ) / (Ω.card : ℝ)) ^ 2 := by
    rw [hfilt_zero]
    have hprob_gt : γ < ((Ω.filter fun S ↦
        ∀ x ∈ G, ∃ j : Fin D, C x j ∈ S \ B).card : ℝ) / (Ω.card : ℝ) :=
      (lt_div_iff₀ hΩ_pos).mpr hpr_zero_gt
    have hsq_le : ((G.card : ℝ) * p) ^ 2 ≤
        (∑ x ∈ G, ((Ω.filter fun S ↦ totallyMisses C (S \ B) x).card : ℝ) / (Ω.card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp_pos.le) hμ_ge 2
    exact (mul_lt_mul_of_pos_right hprob_gt hGp_pos).trans_le
      (mul_le_mul_of_nonneg_left hsq_le (div_nonneg (Nat.cast_nonneg _) hΩ_pos.le))
  have hRHS_le : ∑ x ∈ G, ∑ x' ∈ G,
      (((Ω.filter fun S ↦ totallyMisses C (S \ B) x ∧ totallyMisses C (S \ B) x').card : ℝ) /
        (Ω.card : ℝ) -
        ((Ω.filter fun S ↦ totallyMisses C (S \ B) x).card : ℝ) / (Ω.card : ℝ) *
          (((Ω.filter fun S ↦ totallyMisses C (S \ B) x').card : ℝ) / (Ω.card : ℝ))) ≤
      (((G ×ˢ G).filter fun xx' : Fin N × Fin N ↦ ¬ Disjoint (U xx'.1) (U xx'.2)).card : ℝ) := by
    calc _ ≤ ∑ x ∈ G, ∑ x' ∈ G, if ¬ Disjoint (U x) (U x') then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' _ ↦ ?_
          by_cases hdisj : Disjoint (U x) (U x')
          · rw [ite_eq_right (not_not.mpr hdisj)]
            have hfx2 : (Ω.filter fun S ↦
                totallyMisses C (S \ B) x ∧ totallyMisses C (S \ B) x').card =
                (M - ((U x).card + (U x').card)).choose k := by
              rw [← Finset.card_union_of_disjoint hdisj,
                ← filter_powersetCard_disjoint_card (U x ∪ U x')]
              congr 1; ext S
              simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
                hmiss_iff x S, hmiss_iff x' S, Finset.disjoint_union_left, Ω]
            rw [hfx_eq, hfx_eq, hfx2, hΩ_eq]
            have hch : ((M.choose k : ℝ) * ((M - ((U x).card + (U x').card)).choose k : ℝ)) ≤
                (((M - (U x).card).choose k : ℝ) * ((M - (U x').card).choose k : ℝ)) := by
              exact_mod_cast choose_mul_choose_sub_add_le M (U x).card (U x').card k
            have hch_pos : (0 : ℝ) < (M.choose k : ℝ) := by rw [← hΩ_eq]; exact hΩ_pos
            rw [sub_nonpos, div_mul_div_comm, div_le_div_iff₀ hch_pos (mul_pos hch_pos hch_pos)]
            nlinarith [hch]
          · rw [ite_eq_left hdisj]
            have hle1 : ((Ω.filter fun S ↦
                totallyMisses C (S \ B) x ∧ totallyMisses C (S \ B) x').card : ℝ) /
                (Ω.card : ℝ) ≤ 1 :=
              (div_le_one hΩ_pos).mpr (by exact_mod_cast Finset.card_filter_le Ω _)
            linarith [show 0 ≤ ((Ω.filter fun S ↦ totallyMisses C (S \ B) x).card : ℝ) /
              (Ω.card : ℝ) * (((Ω.filter fun S ↦ totallyMisses C (S \ B) x').card : ℝ) /
                (Ω.card : ℝ)) by positivity]
      _ = (((G ×ˢ G).filter fun xx' : Fin N × Fin N ↦
            ¬ Disjoint (U xx'.1) (U xx'.2)).card : ℝ) := by
          rw [Finset.card_filter, Finset.sum_product, Nat.cast_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by
            rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun x' _ ↦ by split_ifs <;> simp
  have hbad := bad_pairs_card_le hβ_pos hMpos C B G hB_deg
  dsimp only at hbad
  have hG_sq : (N : ℝ) ^ 2 / 4 ≤ (G.card : ℝ) ^ 2 := by nlinarith
  have hcomb : γ * ((N : ℝ) ^ 2 / 4) * p ^ 2 < (N : ℝ) ^ 2 * (D : ℝ) ^ 2 / (β * (M : ℝ)) := by
    have h1 : γ * ((N : ℝ) ^ 2 / 4) * p ^ 2 ≤ γ * ((G.card : ℝ) * p) ^ 2 :=
      (by gcongr : γ * ((N : ℝ) ^ 2 / 4) * p ^ 2 ≤ γ * (G.card : ℝ) ^ 2 * p ^ 2).trans_eq (by ring)
    exact h1.trans_lt (hLHS_gt.trans_le (h2m.trans (hRHS_le.trans hbad)))
  have hcancel : (1 / 4 : ℝ) * γ * p ^ 2 < (D : ℝ) ^ 2 / (β * (M : ℝ)) :=
    lt_of_mul_lt_mul_right (by calc ((1 / 4 : ℝ) * γ * p ^ 2) * (N : ℝ) ^ 2
        = γ * ((N : ℝ) ^ 2 / 4) * p ^ 2 := by ring
      _ < (N : ℝ) ^ 2 * (D : ℝ) ^ 2 / (β * (M : ℝ)) := hcomb
      _ = (D : ℝ) ^ 2 / (β * (M : ℝ)) * (N : ℝ) ^ 2 := by ring) (pow_pos hNpos 2).le
  have hexp_sq : p ^ 2 = (Real.exp (10 * lam * (D : ℝ)))⁻¹ := by
    dsimp [p]; rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  rw [hexp_sq, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (mul_pos hβ_pos hMpos)] at hcancel
  have hcancel' : β * γ * (M : ℝ) < 4 * (D : ℝ) ^ 2 * Real.exp (10 * lam * (D : ℝ)) := by
    linarith [show 1 / 4 * γ * (β * (M : ℝ)) = (1 / 4 : ℝ) * (β * γ * (M : ℝ)) by ring]
  have h2 : lam * γ * (M : ℝ) < 10 * (β * γ * (M : ℝ)) := by
    have : 0 < γ * (M : ℝ) := mul_pos hγ hMpos
    dsimp only [β]; nlinarith
  linarith

private lemma abnormal_min_of_exp_bound {D M : ℕ} (hDpos : (0 : ℝ) < D) {γ lam : ℝ}
    (hlam0 : 0 < lam) (hγ : 0 < γ) (hMpos : (0 : ℝ) < M)
    (hM_bound : lam * γ * (M : ℝ) ≤ 40 * (D : ℝ) ^ 2 * Real.exp (10 * lam * (D : ℝ))) :
    min ((1 / (20 * lam)) * Real.log (lam * γ * (M : ℝ)))
        ((1 / 7 : ℝ) * (lam * γ * (M : ℝ)) ^ (1 / 4 : ℝ)) ≤ (D : ℝ) := by
  let R : ℝ := lam * γ * (M : ℝ)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hsplit : Real.sqrt R ≤ 40 * (D : ℝ) ^ 2 ∨ Real.sqrt R ≤ Real.exp (10 * lam * (D : ℝ)) := by
    by_contra hboth; push Not at hboth
    have : 40 * (D : ℝ) ^ 2 * Real.exp (10 * lam * (D : ℝ)) < Real.sqrt R * Real.sqrt R := by
      nlinarith [Real.sqrt_pos.mpr hR_pos, Real.exp_pos (10 * lam * (D : ℝ))]
    rw [Real.mul_self_sqrt hR_pos.le] at this; linarith
  rcases hsplit with hpoly | hexp
  · refine (min_le_right _ _).trans ?_
    have hR4 : R ^ (1 / 4 : ℝ) ≤ Real.sqrt 40 * (D : ℝ) := by
      have hsq : R ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt R) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hR_pos.le]; norm_num
      rw [hsq, show Real.sqrt 40 * (D : ℝ) = Real.sqrt (40 * (D : ℝ) ^ 2) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hDpos.le]]
      exact Real.sqrt_le_sqrt hpoly
    have hsqrt40 : Real.sqrt 40 ≤ 7 := by rw [Real.sqrt_le_iff]; norm_num
    nlinarith [Real.rpow_nonneg hR_pos.le (1 / 4 : ℝ)]
  · refine (min_le_left _ _).trans ?_
    have hlog : Real.log (Real.sqrt R) ≤ 10 * lam * (D : ℝ) :=
      (Real.log_le_iff_le_exp (Real.sqrt_pos.mpr hR_pos)).mpr hexp
    rw [Real.sqrt_eq_rpow, Real.log_rpow hR_pos] at hlog
    rw [show (1 / (20 * lam)) * Real.log R = ((1 / 2 : ℝ) * Real.log R) / (10 * lam) by
      field_simp [hlam0.ne']; ring]
    exact (div_le_iff₀ (by positivity : 0 < 10 * lam)).mpr (by linarith)

/-- **Lemma 2 (`mergerlowerbound.tex`, lines 120–128, natural-logarithm form)**: if
`C : Fin N → Fin D → Fin M` is `(γ, λ)`-abnormal (`0 < γ`, `10 * ε < λ < 1 / 2`) and `C(X, J)`
is `ε`-close to uniform on `Fin M`, then
`D ≥ min ((1 / (20 * λ)) * Real.log (λ * γ * M)) ((1 / 7) * (λ * γ * M) ^ (1 / 4 : ℝ))`. -/
theorem conductor_seed_lower_bound_of_isAbnormalConductor_log
    {N D M : ℕ} [NeZero N] [NeZero D] [NeZero M] {ε γ lam : ℝ}
    (hε : 10 * ε < lam) (hlam : lam < 1 / 2) (hγ : 0 < γ)
    {C : Fin N → Fin D → Fin M} (hC : IsAbnormalConductor γ lam C)
    (hUnif : Computability.statisticalDistance
      ((PMF.uniformFintype (Fin N × Fin D)).map (fun p ↦ C p.1 p.2))
      (PMF.uniformFintype (Fin M)) ≤ ε) :
    min ((1 / (20 * lam)) * Real.log (lam * γ * (M : ℝ)))
        ((1 / 7 : ℝ) * (lam * γ * (M : ℝ)) ^ (1 / 4 : ℝ)) ≤ (D : ℝ) := by
  classical
  have hε0 : 0 ≤ ε := (Computability.statisticalDistance_nonneg _ _).trans hUnif
  have hlam0 : 0 < lam := by linarith
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast NeZero.pos D
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hk_le : Nat.ceil (lam * (M : ℝ)) ≤ M := Nat.ceil_le.mpr (by nlinarith)
  have hγ1 : γ < 1 := by
    let Ω := (Finset.univ : Finset (Fin M)).powersetCard (Nat.ceil (lam * (M : ℝ)))
    have hΩ_pos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr (by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; exact Nat.choose_pos hk_le)
    have hlt := isAbnormalConductor_iff.mp hC
    change _ < (1 - γ) * (Ω.card : ℝ) at hlt
    nlinarith [Nat.cast_nonneg (α := ℝ)
      (Ω.filter fun S ↦ ∃ x : Fin N, mostlyMisses C S x).card]
  by_cases hsmall : lam * γ * (M : ℝ) ≤ 16
  · have hr4 : (lam * γ * (M : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow (by positivity) hsmall (by norm_num)).trans_eq <| by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two]; norm_num
    exact (min_le_right _ _).trans (by linarith)
  · push Not at hsmall
    by_cases hDbig : (M : ℝ) / 4 < (D : ℝ)
    · have hlamγ : lam * γ < 1 := by nlinarith
      have hr_lt_M : lam * γ * (M : ℝ) < (M : ℝ) := by nlinarith
      have hM_ge_pow : (M : ℝ) ^ (1 / 4 : ℝ) ≤ (M : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one _)
      have hr_le : (lam * γ * (M : ℝ)) ^ (1 / 4 : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hr_lt_M.le (by norm_num)
      exact (min_le_right _ _).trans (by linarith)
    · push Not at hDbig
      obtain ⟨B, G, hG_ge, hB_deg, hpr_zero_gt⟩ := abnormal_pruned_pair hε hC hUnif
      exact abnormal_min_of_exp_bound hDpos hlam0 hγ hMpos
        (abnormal_exp_bound_of_pruned hε0 hε hlam hγ (by nlinarith) hDbig C B G hG_ge hB_deg
          hpr_zero_gt)

/-- **Lemma 2 (`mergerlowerbound.tex`, lines 120–128, base-2 logarithm form)**: under the
hypotheses of `conductor_seed_lower_bound_of_isAbnormalConductor_log`,
`D ≥ min ((1 / (40 * λ)) * Real.logb 2 (λ * γ * M)) ((1 / 7) * (λ * γ * M) ^ (1 / 4 : ℝ))`. -/
theorem conductor_seed_lower_bound_of_isAbnormalConductor
    {N D M : ℕ} [NeZero N] [NeZero D] [NeZero M] {ε γ lam : ℝ}
    (hε : 10 * ε < lam) (hlam : lam < 1 / 2) (hγ : 0 < γ)
    {C : Fin N → Fin D → Fin M} (hC : IsAbnormalConductor γ lam C)
    (hUnif : Computability.statisticalDistance
      ((PMF.uniformFintype (Fin N × Fin D)).map (fun p ↦ C p.1 p.2))
      (PMF.uniformFintype (Fin M)) ≤ ε) :
    min ((1 / (40 * lam)) * Real.logb 2 (lam * γ * (M : ℝ)))
        ((1 / 7 : ℝ) * (lam * γ * (M : ℝ)) ^ (1 / 4 : ℝ)) ≤ (D : ℝ) := by
  have hlog := conductor_seed_lower_bound_of_isAbnormalConductor_log hε hlam hγ hC hUnif
  have hlam0 : 0 < lam := by linarith [(Computability.statisticalDistance_nonneg _ _).trans hUnif]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast NeZero.pos D
  rcases le_or_gt (lam * γ * (M : ℝ)) 1 with hr1 | hr1
  · have hlogb_le : Real.logb 2 (lam * γ * (M : ℝ)) ≤ 0 :=
      Real.logb_nonpos one_lt_two (by positivity) hr1
    exact (min_le_left _ _).trans
      ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hlogb_le).trans (by linarith))
  · have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogb_pos : 0 < Real.logb 2 (lam * γ * (M : ℝ)) := Real.logb_pos one_lt_two hr1
    have hle_log : (1 / (40 * lam)) * Real.logb 2 (lam * γ * (M : ℝ)) ≤
        (1 / (20 * lam)) * Real.log (lam * γ * (M : ℝ)) := by
      have hlog_eq : Real.log (lam * γ * (M : ℝ)) =
          Real.log 2 * Real.logb 2 (lam * γ * (M : ℝ)) := by
        rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
      have hcoef : (1 / (40 * lam)) ≤ (1 / (20 * lam)) * Real.log 2 :=
        (show 1 / (40 * lam) = (1 / (20 * lam)) * (1 / 2) by
          field_simp [hlam0.ne']; ring).trans_le
            (mul_le_mul_of_nonneg_left hlog2_ge (by positivity))
      rw [hlog_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef hlogb_pos.le
    exact (min_le_min hle_log le_rfl).trans hlog

end AbnormalStructure

/-! ### Main seed-length lower bounds (Section 4.3, Theorem 4, `mergerlowerbound.tex`) -/

section MergerLowerBoundTheorem

private lemma slice_unif_dist_le_of_weak {N D M : ℕ} [NeZero N] [NeZero D] [NeZero M]
    {ε : ℝ} {E : (Fin 2 → Fin N) → Fin D → Fin M} (hE : IsWeakExtractingMergerOn ε E)
    (y : Fin N) :
    Computability.statisticalDistance
      ((PMF.uniformFintype (Fin N × Fin D)).map (fun p ↦ E ![p.1, y] p.2))
      (PMF.uniformFintype (Fin M)) ≤ ε := by
  have hdist := hE (pairFirstSource fun _ ↦ y) (isSomewhereRandomSource_pairFirstSource _)
  have hmap : ((pairFirstSource fun _ ↦ y).bind fun x ↦
      (PMF.uniformFintype (Fin D)).map fun j ↦ E x j) =
      (PMF.uniformFintype (Fin N × Fin D)).map fun p : Fin N × Fin D ↦ E ![p.1, y] p.2 := by
    rw [pairFirstSource_def, PMF.bind_map]
    exact bind_uniform_prod_eq_map fun x j ↦ E ![x, y] j
  rwa [hmap] at hdist

private lemma alphabet_merger_lower_bound_of_ge {N D M : ℕ} [NeZero N] [NeZero D] [NeZero M]
    {ε ε_w : ℝ} (hε0 : 0 < ε) (hε_lt : ε < 1 / 40) (hεw_lt : ε_w < 2 * ε)
    {E : (Fin 2 → Fin N) → Fin D → Fin M} (hEw : IsWeakExtractingMergerOn ε_w E)
    (hbig : (M : ℝ) ^ (-(1 / 10 : ℝ)) ≤ ε) :
    (1 / (400 * ε)) * Real.log (20 * ε ^ 2 * (M : ℝ)) ≤ (D : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hlam_lt : 20 * ε < 1 / 2 := by linarith
  have h10ε : 10 * ε_w < 20 * ε := by linarith
  obtain ⟨y, hy⟩ := exists_slice_isAbnormalConductor (lam := 20 * ε)
    hε0 (by linarith) (hlam_lt.le.trans (by norm_num)) hEw
  have hstruct := conductor_seed_lower_bound_of_isAbnormalConductor_log h10ε hlam_lt hε0 hy
    (slice_unif_dist_le_of_weak hEw y)
  rw [show 1 / (20 * (20 * ε)) = 1 / (400 * ε) by ring,
    show (20 * ε) * ε * (M : ℝ) = 20 * ε ^ 2 * (M : ℝ) by ring] at hstruct
  let x : ℝ := (M : ℝ) ^ (1 / 10 : ℝ)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hMpos _
  have hM_eq : (M : ℝ) = x ^ (10 : ℝ) := by
    dsimp [x]; rw [← Real.rpow_mul hMpos.le]; norm_num
  have hx_inv : x⁻¹ = (M : ℝ) ^ (-(1 / 10 : ℝ)) := by
    dsimp [x]; rw [← Real.rpow_neg hMpos.le]
  have hε_inv : 1 / ε ≤ x := by
    have h1 := inv_anti₀ (Real.rpow_pos_of_pos hMpos _) hbig
    rwa [← hx_inv, inv_inv, ← one_div] at h1
  have hx_gt1 : (40 : ℝ) < x := by linarith [(lt_div_iff₀ hε0).mpr (by linarith : 40 * ε < 1)]
  have hx2 : x ^ (-2 : ℝ) ≤ ε ^ 2 := by
    rw [Real.rpow_neg hx_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hx_pos.le) (by rwa [hx_inv]) 2
  have h20ε2 : 20 * ε ^ 2 < 1 := by nlinarith
  have hprod_lt : 20 * ε ^ 2 * (M : ℝ) ≤ x ^ (10 : ℝ) := by rw [← hM_eq]; nlinarith
  have hlog_lt : Real.log (20 * ε ^ 2 * (M : ℝ)) < 10 * x := by
    calc Real.log (20 * ε ^ 2 * (M : ℝ))
        ≤ Real.log (x ^ (10 : ℝ)) := Real.log_le_log (by positivity) hprod_lt
      _ = 10 * Real.log x := Real.log_rpow hx_pos 10
      _ < 10 * x := by linarith [Real.log_lt_sub_one_of_pos hx_pos (by linarith : x ≠ 1)]
  have hfirst_lt : (1 / (400 * ε)) * Real.log (20 * ε ^ 2 * (M : ℝ)) ≤ (1 / 40 : ℝ) * x ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (20 * ε ^ 2 * (M : ℝ)) := Real.log_nonneg <| by
      have h1 : 1 ≤ x ^ (8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have h20 : 20 * x ^ (8 : ℝ) = 20 * x ^ (-2 : ℝ) * x ^ (10 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hx_pos]; norm_num
      have hM_ge : 20 * x ^ (-2 : ℝ) * x ^ (10 : ℝ) ≤ 20 * ε ^ 2 * (M : ℝ) := by
        rw [hM_eq]; gcongr
      linarith
    calc (1 / (400 * ε)) * Real.log (20 * ε ^ 2 * (M : ℝ))
        ≤ (1 / 400 : ℝ) * x * (10 * x) := by
          rw [show 1 / (400 * ε) = (1 / 400 : ℝ) * (1 / ε) by ring]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hε_inv (by norm_num)) hlog_lt.le hlog_nn
            (by positivity)
      _ = (1 / 40 : ℝ) * x ^ 2 := by ring
  have hsecond_ge : (2 / 7 : ℝ) * x ^ 2 ≤ (1 / 7 : ℝ) * (20 * ε ^ 2 * (M : ℝ)) ^ (1 / 4 : ℝ) := by
    have hlow_prod : (2 * x ^ 2) ^ (4 : ℝ) ≤ 20 * ε ^ 2 * (M : ℝ) := by
      have h20 : (2 * x ^ 2) ^ (4 : ℝ) = 16 * x ^ (8 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg x), ← Real.rpow_natCast x 2,
          ← Real.rpow_mul hx_pos.le]; norm_num
      have h8 : 16 * x ^ (8 : ℝ) ≤ 20 * x ^ (-2 : ℝ) * x ^ (10 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hx_pos]; norm_num
        exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hx_pos.le 8)
      rw [h20, hM_eq]; exact h8.trans (by gcongr)
    have h4 : 2 * x ^ 2 ≤ (20 * ε ^ 2 * (M : ℝ)) ^ (1 / 4 : ℝ) :=
      ((by rw [← Real.rpow_mul (by positivity)]; norm_num :
        2 * x ^ 2 = ((2 * x ^ 2) ^ (4 : ℝ)) ^ (1 / 4 : ℝ)).trans_le
        (Real.rpow_le_rpow (by positivity) hlow_prod (by norm_num)))
    linarith
  have hmin_eq := min_eq_left (hfirst_lt.trans (by linarith [sq_nonneg x] :
    (1 / 40 : ℝ) * x ^ 2 ≤ (1 / 7 : ℝ) * (20 * ε ^ 2 * (M : ℝ)) ^ (1 / 4 : ℝ)))
  linarith

/-- **Theorem 4 (`mergerlowerbound.tex`, lines 10–20, weak alphabet form, `ε ≥ M ^ (-1 / 10)`)**:
for any `0 < ε < 1 / 40` and weak `ε`-extracting merger `E : (Fin 2 → Fin N) → Fin D → Fin M`, if
`ε ≥ M ^ (-1 / 10)`, then `D ≥ (1 / (400 * ε)) * Real.log (20 * ε ^ 2 * M)`. -/
theorem alphabet_merger_lower_bound_weak {N D M : ℕ} [NeZero N] [NeZero D] [NeZero M]
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 40)
    {E : (Fin 2 → Fin N) → Fin D → Fin M} (hE : IsWeakExtractingMergerOn ε E)
    (hbig : (M : ℝ) ^ (-(1 / 10 : ℝ)) ≤ ε) :
    (1 / (400 * ε)) * Real.log (20 * ε ^ 2 * (M : ℝ)) ≤ (D : ℝ) :=
  alphabet_merger_lower_bound_of_ge hε0 hε (by linarith) hE hbig

private lemma bitstring_lower_bound_large_eps {n d m : ℕ} {ε ε_w : ℝ} (hε0 : 0 < ε)
    (hε_lt : ε < 1 / 40) (hεw_lt : ε_w < 2 * ε)
    {E : (Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hEw : IsWeakExtractingMerger ε_w E)
    (hbig : (2 : ℝ) ^ (-(m : ℝ) / 10) ≤ ε) :
    Real.logb 2 (m : ℝ) + Real.logb 2 (1 / ε) - 10 ≤ (d : ℝ) := by
  let N : ℕ := 2 ^ n; let D : ℕ := 2 ^ d; let M : ℕ := 2 ^ m
  have instN : NeZero N := ⟨pow_ne_zero _ (by decide)⟩
  have instD : NeZero D := ⟨pow_ne_zero _ (by decide)⟩
  have instM : NeZero M := ⟨pow_ne_zero _ (by decide)⟩
  let E' : (Fin 2 → Fin N) → Fin D → Fin M :=
    transportMerger (finTwoPowEquivBoolVec n) (finTwoPowEquivBoolVec d)
      (finTwoPowEquivBoolVec m).symm E
  have hEw' : IsWeakExtractingMergerOn ε_w E' := isWeakExtractingMerger_iff_finTwoPow.mp hEw
  have hM_rpow : (M : ℝ) ^ (-(1 / 10 : ℝ)) = (2 : ℝ) ^ (-(m : ℝ) / 10) := by
    dsimp [M]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hD_ge := alphabet_merger_lower_bound_of_ge hε0 hε_lt hεw_lt hEw' (hM_rpow ▸ hbig)
  have hm54 : 54 ≤ m := by
    by_contra hm_lt; push Not at hm_lt
    have h40_lt : (40 : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 10) := by
      have h1 : (40 : ℝ) < 1 / ε := (lt_div_iff₀ hε0).mpr (by linarith)
      have h2 : 1 / ε ≤ (2 : ℝ) ^ ((m : ℝ) / 10) := by
        rw [one_div, show (m : ℝ) / 10 = -(-(m : ℝ) / 10) by ring, Real.rpow_neg zero_le_two]
        exact inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) hbig
      linarith
    have hpow53 : (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ (53 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (by omega : m ≤ 53))
    have hpow_lt : (40 : ℝ) ^ (10 : ℝ) < (2 : ℝ) ^ (m : ℝ) := by
      calc (40 : ℝ) ^ (10 : ℝ) < ((2 : ℝ) ^ ((m : ℝ) / 10)) ^ (10 : ℝ) :=
            Real.rpow_lt_rpow (by norm_num) h40_lt (by norm_num)
        _ = (2 : ℝ) ^ (m : ℝ) := by rw [← Real.rpow_mul zero_le_two]; ring_nf
    linarith [show (2 : ℝ) ^ (53 : ℝ) < (40 : ℝ) ^ (10 : ℝ) by norm_num]
  have hprod_ge : (M : ℝ) ^ (4 / 5 : ℝ) ≤ 20 * ε ^ 2 * (M : ℝ) := by
    have h1 : (M : ℝ) ^ (-(1 / 5 : ℝ)) ≤ ε ^ 2 := by
      rw [show (M : ℝ) ^ (-(1 / 5 : ℝ)) = ((M : ℝ) ^ (-(1 / 10 : ℝ))) ^ 2 by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hM_rpow ▸ hbig) 2
    calc (M : ℝ) ^ (4 / 5 : ℝ)
        = 1 * ((M : ℝ) ^ (-(1 / 5 : ℝ)) * (M : ℝ)) := by
          rw [one_mul, ← Real.rpow_add_one (by positivity : (M : ℝ) ≠ 0)]; norm_num
      _ ≤ 20 * (ε ^ 2 * (M : ℝ)) :=
          mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
            (by positivity) (by norm_num)
      _ = 20 * ε ^ 2 * (M : ℝ) := by ring
  have hlog_ge : (4 / 5 : ℝ) * (m : ℝ) * Real.log 2 ≤ Real.log (20 * ε ^ 2 * (M : ℝ)) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hM_pos _) hprod_ge
    rw [Real.log_rpow hM_pos] at h1
    have hlogM : Real.log (M : ℝ) = (m : ℝ) * Real.log 2 := by simp [M, Real.log_pow]
    linarith [h1, show (4 / 5 : ℝ) * ((m : ℝ) * Real.log 2) = (4 / 5 : ℝ) * (m : ℝ) * Real.log 2
      by ring]
  have hD_lower : (Real.log 2 / 500 : ℝ) * ((m : ℝ) / ε) ≤ (D : ℝ) := by
    calc (Real.log 2 / 500 : ℝ) * ((m : ℝ) / ε)
        = (1 / (400 * ε)) * ((4 / 5 : ℝ) * (m : ℝ) * Real.log 2) := by
          field_simp [hε0.ne']; ring
      _ ≤ (1 / (400 * ε)) * Real.log (20 * ε ^ 2 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      _ ≤ (D : ℝ) := hD_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_D : Real.logb 2 ((Real.log 2 / 500 : ℝ) * ((m : ℝ) / ε)) ≤ (d : ℝ) := by
    have h1 := Real.logb_le_logb_of_le one_lt_two
      (mul_pos (div_pos (Real.log_pos one_lt_two) (by norm_num)) (div_pos hm_pos hε0)) hD_lower
    have hDd : Real.logb 2 (D : ℝ) = (d : ℝ) := by
      dsimp [D]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one]
    rwa [hDd] at h1
  have hsplit : Real.logb 2 ((Real.log 2 / 500 : ℝ) * ((m : ℝ) / ε)) =
      Real.logb 2 (Real.log 2 / 500 : ℝ) + Real.logb 2 (m : ℝ) + Real.logb 2 (1 / ε) := by
    rw [Real.logb_mul (div_pos (Real.log_pos one_lt_two) (by norm_num)).ne'
        (div_pos hm_pos hε0).ne', show (m : ℝ) / ε = (m : ℝ) * (1 / ε) by ring,
      Real.logb_mul hm_pos.ne' (one_div_pos.mpr hε0).ne', add_assoc]
  have hconst : (-10 : ℝ) ≤ Real.logb 2 (Real.log 2 / 500 : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (div_pos (Real.log_pos one_lt_two) (by norm_num)),
      show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    have h2 : (2 : ℝ) ^ 10 = 1024 := by norm_num
    rw [h2]; linarith [Real.log_two_gt_d9]
  linarith

private lemma bitstring_lower_bound_all {n d m : ℕ} {ε ε_w : ℝ} (hε0 : 0 < ε)
    (hε_lt : ε < 1 / 40) (hεw_lt : ε_w < 2 * ε)
    {E : (Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hEw : IsWeakExtractingMerger ε_w E)
    (hseed0 : d = 0 → 1 ≤ m → False)
    (hlarge : ∀ ε' : ℝ, 0 < ε' → ε' < 1 / 40 → (2 : ℝ) ^ (-(m : ℝ) / 10) ≤ ε' →
      ε ≤ ε' → Real.logb 2 (m : ℝ) + Real.logb 2 (1 / ε') - 10 ≤ (d : ℝ)) :
    ((2 : ℝ) ^ (-(m : ℝ) / 10) ≤ ε → Real.logb 2 (m : ℝ) + Real.logb 2 (1 / ε) - 10 ≤ (d : ℝ)) ∧
    (ε < (2 : ℝ) ^ (-(m : ℝ) / 10) → (1 / 100 : ℝ) * (m : ℝ) ≤ (d : ℝ)) := by
  refine ⟨fun hbig ↦ bitstring_lower_bound_large_eps hε0 hε_lt hεw_lt hEw hbig, fun hsmall ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  · by_cases hm54 : m < 54
    · have hdR : (1 : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero fun hd0 ↦ hseed0 hd0 hmpos
      have hmR : (m : ℝ) ≤ 53 := by exact_mod_cast (by omega : m ≤ 53)
      linarith
    · push Not at hm54
      let ε' : ℝ := (2 : ℝ) ^ (-(m : ℝ) / 10)
      have hε'0 : 0 < ε' := Real.rpow_pos_of_pos zero_lt_two _
      have hneg : -(m : ℝ) / 10 = -((m : ℝ) / 10) := by ring
      have hε'_lt : ε' < 1 / 40 := by
        have hpow54 : (2 : ℝ) ^ (54 : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hm54)
        have h1 : (40 : ℝ) ^ (10 : ℝ) < (2 : ℝ) ^ (m : ℝ) := by
          linarith [show (40 : ℝ) ^ (10 : ℝ) < (2 : ℝ) ^ (54 : ℝ) by norm_num]
        have h2 : (40 : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 10) := by
          rw [← Real.rpow_lt_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 10)]
          calc (40 : ℝ) ^ (10 : ℝ) < (2 : ℝ) ^ (m : ℝ) := h1
            _ = ((2 : ℝ) ^ ((m : ℝ) / 10)) ^ (10 : ℝ) := by
                rw [← Real.rpow_mul zero_le_two]; ring_nf
        dsimp [ε']
        rw [hneg, Real.rpow_neg zero_le_two, ← one_div]
        exact one_div_lt_one_div_of_lt (by norm_num) h2
      have hε'_ge := hlarge ε' hε'0 hε'_lt le_rfl hsmall.le
      have hlog1 : Real.logb 2 (1 / ε') = (m : ℝ) / 10 := by
        dsimp [ε']
        rw [one_div, hneg, Real.rpow_neg zero_le_two, inv_inv,
          Real.logb_rpow zero_lt_two (by norm_num)]
      have hlogm : (11 / 2 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
        have h2048 : (2 : ℝ) ^ (11 : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by
          rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have : (54 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm54
          nlinarith
        have hlogm2 : (11 : ℝ) ≤ Real.logb 2 ((m : ℝ) ^ (2 : ℕ)) := by
          rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]; exact h2048
        rw [Real.logb_pow, Nat.cast_ofNat] at hlogm2
        linarith
      have hmR : (54 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm54
      rw [hlog1] at hε'_ge; linarith

/-- **Theorem 4 (`mergerlowerbound.tex`, lines 10–20, weak extracting mergers)**: for
`0 < ε < 1 / 40` and any weak `ε`-extracting merger
`E : (Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)`,
- if `ε ≥ 2 ^ (-(m : ℝ) / 10)`, then `d ≥ Real.logb 2 m + Real.logb 2 (1 / ε) - 10`;
- if `ε < 2 ^ (-(m : ℝ) / 10)`, then `d ≥ (1 / 100 : ℝ) * m`. -/
theorem merger_lower_bound_weak {n d m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 40)
    {E : (Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hE : IsWeakExtractingMerger ε E) :
    ((2 : ℝ) ^ (-(m : ℝ) / 10) ≤ ε → Real.logb 2 (m : ℝ) + Real.logb 2 (1 / ε) - 10 ≤ (d : ℝ)) ∧
    (ε < (2 : ℝ) ^ (-(m : ℝ) / 10) → (1 / 100 : ℝ) * (m : ℝ) ≤ (d : ℝ)) :=
  bitstring_lower_bound_all hε0 hε (by linarith) hE
    (fun hd0 hmpos ↦ not_isWeakExtractingMerger_of_seed_zero le_rfl hmpos hd0 (by linarith) E hE)
    (fun ε' hε'0 hε'_lt hbig hle ↦ bitstring_lower_bound_large_eps hε'0 hε'_lt
      (by linarith) (hE.mono hle) hbig)

/-- **Theorem 4 (`mergerlowerbound.tex`, lines 10–20, strong extracting mergers)**: for
`0 < ε < 1 / 40` and any strong `ε`-extracting merger
`E : (Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)`,
- if `ε ≥ 2 ^ (-(m : ℝ) / 10)`, then `d ≥ Real.logb 2 m + Real.logb 2 (1 / ε) - 10`;
- if `ε < 2 ^ (-(m : ℝ) / 10)`, then `d ≥ (1 / 100 : ℝ) * m`. -/
theorem merger_lower_bound_strong {n d m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 40)
    {E : (Fin 2 → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hE : IsStrongExtractingMerger ε E) :
    ((2 : ℝ) ^ (-(m : ℝ) / 10) ≤ ε → Real.logb 2 (m : ℝ) + Real.logb 2 (1 / ε) - 10 ≤ (d : ℝ)) ∧
    (ε < (2 : ℝ) ^ (-(m : ℝ) / 10) → (1 / 100 : ℝ) * (m : ℝ) ≤ (d : ℝ)) := by
  have hEw : IsWeakExtractingMerger (2 * ε - ε ^ 2) E :=
    IsStrongExtractingMergerOn.isWeakExtractingMergerOn_tight (by linarith) hE
  refine bitstring_lower_bound_all hε0 hε (by nlinarith [sq_pos_of_pos hε0]) hEw
    (fun hd0 hmpos ↦ not_isStrongExtractingMerger_of_seed_zero le_rfl hmpos hd0 (by linarith) E hE)
    (fun ε' hε'0 hε'_lt hbig hle' ↦ ?_)
  have hEw' : IsWeakExtractingMerger (2 * ε' - ε' ^ 2) E :=
    IsStrongExtractingMergerOn.isWeakExtractingMergerOn_tight (by linarith) (hE.mono hle')
  exact bitstring_lower_bound_large_eps hε'0 hε'_lt (by nlinarith [sq_pos_of_pos hε'0]) hEw' hbig

private lemma isSomewhereRandomSource_pad {n t : ℕ} (ht : 2 ≤ t)
    {X : PMF (Fin 2 → Fin n → Bool)} (hX : IsSomewhereRandomSource 2 X) :
    IsSomewhereRandomSource t (X.map fun (x : Fin 2 → Fin n → Bool) (i : Fin t) ↦
      if i.1 = 0 then x 0 else x 1) := by
  obtain ⟨i₀, hi₀⟩ := hX
  have hi_lt : (i₀ : ℕ) < t := lt_of_lt_of_le i₀.isLt ht
  refine ⟨⟨i₀, hi_lt⟩, ?_⟩
  rw [PMF.map_comp]
  have hfun : (fun z : Fin t → Fin n → Bool ↦ z ⟨i₀, hi_lt⟩) ∘
      (fun (x : Fin 2 → Fin n → Bool) (i : Fin t) ↦ if i.1 = 0 then x 0 else x 1) =
      fun x : Fin 2 → Fin n → Bool ↦ x i₀ := by
    ext x k; fin_cases i₀ <;> simp
  rwa [hfun]

private lemma restrict_two_of_weak {n t d m : ℕ} (ht : 2 ≤ t) {ε : ℝ}
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hE : IsWeakExtractingMerger ε E) :
    IsWeakExtractingMerger ε (fun x : Fin 2 → Fin n → Bool ↦
      E (fun i : Fin t ↦ if i.1 = 0 then x 0 else x 1)) := fun X hX ↦ by
  simpa [PMF.bind_map, Function.comp_def] using hE _ (isSomewhereRandomSource_pad ht hX)

private lemma restrict_two_of_strong {n t d m : ℕ} (ht : 2 ≤ t) {ε : ℝ}
    {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hE : IsStrongExtractingMerger ε E) :
    IsStrongExtractingMerger ε (fun x : Fin 2 → Fin n → Bool ↦
      E (fun i : Fin t ↦ if i.1 = 0 then x 0 else x 1)) := fun X hX ↦ by
  obtain ⟨S, hSc, hSd⟩ := hE _ (isSomewhereRandomSource_pad ht hX)
  exact ⟨S, hSc, fun j hj ↦ by simpa [PMF.map_comp, Function.comp_def] using hSd j hj⟩

/-- General `t ≥ 2` extension of `merger_lower_bound_weak`. -/
theorem merger_lower_bound_weak_of_two_le {n t d m : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < 1 / 40) {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hE : IsWeakExtractingMerger ε E) :
    ((2 : ℝ) ^ (-(m : ℝ) / 10) ≤ ε → Real.logb 2 (m : ℝ) + Real.logb 2 (1 / ε) - 10 ≤ (d : ℝ)) ∧
    (ε < (2 : ℝ) ^ (-(m : ℝ) / 10) → (1 / 100 : ℝ) * (m : ℝ) ≤ (d : ℝ)) :=
  merger_lower_bound_weak hε0 hε (restrict_two_of_weak ht hE)

/-- General `t ≥ 2` extension of `merger_lower_bound_strong`. -/
theorem merger_lower_bound_strong_of_two_le {n t d m : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < 1 / 40) {E : (Fin t → Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hE : IsStrongExtractingMerger ε E) :
    ((2 : ℝ) ^ (-(m : ℝ) / 10) ≤ ε → Real.logb 2 (m : ℝ) + Real.logb 2 (1 / ε) - 10 ≤ (d : ℝ)) ∧
    (ε < (2 : ℝ) ^ (-(m : ℝ) / 10) → (1 / 100 : ℝ) * (m : ℝ) ≤ (d : ℝ)) :=
  merger_lower_bound_strong hε0 hε (restrict_two_of_strong ht hE)

end MergerLowerBoundTheorem

/-! ### Section 4 counterexamples and nontrivial witnesses -/

section ErrataAndWitnesses

/-- Disproof of the reversed auxiliary inequality `1 - x < exp (-2 * x)` on `(0, 1 / 2)` from
the footnote on line 162 of `mergerlowerbound.tex`, witnessed at `x = 1 / 4`. -/
theorem not_footnote_one_sub_lt_exp_neg_two :
    ¬ (∀ x : ℝ, 0 < x → x < 1 / 2 → 1 - x < Real.exp (-2 * x)) := by
  intro h
  have h14 := h (1 / 4 : ℝ) (by norm_num) (by norm_num)
  have hexp_pos : 0 < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
  have hsq : (Real.exp (-1 / 2 : ℝ)) ^ 2 = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  have hinv : (Real.exp 1)⁻¹ < (2.7 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hlt : (Real.exp (-1 / 2 : ℝ)) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    rw [hsq]; exact hinv.trans (by norm_num)
  nlinarith

/-- Disproof of the reversed inequality `exp (-2 * D / ((1 - λ) * M)) < exp (-4 * D / M)` in
the line 162 footnote: for `0 < D`, `0 < M`, and `λ < 1 / 2`, the strict reverse holds. -/
theorem not_footnote_exp_lt_exp {D M : ℕ} {lam : ℝ} (hD : 0 < D) (hM : 0 < M) (hlam : lam < 1 / 2) :
    Real.exp (-4 * (D : ℝ) / (M : ℝ)) < Real.exp (-2 * (D : ℝ) / ((1 - lam) * (M : ℝ))) := by
  apply Real.exp_lt_exp.mpr
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1lam : 1 / 2 < 1 - lam := by linarith
  rw [neg_mul, neg_mul, neg_div, neg_div, neg_lt_neg_iff]
  calc 2 * (D : ℝ) / ((1 - lam) * (M : ℝ))
      < 2 * (D : ℝ) / ((1 / 2 : ℝ) * (M : ℝ)) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) (mul_lt_mul_of_pos_right h1lam hMpos)
    _ = 4 * (D : ℝ) / (M : ℝ) := by ring

private lemma isAbnormalConductor_id_eight {N : ℕ} :
    IsAbnormalConductor (1 / 100 : ℝ) (1 / 4 : ℝ) (fun (_ : Fin N) (j : Fin 8) ↦ j) := by
  classical
  have hceil : Nat.ceil ((1 / 4 : ℝ) * ((8 : ℕ) : ℝ)) = 2 := by
    rw [Nat.cast_ofNat, show (1 / 4 : ℝ) * (8 : ℝ) = (2 : ℕ) by norm_num, Nat.ceil_natCast]
  have hch : Nat.choose 8 2 = 28 := by decide
  rw [isAbnormalConductor_iff, isAbnormalConductorWithSize_iff, hceil]
  have hfilt0 : ((Finset.univ : Finset (Fin 8)).powersetCard 2 |>.filter
      fun S ↦ ∃ x : Fin N, mostlyMisses (fun (_ : Fin N) (j : Fin 8) ↦ j) S x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; rintro S hS ⟨_, hx⟩
    rw [mostlyMisses_iff, (Finset.mem_powersetCard.mp hS).2] at hx
    have hfilt : (Finset.univ.filter fun j : Fin 8 ↦ j ∈ S) = S := by ext j; simp
    rw [hfilt, (Finset.mem_powersetCard.mp hS).2] at hx; norm_num at hx
  rw [hfilt0, Finset.card_empty, Nat.cast_zero, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, hch]
  norm_num

/-- Concrete counterexample to the intermediate inequality `Pr[A_x] ≥ exp (-4 * λ * D)` on line
162 of `mergerlowerbound.tex` when `D > (1 - λ) * M`: `C(x, j) = j` on `Fin 2 × Fin 8 → Fin 8`
satisfies all hypotheses of `lem:abnormalstructure` (`ε = 1 / 100`, `γ = 1 / 100`, `λ = 1 / 4`),
has `B = ∅` and `0 ∈ G`, yet `Pr[totallyMisses C (S \ ∅) 0] = 0 < exp (-4 * λ * D)`. -/
theorem exists_abnormal_conductor_prob_miss_lt_exp :
    let C : Fin 2 → Fin 8 → Fin 8 := fun _ j ↦ j
    let ε : ℝ := 1 / 100; let γ : ℝ := 1 / 100; let lam : ℝ := 1 / 4
    10 * ε < lam ∧ lam < 1 / 2 ∧ 0 < γ ∧ IsAbnormalConductor γ lam C ∧
    Computability.statisticalDistance
      ((PMF.uniformFintype (Fin 2 × Fin 8)).map (fun p ↦ C p.1 p.2))
      (PMF.uniformFintype (Fin 8)) ≤ ε ∧
    ∀ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard (Nat.ceil (lam * (8 : ℝ))),
      ¬ totallyMisses C S 0 ∧ (0 : ℝ) < Real.exp (-4 * lam * (8 : ℝ)) := by
  intro C ε γ lam
  have hceil' : Nat.ceil (lam * (8 : ℝ)) = 2 := by
    rw [show lam * (8 : ℝ) = ((2 : ℕ) : ℝ) by norm_num [lam], Nat.ceil_natCast]
  have hUnif_eq : ((PMF.uniformFintype (Fin 2 × Fin 8)).map fun p ↦ C p.1 p.2) =
      PMF.uniformFintype (Fin 8) := by
    let e : (Fin 2 × Fin 8) ≃ (Fin 8 × Fin 2) := Equiv.prodComm _ _
    rw [show (fun p : Fin 2 × Fin 8 ↦ C p.1 p.2) = Prod.fst ∘ e from rfl,
      ← PMF.map_comp, map_uniformFintype_equiv e, map_uniformFintype_fst]
  have hdist : Computability.statisticalDistance
      ((PMF.uniformFintype (Fin 2 × Fin 8)).map fun p ↦ C p.1 p.2)
      (PMF.uniformFintype (Fin 8)) ≤ ε := by
    rw [hUnif_eq, Computability.statisticalDistance_self]; norm_num [ε]
  refine ⟨by norm_num [ε, lam], by norm_num [lam], by norm_num [γ],
    isAbnormalConductor_id_eight, hdist, fun S hS ↦ ?_⟩
  rw [hceil'] at hS
  obtain ⟨j, hj⟩ := Finset.card_pos.mp
    (Nat.lt_of_lt_of_eq (by decide : 0 < 2) (Finset.mem_powersetCard.mp hS).2.symm)
  exact ⟨fun hmiss ↦ totallyMisses_iff.mp hmiss j hj, Real.exp_pos _⟩

/-- Positive and negative nontrivial witnesses for `IsAbnormalConductor` on `Fin 3 → Fin 8 → Fin 8`.
-/
theorem exists_nontrivial_isAbnormalConductor_and_not :
    (∃ C : Fin 3 → Fin 8 → Fin 8, IsAbnormalConductor (1 / 100 : ℝ) (1 / 4 : ℝ) C) ∧
    (∃ C : Fin 3 → Fin 8 → Fin 8, ¬ IsAbnormalConductor (1 / 100 : ℝ) (1 / 4 : ℝ) C) := by
  refine ⟨⟨fun _ j ↦ j, isAbnormalConductor_id_eight⟩, ⟨fun x _ ↦ ⟨x.1, by omega⟩, ?_⟩⟩
  classical
  have hceil : Nat.ceil ((1 / 4 : ℝ) * ((8 : ℕ) : ℝ)) = 2 := by
    rw [Nat.cast_ofNat, show (1 / 4 : ℝ) * (8 : ℝ) = (2 : ℕ) by norm_num, Nat.ceil_natCast]
  have hch : Nat.choose 8 2 = 28 := by decide
  rw [isAbnormalConductor_iff, isAbnormalConductorWithSize_iff, hceil]
  have hfiltAll : ((Finset.univ : Finset (Fin 8)).powersetCard 2 |>.filter
      fun S ↦ ∃ x : Fin 3, mostlyMisses (fun (x : Fin 3) (_ : Fin 8) ↦ ⟨x.1, by omega⟩) S x) =
      (Finset.univ : Finset (Fin 8)).powersetCard 2 := by
    rw [Finset.filter_eq_self]; intro S hS
    have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    have hlt : ∃ x : Fin 3, (⟨x.1, by omega⟩ : Fin 8) ∉ S := by
      by_contra hall; push Not at hall
      have hinj := Finset.card_le_card
        (Finset.image_subset_iff.mpr fun (x : Fin 3) _ ↦ hall x :
          Finset.univ.image (fun x : Fin 3 ↦ (⟨x.1, by omega⟩ : Fin 8)) ⊆ S)
      rw [Finset.card_image_of_injective _ fun a b h ↦ Fin.ext (Fin.mk.inj h),
        Finset.card_univ, Fintype.card_fin] at hinj
      omega
    obtain ⟨x, hx⟩ := hlt; exact ⟨x, by rw [mostlyMisses_iff, hcard]; simp [hx]⟩
  rw [hfiltAll, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hch]; norm_num

/-- Joint intended-domain non-vacuity witness connecting Section 3 upper bounds
(`exists_isWeakExtractingMerger_upper`, `exists_isStrongExtractingMerger_upper`) to Section 4
lower bounds (`merger_lower_bound_weak`, `merger_lower_bound_strong`) in both the
`ε ≥ 2 ^ (-m / 10)` (`n = 100, m = 60, ε = 1 / 64`) and `ε < 2 ^ (-m / 10)` (`ε = 1 / 128`)
regimes. -/
theorem exists_nontrivial_merger_lower_bound_witness :
    (∃ d : ℕ, ∃ E : (Fin 2 → Fin 100 → Bool) → (Fin d → Bool) → (Fin 60 → Bool),
      IsWeakExtractingMerger (1 / 64 : ℝ) E ∧
      Real.logb 2 (60 : ℝ) + Real.logb 2 (64 : ℝ) - 10 ≤ (d : ℝ) ∧
      (d : ℝ) ≤ Real.logb 2 (101 : ℝ) + 15) ∧
    (∃ d : ℕ, ∃ E : (Fin 2 → Fin 100 → Bool) → (Fin d → Bool) → (Fin 60 → Bool),
      IsStrongExtractingMerger (1 / 128 : ℝ) E ∧
      (1 / 100 : ℝ) * (60 : ℝ) ≤ (d : ℝ) ∧
      (d : ℝ) ≤ Real.logb 2 (101 : ℝ) + 31) := by
  have h64 : Real.logb 2 (1 / (1 / 64 : ℝ)) = 6 := by
    rw [show (1 / (1 / 64 : ℝ)) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat]
  obtain ⟨d₁, hd₁, E₁, hE₁⟩ := exists_isWeakExtractingMerger_upper (n := 100) (t := 2)
    (b := 100) (m := 60) (ε := 1 / 64) le_rfl le_rfl (by norm_num) (by norm_num)
    (by rw [h64]; norm_num)
  have hlb₁ := (merger_lower_bound_weak (by norm_num) (by norm_num : (1 / 64 : ℝ) < 1 / 40)
    hE₁).1 (by norm_num)
  rw [show (1 / (1 / 64 : ℝ)) = 64 by norm_num] at hlb₁
  rw [show ((((2 - 1) * 100 : ℕ) : ℝ) + 1) = 101 by norm_num, h64] at hd₁
  have h128 : Real.logb 2 (1 / (1 / 128 : ℝ)) = 7 := by
    rw [show (1 / (1 / 128 : ℝ)) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat]
  obtain ⟨d₂, hd₂, E₂, hE₂⟩ := exists_isStrongExtractingMerger_upper (n := 100) (t := 2)
    (b := 100) (m := 60) (ε := 1 / 128) le_rfl le_rfl (by norm_num) (by norm_num)
    (by rw [h128]; norm_num)
  have hlb₂ := (merger_lower_bound_strong (by norm_num) (by norm_num : (1 / 128 : ℝ) < 1 / 40)
    hE₂).2 (by norm_num)
  rw [show ((((2 - 1) * 100 : ℕ) : ℝ) + 1) = 101 by norm_num, h128] at hd₂
  exact ⟨⟨d₁, E₁, hE₁, hlb₁, by linarith⟩, ⟨d₂, E₂, hE₂, hlb₂, by linarith⟩⟩

end ErrataAndWitnesses

end Papers.arxiv_2306_16915
