module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Magal, "A return-to-home model with
   commuting people and workers", arXiv:2309.17030, https://arxiv.org/abs/2309.17030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Noncompactness.Semigroup
public import PaperLib.LinearAlgebra.Matrix.MetzlerPerron
public import Mathlib.Dynamics.OmegaLimit

import PaperLib.Dynamics.Semigroup.OmegaLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Relative Compactness of Semigroup Orbits and Perron–Frobenius Decay for the `3 × 3` ODE

This module provides two reusable analytical components for the asymptotic theory of Section 4 of
Pierre Magal's return-to-home model (`arXiv:2309.17030v1`):

1. **General Banach-space orbit relative compactness and `ω`-limit sets**:
   Under `S.essentialGrowthBound < 0`, every bounded forward orbit of a strongly continuous
   semigroup `S` on a Banach space `X` has compact closure, and its `ω`-limit set is nonempty,
   compact, equals the nested intersection of closed tail orbits, and lies inside every closed
   positively invariant set containing the trajectory.
2. **Perron–Frobenius exponential convergence for the `3 × 3` total-mass ODE**:
   Explicit irreducible-Metzler analysis of `homeWorkOdeMatrix γ α χ` (`0 < γ, α, χ`), zero
   Frobenius eigenvalue, explicit rank-one Perron projection onto `homeWorkOdeEquilibrium`,
   uniform-in-initial-data exponential decay on the zero-mass subspace, mass conservation, and
   exponential convergence of solutions.

## Main declarations

* `isCompact_closure_orbit_of_essentialGrowthBound_lt_zero`,
  `omegaLimit_singleton_eq_biInter`,
  `omegaLimit_singleton_nonempty_isCompact_of_essentialGrowthBound_lt_zero`.
* `homeWorkOdeMatrix`, `homeWorkOdeMatrix_def`, `homeWorkOdeMatrix_mulVec`,
  `homeWorkOdeMatrix_transpose_mulVec_ones`, `isIrreducibleMetzler_homeWorkOdeMatrix`,
  `frobeniusEig_homeWorkOdeMatrix_eq_zero`.
* `homeWorkOdeEquilibrium`, `homeWorkOdeEquilibrium_def`, `homeWorkOdeEquilibrium_apply_0`,
  `homeWorkOdeEquilibrium_apply_1`, `homeWorkOdeEquilibrium_apply_2`,
  `homeWorkOdeEquilibrium_sum`, `homeWorkOdeEquilibrium_mulVec`,
  `perronProjection_homeWorkOdeMatrix_mulVec`.
* `sum_exp_smul_homeWorkOdeMatrix_mulVec`, `tendsto_exp_smul_homeWorkOdeMatrix_zero_sum`,
  `exists_exp_decay_homeWorkOdeMatrix`, `le4_7_uniform`, `le4_7`.

## Source correspondence

* `Magal-article.tex:1329-1348` (`\label{4.12}`, Proposition 4.6):
  `isCompact_closure_orbit_of_essentialGrowthBound_lt_zero`, `omegaLimit_singleton_eq_biInter`,
  `omegaLimit_singleton_nonempty_isCompact_of_essentialGrowthBound_lt_zero`.
* `Magal-article.tex:1278-1290`,
  `Magal-article.tex:1419-1457`:
  `homeWorkOdeMatrix`, `isIrreducibleMetzler_homeWorkOdeMatrix`,
  `frobeniusEig_homeWorkOdeMatrix_eq_zero`, `homeWorkOdeEquilibrium`,
  `perronProjection_homeWorkOdeMatrix_mulVec`, `le4_7_uniform`, `le4_7`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter Set Topology
open scoped Matrix

/-! ### Part 1: Relative compactness and `ω`-limit sets under negative essential growth bound -/

section OmegaLimitCompactness

open TauCeti.Semigroups

/-- A bounded forward orbit `{S(t) x₀ | t ≥ 0}` of a strongly continuous semigroup with negative
essential growth bound on a Banach space has compact closure. -/
theorem isCompact_closure_orbit_of_essentialGrowthBound_lt_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {x₀ : X}
    (h_ess : S.essentialGrowthBound < 0)
    (hbdd : Bornology.IsBounded ((fun t : ℝ ↦ S.realOperator t x₀) '' Set.Ici 0)) :
    IsCompact (closure ((fun t : ℝ ↦ S.realOperator t x₀) '' Set.Ici 0)) := by
  obtain ⟨t₀, ht₀, hc_lt⟩ :=
    S.essentialGrowthBound_lt_zero_iff_exists_hausdorffNoncompactness_lt_one.mp h_ess
  set B : Set X := (fun t : ℝ ↦ S.realOperator t x₀) '' Set.Ici 0
  set K₀ : Set X := (fun t : ℝ ↦ S.realOperator t x₀) '' Set.Icc 0 t₀
  have hB_sub : B ⊆ K₀ ∪ (S.realOperator t₀) '' B := by
    rintro _ ⟨t, ht : 0 ≤ t, rfl⟩
    rcases le_or_gt t t₀ with htt₀ | htt₀
    · exact Or.inl ⟨t, ⟨ht, htt₀⟩, rfl⟩
    · refine Or.inr ⟨S.realOperator (t - t₀) x₀, ⟨t - t₀, sub_nonneg.mpr htt₀.le, rfl⟩, ?_⟩
      rw [← S.realOperator_add_apply t₀ (t - t₀) ht₀.le (sub_nonneg.mpr htt₀.le),
        add_sub_cancel]
  have hK₀_comp : IsCompact K₀ :=
    isCompact_Icc.image_of_continuousOn
      ((S.realOperator_continuousOn_Ici x₀).mono Set.Icc_subset_Ici_self)
  have hK₀_bdd : Bornology.IsBounded K₀ := hK₀_comp.isBounded
  have hK₀_chi : Metric.hausdorffNoncompactness K₀ = 0 :=
    Metric.hausdorffNoncompactness_eq_zero_of_totallyBounded hK₀_comp.totallyBounded
  have hTB_bdd : Bornology.IsBounded ((S.realOperator t₀) '' B) :=
    (S.realOperator t₀).lipschitzWith.isBounded_image hbdd
  have h_le :
      Metric.hausdorffNoncompactness B ≤
        (S.realOperator t₀).hausdorffNoncompactness * Metric.hausdorffNoncompactness B := by
    calc
      Metric.hausdorffNoncompactness B
          ≤ Metric.hausdorffNoncompactness (K₀ ∪ (S.realOperator t₀) '' B) :=
            Metric.hausdorffNoncompactness_mono hB_sub (hK₀_bdd.union hTB_bdd)
      _ = max (Metric.hausdorffNoncompactness K₀)
            (Metric.hausdorffNoncompactness ((S.realOperator t₀) '' B)) :=
            Metric.hausdorffNoncompactness_union hK₀_bdd hTB_bdd
      _ = Metric.hausdorffNoncompactness ((S.realOperator t₀) '' B) := by
            rw [hK₀_chi, max_eq_right (Metric.hausdorffNoncompactness_nonneg _)]
      _ ≤ (S.realOperator t₀).hausdorffNoncompactness * Metric.hausdorffNoncompactness B :=
            (S.realOperator t₀).hausdorffNoncompactness_image_le hbdd
  have h_chi_zero : Metric.hausdorffNoncompactness B = 0 := by
    have hnn := Metric.hausdorffNoncompactness_nonneg B
    nlinarith
  exact (Metric.hausdorffNoncompactness_eq_zero_iff_isCompact_closure hbdd).mp h_chi_zero

/-- The `ω`-limit set of a singleton trajectory `{x₀}` under a strongly continuous semigroup
coincides with the intersection over `t ≥ 0` of closures of tail orbits. -/
theorem omegaLimit_singleton_eq_biInter
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) (x₀ : X) :
    omegaLimit atTop (fun t x ↦ S.realOperator t x) {x₀} =
      ⋂ t ≥ (0 : ℝ), closure (⋃ s ≥ t, {S.realOperator s x₀}) := by
  rw [Dynamics.Semigroup.omegaLimit_atTop_eq_biInter_tailOrbit]
  simp only [Dynamics.Semigroup.tailOrbit_def, Set.image_singleton]

private lemma orbit_seq_compact_of_essentialGrowthBound_lt_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {x₀ : X}
    (h_ess : S.essentialGrowthBound < 0)
    (hbdd : Bornology.IsBounded ((fun t : ℝ ↦ S.realOperator t x₀) '' Set.Ici 0)) :
    ∀ (t : ℕ → ℝ), Tendsto t atTop atTop → ∀ (x : ℕ → X), (∀ n, x n ∈ ({x₀} : Set X)) →
      ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ S.realOperator (t (φ n)) (x (φ n))) atTop (𝓝 a) := by
  have hcomp := isCompact_closure_orbit_of_essentialGrowthBound_lt_zero h_ess hbdd
  intro t _ x hx
  have hmem : ∀ n : ℕ,
      S.realOperator (t n) (x n) ∈
        closure ((fun s : ℝ ↦ S.realOperator s x₀) '' Set.Ici 0) := by
    intro n
    have hxn : x n = x₀ := Set.mem_singleton_iff.mp (hx n)
    rw [hxn, ← S.realOperator_max_zero (t n)]
    exact subset_closure ⟨max (t n) 0, le_max_right _ _, rfl⟩
  obtain ⟨a, _, φ, hφ_mono, hφ_lim⟩ := hcomp.isSeqCompact hmem
  exact ⟨a, φ, hφ_mono, hφ_lim⟩

/-- Under negative essential growth bound and boundedness of the forward orbit of `x₀`, the
`ω`-limit set `ω({x₀})` is nonempty, compact, and contained in every closed set containing the
forward orbit `{S(t) x₀ | t ≥ 0}`. -/
theorem omegaLimit_singleton_nonempty_isCompact_of_essentialGrowthBound_lt_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {x₀ : X}
    (h_ess : S.essentialGrowthBound < 0)
    (hbdd : Bornology.IsBounded ((fun t : ℝ ↦ S.realOperator t x₀) '' Set.Ici 0)) :
    (omegaLimit atTop (fun t x ↦ S.realOperator t x) {x₀}).Nonempty ∧
      IsCompact (omegaLimit atTop (fun t x ↦ S.realOperator t x) {x₀}) ∧
      ∀ {K : Set X}, IsClosed K → (∀ t : ℝ, 0 ≤ t → S.realOperator t x₀ ∈ K) →
        omegaLimit atTop (fun t x ↦ S.realOperator t x) {x₀} ⊆ K := by
  have hseq := orbit_seq_compact_of_essentialGrowthBound_lt_zero h_ess hbdd
  refine ⟨?_, Dynamics.Semigroup.isCompact_omegaLimit_of_seq_compact hseq, fun hK hmem ↦ ?_⟩
  · obtain ⟨a, ha, _⟩ := Dynamics.Semigroup.exists_omegaLimit_tendsto_of_seq_compact
      (S := fun t x ↦ S.realOperator t x) hseq tendsto_natCast_atTop_atTop
      fun _ ↦ Set.mem_singleton x₀
    exact ⟨a, ha⟩
  · refine (Dynamics.Semigroup.omegaLimit_subset_closure_tailOrbit
      (fun t x ↦ S.realOperator t x) {x₀} (le_rfl : (0 : ℝ) ≤ 0)).trans ?_
    refine hK.closure_subset_iff.mpr ?_
    intro y hy
    rcases Dynamics.Semigroup.mem_tailOrbit_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
    rw [Set.mem_singleton_iff.mp hx]
    exact hmem τ hτ

end OmegaLimitCompactness

/-! ### Part 2: Perron–Frobenius exponential convergence for the `3 × 3` ODE -/

section HomeWorkOde

private lemma vec3_0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec3_1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec3_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

/-- Coefficient matrix `L` of the `3 × 3` linear total-mass ODE system. -/
def homeWorkOdeMatrix (γ α χ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(-γ), 0, χ], ![γ, (-α), 0], ![0, α, (-χ)]]

/-- Definitional unfolding of `homeWorkOdeMatrix`. -/
theorem homeWorkOdeMatrix_def (γ α χ : ℝ) :
    homeWorkOdeMatrix γ α χ =
      Matrix.of ![![(-γ), 0, χ], ![γ, (-α), 0], ![0, α, (-χ)]] := (rfl)

@[simp] theorem homeWorkOdeMatrix_apply_0_0 (γ α χ : ℝ) : homeWorkOdeMatrix γ α χ 0 0 = -γ := (rfl)
@[simp] theorem homeWorkOdeMatrix_apply_0_1 (γ α χ : ℝ) : homeWorkOdeMatrix γ α χ 0 1 = 0 := (rfl)
@[simp] theorem homeWorkOdeMatrix_apply_0_2 (γ α χ : ℝ) : homeWorkOdeMatrix γ α χ 0 2 = χ := (rfl)
@[simp] theorem homeWorkOdeMatrix_apply_1_0 (γ α χ : ℝ) : homeWorkOdeMatrix γ α χ 1 0 = γ := (rfl)
@[simp] theorem homeWorkOdeMatrix_apply_1_1 (γ α χ : ℝ) : homeWorkOdeMatrix γ α χ 1 1 = -α := (rfl)
@[simp] theorem homeWorkOdeMatrix_apply_1_2 (γ α χ : ℝ) : homeWorkOdeMatrix γ α χ 1 2 = 0 := (rfl)
@[simp] theorem homeWorkOdeMatrix_apply_2_0 (γ α χ : ℝ) : homeWorkOdeMatrix γ α χ 2 0 = 0 := (rfl)
@[simp] theorem homeWorkOdeMatrix_apply_2_1 (γ α χ : ℝ) : homeWorkOdeMatrix γ α χ 2 1 = α := (rfl)
@[simp] theorem homeWorkOdeMatrix_apply_2_2 (γ α χ : ℝ) : homeWorkOdeMatrix γ α χ 2 2 = -χ := (rfl)

@[simp]
theorem homeWorkOdeMatrix_mulVec (γ α χ : ℝ) (x : Fin 3 → ℝ) :
    homeWorkOdeMatrix γ α χ *ᵥ x =
      ![χ * x 2 - γ * x 0, -(α * x 1) + γ * x 0, α * x 1 - χ * x 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The all-ones vector is a left `0`-eigenvector of `homeWorkOdeMatrix`. -/
theorem homeWorkOdeMatrix_transpose_mulVec_ones (γ α χ : ℝ) :
    (homeWorkOdeMatrix γ α χ)ᵀ *ᵥ ![1, 1, 1] = 0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- For strictly positive transition rates `γ, α, χ > 0`, `homeWorkOdeMatrix γ α χ` is an
irreducible Metzler matrix. -/
theorem isIrreducibleMetzler_homeWorkOdeMatrix {γ α χ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) :
    (homeWorkOdeMatrix γ α χ).IsIrreducibleMetzler := by
  rw [Matrix.isIrreducibleMetzler_iff]
  refine ⟨?_, max γ (max α χ) + 1, 3, by positivity, ?_⟩
  · rw [Matrix.isMetzler_iff]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact le_rfl
    · exact hχ.le
    · exact hγ.le
    · exact absurd rfl hij
    · exact le_rfl
    · exact le_rfl
    · exact hα.le
    · exact absurd rfl hij
  · set r : ℝ := max γ (max α χ) + 1
    set B : Matrix (Fin 3) (Fin 3) ℝ :=
      r • (1 : Matrix (Fin 3) (Fin 3) ℝ) + homeWorkOdeMatrix γ α χ
    have hrγ : 0 < r - γ := by have := le_max_left γ (max α χ); linarith
    have hrα : 0 < r - α := by have := (le_max_left α χ).trans (le_max_right γ _); linarith
    have hrχ : 0 < r - χ := by have := (le_max_right α χ).trans (le_max_right γ _); linarith
    have hB00 : B 0 0 = r - γ := by simp [B, sub_eq_add_neg]
    have hB01 : B 0 1 = 0 := by simp [B]
    have hB02 : B 0 2 = χ := by simp [B]
    have hB10 : B 1 0 = γ := by simp [B]
    have hB11 : B 1 1 = r - α := by simp [B, sub_eq_add_neg]
    have hB12 : B 1 2 = 0 := by simp [B]
    have hB20 : B 2 0 = 0 := by simp [B]
    have hB21 : B 2 1 = α := by simp [B]
    have hB22 : B 2 2 = r - χ := by simp [B, sub_eq_add_neg]
    have hB3 : B ^ 3 = B * B * B := by rw [pow_succ, pow_succ, pow_one]
    intro i j
    rw [hB3]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.mul_apply, Fin.sum_univ_three,
        hB00, hB01, hB02, hB10, hB11, hB12, hB20, hB21, hB22,
        zero_mul, mul_zero, add_zero, zero_add] <;> positivity

/-- The Frobenius eigenvalue of `homeWorkOdeMatrix γ α χ` for `γ, α, χ > 0` equals `0`. -/
theorem frobeniusEig_homeWorkOdeMatrix_eq_zero {γ α χ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) :
    (homeWorkOdeMatrix γ α χ).frobeniusEig = 0 := by
  have hL := isIrreducibleMetzler_homeWorkOdeMatrix hγ hα hχ
  let v : Fin 3 → ℝ := ![γ⁻¹, α⁻¹, χ⁻¹]
  have hv : ∀ i, 0 < v i := fun i ↦ by
    fin_cases i
    · exact inv_pos.mpr hγ
    · exact inv_pos.mpr hα
    · exact inv_pos.mpr hχ
  have hv0 : v ≠ 0 := fun h ↦ (hv 0).ne' (congrFun h 0)
  have hLv : homeWorkOdeMatrix γ α χ *ᵥ v = (0 : ℝ) • v := by
    ext i; fin_cases i <;> simp [v, hγ.ne', hα.ne', hχ.ne']
  exact (hL.frobeniusEig_eq_of_mulVec_eq_smul (fun i ↦ (hv i).le) hv0 hLv).symm

/-- Equilibrium distribution of the `3 × 3` linear ODE with total mass `n` and positive
rates `γ, α, χ`. -/
def homeWorkOdeEquilibrium (γ α χ n : ℝ) : Fin 3 → ℝ :=
  (1 / (γ⁻¹ + α⁻¹ + χ⁻¹) * n) • ![γ⁻¹, α⁻¹, χ⁻¹]

/-- Definitional unfolding of `homeWorkOdeEquilibrium`. -/
theorem homeWorkOdeEquilibrium_def (γ α χ n : ℝ) :
    homeWorkOdeEquilibrium γ α χ n =
      (1 / (γ⁻¹ + α⁻¹ + χ⁻¹) * n) • ![γ⁻¹, α⁻¹, χ⁻¹] := (rfl)

/-- First coordinate of `homeWorkOdeEquilibrium γ α χ n` in normalized rate-ratio form. -/
theorem homeWorkOdeEquilibrium_apply_0 {γ α χ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ)
    (n : ℝ) : homeWorkOdeEquilibrium γ α χ n 0 = n / (1 + γ / α + γ / χ) := by
  have hden : 1 + γ / α + γ / χ ≠ 0 := by positivity
  have hinv : γ⁻¹ + α⁻¹ + χ⁻¹ ≠ 0 := by positivity
  rw [homeWorkOdeEquilibrium_def, Pi.smul_apply, smul_eq_mul, vec3_0]
  field_simp [hγ.ne', hα.ne', hχ.ne', hden, hinv]

/-- Second coordinate of `homeWorkOdeEquilibrium γ α χ n` in normalized rate-ratio form. -/
theorem homeWorkOdeEquilibrium_apply_1 {γ α χ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ)
    (n : ℝ) : homeWorkOdeEquilibrium γ α χ n 1 = n / (α / γ + 1 + α / χ) := by
  have hden : α / γ + 1 + α / χ ≠ 0 := by positivity
  have hinv : γ⁻¹ + α⁻¹ + χ⁻¹ ≠ 0 := by positivity
  rw [homeWorkOdeEquilibrium_def, Pi.smul_apply, smul_eq_mul, vec3_1]
  field_simp [hγ.ne', hα.ne', hχ.ne', hden, hinv]

/-- Third coordinate of `homeWorkOdeEquilibrium γ α χ n` in normalized rate-ratio form. -/
theorem homeWorkOdeEquilibrium_apply_2 {γ α χ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ)
    (n : ℝ) : homeWorkOdeEquilibrium γ α χ n 2 = n / (χ / γ + χ / α + 1) := by
  have hden : χ / γ + χ / α + 1 ≠ 0 := by positivity
  have hinv : γ⁻¹ + α⁻¹ + χ⁻¹ ≠ 0 := by positivity
  rw [homeWorkOdeEquilibrium_def, Pi.smul_apply, smul_eq_mul, vec3_2]
  field_simp [hγ.ne', hα.ne', hχ.ne', hden, hinv]

/-- The three components of `homeWorkOdeEquilibrium γ α χ n` sum to `n`. -/
theorem homeWorkOdeEquilibrium_sum {γ α χ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ)
    (n : ℝ) :
    homeWorkOdeEquilibrium γ α χ n 0 + homeWorkOdeEquilibrium γ α χ n 1 +
      homeWorkOdeEquilibrium γ α χ n 2 = n := by
  have hinv : γ⁻¹ + α⁻¹ + χ⁻¹ ≠ 0 := by positivity
  simp only [homeWorkOdeEquilibrium_def, Pi.smul_apply, smul_eq_mul, vec3_0, vec3_1, vec3_2]
  field_simp [hinv]

/-- `homeWorkOdeEquilibrium γ α χ n` lies in the kernel of `homeWorkOdeMatrix γ α χ`. -/
theorem homeWorkOdeEquilibrium_mulVec {γ α χ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ)
    (n : ℝ) : homeWorkOdeMatrix γ α χ *ᵥ homeWorkOdeEquilibrium γ α χ n = 0 := by
  rw [homeWorkOdeEquilibrium_def, Matrix.mulVec_smul]
  have h0 : homeWorkOdeMatrix γ α χ *ᵥ ![γ⁻¹, α⁻¹, χ⁻¹] = 0 := by
    ext i; fin_cases i <;> simp [hγ.ne', hα.ne', hχ.ne']
  rw [h0, smul_zero]

/-- The Perron projection of `homeWorkOdeMatrix γ α χ` maps `x₀` to
`homeWorkOdeEquilibrium γ α χ (x₀ 0 + x₀ 1 + x₀ 2)`. -/
theorem perronProjection_homeWorkOdeMatrix_mulVec {γ α χ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ)
    (hL : (homeWorkOdeMatrix γ α χ).IsIrreducibleMetzler) (x₀ : Fin 3 → ℝ) :
    hL.perronProjection *ᵥ x₀ = homeWorkOdeEquilibrium γ α χ (x₀ 0 + x₀ 1 + x₀ 2) := by
  let v' : Fin 3 → ℝ := (γ⁻¹ + α⁻¹ + χ⁻¹)⁻¹ • ![γ⁻¹, α⁻¹, χ⁻¹]
  let w : Fin 3 → ℝ := ![1, 1, 1]
  have hinv_pos : 0 < γ⁻¹ + α⁻¹ + χ⁻¹ := by positivity
  have hv' : ∀ i, 0 < v' i := fun i ↦ by
    fin_cases i
    · exact mul_pos (inv_pos.mpr hinv_pos) (inv_pos.mpr hγ)
    · exact mul_pos (inv_pos.mpr hinv_pos) (inv_pos.mpr hα)
    · exact mul_pos (inv_pos.mpr hinv_pos) (inv_pos.mpr hχ)
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hwv' : w ⬝ᵥ v' = 1 := by
    simp only [v', w, dotProduct, Fin.sum_univ_three, Fin.isValue, Pi.smul_apply, smul_eq_mul,
      vec3_0, vec3_1, vec3_2, one_mul]
    field_simp [hinv_pos.ne']
  have hLv' : homeWorkOdeMatrix γ α χ *ᵥ v' = (0 : ℝ) • v' := by
    rw [Matrix.mulVec_smul, zero_smul]
    have h0 : homeWorkOdeMatrix γ α χ *ᵥ ![γ⁻¹, α⁻¹, χ⁻¹] = 0 := by
      ext i; fin_cases i <;> simp [hγ.ne', hα.ne', hχ.ne']
    rw [h0, smul_zero]
  have hLTw : (homeWorkOdeMatrix γ α χ)ᵀ *ᵥ w = (0 : ℝ) • w := by
    rw [zero_smul]
    exact homeWorkOdeMatrix_transpose_mulVec_ones γ α χ
  rw [← hL.vecMulVec_eq_perronProjection hv' hw hLv' hLTw hwv']
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three, Fin.isValue,
    v', w, Pi.smul_apply, smul_eq_mul, homeWorkOdeEquilibrium_def]
  fin_cases i <;> simp [vec3_2] <;> ring

/-- Total mass conservation along the matrix-exponential flow `exp (t • homeWorkOdeMatrix γ α χ)`:
the sum of the three coordinates is constant for all `t : ℝ`. -/
theorem sum_exp_smul_homeWorkOdeMatrix_mulVec (γ α χ t : ℝ) (x : Fin 3 → ℝ) :
    (NormedSpace.exp (t • homeWorkOdeMatrix γ α χ) *ᵥ x) 0 +
      (NormedSpace.exp (t • homeWorkOdeMatrix γ α χ) *ᵥ x) 1 +
      (NormedSpace.exp (t • homeWorkOdeMatrix γ α χ) *ᵥ x) 2 = x 0 + x 1 + x 2 := by
  let F : ℝ → Fin 3 → ℝ := fun s ↦ NormedSpace.exp (s • homeWorkOdeMatrix γ α χ) *ᵥ x
  let g : ℝ → ℝ := fun s ↦ F s 0 + F s 1 + F s 2
  have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hF := Matrix.MetzlerPerron.hasDerivAt_exp_smul_mulVec (homeWorkOdeMatrix γ α χ) x s
    have hp (i : Fin 3) : HasDerivAt (fun r ↦ F r i) ((homeWorkOdeMatrix γ α χ *ᵥ F s) i) s :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        s hF
    have hsum := ((hp 0).add (hp 1)).add (hp 2)
    have hzero : (homeWorkOdeMatrix γ α χ *ᵥ F s) 0 + (homeWorkOdeMatrix γ α χ *ᵥ F s) 1 +
        (homeWorkOdeMatrix γ α χ *ᵥ F s) 2 = 0 := by
      rw [homeWorkOdeMatrix_mulVec, vec3_0, vec3_1, vec3_2]; ring
    rwa [hzero] at hsum
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
  have hg0 : g 0 = x 0 + x 1 + x 2 := by
    simp [g, F, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  exact hg_const.trans hg0

/-- Any zero-sum initial perturbation decays to `0` as `t → ∞` under the matrix-exponential flow
of `homeWorkOdeMatrix γ α χ`. -/
theorem tendsto_exp_smul_homeWorkOdeMatrix_zero_sum {γ α χ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) {y : Fin 3 → ℝ} (hy : y 0 + y 1 + y 2 = 0) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • homeWorkOdeMatrix γ α χ) *ᵥ y) atTop (𝓝 0) := by
  have hL := isIrreducibleMetzler_homeWorkOdeMatrix hγ hα hχ
  have hlim := hL.tendsto_exp_neg_smul_exp_mulVec y
  have hP := perronProjection_homeWorkOdeMatrix_mulVec hγ hα hχ hL y
  rw [hy] at hP
  have hzero : homeWorkOdeEquilibrium γ α χ 0 = 0 := by simp [homeWorkOdeEquilibrium_def]
  rw [frobeniusEig_homeWorkOdeMatrix_eq_zero hγ hα hχ, hP, hzero] at hlim
  simpa using hlim

/-- Uniform exponential decay of `exp (t • homeWorkOdeMatrix γ α χ) *ᵥ y` on the zero-sum
subspace `{y | y 0 + y 1 + y 2 = 0}`, with constants `C > 0` and `δ > 0` depending only on
`γ, α, χ`. -/
theorem exists_exp_decay_homeWorkOdeMatrix {γ α χ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) :
    ∃ C > 0, ∃ δ > 0, ∀ (y : Fin 3 → ℝ), y 0 + y 1 + y 2 = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • homeWorkOdeMatrix γ α χ) *ᵥ y‖ ≤
        C * Real.exp (-(δ * t)) * ‖y‖ := by
  let L := homeWorkOdeMatrix γ α χ
  let e₁ : Fin 3 → ℝ := ![1, -1, 0]
  let e₂ : Fin 3 → ℝ := ![0, 1, -1]
  have he₁ : e₁ 0 + e₁ 1 + e₁ 2 = 0 := by simp [e₁]
  have he₂ : e₂ 0 + e₂ 1 + e₂ 2 = 0 := by simp [e₂]
  have hlim₁ := (tendsto_exp_smul_homeWorkOdeMatrix_zero_sum hγ hα hχ he₁).norm
  have hlim₂ := (tendsto_exp_smul_homeWorkOdeMatrix_zero_sum hγ hα hχ he₂).norm
  rw [norm_zero] at hlim₁ hlim₂
  obtain ⟨T₁, hT₁⟩ :=
    Filter.eventually_atTop.mp (hlim₁ (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨T₂, hT₂⟩ :=
    Filter.eventually_atTop.mp (hlim₂ (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)))
  let t₀ : ℝ := max 1 (max T₁ T₂)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h_e₁_t₀ : ‖NormedSpace.exp (t₀ • L) *ᵥ e₁‖ ≤ 1 / 4 := by
    have h := Metric.mem_ball.mp (hT₁ t₀ ((le_max_left T₁ T₂).trans (le_max_right 1 _)))
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.le
  have h_e₂_t₀ : ‖NormedSpace.exp (t₀ • L) *ᵥ e₂‖ ≤ 1 / 4 := by
    have h := Metric.mem_ball.mp (hT₂ t₀ ((le_max_right T₁ T₂).trans (le_max_right 1 _)))
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.le
  have hdecomp : ∀ (y : Fin 3 → ℝ), y 0 + y 1 + y 2 = 0 → ∀ s : ℝ,
      ‖NormedSpace.exp (s • L) *ᵥ y‖ ≤
        (‖NormedSpace.exp (s • L) *ᵥ e₁‖ + ‖NormedSpace.exp (s • L) *ᵥ e₂‖) * ‖y‖ := by
    intro y hy s
    have hy_eq : y = y 0 • e₁ + (-y 2) • e₂ := by
      ext i; fin_cases i <;> simp [e₁, e₂]; linarith
    have hexp_eq : NormedSpace.exp (s • L) *ᵥ y =
        y 0 • (NormedSpace.exp (s • L) *ᵥ e₁) + (-y 2) • (NormedSpace.exp (s • L) *ᵥ e₂) := by
      conv_lhs => rw [hy_eq]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hy0 : |y 0| ≤ ‖y‖ := norm_le_pi_norm y 0
    have hy2 : |-y 2| ≤ ‖y‖ := by rw [abs_neg]; exact norm_le_pi_norm y 2
    calc ‖NormedSpace.exp (s • L) *ᵥ y‖
        ≤ ‖y 0 • (NormedSpace.exp (s • L) *ᵥ e₁)‖ +
            ‖(-y 2) • (NormedSpace.exp (s • L) *ᵥ e₂)‖ := by rw [hexp_eq]; exact norm_add_le _ _
      _ = |y 0| * ‖NormedSpace.exp (s • L) *ᵥ e₁‖ +
            |-y 2| * ‖NormedSpace.exp (s • L) *ᵥ e₂‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖y‖ * ‖NormedSpace.exp (s • L) *ᵥ e₁‖ +
            ‖y‖ * ‖NormedSpace.exp (s • L) *ᵥ e₂‖ := by gcongr
      _ = (‖NormedSpace.exp (s • L) *ᵥ e₁‖ + ‖NormedSpace.exp (s • L) *ᵥ e₂‖) * ‖y‖ := by ring
  have hstep_t₀ : ∀ (y : Fin 3 → ℝ), y 0 + y 1 + y 2 = 0 →
      ‖NormedSpace.exp (t₀ • L) *ᵥ y‖ ≤ (1 / 2 : ℝ) * ‖y‖ := fun y hy ↦ by
    calc ‖NormedSpace.exp (t₀ • L) *ᵥ y‖
        ≤ (‖NormedSpace.exp (t₀ • L) *ᵥ e₁‖ + ‖NormedSpace.exp (t₀ • L) *ᵥ e₂‖) * ‖y‖ :=
          hdecomp y hy t₀
      _ ≤ (1 / 4 + 1 / 4) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (add_le_add h_e₁_t₀ h_e₂_t₀) (norm_nonneg y)
      _ = (1 / 2 : ℝ) * ‖y‖ := by ring
  have hpow_t₀ : ∀ (n : ℕ) (y : Fin 3 → ℝ), y 0 + y 1 + y 2 = 0 →
      ‖NormedSpace.exp (((n : ℝ) * t₀) • L) *ᵥ y‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    intro n; induction n with
    | zero => intro y _; simp [NormedSpace.exp_zero, Matrix.one_mulVec]
    | succ n ih =>
      intro y hy
      rw [show (((n + 1 : ℕ) : ℝ) * t₀) = t₀ + (n : ℝ) * t₀ by push_cast; ring,
        Matrix.MetzlerPerron.exp_smul_mulVec_add]
      have hsum_z : (NormedSpace.exp (((n : ℝ) * t₀) • L) *ᵥ y) 0 +
          (NormedSpace.exp (((n : ℝ) * t₀) • L) *ᵥ y) 1 +
          (NormedSpace.exp (((n : ℝ) * t₀) • L) *ᵥ y) 2 = 0 := by
        rw [sum_exp_smul_homeWorkOdeMatrix_mulVec, hy]
      calc ‖NormedSpace.exp (t₀ • L) *ᵥ (NormedSpace.exp (((n : ℝ) * t₀) • L) *ᵥ y)‖
          ≤ (1 / 2 : ℝ) * ‖NormedSpace.exp (((n : ℝ) * t₀) • L) *ᵥ y‖ := hstep_t₀ _ hsum_z
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖y‖) := by gcongr; exact ih y hy
        _ = (1 / 2 : ℝ) ^ (n + 1) * ‖y‖ := by ring
  let f : ℝ → ℝ := fun r ↦ ‖NormedSpace.exp (r • L) *ᵥ e₁‖ + ‖NormedSpace.exp (r • L) *ᵥ e₂‖
  have hf_cont : Continuous f :=
    (continuous_iff_continuousAt.mpr fun r ↦
      (Matrix.MetzlerPerron.hasDerivAt_exp_smul_mulVec L e₁ r).continuousAt).norm.add
      (continuous_iff_continuousAt.mpr fun r ↦
        (Matrix.MetzlerPerron.hasDerivAt_exp_smul_mulVec L e₂ r).continuousAt).norm
  obtain ⟨r_max, _, hr_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, le_rfl, ht₀_pos.le⟩ : (Set.Icc 0 t₀).Nonempty) hf_cont.continuousOn
  let K : ℝ := max (f r_max) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := Real.log 2 / t₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * K, by positivity, δ, div_pos hlog2_pos ht₀_pos, fun y hy t ht ↦ ?_⟩
  let n : ℕ := Nat.floor (t / t₀)
  let r : ℝ := t - (n : ℝ) * t₀
  have hr_nn : 0 ≤ r := by
    have := (le_div_iff₀ ht₀_pos).mp (Nat.floor_le (div_nonneg ht ht₀_pos.le))
    linarith
  have h_lt_n1 : t / t₀ < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / t₀)
  have hr_lt : r < t₀ := by have := (div_lt_iff₀ ht₀_pos).mp h_lt_n1; linarith
  have hfr_le : f r ≤ K := (hr_max ⟨hr_nn, hr_lt.le⟩).trans (le_max_left _ _)
  let z : Fin 3 → ℝ := NormedSpace.exp (((n : ℝ) * t₀) • L) *ᵥ y
  have hz_sum : z 0 + z 1 + z 2 = 0 := by
    simp only [z]; rw [sum_exp_smul_homeWorkOdeMatrix_mulVec, hy]
  have hexp_split : NormedSpace.exp (t • L) *ᵥ y = NormedSpace.exp (r • L) *ᵥ z := by
    conv_lhs => rw [show t = r + (n : ℝ) * t₀ by simp [r]]
    rw [Matrix.MetzlerPerron.exp_smul_mulVec_add]
  have hhalf_pow : (1 / 2 : ℝ) ^ n ≤ 2 * Real.exp (-(δ * t)) := by
    have hpow_nat : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    have h_exp_half : (1 / 2 : ℝ) ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * (-Real.log 2)) := by
      rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
    have harg : ((n + 1 : ℕ) : ℝ) * (-Real.log 2) ≤ -(δ * t) := by
      have hmul : δ * t < ((n : ℝ) + 1) * Real.log 2 := by
        rw [show δ * t = (t / t₀) * Real.log 2 by simp only [δ]; ring]
        exact mul_lt_mul_of_pos_right h_lt_n1 hlog2_pos
      push_cast; linarith
    rw [hpow_nat, h_exp_half]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
  calc ‖NormedSpace.exp (t • L) *ᵥ y‖ = ‖NormedSpace.exp (r • L) *ᵥ z‖ := by rw [hexp_split]
    _ ≤ f r * ‖z‖ := hdecomp z hz_sum r
    _ ≤ K * ((1 / 2 : ℝ) ^ n * ‖y‖) :=
        mul_le_mul hfr_le (hpow_t₀ n y hy) (norm_nonneg z) hK_pos.le
    _ = K * ((1 / 2 : ℝ) ^ n) * ‖y‖ := by ring
    _ ≤ K * (2 * Real.exp (-(δ * t))) * ‖y‖ := by gcongr
    _ = (2 * K) * Real.exp (-(δ * t)) * ‖y‖ := by ring

private lemma ode_solution_eq_exp_mulVec {γ α χ u₀ V₀ W₀ : ℝ}
    {u V W : ℝ → ℝ} (hu0 : u 0 = u₀) (hV0 : V 0 = V₀) (hW0 : W 0 = W₀)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt u (χ * W t - γ * u t) (Set.Ici 0) t ∧
      HasDerivWithinAt V (-(α * V t) + γ * u t) (Set.Ici 0) t ∧
      HasDerivWithinAt W (α * V t - χ * W t) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    (![u t, V t, W t] : Fin 3 → ℝ) =
      NormedSpace.exp (t • homeWorkOdeMatrix γ α χ) *ᵥ ![u₀, V₀, W₀] := by
  let x : ℝ → Fin 3 → ℝ := fun s ↦ ![u s, V s, W s]
  let x₀ : Fin 3 → ℝ := ![u₀, V₀, W₀]
  have hx0 : x 0 = x₀ := by ext i; fin_cases i <;> simp [x, x₀, hu0, hV0, hW0]
  have hx_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (homeWorkOdeMatrix γ α χ *ᵥ x s) (Set.Ici 0) s := by
    intro s hs
    obtain ⟨hu, hV, hW⟩ := hode s hs
    have hd := ((hu.smul_const (![1, 0, 0] : Fin 3 → ℝ)).add
      (hV.smul_const (![0, 1, 0] : Fin 3 → ℝ))).add
      (hW.smul_const (![0, 0, 1] : Fin 3 → ℝ))
    have hval : (χ * W s - γ * u s) • (![1, 0, 0] : Fin 3 → ℝ) +
        (-(α * V s) + γ * u s) • (![0, 1, 0] : Fin 3 → ℝ) +
        (α * V s - χ * W s) • (![0, 0, 1] : Fin 3 → ℝ) =
        homeWorkOdeMatrix γ α χ *ᵥ x s := by
      ext i; fin_cases i <;> simp [x]
    rw [hval] at hd
    exact hd.congr (fun r _ ↦ by ext i; fin_cases i <;> simp [x])
      (by ext i; fin_cases i <;> simp [x])
  exact Matrix.MetzlerPerron.eq_exp_smul_mulVec_of_hasDerivWithinAt hx0 hx_deriv ht

private lemma exp_smul_homeWorkOdeEquilibrium {γ α χ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) (n t : ℝ) (ht : 0 ≤ t) :
    NormedSpace.exp (t • homeWorkOdeMatrix γ α χ) *ᵥ homeWorkOdeEquilibrium γ α χ n =
      homeWorkOdeEquilibrium γ α χ n := by
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun _ : ℝ ↦ homeWorkOdeEquilibrium γ α χ n)
        (homeWorkOdeMatrix γ α χ *ᵥ homeWorkOdeEquilibrium γ α χ n) (Set.Ici 0) s := by
    intro s _
    rw [homeWorkOdeEquilibrium_mulVec hγ hα hχ n]
    exact hasDerivWithinAt_const s (Set.Ici 0) _
  exact (Matrix.MetzlerPerron.eq_exp_smul_mulVec_of_hasDerivWithinAt rfl hderiv ht).symm

/-- Uniform-in-initial-data exponential convergence for the `3 × 3` linear total-mass ODE:
there exist `C > 0` and `δ > 0` depending only on `γ, α, χ` bounding the deviation of every
solution `(u, V, W)` on `[0, ∞)` from its equilibrium `(ū, V̄, W̄)`. -/
theorem le4_7_uniform {γ α χ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ) :
    ∃ C > 0, ∃ δ > 0,
      ∀ {u₀ V₀ W₀ : ℝ} {u V W : ℝ → ℝ},
        u 0 = u₀ → V 0 = V₀ → W 0 = W₀ →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt u (χ * W t - γ * u t) (Set.Ici 0) t ∧
          HasDerivWithinAt V (-(α * V t) + γ * u t) (Set.Ici 0) t ∧
          HasDerivWithinAt W (α * V t - χ * W t) (Set.Ici 0) t) →
        let n := u₀ + V₀ + W₀
        let uBar := n / (1 + γ / α + γ / χ)
        let vBar := n / (α / γ + 1 + α / χ)
        let wBar := n / (χ / γ + χ / α + 1)
        let D₀ := max |u₀ - uBar| (max |V₀ - vBar| |W₀ - wBar|)
        ∀ t : ℝ, 0 ≤ t →
          |u t - uBar| ≤ C * D₀ * Real.exp (-(δ * t)) ∧
          |V t - vBar| ≤ C * D₀ * Real.exp (-(δ * t)) ∧
          |W t - wBar| ≤ C * D₀ * Real.exp (-(δ * t)) := by
  obtain ⟨C, hC, δ, hδ, hdecay⟩ := exists_exp_decay_homeWorkOdeMatrix hγ hα hχ
  refine ⟨C, hC, δ, hδ, fun {u₀ V₀ W₀ u V W} hu0 hV0 hW0 hode ↦ ?_⟩
  dsimp only; intro t ht
  let n := u₀ + V₀ + W₀
  let x₀ : Fin 3 → ℝ := ![u₀, V₀, W₀]
  let xbar := homeWorkOdeEquilibrium γ α χ n
  let y := x₀ - xbar
  have hy_sum : y 0 + y 1 + y 2 = 0 := by
    have : y 0 + y 1 + y 2 = (x₀ 0 + x₀ 1 + x₀ 2) - (xbar 0 + xbar 1 + xbar 2) := by
      simp only [y, Pi.sub_apply]; ring
    rw [this, homeWorkOdeEquilibrium_sum hγ hα hχ n]
    simp [x₀, n]
  have hdiff : ![u t, V t, W t] - xbar =
      NormedSpace.exp (t • homeWorkOdeMatrix γ α χ) *ᵥ y := by
    calc ![u t, V t, W t] - xbar
        = NormedSpace.exp (t • homeWorkOdeMatrix γ α χ) *ᵥ x₀ -
            NormedSpace.exp (t • homeWorkOdeMatrix γ α χ) *ᵥ xbar := by
          rw [ode_solution_eq_exp_mulVec hu0 hV0 hW0 hode ht]
          dsimp only [x₀, xbar]
          rw [exp_smul_homeWorkOdeEquilibrium hγ hα hχ n t ht]
      _ = NormedSpace.exp (t • homeWorkOdeMatrix γ α χ) *ᵥ y :=
          (Matrix.mulVec_sub _ x₀ xbar).symm
  have hbound : ‖![u t, V t, W t] - xbar‖ ≤ C * Real.exp (-(δ * t)) * ‖y‖ := by
    rw [hdiff]; exact hdecay y hy_sum t ht
  have hy_norm : ‖y‖ ≤ max |u₀ - xbar 0| (max |V₀ - xbar 1| |W₀ - xbar 2|) := by
    refine (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))).mpr fun i ↦ ?_
    fin_cases i
    · change |u₀ - xbar 0| ≤ _; exact le_max_left _ _
    · change |V₀ - xbar 1| ≤ _; exact (le_max_left _ _).trans (le_max_right |u₀ - xbar 0| _)
    · change |W₀ - xbar 2| ≤ _; exact (le_max_right _ _).trans (le_max_right |u₀ - xbar 0| _)
  have h0 : |u t - xbar 0| ≤ C * Real.exp (-(δ * t)) * ‖y‖ := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (![u t, V t, W t] - xbar) 0).trans hbound
  have h1 : |V t - xbar 1| ≤ C * Real.exp (-(δ * t)) * ‖y‖ := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (![u t, V t, W t] - xbar) 1).trans hbound
  have h2 : |W t - xbar 2| ≤ C * Real.exp (-(δ * t)) * ‖y‖ := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (![u t, V t, W t] - xbar) 2).trans hbound
  have hscale : C * Real.exp (-(δ * t)) * ‖y‖ ≤
      C * max |u₀ - xbar 0| (max |V₀ - xbar 1| |W₀ - xbar 2|) * Real.exp (-(δ * t)) := by
    rw [mul_assoc, mul_comm (Real.exp (-(δ * t))) ‖y‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy_norm hC.le) (Real.exp_pos _).le
  have hx0 := homeWorkOdeEquilibrium_apply_0 hγ hα hχ n
  have hx1 := homeWorkOdeEquilibrium_apply_1 hγ hα hχ n
  have hx2 := homeWorkOdeEquilibrium_apply_2 hγ hα hχ n
  dsimp only [xbar] at hx0 hx1 hx2 h0 h1 h2 hscale
  rw [hx0] at h0 hscale; rw [hx1] at h1 hscale; rw [hx2] at h2 hscale
  exact ⟨h0.trans hscale, h1.trans hscale, h2.trans hscale⟩

private lemma tendsto_of_abs_sub_le_mul_exp {f : ℝ → ℝ} {L M δ : ℝ}
    (hδ : 0 < δ) (hbound : ∀ t : ℝ, 0 ≤ t → |f t - L| ≤ M * Real.exp (-(δ * t))) :
    Tendsto f atTop (𝓝 L) := by
  have h_zero : Tendsto (fun t : ℝ ↦ M * Real.exp (-(δ * t))) atTop (𝓝 0) := by
    have harg := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hδ)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul M
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ h_zero
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [Real.norm_eq_abs] using hbound t ht

/-- Perron–Frobenius mass conservation and exponential convergence for any solution `(u, V, W)`
of the `3 × 3` linear ODE with positive rates `γ, α, χ > 0` on `[0, ∞)`. -/
theorem le4_7 {γ α χ u₀ V₀ W₀ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hχ : 0 < χ)
    {u V W : ℝ → ℝ} (hu0 : u 0 = u₀) (hV0 : V 0 = V₀) (hW0 : W 0 = W₀)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt u (χ * W t - γ * u t) (Set.Ici 0) t ∧
      HasDerivWithinAt V (-(α * V t) + γ * u t) (Set.Ici 0) t ∧
      HasDerivWithinAt W (α * V t - χ * W t) (Set.Ici 0) t) :
    let n := u₀ + V₀ + W₀
    let uBar := n / (1 + γ / α + γ / χ)
    let vBar := n / (α / γ + 1 + α / χ)
    let wBar := n / (χ / γ + χ / α + 1)
    (∀ t : ℝ, 0 ≤ t → u t + V t + W t = n) ∧
    (Tendsto u atTop (𝓝 uBar) ∧
      Tendsto V atTop (𝓝 vBar) ∧
      Tendsto W atTop (𝓝 wBar)) ∧
    ∃ M > 0, ∃ δ > 0, ∀ t : ℝ, 0 ≤ t →
      |u t - uBar| ≤ M * Real.exp (-(δ * t)) ∧
      |V t - vBar| ≤ M * Real.exp (-(δ * t)) ∧
      |W t - wBar| ≤ M * Real.exp (-(δ * t)) := by
  dsimp only
  let n := u₀ + V₀ + W₀
  let uBar := n / (1 + γ / α + γ / χ)
  let vBar := n / (α / γ + 1 + α / χ)
  let wBar := n / (χ / γ + χ / α + 1)
  have hmass : ∀ t : ℝ, 0 ≤ t → u t + V t + W t = n := by
    intro t ht
    have hsol := ode_solution_eq_exp_mulVec hu0 hV0 hW0 hode ht
    have hsum := sum_exp_smul_homeWorkOdeMatrix_mulVec γ α χ t ![u₀, V₀, W₀]
    rw [← hsol] at hsum
    simpa [n] using hsum
  obtain ⟨C, hC, δ, hδ, hunif⟩ := le4_7_uniform hγ hα hχ
  let D₀ := max |u₀ - uBar| (max |V₀ - vBar| |W₀ - wBar|)
  let M : ℝ := C * (D₀ + 1)
  have hD₀_nn : 0 ≤ D₀ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hexp : ∀ t : ℝ, 0 ≤ t →
      |u t - uBar| ≤ M * Real.exp (-(δ * t)) ∧
      |V t - vBar| ≤ M * Real.exp (-(δ * t)) ∧
      |W t - wBar| ≤ M * Real.exp (-(δ * t)) := by
    intro t ht
    obtain ⟨hu_b, hV_b, hW_b⟩ := hunif hu0 hV0 hW0 hode t ht
    have hCD : C * D₀ * Real.exp (-(δ * t)) ≤ M * Real.exp (-(δ * t)) :=
      mul_le_mul_of_nonneg_right (by simp only [M]; nlinarith) (Real.exp_pos _).le
    exact ⟨hu_b.trans hCD, hV_b.trans hCD, hW_b.trans hCD⟩
  exact ⟨hmass,
    ⟨tendsto_of_abs_sub_le_mul_exp hδ fun t ht ↦ (hexp t ht).1,
     tendsto_of_abs_sub_le_mul_exp hδ fun t ht ↦ (hexp t ht).2.1,
     tendsto_of_abs_sub_le_mul_exp hδ fun t ht ↦ (hexp t ht).2.2⟩,
    M, mul_pos hC (by linarith), δ, hδ, hexp⟩

end HomeWorkOde

end Papers.arxiv_2309_17030

end
