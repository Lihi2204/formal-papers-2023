module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duván Cardona, André Pedroso Kowacs,
   "Global hypoellipticity of $G$-invariant operators on homogeneous vector bundles",
   arXiv:2310.17288, https://arxiv.org/abs/2310.17288. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17288.Defs

/-!
# Theorem 3.1 and Examples 3.1, 3.3, and 3.4 on Compact Lie Groups

This module formalizes Theorem 3.1 together with Examples 3.1, 3.3 (fractional powers of a
Hörmander sub-Laplacian), and 3.4
(`\label{subellineq}`, subelliptic operators) from Duván Cardona and André Pedroso Kowacs,
*Global hypoellipticity of $G$-invariant operators on homogeneous vector bundles*
(`arXiv:2310.17288v1`):

1. **Theorem 3.1 (`\label{theoghcompact}`, `main.tex:487-500, 608-649`)**:
   A left-invariant pseudo-differential operator (Fourier multiplier) $D$ on a compact Lie group
   $G$ with matrix symbol $\sigma_D$ is globally hypoelliptic (`IsGloballyHypoellipticG`) if and
   only if there exist $C > 0$ and $k \in \mathbb{R}$ such that
   $$\lambda_{\min}[\sigma_D(\xi)] \ge C \langle \xi \rangle^k$$
   for all but finitely many $[\xi] \in \widehat{G}$ (`isGloballyHypoellipticG_iff`).
2. **Example 3.1 (`\label{examplediag}`, `main.tex:773-779`)**:
   For a left-invariant operator with diagonal matrix symbol
   $\sigma_D(\xi) = \mathrm{diag}(d(\xi)_1, \dots, d(\xi)_{d_\xi})$, global hypoellipticity holds
   if and only if there exist $C > 0$ and $k \in \mathbb{R}$ such that
   $|d(\xi)_j| \ge C \langle \xi \rangle^k$ for all $1 \le j \le d_\xi$ and all but finitely many
   $[\xi] \in \widehat{G}$ (`isGloballyHypoellipticG_diagonal_iff`).
3. **Example 3.3 (`main.tex:801-816`)**:
   Under the Garetto–Ruzhansky eigenvalue bounds
   $C_2 \langle \xi \rangle^{1/\kappa} \le (1 + \nu_j(\xi)^2)^{1/2} \le C_1 \langle \xi \rangle$
   for a step-$\kappa$ Hörmander sub-Laplacian $\mathcal{L}$, the fractional power
   $(\mathrm{Id} - \mathcal{L})^{s/2}$ is globally hypoelliptic for every $s \in \mathbb{R}$
   (`isGloballyHypoellipticG_fractionalSubLaplacian`).
4. **Example 3.4 (`\label{subellineq}`, `main.tex:818-851`)**:
   Any subelliptic operator $\mathcal{L}$ satisfying the subelliptic estimate
   $\|u\|_{H^{2/r}(G)} \le C (\|\mathcal{L} u\|_{L^2(G)} + \|u\|_{L^2(G)})$ (or its squared
   Plancherel form `main.tex:838`) satisfies
   $\lambda_{\min}[\sigma_{\mathcal{L}}(\xi)] \ge \sqrt{C^{-1} \langle \xi \rangle^{2/r} - 1}$
   (respectively $\lambda_{\min}[\sigma_{\mathcal{L}}(\xi)] \ge
   C^{-1} \langle \xi \rangle^{2/r} - 1$) and is therefore globally hypoelliptic
   (`smallestSingularValue_ge_sqrt_of_sq_subelliptic_estimate`,
   `isGloballyHypoellipticG_of_sq_subelliptic_estimate`,
   `smallestSingularValue_ge_of_subelliptic_estimate`,
   `isGloballyHypoellipticG_of_subelliptic_estimate`).
-/

public section

noncomputable section

open Filter Finset Matrix
open scoped BigOperators ComplexOrder InnerProductSpace Topology

namespace Papers.arxiv_2310_17288

variable {G ι : Type*} [Group G] [TopologicalSpace G]

/-! ### 1. Cofinite Summability and Sequence Extraction Helpers -/

private lemma summable_of_nonneg_of_eventually_le_cofinite {f g : ι → ℝ}
    (hf : ∀ ξ : ι, 0 ≤ f ξ) (hfg : ∀ᶠ ξ in Filter.cofinite, f ξ ≤ g ξ) (hg : Summable g) :
    Summable f := by
  classical
  let f₁ : ι → ℝ := fun ξ ↦ if f ξ ≤ g ξ then f ξ else 0
  let f₂ : ι → ℝ := fun ξ ↦ if f ξ ≤ g ξ then 0 else f ξ
  have hg_pos : Summable fun ξ ↦ max (g ξ) 0 :=
    (hg.add hg.abs).mul_left (1 / 2) |>.congr fun ξ ↦ by
      rw [max_def]
      split_ifs with h
      · rw [abs_of_nonpos h]
        ring
      · push Not at h
        rw [abs_of_pos h]
        ring
  have hf₁_nonneg : ∀ ξ : ι, 0 ≤ f₁ ξ := by
    intro ξ
    dsimp [f₁]
    split_ifs
    · exact hf ξ
    · exact le_refl 0
  have hf₁_le : ∀ ξ : ι, f₁ ξ ≤ max (g ξ) 0 := by
    intro ξ
    dsimp [f₁]
    split_ifs with h
    · exact h.trans (le_max_left _ _)
    · exact le_max_right _ _
  have hf₁_sum : Summable f₁ := Summable.of_nonneg_of_le hf₁_nonneg hf₁_le hg_pos
  have hfin : {ξ : ι | ¬ f ξ ≤ g ξ}.Finite := Filter.eventually_cofinite.mp hfg
  have hf₂_sum : Summable f₂ := by
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun ξ hξ ↦ ?_
    rw [Set.Finite.mem_toFinset] at hξ
    have hle : f ξ ≤ g ξ := by
      by_contra hnot
      exact hξ hnot
    dsimp [f₂]
    exact ite_eq_left_iff.mpr fun h ↦ (h hle).elim
  refine (hf₁_sum.add hf₂_sum).congr fun ξ ↦ ?_
  dsimp [f₁, f₂]
  split_ifs <;> ring

private noncomputable def chooseDistinctSeq (B : ℕ → Set ι) (hB : ∀ k : ℕ, (B k).Infinite) :
    ℕ → ι
  | k =>
    have hne : (B k \ Set.range fun i : Fin k ↦ chooseDistinctSeq B hB i.1).Nonempty :=
      ((hB k).sdiff (Set.finite_range _)).nonempty
    hne.some

private lemma chooseDistinctSeq_mem_diff (B : ℕ → Set ι) (hB : ∀ k : ℕ, (B k).Infinite) (k : ℕ) :
    chooseDistinctSeq B hB k ∈
      B k \ Set.range fun i : Fin k ↦ chooseDistinctSeq B hB i.1 := by
  rw [chooseDistinctSeq]
  exact Set.Nonempty.some_mem _

private lemma chooseDistinctSeq_mem (B : ℕ → Set ι) (hB : ∀ k : ℕ, (B k).Infinite) (k : ℕ) :
    chooseDistinctSeq B hB k ∈ B k :=
  (chooseDistinctSeq_mem_diff B hB k).1

private lemma chooseDistinctSeq_ne_of_lt (B : ℕ → Set ι) (hB : ∀ k : ℕ, (B k).Infinite)
    {i k : ℕ} (hik : i < k) :
    chooseDistinctSeq B hB i ≠ chooseDistinctSeq B hB k := by
  intro heq
  have hnot := (chooseDistinctSeq_mem_diff B hB k).2
  exact hnot ⟨⟨i, hik⟩, heq⟩

private lemma chooseDistinctSeq_injective (B : ℕ → Set ι) (hB : ∀ k : ℕ, (B k).Infinite) :
    Function.Injective (chooseDistinctSeq B hB) := by
  intro i k heq
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact (chooseDistinctSeq_ne_of_lt B hB hik heq).elim
  · rfl
  · exact (chooseDistinctSeq_ne_of_lt B hB hki heq.symm).elim

/-! ### 2. Theorem 3.1: Global Hypoellipticity on Compact Lie Groups -/

section Theorem3_1

/-- Frequency-wise lower bound on the Sobolev energy of `fourierMultiplierG σ_D u` from Lemma 3.1
(`main.tex:611-621`):
`smallestSingularValue (σ_D ξ) ^ 2 * sobolevTermG models ν s u ξ ≤
  sobolevTermG models ν s (fourierMultiplierG σ_D u) ξ`. -/
theorem smallestSingularValue_sq_mul_sobolevTermG_le
    (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s : ℝ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι) :
    smallestSingularValue (σ_D ξ) ^ 2 * sobolevTermG models ν s u ξ ≤
      sobolevTermG models ν s (fourierMultiplierG σ_D u) ξ := by
  simp only [sobolevTermG_apply, fourierMultiplierG_apply]
  have hnonneg : 0 ≤ ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (TauCeti.spectralBracket_nonneg ν ξ) _)
  calc
    smallestSingularValue (σ_D ξ) ^ 2 *
        (((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) *
          TauCeti.matrixHilbertSchmidtNormSq (u ξ))
      = ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) *
          (smallestSingularValue (σ_D ξ) ^ 2 * TauCeti.matrixHilbertSchmidtNormSq (u ξ)) := by
        ring
    _ ≤ ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (2 * s) *
          TauCeti.matrixHilbertSchmidtNormSq (σ_D ξ * u ξ) :=
        mul_le_mul_of_nonneg_left
          (sq_smallestSingularValue_mul_matrixHilbertSchmidtNormSq_le (σ_D ξ) (u ξ)) hnonneg

/-- If `C * TauCeti.spectralBracket ν ξ ^ k ≤ smallestSingularValue (σ_D ξ)` (`0 ≤ C`, `0 ≤ ν ξ`),
then `C ^ 2 * sobolevTermG models ν (s + k) u ξ ≤
  sobolevTermG models ν s (fourierMultiplierG σ_D u) ξ` (`main.tex:621-623`). -/
theorem mul_sobolevTermG_add_le_of_le_smallestSingularValue
    (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (s C k : ℝ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ : ι)
    (hC : 0 ≤ C) (hν : 0 ≤ ν ξ)
    (hσ : C * TauCeti.spectralBracket ν ξ ^ k ≤ smallestSingularValue (σ_D ξ)) :
    C ^ 2 * sobolevTermG models ν (s + k) u ξ ≤
      sobolevTermG models ν s (fourierMultiplierG σ_D u) ξ := by
  have hpos : 0 < TauCeti.spectralBracket ν ξ := TauCeti.spectralBracket_pos hν
  have hrpow_add :
      TauCeti.spectralBracket ν ξ ^ (2 * (s + k)) =
        TauCeti.spectralBracket ν ξ ^ (2 * s) * (TauCeti.spectralBracket ν ξ ^ k) ^ 2 := by
    rw [mul_add, Real.rpow_add hpos, ← Real.rpow_natCast (TauCeti.spectralBracket ν ξ ^ k) 2,
      ← Real.rpow_mul (le_of_lt hpos)]
    ring_nf
  have hsq_le :
      (C * TauCeti.spectralBracket ν ξ ^ k) ^ 2 ≤ smallestSingularValue (σ_D ξ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hpos) k)) hσ 2
  calc
    C ^ 2 * sobolevTermG models ν (s + k) u ξ
      = (C * TauCeti.spectralBracket ν ξ ^ k) ^ 2 * sobolevTermG models ν s u ξ := by
        simp only [sobolevTermG_apply, hrpow_add]
        ring
    _ ≤ smallestSingularValue (σ_D ξ) ^ 2 * sobolevTermG models ν s u ξ :=
        mul_le_mul_of_nonneg_right hsq_le (sobolevTermG_nonneg models ν s u ξ)
    _ ≤ sobolevTermG models ν s (fourierMultiplierG σ_D u) ξ :=
        smallestSingularValue_sq_mul_sobolevTermG_le models ν s σ_D u ξ

/-- **Theorem 3.1 (sufficiency)** (`\label{theoghcompact}`, `main.tex:609-624`): if there exist
`C > 0` and `k : ℝ` such that
`C * TauCeti.spectralBracket ν ξ ^ k ≤ smallestSingularValue (σ_D ξ)` for all but finitely many
`ξ : ι`, then `IsGloballyHypoellipticG models ν σ_D`. -/
theorem isGloballyHypoellipticG_of_cofinite_lower_bound
    (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (hν : ∀ ξ : ι, 0 ≤ ν ξ)
    (h : ∃ C > 0, ∃ k : ℝ, ∀ᶠ ξ in Filter.cofinite,
      C * TauCeti.spectralBracket ν ξ ^ k ≤ smallestSingularValue (σ_D ξ)) :
    IsGloballyHypoellipticG models ν σ_D := by
  rcases h with ⟨C, hC, k, hcof⟩
  rw [isGloballyHypoellipticG_iff_def]
  intro u _ huD
  rw [isSmoothG_iff] at huD ⊢
  intro r
  rw [inSobolevG_iff]
  have hDu : Summable (sobolevTermG models ν (r - k) (fourierMultiplierG σ_D u)) :=
    (inSobolevG_iff models ν (r - k) (fourierMultiplierG σ_D u)).mp (huD (r - k))
  have hDu_scaled :
      Summable fun ξ : ι ↦
        (C ^ 2)⁻¹ * sobolevTermG models ν (r - k) (fourierMultiplierG σ_D u) ξ :=
    hDu.mul_left (C ^ 2)⁻¹
  refine summable_of_nonneg_of_eventually_le_cofinite (sobolevTermG_nonneg models ν r u) ?_
    hDu_scaled
  filter_upwards [hcof] with ξ hξ
  have hstep :=
    mul_sobolevTermG_add_le_of_le_smallestSingularValue models ν (r - k) C k σ_D u ξ
      (le_of_lt hC) (hν ξ) hξ
  rw [sub_add_cancel] at hstep
  have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC
  calc
    sobolevTermG models ν r u ξ
      = (C ^ 2)⁻¹ * (C ^ 2 * sobolevTermG models ν r u ξ) := by
        rw [inv_mul_cancel_left₀ (ne_of_gt hC2_pos)]
    _ ≤ (C ^ 2)⁻¹ * sobolevTermG models ν (r - k) (fourierMultiplierG σ_D u) ξ :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (le_of_lt hC2_pos))

/-- Single-mode Fourier coefficient family supported at `ξ₀ : ι`, whose matrix at `ξ₀` has first
column `v` and all other columns `0` (`main.tex:635, 829`). -/
def singleModeCoeff (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι] (ξ₀ : ι)
    (v : EuclideanSpace ℂ (Fin (models ξ₀).dim)) (ξ : ι) :
    Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ :=
  if h : ξ = ξ₀ then h ▸ singleColMatrix ⟨0, (models ξ₀).dim_pos⟩ v else 0

/-- Evaluation of `singleModeCoeff` at its support frequency `ξ₀`. -/
@[simp, grind =]
theorem singleModeCoeff_self (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι] (ξ₀ : ι)
    (v : EuclideanSpace ℂ (Fin (models ξ₀).dim)) :
    singleModeCoeff models ξ₀ v ξ₀ = singleColMatrix ⟨0, (models ξ₀).dim_pos⟩ v := by
  simp [singleModeCoeff]

/-- Evaluation of `singleModeCoeff` away from `ξ₀`. -/
theorem singleModeCoeff_of_ne (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι] (ξ₀ : ι)
    (v : EuclideanSpace ℂ (Fin (models ξ₀).dim)) {ξ : ι} (h : ξ ≠ ξ₀) :
    singleModeCoeff models ξ₀ v ξ = 0 := by
  simp [singleModeCoeff, h]

/-- The squared Hilbert–Schmidt norm of `singleModeCoeff models ξ₀ v ξ₀` equals `‖v‖ ^ 2`. -/
theorem matrixHilbertSchmidtNormSq_singleModeCoeff_self
    (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι] (ξ₀ : ι)
    (v : EuclideanSpace ℂ (Fin (models ξ₀).dim)) :
    TauCeti.matrixHilbertSchmidtNormSq (singleModeCoeff models ξ₀ v ξ₀) = ‖v‖ ^ 2 := by
  rw [singleModeCoeff_self, ← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq,
    rectHilbertSchmidtNormSq_singleColMatrix]

/-- The squared Hilbert–Schmidt norm of `fourierMultiplierG σ_D (singleModeCoeff models ξ₀ v) ξ₀`
equals `‖(σ_D ξ₀).toEuclideanLin v‖ ^ 2`. -/
theorem matrixHilbertSchmidtNormSq_fourierMultiplierG_singleModeCoeff_self
    (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι]
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ₀ : ι)
    (v : EuclideanSpace ℂ (Fin (models ξ₀).dim)) :
    TauCeti.matrixHilbertSchmidtNormSq
        (fourierMultiplierG σ_D (singleModeCoeff models ξ₀ v) ξ₀) =
      ‖(σ_D ξ₀).toEuclideanLin v‖ ^ 2 := by
  rw [fourierMultiplierG_apply, singleModeCoeff_self,
    ← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq,
    rectHilbertSchmidtNormSq_mul_singleColMatrix]

/-- Frequency-wise Sobolev energy of `singleModeCoeff models ξ₀ v`. -/
theorem sobolevTermG_singleModeCoeff (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι]
    (ν : ι → ℝ) (s : ℝ) (ξ₀ : ι) (v : EuclideanSpace ℂ (Fin (models ξ₀).dim)) (ξ : ι) :
    sobolevTermG models ν s (singleModeCoeff models ξ₀ v) ξ =
      if ξ = ξ₀ then
        ((models ξ₀).dim : ℝ) * TauCeti.spectralBracket ν ξ₀ ^ (2 * s) * ‖v‖ ^ 2
      else 0 := by
  by_cases h : ξ = ξ₀
  · subst h
    rw [ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim, sobolevTermG_apply,
      matrixHilbertSchmidtNormSq_singleModeCoeff_self]
  · rw [ite_eq_right_iff.mpr fun heq ↦ (h heq).elim, sobolevTermG_apply,
      singleModeCoeff_of_ne models ξ₀ v h,
      ← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq,
      rectHilbertSchmidtNormSq_zero, mul_zero]

/-- Frequency-wise Sobolev energy of `fourierMultiplierG σ_D (singleModeCoeff models ξ₀ v)`. -/
theorem sobolevTermG_fourierMultiplierG_singleModeCoeff
    (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι] (ν : ι → ℝ) (s : ℝ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ₀ : ι)
    (v : EuclideanSpace ℂ (Fin (models ξ₀).dim)) (ξ : ι) :
    sobolevTermG models ν s (fourierMultiplierG σ_D (singleModeCoeff models ξ₀ v)) ξ =
      if ξ = ξ₀ then
        ((models ξ₀).dim : ℝ) * TauCeti.spectralBracket ν ξ₀ ^ (2 * s) *
          ‖(σ_D ξ₀).toEuclideanLin v‖ ^ 2
      else 0 := by
  by_cases h : ξ = ξ₀
  · subst h
    rw [ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim, sobolevTermG_apply,
      matrixHilbertSchmidtNormSq_fourierMultiplierG_singleModeCoeff_self]
  · rw [ite_eq_right_iff.mpr fun heq ↦ (h heq).elim, sobolevTermG_apply,
      fourierMultiplierG_apply, singleModeCoeff_of_ne models ξ₀ v h, Matrix.mul_zero,
      ← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq,
      rectHilbertSchmidtNormSq_zero, mul_zero]

/-- Every single-mode coefficient family is smooth (`IsSmoothG`). -/
theorem isSmoothG_singleModeCoeff (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι]
    (ν : ι → ℝ) (ξ₀ : ι) (v : EuclideanSpace ℂ (Fin (models ξ₀).dim)) :
    IsSmoothG models ν (singleModeCoeff models ξ₀ v) := by
  rw [isSmoothG_iff]
  intro s
  rw [inSobolevG_iff]
  refine summable_of_ne_finset_zero (s := {ξ₀}) fun ξ hξ ↦ ?_
  rw [Finset.mem_singleton] at hξ
  rw [sobolevTermG_singleModeCoeff, ite_eq_right_iff.mpr fun h ↦ (hξ h).elim]

/-- Every single-mode coefficient family is a distribution (`IsDistributionG`). -/
theorem isDistributionG_singleModeCoeff (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι]
    (ν : ι → ℝ) (ξ₀ : ι) (v : EuclideanSpace ℂ (Fin (models ξ₀).dim)) :
    IsDistributionG models ν (singleModeCoeff models ξ₀ v) :=
  (isSmoothG_singleModeCoeff models ν ξ₀ v).isDistributionG

/-- Squared Sobolev norm of `singleModeCoeff models ξ₀ v`. -/
@[simp, grind =]
theorem sobolevNormSqG_singleModeCoeff (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι]
    (ν : ι → ℝ) (s : ℝ) (ξ₀ : ι) (v : EuclideanSpace ℂ (Fin (models ξ₀).dim)) :
    sobolevNormSqG models ν s (singleModeCoeff models ξ₀ v) =
      ((models ξ₀).dim : ℝ) * TauCeti.spectralBracket ν ξ₀ ^ (2 * s) * ‖v‖ ^ 2 := by
  rw [sobolevNormSqG_def, tsum_eq_single ξ₀]
  · rw [sobolevTermG_singleModeCoeff, ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]
  · intro ξ hξ
    rw [sobolevTermG_singleModeCoeff, ite_eq_right_iff.mpr fun h ↦ (hξ h).elim]

/-- Squared Sobolev norm of `fourierMultiplierG σ_D (singleModeCoeff models ξ₀ v)`. -/
@[simp, grind =]
theorem sobolevNormSqG_fourierMultiplierG_singleModeCoeff
    (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι] (ν : ι → ℝ) (s : ℝ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ) (ξ₀ : ι)
    (v : EuclideanSpace ℂ (Fin (models ξ₀).dim)) :
    sobolevNormSqG models ν s (fourierMultiplierG σ_D (singleModeCoeff models ξ₀ v)) =
      ((models ξ₀).dim : ℝ) * TauCeti.spectralBracket ν ξ₀ ^ (2 * s) *
        ‖(σ_D ξ₀).toEuclideanLin v‖ ^ 2 := by
  rw [sobolevNormSqG_def, tsum_eq_single ξ₀]
  · rw [sobolevTermG_fourierMultiplierG_singleModeCoeff,
      ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim]
  · intro ξ hξ
    rw [sobolevTermG_fourierMultiplierG_singleModeCoeff,
      ite_eq_right_iff.mpr fun h ↦ (hξ h).elim]

/-- **Theorem 3.1 (necessity)** (`\label{theoghcompact}`, `main.tex:624-649`): if there exists
`t₀ : ℝ` such that `∑_{ξ} d_ξ^2 ⟨ξ⟩^{-2 t₀} < ∞` and `IsGloballyHypoellipticG models ν σ_D`,
then there exist `C > 0` and `k : ℝ` such that
`C * TauCeti.spectralBracket ν ξ ^ k ≤ smallestSingularValue (σ_D ξ)` for all but finitely many
`ξ : ι`. -/
theorem cofinite_lower_bound_of_isGloballyHypoellipticG
    (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (hν : ∀ ξ : ι, 0 ≤ ν ξ)
    (hw : ∃ t₀ : ℝ,
      Summable fun ξ : ι ↦ ((models ξ).dim : ℝ) ^ 2 * TauCeti.spectralBracket ν ξ ^ (-2 * t₀))
    (hgh : IsGloballyHypoellipticG models ν σ_D) :
    ∃ C > 0, ∃ k : ℝ, ∀ᶠ ξ in Filter.cofinite,
      C * TauCeti.spectralBracket ν ξ ^ k ≤ smallestSingularValue (σ_D ξ) := by
  classical
  by_contra hnot
  rcases hw with ⟨t₀, hsum_t₀⟩
  let B : ℕ → Set ι := fun k ↦
    {ξ : ι |
      smallestSingularValue (σ_D ξ) <
        (2 : ℝ) ^ (-(k : ℝ)) * TauCeti.spectralBracket ν ξ ^ (-(k : ℝ))}
  have hB_inf : ∀ k : ℕ, (B k).Infinite := by
    intro k
    rw [Set.Infinite]
    intro hfin
    apply hnot
    refine ⟨(2 : ℝ) ^ (-(k : ℝ)), Real.rpow_pos_of_pos two_pos _, -(k : ℝ), ?_⟩
    rw [Filter.eventually_cofinite]
    refine hfin.subset fun ξ hξ ↦ ?_
    simpa [B, not_le] using hξ
  let seq : ℕ → ι := chooseDistinctSeq B hB_inf
  have hseq_inj : Function.Injective seq := chooseDistinctSeq_injective B hB_inf
  have hseq_lt : ∀ k : ℕ,
      smallestSingularValue (σ_D (seq k)) <
        (2 : ℝ) ^ (-(k : ℝ)) * TauCeti.spectralBracket ν (seq k) ^ (-(k : ℝ)) :=
    chooseDistinctSeq_mem B hB_inf
  have hex_v : ∀ k : ℕ,
      ∃ v : EuclideanSpace ℂ (Fin (models (seq k)).dim),
        ‖v‖ = 1 ∧ ‖(σ_D (seq k)).toEuclideanLin v‖ = smallestSingularValue (σ_D (seq k)) := by
    intro k
    have : Nonempty (Fin (models (seq k)).dim) := ⟨⟨0, (models (seq k)).dim_pos⟩⟩
    obtain ⟨v, hv1, -, hvA⟩ := exists_unit_eigenvector_smallestSingularValue (σ_D (seq k))
    exact ⟨v, hv1, hvA⟩
  choose v hv_norm hv_apply using hex_v
  let u : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ := fun ξ ↦
    if h : ∃ k : ℕ, seq k = ξ then
      singleModeCoeff models (seq h.choose) (v h.choose) ξ
    else 0
  have hu_seq : ∀ k : ℕ, u (seq k) = singleColMatrix ⟨0, (models (seq k)).dim_pos⟩ (v k) := by
    intro k
    have hex : ∃ m : ℕ, seq m = seq k := ⟨k, rfl⟩
    dsimp [u]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hmk : hex.choose = k := hseq_inj hex.choose_spec
    rw [hmk, singleModeCoeff_self]
  have hu_not_range : ∀ ξ : ι, (¬ ∃ k : ℕ, seq k = ξ) → u ξ = 0 := by
    intro ξ hξ
    dsimp [u]
    exact dite_eq_right_of_eq_false (eq_false hξ)
  have hdim_ge_one : ∀ ξ : ι, (1 : ℝ) ≤ ((models ξ).dim : ℝ) := by
    intro ξ
    exact Nat.one_le_cast.mpr (models ξ).dim_pos
  have hdim_le_sq : ∀ ξ : ι, ((models ξ).dim : ℝ) ≤ ((models ξ).dim : ℝ) ^ 2 := by
    intro ξ
    have h1 := hdim_ge_one ξ
    nlinarith
  have hu_hs_le_one : ∀ ξ : ι, TauCeti.matrixHilbertSchmidtNormSq (u ξ) ≤ 1 := by
    intro ξ
    by_cases h : ∃ k : ℕ, seq k = ξ
    · rcases h with ⟨k, rfl⟩
      rw [hu_seq k, ← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq,
        rectHilbertSchmidtNormSq_singleColMatrix, hv_norm k, one_pow]
    · rw [hu_not_range ξ h, ← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq,
        rectHilbertSchmidtNormSq_zero]
      exact zero_le_one
  have hu_dist : IsDistributionG models ν u := by
    rw [isDistributionG_iff]
    refine ⟨-t₀, ?_⟩
    rw [inSobolevG_iff]
    refine Summable.of_nonneg_of_le (sobolevTermG_nonneg models ν (-t₀) u) (fun ξ ↦ ?_) hsum_t₀
    rw [sobolevTermG_apply]
    have hbr : TauCeti.spectralBracket ν ξ ^ (2 * -t₀) =
        TauCeti.spectralBracket ν ξ ^ (-2 * t₀) := by ring_nf
    rw [hbr]
    have hnonneg : 0 ≤ TauCeti.spectralBracket ν ξ ^ (-2 * t₀) :=
      Real.rpow_nonneg (TauCeti.spectralBracket_nonneg ν ξ) _
    calc
      ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (-2 * t₀) *
          TauCeti.matrixHilbertSchmidtNormSq (u ξ)
        ≤ ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (-2 * t₀) * 1 :=
          mul_le_mul_of_nonneg_left (hu_hs_le_one ξ)
            (mul_nonneg (Nat.cast_nonneg _) hnonneg)
      _ = ((models ξ).dim : ℝ) * TauCeti.spectralBracket ν ξ ^ (-2 * t₀) := mul_one _
      _ ≤ ((models ξ).dim : ℝ) ^ 2 * TauCeti.spectralBracket ν ξ ^ (-2 * t₀) :=
          mul_le_mul_of_nonneg_right (hdim_le_sq ξ) hnonneg
  have hu_Du_smooth : IsSmoothG models ν (fourierMultiplierG σ_D u) := by
    rw [isSmoothG_iff]
    intro s
    rw [inSobolevG_iff]
    let N : ℕ := Nat.ceil (max (s + t₀) 0) + 1
    let S : Finset ι := (Finset.range N).image seq
    refine summable_of_nonneg_of_eventually_le_cofinite
      (sobolevTermG_nonneg models ν s (fourierMultiplierG σ_D u)) ?_ hsum_t₀
    rw [Filter.eventually_cofinite]
    refine (Finset.finite_toSet S).subset fun ξ hξ ↦ ?_
    by_contra hξS
    apply hξ
    by_cases hex : ∃ k : ℕ, seq k = ξ
    · rcases hex with ⟨k, rfl⟩
      have hkN : N ≤ k := by
        by_contra hlt
        apply hξS
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨k, Finset.mem_range.mpr (not_le.mp hlt), rfl⟩
      have hst_le_k : s + t₀ ≤ (k : ℝ) := by
        have h1 : s + t₀ ≤ max (s + t₀) 0 := le_max_left _ _
        have h2 : max (s + t₀) 0 ≤ (Nat.ceil (max (s + t₀) 0) : ℝ) :=
          Nat.le_ceil (max (s + t₀) 0)
        have h3 : (Nat.ceil (max (s + t₀) 0) : ℝ) ≤ (N : ℝ) := by
          dsimp [N]
          push_cast
          linarith
        have h4 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN
        linarith
      have hDu_hs :
          TauCeti.matrixHilbertSchmidtNormSq (fourierMultiplierG σ_D u (seq k)) =
            smallestSingularValue (σ_D (seq k)) ^ 2 := by
        rw [fourierMultiplierG_apply, hu_seq k,
          ← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq,
          rectHilbertSchmidtNormSq_mul_singleColMatrix, hv_apply k]
      have h2_le_one : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 := by
        calc
          (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (neg_nonpos.mpr (Nat.cast_nonneg k))
          _ = 1 := Real.rpow_zero 2
      have hbr_pos : 0 < TauCeti.spectralBracket ν (seq k) :=
        TauCeti.spectralBracket_pos (hν (seq k))
      have hbr_ge_one : 1 ≤ TauCeti.spectralBracket ν (seq k) :=
        TauCeti.one_le_spectralBracket (hν (seq k))
      have hssv_le :
          smallestSingularValue (σ_D (seq k)) ≤
            TauCeti.spectralBracket ν (seq k) ^ (-(k : ℝ)) := by
        calc
          smallestSingularValue (σ_D (seq k))
            ≤ (2 : ℝ) ^ (-(k : ℝ)) * TauCeti.spectralBracket ν (seq k) ^ (-(k : ℝ)) :=
              le_of_lt (hseq_lt k)
          _ ≤ 1 * TauCeti.spectralBracket ν (seq k) ^ (-(k : ℝ)) :=
              mul_le_mul_of_nonneg_right h2_le_one (Real.rpow_nonneg (le_of_lt hbr_pos) _)
          _ = TauCeti.spectralBracket ν (seq k) ^ (-(k : ℝ)) := one_mul _
      have hssv_sq_le :
          smallestSingularValue (σ_D (seq k)) ^ 2 ≤
            TauCeti.spectralBracket ν (seq k) ^ (-2 * (k : ℝ)) := by
        calc
          smallestSingularValue (σ_D (seq k)) ^ 2
            ≤ (TauCeti.spectralBracket ν (seq k) ^ (-(k : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (smallestSingularValue_nonneg _) hssv_le 2
          _ = TauCeti.spectralBracket ν (seq k) ^ (-2 * (k : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbr_pos)]
              ring_nf
      have hprod_le :
          TauCeti.spectralBracket ν (seq k) ^ (2 * s) *
              smallestSingularValue (σ_D (seq k)) ^ 2 ≤
            TauCeti.spectralBracket ν (seq k) ^ (-2 * t₀) := by
        calc
          TauCeti.spectralBracket ν (seq k) ^ (2 * s) *
              smallestSingularValue (σ_D (seq k)) ^ 2
            ≤ TauCeti.spectralBracket ν (seq k) ^ (2 * s) *
                TauCeti.spectralBracket ν (seq k) ^ (-2 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hssv_sq_le (Real.rpow_nonneg (le_of_lt hbr_pos) _)
          _ = TauCeti.spectralBracket ν (seq k) ^ (2 * s + -2 * (k : ℝ)) := by
              rw [← Real.rpow_add hbr_pos]
          _ ≤ TauCeti.spectralBracket ν (seq k) ^ (-2 * t₀) :=
              Real.rpow_le_rpow_of_exponent_le hbr_ge_one (by linarith)
      rw [sobolevTermG_apply, hDu_hs]
      calc
        ((models (seq k)).dim : ℝ) * TauCeti.spectralBracket ν (seq k) ^ (2 * s) *
            smallestSingularValue (σ_D (seq k)) ^ 2
          = ((models (seq k)).dim : ℝ) *
              (TauCeti.spectralBracket ν (seq k) ^ (2 * s) *
                smallestSingularValue (σ_D (seq k)) ^ 2) := by ring
        _ ≤ ((models (seq k)).dim : ℝ) * TauCeti.spectralBracket ν (seq k) ^ (-2 * t₀) :=
            mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
        _ ≤ ((models (seq k)).dim : ℝ) ^ 2 * TauCeti.spectralBracket ν (seq k) ^ (-2 * t₀) :=
            mul_le_mul_of_nonneg_right (hdim_le_sq (seq k))
              (Real.rpow_nonneg (le_of_lt hbr_pos) _)
    · have hu0 : u ξ = 0 := hu_not_range ξ hex
      rw [sobolevTermG_apply, fourierMultiplierG_apply, hu0, Matrix.mul_zero,
        ← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq, rectHilbertSchmidtNormSq_zero,
        mul_zero]
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (TauCeti.spectralBracket_nonneg ν ξ) _)
  rw [isGloballyHypoellipticG_iff_def] at hgh
  have hu_smooth : IsSmoothG models ν u := hgh u hu_dist hu_Du_smooth
  rw [isSmoothG_iff] at hu_smooth
  have hu_l2 : Summable (sobolevTermG models ν 0 u) :=
    (inSobolevG_iff models ν 0 u).mp (hu_smooth 0)
  have hu_comp : Summable (fun k : ℕ ↦ sobolevTermG models ν 0 u (seq k)) :=
    hu_l2.comp_injective hseq_inj
  have hge_one : ∀ k : ℕ, 1 ≤ sobolevTermG models ν 0 u (seq k) := by
    intro k
    rw [sobolevTermG_apply, hu_seq k, ← rectHilbertSchmidtNormSq_eq_matrixHilbertSchmidtNormSq,
      rectHilbertSchmidtNormSq_singleColMatrix, hv_norm k]
    simp only [mul_zero, Real.rpow_zero, one_pow, mul_one]
    exact hdim_ge_one (seq k)
  have htend := hu_comp.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  rcases htend (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hN1 := hN N (le_refl N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sobolevTermG_nonneg models ν 0 u (seq N))] at hN1
  linarith [hge_one N]

/-- **Theorem 3.1** (`\label{theoghcompact}`, `main.tex:487-500`): on a compact Lie group $G$
satisfying the Weyl eigenvalue counting bound `HasWeylCountingBound models ν dimG`, a
left-invariant pseudo-differential operator (Fourier multiplier) $D$ with matrix symbol $\sigma_D$
is globally hypoelliptic if and only if there exist $C > 0$ and $k \in \mathbb{R}$ such that
$$\lambda_{\min}[\sigma_D(\xi)] \ge C \langle \xi \rangle^k$$
for all but finitely many $[\xi] \in \widehat{G}$. -/
theorem isGloballyHypoellipticG_iff
    (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (dimG : ℝ)
    (σ_D : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    (hν : ∀ ξ : ι, 0 ≤ ν ξ) (hw : HasWeylCountingBound models ν dimG) :
    IsGloballyHypoellipticG models ν σ_D ↔
      ∃ C > 0, ∃ k : ℝ, ∀ᶠ ξ in Filter.cofinite,
        C * TauCeti.spectralBracket ν ξ ^ k ≤ smallestSingularValue (σ_D ξ) :=
  ⟨cofinite_lower_bound_of_isGloballyHypoellipticG models ν σ_D hν hw.exists_summable,
    isGloballyHypoellipticG_of_cofinite_lower_bound models ν σ_D hν⟩

end Theorem3_1

/-! ### 3. Example 3.1: Left-Invariant Operators with Diagonal Symbol -/

section Example3_1

/-- **Example 3.1** (`\label{examplediag}`, `main.tex:773-779`): for a left-invariant
pseudo-differential operator on $G$ with diagonal matrix symbol
$\sigma_D(\xi) = \mathrm{diag}(d(\xi)_1, \dots, d(\xi)_{d_\xi})$, global hypoellipticity holds if
and only if there exist $C > 0$ and $k \in \mathbb{R}$ such that
$|d(\xi)_j| \ge C \langle \xi \rangle^k$ for all $1 \le j \le d_\xi$ and all but finitely many
$[\xi] \in \widehat{G}$. -/
theorem isGloballyHypoellipticG_diagonal_iff
    (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (dimG : ℝ)
    (d : ∀ ξ : ι, Fin (models ξ).dim → ℂ)
    (hν : ∀ ξ : ι, 0 ≤ ν ξ) (hw : HasWeylCountingBound models ν dimG) :
    IsGloballyHypoellipticG models ν (fun ξ ↦ Matrix.diagonal (d ξ)) ↔
      ∃ C > 0, ∃ k : ℝ, ∀ᶠ ξ in Filter.cofinite,
        ∀ j : Fin (models ξ).dim, C * TauCeti.spectralBracket ν ξ ^ k ≤ ‖d ξ j‖ := by
  rw [isGloballyHypoellipticG_iff models ν dimG (fun ξ ↦ Matrix.diagonal (d ξ)) hν hw]
  refine exists_congr fun C ↦ and_congr_right fun hC ↦ exists_congr fun k ↦ ?_
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have : Nonempty (Fin (models ξ).dim) := ⟨⟨0, (models ξ).dim_pos⟩⟩
  have hnonneg : 0 ≤ C * TauCeti.spectralBracket ν ξ ^ k :=
    mul_nonneg (le_of_lt hC) (Real.rpow_nonneg (TauCeti.spectralBracket_nonneg ν ξ) k)
  exact le_smallestSingularValue_diagonal_iff (d ξ) hnonneg

end Example3_1

/-! ### 4. Example 3.3: Fractional Powers of a Hörmander Sub-Laplacian -/

section Example3_3

/-- Diagonal entries $((1 + \mu(\xi)_j^2)^{s/2} : \mathbb{C})$ of the symbol of the fractional
power $(\mathrm{Id} - \mathcal{L})^{s/2}$ of a sub-Laplacian $\mathcal{L}$ with symbol
$\sigma_{\mathcal{L}}(\xi) = \mathrm{diag}(-\mu(\xi)_1^2, \dots, -\mu(\xi)_{d_\xi}^2)$
(`main.tex:804-809`). -/
def fractionalSubLaplacianDiag (models : ι → TauCeti.IrrepModel ℂ G)
    (μ : ∀ ξ : ι, Fin (models ξ).dim → ℝ) (s : ℝ) (ξ : ι) (j : Fin (models ξ).dim) : ℂ :=
  (((1 + μ ξ j ^ 2) ^ (s / 2) : ℝ) : ℂ)

/-- Diagonal matrix symbol
$\sigma_{(\mathrm{Id} - \mathcal{L})^{s/2}}(\xi) =
  \mathrm{diag}((1 + \mu(\xi)_1^2)^{s/2}, \dots, (1 + \mu(\xi)_{d_\xi}^2)^{s/2})$
of $(\mathrm{Id} - \mathcal{L})^{s/2}$ (`main.tex:808`). -/
def fractionalSubLaplacianSymbol (models : ι → TauCeti.IrrepModel ℂ G)
    (μ : ∀ ξ : ι, Fin (models ξ).dim → ℝ) (s : ℝ) (ξ : ι) :
    Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ :=
  Matrix.diagonal (fractionalSubLaplacianDiag models μ s ξ)

/-- Pointwise evaluation of `fractionalSubLaplacianDiag`. -/
@[simp, grind =]
theorem fractionalSubLaplacianDiag_apply (models : ι → TauCeti.IrrepModel ℂ G)
    (μ : ∀ ξ : ι, Fin (models ξ).dim → ℝ) (s : ℝ) (ξ : ι) (j : Fin (models ξ).dim) :
    fractionalSubLaplacianDiag models μ s ξ j = (((1 + μ ξ j ^ 2) ^ (s / 2) : ℝ) : ℂ) := by
  rfl

/-- Definitional expansion of `fractionalSubLaplacianSymbol`. -/
theorem fractionalSubLaplacianSymbol_def (models : ι → TauCeti.IrrepModel ℂ G)
    (μ : ∀ ξ : ι, Fin (models ξ).dim → ℝ) (s : ℝ) (ξ : ι) :
    fractionalSubLaplacianSymbol models μ s ξ =
      Matrix.diagonal (fractionalSubLaplacianDiag models μ s ξ) := by
  rfl

/-- The complex norm of `fractionalSubLaplacianDiag models μ s ξ j` equals
`(Real.sqrt (1 + μ ξ j ^ 2)) ^ s`. -/
theorem norm_fractionalSubLaplacianDiag (models : ι → TauCeti.IrrepModel ℂ G)
    (μ : ∀ ξ : ι, Fin (models ξ).dim → ℝ) (s : ℝ) (ξ : ι) (j : Fin (models ξ).dim) :
    ‖fractionalSubLaplacianDiag models μ s ξ j‖ = Real.sqrt (1 + μ ξ j ^ 2) ^ s := by
  have hpos : 0 < 1 + μ ξ j ^ 2 := by positivity
  rw [fractionalSubLaplacianDiag_apply, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hpos) _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hpos)]
  ring_nf

/-- **Example 3.3** (`main.tex:801-816`): if the symbol eigenvalues $-\mu(\xi)_j^2$ of a
step-$\kappa$ Hörmander sub-Laplacian $\mathcal{L}$ satisfy the Garetto–Ruzhansky bounds
$$C_2 \langle \xi \rangle^{1/\kappa} \le \sqrt{1 + \mu(\xi)_j^2} \le C_1 \langle \xi \rangle$$
with $C_1, C_2 > 0$, then for every $s \in \mathbb{R}$ the fractional power
$(\mathrm{Id} - \mathcal{L})^{s/2}$ is globally hypoelliptic. -/
theorem isGloballyHypoellipticG_fractionalSubLaplacian
    (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ)
    (μ : ∀ ξ : ι, Fin (models ξ).dim → ℝ) {κ C₁ C₂ : ℝ} (s : ℝ)
    (hν : ∀ ξ : ι, 0 ≤ ν ξ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hGR : ∀ (ξ : ι) (j : Fin (models ξ).dim),
      C₂ * TauCeti.spectralBracket ν ξ ^ (1 / κ) ≤ Real.sqrt (1 + μ ξ j ^ 2) ∧
        Real.sqrt (1 + μ ξ j ^ 2) ≤ C₁ * TauCeti.spectralBracket ν ξ) :
    IsGloballyHypoellipticG models ν (fractionalSubLaplacianSymbol models μ s) := by
  refine isGloballyHypoellipticG_of_cofinite_lower_bound models ν
    (fractionalSubLaplacianSymbol models μ s) hν ?_
  by_cases hs : 0 ≤ s
  · refine ⟨C₂ ^ s, Real.rpow_pos_of_pos hC₂ s, s / κ, Filter.Eventually.of_forall fun ξ ↦ ?_⟩
    have : Nonempty (Fin (models ξ).dim) := ⟨⟨0, (models ξ).dim_pos⟩⟩
    have hbr_pos : 0 < TauCeti.spectralBracket ν ξ := TauCeti.spectralBracket_pos (hν ξ)
    have hlhs_nonneg : 0 ≤ C₂ ^ s * TauCeti.spectralBracket ν ξ ^ (s / κ) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hC₂) s)
        (Real.rpow_nonneg (le_of_lt hbr_pos) (s / κ))
    rw [fractionalSubLaplacianSymbol_def,
      le_smallestSingularValue_diagonal_iff _ hlhs_nonneg]
    intro j
    rw [norm_fractionalSubLaplacianDiag]
    have hlow := (hGR ξ j).1
    have hlow_nonneg : 0 ≤ C₂ * TauCeti.spectralBracket ν ξ ^ (1 / κ) :=
      mul_nonneg (le_of_lt hC₂) (Real.rpow_nonneg (le_of_lt hbr_pos) _)
    calc
      C₂ ^ s * TauCeti.spectralBracket ν ξ ^ (s / κ)
        = (C₂ * TauCeti.spectralBracket ν ξ ^ (1 / κ)) ^ s := by
          rw [Real.mul_rpow (le_of_lt hC₂) (Real.rpow_nonneg (le_of_lt hbr_pos) _),
            ← Real.rpow_mul (le_of_lt hbr_pos)]
          ring_nf
      _ ≤ Real.sqrt (1 + μ ξ j ^ 2) ^ s := Real.rpow_le_rpow hlow_nonneg hlow hs
  · push Not at hs
    refine ⟨C₁ ^ s, Real.rpow_pos_of_pos hC₁ s, s, Filter.Eventually.of_forall fun ξ ↦ ?_⟩
    have : Nonempty (Fin (models ξ).dim) := ⟨⟨0, (models ξ).dim_pos⟩⟩
    have hbr_pos : 0 < TauCeti.spectralBracket ν ξ := TauCeti.spectralBracket_pos (hν ξ)
    have hlhs_nonneg : 0 ≤ C₁ ^ s * TauCeti.spectralBracket ν ξ ^ s :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hC₁) s) (Real.rpow_nonneg (le_of_lt hbr_pos) s)
    rw [fractionalSubLaplacianSymbol_def,
      le_smallestSingularValue_diagonal_iff _ hlhs_nonneg]
    intro j
    rw [norm_fractionalSubLaplacianDiag]
    have hhigh := (hGR ξ j).2
    have hsqrt_pos : 0 < Real.sqrt (1 + μ ξ j ^ 2) := Real.sqrt_pos.mpr (by positivity)
    calc
      C₁ ^ s * TauCeti.spectralBracket ν ξ ^ s
        = (C₁ * TauCeti.spectralBracket ν ξ) ^ s := by
          rw [Real.mul_rpow (le_of_lt hC₁) (le_of_lt hbr_pos)]
      _ ≤ Real.sqrt (1 + μ ξ j ^ 2) ^ s :=
          Real.rpow_le_rpow_of_nonpos hsqrt_pos hhigh (le_of_lt hs)

end Example3_3

/-! ### 5. Example 3.4: Subelliptic Estimates and Hypoellipticity -/

section Example3_4

/-- Under `HasWeylCountingBound models ν dimG` and `∀ ξ, 0 ≤ ν ξ`, for every positive exponent
`p > 0` and every bound `B : ℝ`, `B ≤ TauCeti.spectralBracket ν ξ ^ p` holds for all but finitely
many `ξ : ι`. -/
theorem eventually_cofinite_le_spectralBracket_rpow
    (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (dimG : ℝ)
    (hν : ∀ ξ : ι, 0 ≤ ν ξ) (hw : HasWeylCountingBound models ν dimG)
    {p : ℝ} (hp : 0 < p) (B : ℝ) :
    ∀ᶠ ξ in Filter.cofinite, B ≤ TauCeti.spectralBracket ν ξ ^ p := by
  let t : ℝ := max (dimG / 2) 0 + 1
  have ht_gt : dimG / 2 < t := by
    dsimp [t]
    linarith [le_max_left (dimG / 2) 0]
  have ht_pos : 0 < t := by
    dsimp [t]
    linarith [le_max_right (dimG / 2) 0]
  rw [hasWeylCountingBound_iff] at hw
  have hsum :
      Summable fun ξ : ι ↦ ((models ξ).dim : ℝ) ^ 2 * TauCeti.spectralBracket ν ξ ^ (-2 * t) :=
    (hw t).mpr ht_gt
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hε_pos : 0 < M ^ (-2 * t / p) := Real.rpow_pos_of_pos hM_pos _
  have htend := hsum.tendsto_cofinite_zero
  have hev : ∀ᶠ ξ in Filter.cofinite,
      ((models ξ).dim : ℝ) ^ 2 * TauCeti.spectralBracket ν ξ ^ (-2 * t) < M ^ (-2 * t / p) :=
    (Metric.tendsto_nhds.mp htend (M ^ (-2 * t / p)) hε_pos).mono fun ξ hξ ↦ by
      rw [Real.dist_eq, sub_zero] at hξ
      exact (le_abs_self _).trans_lt hξ
  filter_upwards [hev] with ξ hξ
  have hbr_pos : 0 < TauCeti.spectralBracket ν ξ := TauCeti.spectralBracket_pos (hν ξ)
  have hdim_ge_one : (1 : ℝ) ≤ ((models ξ).dim : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((models ξ).dim : ℝ) := Nat.one_le_cast.mpr (models ξ).dim_pos
    nlinarith
  have hbr_lt : TauCeti.spectralBracket ν ξ ^ (-2 * t) < M ^ (-2 * t / p) := by
    calc
      TauCeti.spectralBracket ν ξ ^ (-2 * t)
        = 1 * TauCeti.spectralBracket ν ξ ^ (-2 * t) := (one_mul _).symm
      _ ≤ ((models ξ).dim : ℝ) ^ 2 * TauCeti.spectralBracket ν ξ ^ (-2 * t) :=
          mul_le_mul_of_nonneg_right hdim_ge_one (Real.rpow_nonneg (le_of_lt hbr_pos) _)
      _ < M ^ (-2 * t / p) := hξ
  have hM_le : M ≤ TauCeti.spectralBracket ν ξ ^ p := by
    by_contra hlt
    push Not at hlt
    have hpow :
        (TauCeti.spectralBracket ν ξ ^ p) ^ (2 * t / p) ≤ M ^ (2 * t / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hbr_pos) p) (le_of_lt hlt)
        (div_nonneg (by linarith) (le_of_lt hp))
    have hpow_eq :
        (TauCeti.spectralBracket ν ξ ^ p) ^ (2 * t / p) =
          TauCeti.spectralBracket ν ξ ^ (2 * t) := by
      rw [← Real.rpow_mul (le_of_lt hbr_pos), mul_div_cancel₀ _ (ne_of_gt hp)]
    rw [hpow_eq] at hpow
    have hinv :
        (M ^ (2 * t / p))⁻¹ ≤ (TauCeti.spectralBracket ν ξ ^ (2 * t))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hbr_pos (2 * t)) hpow
    rw [← Real.rpow_neg (le_of_lt hM_pos), ← Real.rpow_neg (le_of_lt hbr_pos)] at hinv
    have hneg1 : -(2 * t / p) = -2 * t / p := by ring
    have hneg2 : -(2 * t) = -2 * t := by ring
    rw [hneg1, hneg2] at hinv
    linarith
  exact (le_max_left B 1).trans hM_le

/-- **Example 3.4 (pointwise singular value lower bound from squared Plancherel subelliptic
estimate)** (`\label{subellineq}`, `main.tex:838-844`): if for a frequency `ξ : ι` and every
vector `v : EuclideanSpace ℂ (Fin (models ξ).dim)` the single-mode distribution
`u = singleModeCoeff models ξ v` satisfies
`sobolevNormSqG models ν (1 / r) u ≤
  C * (sobolevNormSqG models ν 0 (fourierMultiplierG σ_L u) + sobolevNormSqG models ν 0 u)`
with `0 < C`, then
$$\lambda_{\min}[\sigma_{\mathcal{L}}(\xi)] \ge \sqrt{C^{-1} \langle \xi \rangle^{2/r} - 1}.$$
-/
theorem smallestSingularValue_ge_sqrt_of_sq_subelliptic_estimate
    (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι] (ν : ι → ℝ)
    (σ_L : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    {r C : ℝ} (hC : 0 < C) (ξ : ι)
    (hest : ∀ v : EuclideanSpace ℂ (Fin (models ξ).dim),
      sobolevNormSqG models ν (1 / r) (singleModeCoeff models ξ v) ≤
        C * (sobolevNormSqG models ν 0 (fourierMultiplierG σ_L (singleModeCoeff models ξ v)) +
          sobolevNormSqG models ν 0 (singleModeCoeff models ξ v))) :
    Real.sqrt (C⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) - 1) ≤
      smallestSingularValue (σ_L ξ) := by
  have : Nonempty (Fin (models ξ).dim) := ⟨⟨0, (models ξ).dim_pos⟩⟩
  obtain ⟨v, hv1, -, hvA⟩ := exists_unit_eigenvector_smallestSingularValue (σ_L ξ)
  have h := hest v
  simp only [sobolevNormSqG_singleModeCoeff, sobolevNormSqG_fourierMultiplierG_singleModeCoeff,
    hv1, hvA, one_pow, mul_one, mul_zero, Real.rpow_zero] at h
  have h2r : (2 : ℝ) * (1 / r) = 2 / r := by ring
  rw [h2r] at h
  have hdim_pos : (0 : ℝ) < ((models ξ).dim : ℝ) := Nat.cast_pos.mpr (models ξ).dim_pos
  have hdiv :
      TauCeti.spectralBracket ν ξ ^ (2 / r) ≤
        C * (smallestSingularValue (σ_L ξ) ^ 2 + 1) := by
    refine le_of_mul_le_mul_left ?_ hdim_pos
    linarith
  have hsub :
      C⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) - 1 ≤ smallestSingularValue (σ_L ξ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr (le_of_lt hC))
    rw [inv_mul_cancel_left₀ (ne_of_gt hC)] at hmul
    linarith
  rw [← Real.sqrt_sq (smallestSingularValue_nonneg (σ_L ξ))]
  exact Real.sqrt_le_sqrt hsub

/-- **Example 3.4 (global hypoellipticity from squared Plancherel subelliptic estimate)**
(`\label{subellineq}`, `main.tex:838-850`): if `0 < r`, `0 < C`, and every single-mode
distribution `u = singleModeCoeff models ξ v` satisfies
`sobolevNormSqG models ν (1 / r) u ≤
  C * (sobolevNormSqG models ν 0 (fourierMultiplierG σ_L u) + sobolevNormSqG models ν 0 u)`,
then under `HasWeylCountingBound models ν dimG`, `σ_L` is globally hypoelliptic. -/
theorem isGloballyHypoellipticG_of_sq_subelliptic_estimate
    (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι] (ν : ι → ℝ) (dimG : ℝ)
    (σ_L : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hν : ∀ ξ : ι, 0 ≤ ν ξ) (hw : HasWeylCountingBound models ν dimG)
    (hest : ∀ (ξ : ι) (v : EuclideanSpace ℂ (Fin (models ξ).dim)),
      sobolevNormSqG models ν (1 / r) (singleModeCoeff models ξ v) ≤
        C * (sobolevNormSqG models ν 0 (fourierMultiplierG σ_L (singleModeCoeff models ξ v)) +
          sobolevNormSqG models ν 0 (singleModeCoeff models ξ v))) :
    IsGloballyHypoellipticG models ν σ_L := by
  refine isGloballyHypoellipticG_of_cofinite_lower_bound models ν σ_L hν ?_
  have h2C_inv_pos : 0 < (2 * C)⁻¹ := inv_pos.mpr (by positivity)
  refine ⟨Real.sqrt ((2 * C)⁻¹), Real.sqrt_pos.mpr h2C_inv_pos, 1 / r, ?_⟩
  have hcof :=
    eventually_cofinite_le_spectralBracket_rpow models ν dimG hν hw
      (div_pos two_pos hr) (2 * C)
  filter_upwards [hcof] with ξ hξ
  have hpt :=
    smallestSingularValue_ge_sqrt_of_sq_subelliptic_estimate models ν σ_L hC ξ (hest ξ)
  have hbr_pos : 0 < TauCeti.spectralBracket ν ξ := TauCeti.spectralBracket_pos (hν ξ)
  have h1_le : 1 ≤ (2 * C)⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) := by
    calc
      (1 : ℝ) = (2 * C)⁻¹ * (2 * C) := (inv_mul_cancel₀ (by positivity)).symm
      _ ≤ (2 * C)⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) :=
          mul_le_mul_of_nonneg_left hξ (le_of_lt h2C_inv_pos)
  have hhalf_le :
      (2 * C)⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) ≤
        C⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) - 1 := by
    have hsplit :
        C⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) =
          (2 * C)⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) +
            (2 * C)⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) := by
      ring
    linarith
  have hsqrt_eq :
      Real.sqrt ((2 * C)⁻¹) * TauCeti.spectralBracket ν ξ ^ (1 / r) =
        Real.sqrt ((2 * C)⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r)) := by
    have hrpow_sq :
        (TauCeti.spectralBracket ν ξ ^ (1 / r)) ^ 2 =
          TauCeti.spectralBracket ν ξ ^ (2 / r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbr_pos)]
      ring_nf
    rw [Real.sqrt_mul (le_of_lt h2C_inv_pos), ← hrpow_sq,
      Real.sqrt_sq (Real.rpow_nonneg (le_of_lt hbr_pos) _)]
  rw [hsqrt_eq]
  exact (Real.sqrt_le_sqrt hhalf_le).trans hpt

/-- **Example 3.4 (pointwise singular value lower bound from subelliptic estimate (3.12))**
(`\label{subellineq}`, `main.tex:820-822`): if for a frequency `ξ : ι` and every vector
`v : EuclideanSpace ℂ (Fin (models ξ).dim)` the single-mode distribution
`u = singleModeCoeff models ξ v` satisfies
`sobolevNormG models ν (2 / r) u ≤
  C * (sobolevNormG models ν 0 (fourierMultiplierG σ_L u) + sobolevNormG models ν 0 u)`
with `0 < C`, then
$$\lambda_{\min}[\sigma_{\mathcal{L}}(\xi)] \ge C^{-1} \langle \xi \rangle^{2/r} - 1.$$
-/
theorem smallestSingularValue_ge_of_subelliptic_estimate
    (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι] (ν : ι → ℝ)
    (σ_L : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    {r C : ℝ} (hC : 0 < C) (ξ : ι) (hν : 0 ≤ ν ξ)
    (hest : ∀ v : EuclideanSpace ℂ (Fin (models ξ).dim),
      sobolevNormG models ν (2 / r) (singleModeCoeff models ξ v) ≤
        C * (sobolevNormG models ν 0 (fourierMultiplierG σ_L (singleModeCoeff models ξ v)) +
          sobolevNormG models ν 0 (singleModeCoeff models ξ v))) :
    C⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) - 1 ≤ smallestSingularValue (σ_L ξ) := by
  have : Nonempty (Fin (models ξ).dim) := ⟨⟨0, (models ξ).dim_pos⟩⟩
  obtain ⟨v, hv1, -, hvA⟩ := exists_unit_eigenvector_smallestSingularValue (σ_L ξ)
  have h := hest v
  simp only [sobolevNormG_def, sobolevNormSqG_singleModeCoeff,
    sobolevNormSqG_fourierMultiplierG_singleModeCoeff, hv1, hvA, one_pow, mul_one, mul_zero,
    Real.rpow_zero] at h
  have hbr_pos : 0 < TauCeti.spectralBracket ν ξ := TauCeti.spectralBracket_pos hν
  have hbr_sq :
      TauCeti.spectralBracket ν ξ ^ (2 * (2 / r)) =
        (TauCeti.spectralBracket ν ξ ^ (2 / r)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbr_pos)]
    ring_nf
  rw [hbr_sq, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (Real.rpow_nonneg (le_of_lt hbr_pos) _),
    Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (smallestSingularValue_nonneg (σ_L ξ))] at h
  have hsqrt_dim_pos : 0 < Real.sqrt ((models ξ).dim : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (models ξ).dim_pos)
  have hdiv :
      TauCeti.spectralBracket ν ξ ^ (2 / r) ≤ C * (smallestSingularValue (σ_L ξ) + 1) := by
    refine le_of_mul_le_mul_left ?_ hsqrt_dim_pos
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr (le_of_lt hC))
  rw [inv_mul_cancel_left₀ (ne_of_gt hC)] at hmul
  linarith

/-- **Example 3.4 (global hypoellipticity from subelliptic estimate (3.12))**
(`\label{subellineq}`, `main.tex:820-850`): if `0 < r`, `0 < C`, and every single-mode
distribution `u = singleModeCoeff models ξ v` satisfies
`sobolevNormG models ν (2 / r) u ≤
  C * (sobolevNormG models ν 0 (fourierMultiplierG σ_L u) + sobolevNormG models ν 0 u)`,
then under `HasWeylCountingBound models ν dimG`, `σ_L` is globally hypoelliptic. -/
theorem isGloballyHypoellipticG_of_subelliptic_estimate
    (models : ι → TauCeti.IrrepModel ℂ G) [DecidableEq ι] (ν : ι → ℝ) (dimG : ℝ)
    (σ_L : ∀ ξ : ι, Matrix (Fin (models ξ).dim) (Fin (models ξ).dim) ℂ)
    {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hν : ∀ ξ : ι, 0 ≤ ν ξ) (hw : HasWeylCountingBound models ν dimG)
    (hest : ∀ (ξ : ι) (v : EuclideanSpace ℂ (Fin (models ξ).dim)),
      sobolevNormG models ν (2 / r) (singleModeCoeff models ξ v) ≤
        C * (sobolevNormG models ν 0 (fourierMultiplierG σ_L (singleModeCoeff models ξ v)) +
          sobolevNormG models ν 0 (singleModeCoeff models ξ v))) :
    IsGloballyHypoellipticG models ν σ_L := by
  refine isGloballyHypoellipticG_of_cofinite_lower_bound models ν σ_L hν ?_
  have h2C_inv_pos : 0 < (2 * C)⁻¹ := inv_pos.mpr (by positivity)
  refine ⟨(2 * C)⁻¹, h2C_inv_pos, 2 / r, ?_⟩
  have hcof :=
    eventually_cofinite_le_spectralBracket_rpow models ν dimG hν hw
      (div_pos two_pos hr) (2 * C)
  filter_upwards [hcof] with ξ hξ
  have hpt :=
    smallestSingularValue_ge_of_subelliptic_estimate models ν σ_L hC ξ (hν ξ) (hest ξ)
  have h1_le : 1 ≤ (2 * C)⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) := by
    calc
      (1 : ℝ) = (2 * C)⁻¹ * (2 * C) := (inv_mul_cancel₀ (by positivity)).symm
      _ ≤ (2 * C)⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) :=
          mul_le_mul_of_nonneg_left hξ (le_of_lt h2C_inv_pos)
  have hsplit :
      C⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) =
        (2 * C)⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) +
          (2 * C)⁻¹ * TauCeti.spectralBracket ν ξ ^ (2 / r) := by
    ring
  linarith

end Example3_4

end Papers.arxiv_2310_17288
