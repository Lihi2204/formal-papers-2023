module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099,
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09099.Theorem17Moments

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polynomial Overlap Moment Bounds for the MSK Model

This module deduces $2p$-th polynomial overlap moment bounds
$\mathbb{E}\langle ((\Delta^2 \Lambda (\mathbf{R}_{12} - \mathbf{q}))_s)^{2p} \rangle \le C N^{-p}$
from exponential overlap concentration (`thm1_overlap_concentration`), together with uniform bounds
over small perturbations of the empirical species weights and inverse temperature, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09099.replicaWeight_bounds`: nonnegativity, unit upper bound, and unit sum
  of finite-volume Gibbs weights `replicaWeight`.
- `Papers.arxiv_2308_09099.integrable_replicaWeight_sum`: disorder integrability of two-replica
  Gibbs averages.
- `Papers.arxiv_2308_09099.overlapQuadForm_moment_le_explicit`: explicit $N^{-p}$ bound on the
  $p$-th moment of the overlap quadratic form.
- `Papers.arxiv_2308_09099.overlap_coord_moment_le_explicit`,
  `Papers.arxiv_2308_09099.overlap_coord_moment_le`,
  `Papers.arxiv_2308_09099.overlap_coord_moment_le_of_spectral_bound`: explicit, fixed-weight,
  and uniform spectral-neighborhood $2p$-th moment bounds on
  $(\Delta^2 \Lambda (\mathbf{R}_{12} - \mathbf{q}))_s$.
- `Papers.arxiv_2308_09099.continuous_mskSpectralRadius`: continuity of `mskSpectralRadius`.

## Source correspondence

In `main.tex` (`arXiv:2308.09099v1`, Sections 1--2):
- `\label{thm1}` (`main.tex:97-106`) and polynomial moment consequence (`main.tex:387-395`):
  `overlapQuadForm_moment_le_explicit`, `overlap_coord_moment_le_explicit`,
  `overlap_coord_moment_le`, `overlap_coord_moment_le_of_spectral_bound`.

## Formalization Notes

None in the polynomial deduction; requires `0 < γ` inherited from `thm1_overlap_concentration`.
-/

public section

namespace Papers.arxiv_2308_09099

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator

section OverlapMomentBounds

/-- Finite-volume Gibbs weights `replicaWeight h x` lie in $[0, 1]$ and sum to $1$. -/
theorem replicaWeight_bounds {N : ℕ} (h : ℝ) (x : (Fin N → Bool) → ℝ) :
    (∀ σ : Fin N → Bool, 0 ≤ replicaWeight h x σ) ∧
      (∀ σ : Fin N → Bool, replicaWeight h x σ ≤ 1) ∧
      (∑ σ : Fin N → Bool, replicaWeight h x σ = 1) := by
  have hZ_pos : 0 < replicaPartition h x := by
    rw [replicaPartition_def]
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hw_nn : ∀ σ, 0 ≤ replicaWeight h x σ := fun σ ↦ by
    rw [replicaWeight_def]; exact div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hw_sum : ∑ τ : Fin N → Bool, replicaWeight h x τ = 1 := by
    simp only [replicaWeight_def, ← Finset.sum_div, ← replicaPartition_def]
    exact div_self hZ_pos.ne'
  refine ⟨hw_nn, fun σ ↦ ?_, hw_sum⟩
  calc replicaWeight h x σ
      ≤ ∑ τ : Fin N → Bool, replicaWeight h x τ :=
        Finset.single_le_sum (f := fun τ ↦ replicaWeight h x τ)
          (fun _ _ ↦ hw_nn _) (Finset.mem_univ σ)
    _ = 1 := hw_sum

/-- Every two-replica Gibbs-weighted function on the hypercube is integrable under any MSK disorder
law `IsMskDisorder`. -/
theorem integrable_replicaWeight_sum {m N : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    {species : Fin N → Fin m} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} (hg : IsMskDisorder Δ2 species P g)
    (β h : ℝ) (f : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    Integrable (fun ω ↦ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
      replicaWeight h (mskField β N (g ω)) σ₁ *
        replicaWeight h (mskField β N (g ω)) σ₂ * f σ₁ σ₂) P := by
  obtain ⟨hP, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  have hm_field : Measurable (fun ω : Ω ↦ mskField β N (g ω)) := by
    refine Measurable.of_eval fun σ ↦ ?_
    simp only [mskField_def]
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ ((hmeas_g i j).mul_const _).mul_const _)
  have hmeas_sum : Measurable (fun ω ↦ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
      replicaWeight h (mskField β N (g ω)) σ₁ *
        replicaWeight h (mskField β N (g ω)) σ₂ * f σ₁ σ₂) := by
    refine Finset.measurable_sum _ fun σ₁ _ ↦ Finset.measurable_sum _ fun σ₂ _ ↦ ?_
    have hw_cont : ∀ σ : Fin N → Bool,
        Continuous (fun x : (Fin N → Bool) → ℝ ↦ replicaWeight h x σ) :=
      fun σ ↦ by
        simp only [replicaWeight_def, replicaPartition_def]
        fun_prop (disch := intro _; exact
          (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
    exact (((hw_cont σ₁).measurable.comp hm_field).mul
      ((hw_cont σ₂).measurable.comp hm_field)).mul measurable_const
  let B : ℝ := ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, |f σ₁ σ₂|
  refine (integrable_const B).mono' hmeas_sum.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  obtain ⟨hw_nn, hw_le1, _⟩ := replicaWeight_bounds h (mskField β N (g ω))
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ₁ _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ₂ _ ↦ ?_))
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hw_nn σ₁) (hw_nn σ₂))]
  have hprod_le1 : replicaWeight h (mskField β N (g ω)) σ₁ *
      replicaWeight h (mskField β N (g ω)) σ₂ ≤ 1 := by
    calc replicaWeight h (mskField β N (g ω)) σ₁ * replicaWeight h (mskField β N (g ω)) σ₂
        ≤ 1 * replicaWeight h (mskField β N (g ω)) σ₂ :=
          mul_le_mul_of_nonneg_right (hw_le1 σ₁) (hw_nn σ₂)
      _ = replicaWeight h (mskField β N (g ω)) σ₂ := one_mul _
      _ ≤ 1 := hw_le1 σ₂
  exact mul_le_of_le_one_left (abs_nonneg _) hprod_le1

/-- Explicit $2p$-th moment bound for the overlap quadratic form $\mathcal{P}(\mathbf{R}_{12} -
\mathbf{q})$: for any $p \in \mathbb{N}$ and $0 < \gamma < (\beta_c^2 - 4\alpha\beta^2)/2$,
$$\mathbb{E}\langle \mathcal{P}(\mathbf{R}_{12} - \mathbf{q})^p \rangle \le
\frac{p!}{\gamma^p} \det(I - (2\gamma + 4\alpha\beta^2)\mathcal{V})^{-1/2} N^{-p}.$$ -/
theorem overlapQuadForm_moment_le_explicit {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) (hΔ2_symm : Δ2.IsSymm)
    {species : Fin N → Fin m} (hlamN : ∀ s, 0 < lamN N species s)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} (hg : IsMskDisorder Δ2 species P g)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 (lamN N species)) (h : ℝ)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ : 2 * γ < (βc Δ2 (lamN N species)) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2)
    (p : ℕ) :
    let q := mskFixedPoint Δ2 (lamN N species) β h
    ∫ ω, (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        replicaWeight h (mskField β N (g ω)) σ₁ *
          replicaWeight h (mskField β N (g ω)) σ₂ *
          overlapQuadForm Δ2 (lamN N species)
            (fun s ↦ speciesOverlap species σ₁ σ₂ s - q s) ^ p) ∂P ≤
    ((p.factorial : ℝ) / γ ^ p *
        ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) •
          symmProfileAbs Δ2 (lamN N species)).det) ^ (-(1 / 2 : ℝ))) / (N : ℝ) ^ p := by
  dsimp only
  set q := mskFixedPoint Δ2 (lamN N species) β h
  obtain ⟨hP, _, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  have hpt : ∀ ω : Ω,
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        replicaWeight h (mskField β N (g ω)) σ₁ *
          replicaWeight h (mskField β N (g ω)) σ₂ *
          overlapQuadForm Δ2 (lamN N species)
            (fun s ↦ speciesOverlap species σ₁ σ₂ s - q s) ^ p) ≤
      ((p.factorial : ℝ) / (γ ^ p * (N : ℝ) ^ p)) *
        replicaOverlapMgf Δ2 (lamN N species) species q h γ (mskField β N (g ω)) := by
    intro ω
    rw [replicaOverlapMgf_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ₂ _ ↦ ?_
    obtain ⟨hw_nn, _, _⟩ := replicaWeight_bounds h (mskField β N (g ω))
    set Pval := overlapQuadForm Δ2 (lamN N species)
      (fun s ↦ speciesOverlap species σ₁ σ₂ s - q s)
    have hP_nn : 0 ≤ Pval := overlapQuadForm_nonneg Δ2 (lamN N species) _
    have hexp := Real.pow_div_factorial_le_exp (γ * (N : ℝ) * Pval)
      (mul_nonneg (mul_nonneg hγ_pos.le (Nat.cast_nonneg N)) hP_nn) p
    rw [mul_pow, mul_pow] at hexp
    have hpow_le : Pval ^ p ≤ ((p.factorial : ℝ) / (γ ^ p * (N : ℝ) ^ p)) *
        mskOverlapWeight Δ2 (lamN N species) species q γ σ₁ σ₂ := by
      rw [mskOverlapWeight_def]
      have hden_pos : 0 < γ ^ p * (N : ℝ) ^ p := by positivity
      have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := by positivity
      rw [div_le_iff₀ hfac_pos] at hexp
      calc Pval ^ p
          = (γ ^ p * (N : ℝ) ^ p * Pval ^ p) / (γ ^ p * (N : ℝ) ^ p) := by
            field_simp [hden_pos.ne']
        _ ≤ (Real.exp (γ * (N : ℝ) * Pval) * (p.factorial : ℝ)) / (γ ^ p * (N : ℝ) ^ p) :=
            div_le_div_of_nonneg_right hexp hden_pos.le
        _ = ((p.factorial : ℝ) / (γ ^ p * (N : ℝ) ^ p)) * Real.exp (γ * (N : ℝ) * Pval) := by
            ring
    have hc : 0 ≤ replicaWeight h (mskField β N (g ω)) σ₁ *
        replicaWeight h (mskField β N (g ω)) σ₂ :=
      mul_nonneg (hw_nn σ₁) (hw_nn σ₂)
    calc replicaWeight h (mskField β N (g ω)) σ₁ *
          replicaWeight h (mskField β N (g ω)) σ₂ * Pval ^ p
        ≤ replicaWeight h (mskField β N (g ω)) σ₁ *
            replicaWeight h (mskField β N (g ω)) σ₂ *
            (((p.factorial : ℝ) / (γ ^ p * (N : ℝ) ^ p)) *
              mskOverlapWeight Δ2 (lamN N species) species q γ σ₁ σ₂) :=
          mul_le_mul_of_nonneg_left hpow_le hc
      _ = ((p.factorial : ℝ) / (γ ^ p * (N : ℝ) ^ p)) *
            (replicaWeight h (mskField β N (g ω)) σ₁ *
              replicaWeight h (mskField β N (g ω)) σ₂ *
              mskOverlapWeight Δ2 (lamN N species) species q γ σ₁ σ₂) := by ring
  have hint_lhs := integrable_replicaWeight_sum hg β h
    (fun σ₁ σ₂ ↦ overlapQuadForm Δ2 (lamN N species)
      (fun s ↦ speciesOverlap species σ₁ σ₂ s - q s) ^ p)
  have hint_mgf : Integrable
      (fun ω ↦ replicaOverlapMgf Δ2 (lamN N species) species q h γ (mskField β N (g ω))) P := by
    have heq : (fun ω ↦ replicaOverlapMgf Δ2 (lamN N species) species q h γ (mskField β N (g ω))) =
        fun ω ↦ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          replicaWeight h (mskField β N (g ω)) σ₁ *
            replicaWeight h (mskField β N (g ω)) σ₂ *
            mskOverlapWeight Δ2 (lamN N species) species q γ σ₁ σ₂ := by
      ext ω; exact replicaOverlapMgf_def _ _ _ _ _ _ _
    rw [heq]
    exact integrable_replicaWeight_sum hg β h (mskOverlapWeight Δ2 (lamN N species) species q γ)
  have hthm1 := thm1_overlap_concentration hN hΔ2 hΔ2_symm hlamN hg hβ0 hβ h hγ_pos.le hγ
  dsimp only at hthm1
  have hcoeff_nn : 0 ≤ (p.factorial : ℝ) / (γ ^ p * (N : ℝ) ^ p) := by positivity
  refine (integral_mono hint_lhs (hint_mgf.const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hthm1 hcoeff_nn).trans_eq ?_
  have hγ_ne : γ ^ p ≠ 0 := by positivity
  have hN_ne : (N : ℝ) ^ p ≠ 0 := by positivity
  field_simp [hγ_ne, hN_ne]

/-- Explicit $2p$-th moment bound for the species-wise linear overlap
$(\Delta^2 \Lambda (\mathbf{R}_{12} - \mathbf{q}))_s$:
$$\mathbb{E}\langle ((\Delta^2 \Lambda (\mathbf{R}_{12} - \mathbf{q}))_s)^{2p} \rangle \le
\left(\frac{\mathcal{V}_{s,s}}{\lambda_{s,N}}\right)^p \frac{p!}{\gamma^p}
\det(I - (2\gamma + 4\alpha\beta^2)\mathcal{V})^{-1/2} N^{-p}.$$ -/
theorem overlap_coord_moment_le_explicit {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) (hΔ2_symm : Δ2.IsSymm)
    {species : Fin N → Fin m} (hlamN : ∀ s, 0 < lamN N species s)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} (hg : IsMskDisorder Δ2 species P g)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 (lamN N species)) (h : ℝ)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ : 2 * γ < (βc Δ2 (lamN N species)) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2)
    (p : ℕ) (s : Fin m) :
    let q := mskFixedPoint Δ2 (lamN N species) β h
    ∫ ω, (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        replicaWeight h (mskField β N (g ω)) σ₁ *
          replicaWeight h (mskField β N (g ω)) σ₂ *
          ((Δ2 * Matrix.diagonal (lamN N species)).mulVec
            (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s) ^ (2 * p)) ∂P ≤
      ((symmProfileAbs Δ2 (lamN N species) s s / lamN N species s) ^ p *
        ((p.factorial : ℝ) / γ ^ p *
          ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) •
            symmProfileAbs Δ2 (lamN N species)).det) ^ (-(1 / 2 : ℝ)))) / (N : ℝ) ^ p := by
  dsimp only
  set q := mskFixedPoint Δ2 (lamN N species) β h
  obtain ⟨hP, _, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  let cs : ℝ := symmProfileAbs Δ2 (lamN N species) s s / lamN N species s
  have hcs_nn : 0 ≤ cs :=
    div_nonneg (symmProfileAbs_diag_nonneg Δ2 (lamN N species) s) (hlamN s).le
  have hpt : ∀ ω : Ω,
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        replicaWeight h (mskField β N (g ω)) σ₁ *
          replicaWeight h (mskField β N (g ω)) σ₂ *
          ((Δ2 * Matrix.diagonal (lamN N species)).mulVec
            (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s) ^ (2 * p)) ≤
      cs ^ p * ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        replicaWeight h (mskField β N (g ω)) σ₁ *
          replicaWeight h (mskField β N (g ω)) σ₂ *
          overlapQuadForm Δ2 (lamN N species)
            (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) ^ p := by
    intro ω
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ₂ _ ↦ ?_
    obtain ⟨hw_nn, _, _⟩ := replicaWeight_bounds h (mskField β N (g ω))
    have hcoord := coord_mulVec_sq_le_overlapQuadForm hΔ2_symm hlamN
      (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s
    have hpow : ((Δ2 * Matrix.diagonal (lamN N species)).mulVec
          (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s) ^ (2 * p) ≤
        cs ^ p * overlapQuadForm Δ2 (lamN N species)
          (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) ^ p := by
      dsimp only [cs]
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) hcoord p
    calc replicaWeight h (mskField β N (g ω)) σ₁ *
          replicaWeight h (mskField β N (g ω)) σ₂ *
          ((Δ2 * Matrix.diagonal (lamN N species)).mulVec
            (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s) ^ (2 * p)
        ≤ replicaWeight h (mskField β N (g ω)) σ₁ *
            replicaWeight h (mskField β N (g ω)) σ₂ *
            (cs ^ p * overlapQuadForm Δ2 (lamN N species)
              (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) ^ p) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (hw_nn σ₁) (hw_nn σ₂))
      _ = cs ^ p * (replicaWeight h (mskField β N (g ω)) σ₁ *
            replicaWeight h (mskField β N (g ω)) σ₂ *
            overlapQuadForm Δ2 (lamN N species)
              (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) ^ p) := by ring
  have hint_lhs := integrable_replicaWeight_sum hg β h
    (fun σ₁ σ₂ ↦ ((Δ2 * Matrix.diagonal (lamN N species)).mulVec
      (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s) ^ (2 * p))
  have hint_rhs := integrable_replicaWeight_sum hg β h
    (fun σ₁ σ₂ ↦ overlapQuadForm Δ2 (lamN N species)
      (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) ^ p)
  have hmom := overlapQuadForm_moment_le_explicit hN hΔ2 hΔ2_symm hlamN hg hβ0 hβ h hγ_pos hγ p
  dsimp only at hmom
  refine (integral_mono hint_lhs (hint_rhs.const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hmom (pow_nonneg hcs_nn p)).trans_eq ?_
  dsimp only [cs]; ring

/-- Diagonal entries of `symmProfileAbs Δ2 lam` are bounded by `mskSpectralRadius Δ2 lam`. -/
theorem symmProfileAbs_diag_le_mskSpectralRadius {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2_symm : Δ2.IsSymm) (lam : Fin m → ℝ) (s : Fin m) :
    symmProfileAbs Δ2 lam s s ≤ mskSpectralRadius Δ2 lam := by
  let hM := symmProfile_isHermitian hΔ2_symm (lam := lam)
  rw [symmProfileAbs_apply hΔ2_symm]
  have hinv : (βc Δ2 lam)⁻¹ ^ 2 = mskSpectralRadius Δ2 lam := by
    rw [βc_def, inv_inv, Real.sq_sqrt (mskSpectralRadius_nonneg Δ2 lam)]
  have hle_eig : ∀ j : Fin m, |hM.eigenvalues j| ≤ mskSpectralRadius Δ2 lam := fun j ↦ by
    simpa only [hinv] using abs_eigenvalues_symmProfile_le_inv_sq_βc hΔ2_symm lam j
  have hsum_sq : ∑ j : Fin m, (hM.eigenvectorBasis j).ofLp s ^ 2 = 1 := by
    let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun s j ↦ (hM.eigenvectorBasis j).ofLp s
    have hUTU : Uᵀ * U = 1 := by
      ext j₁ j₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, U, Matrix.one_apply]
      have horth := hM.eigenvectorBasis.orthonormal.2
      by_cases hj : j₁ = j₂
      · subst hj
        have hn := hM.eigenvectorBasis.orthonormal.1 j₁
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow] at hn
        simpa [sq] using hn
      · have hi := horth hj
        dsimp only at hi
        rw [PiLp.inner_apply] at hi
        simpa [hj, mul_comm] using hi
    have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
    have hss := congrFun (congrFun hUUT s) s
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, U, sq] using hss
  calc ∑ j : Fin m, |hM.eigenvalues j| * (hM.eigenvectorBasis j).ofLp s *
          (hM.eigenvectorBasis j).ofLp s
      ≤ ∑ j : Fin m, mskSpectralRadius Δ2 lam * (hM.eigenvectorBasis j).ofLp s ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hsq_nn : 0 ≤ (hM.eigenvectorBasis j).ofLp s ^ 2 := sq_nonneg _
        nlinarith [hle_eig j]
    _ = mskSpectralRadius Δ2 lam := by rw [← Finset.mul_sum, hsum_sq, mul_one]

/-- Uniform $2p$-th overlap moment bound with an $N$- and $h$-independent constant depending only
on `p`, `Δ2`, `lam`, and `β`:
$\mathbb{E}\langle ((\Delta^2 \Lambda (\mathbf{R}_{12} - \mathbf{q}))_s)^{2p} \rangle \le C N^{-p}$
whenever `lamN N species = lam` and `0 ≤ β < β₀ Δ2 lam`. -/
theorem overlap_coord_moment_le {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : IsSpeciesWeights lam)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam) (p : ℕ) (s : Fin m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, lamN N species t = lam t) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Fin N → Fin N → ℝ},
        IsMskDisorder Δ2 species P g → ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 lam β h
        ∫ ω, (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            replicaWeight h (mskField β N (g ω)) σ₁ *
              replicaWeight h (mskField β N (g ω)) σ₂ *
              ((Δ2 * Matrix.diagonal lam).mulVec
                (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s) ^ (2 * p)) ∂P ≤
          C / (N : ℝ) ^ p := by
  have hβ0_pos : 0 < β₀ Δ2 lam := lt_of_le_of_lt hβ0 hβ
  have hβc_pos : 0 < βc Δ2 lam := by linarith [β₀_le_half_βc Δ2 lam]
  have hρ_pos : 0 < mskSpectralRadius Δ2 lam := by
    rw [βc_def, inv_pos, Real.sqrt_pos] at hβc_pos; exact hβc_pos
  have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
  have hβ_mul : β * Real.sqrt (4 * indefiniteIndicator Δ2) < βc Δ2 lam := by
    rw [β₀_def] at hβ; exact (lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)).mp hβ
  have h4αβ : 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 lam) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hβ_mul (mul_nonneg hβ0 (Real.sqrt_nonneg _)) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq
    linarith
  set γ : ℝ := ((βc Δ2 lam) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2) / 4
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hγ_lt : 2 * γ < (βc Δ2 lam) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2 := by
    dsimp [γ]; linarith
  have hdet_pos : 0 < (1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) •
      symmProfileAbs Δ2 lam).det :=
    det_one_sub_smul_symmProfileAbs_pos hΔ2_symm lam (by positivity) (by linarith)
  set C : ℝ := (symmProfileAbs Δ2 lam s s / lam s) ^ p *
    ((p.factorial : ℝ) / γ ^ p *
      ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) •
        symmProfileAbs Δ2 lam).det) ^ (-(1 / 2 : ℝ)))
  have hC_nn : 0 ≤ C := by
    have hlam_s : 0 < lam s := (hlam.2.1 s).1
    have hv_nn : 0 ≤ symmProfileAbs Δ2 lam s s := symmProfileAbs_diag_nonneg Δ2 lam s
    have hrpow_nn : 0 ≤ ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) •
        symmProfileAbs Δ2 lam).det) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hdet_pos.le _
    positivity
  refine ⟨C, hC_nn, fun {N} hN {species} hlam_eq {Ω} _ {P} {g} hg h ↦ ?_⟩
  have hlam_fun : lamN N species = lam := funext hlam_eq
  have hlamN_pos : ∀ t, 0 < lamN N species t := fun t ↦ by
    rw [hlam_eq t]; exact (hlam.2.1 t).1
  have hmom := overlap_coord_moment_le_explicit hN hΔ2 hΔ2_symm hlamN_pos hg hβ0
    (hlam_fun ▸ hβ) h hγ_pos (hlam_fun ▸ hγ_lt) p s
  simpa only [hlam_fun] using hmom

private lemma l2_opNorm_le_frobenius {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ s : Fin m, ∑ t : Fin m, (A s t) ^ 2) := by
  let F := Real.sqrt (∑ s : Fin m, ∑ t : Fin m, (A s t) ^ 2)
  have hF_nn : 0 ≤ F := Real.sqrt_nonneg _
  have hF_sq : F ^ 2 = ∑ s : Fin m, ∑ t : Fin m, (A s t) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine LinearMap.mkContinuous_norm_le (Matrix.toEuclideanLin A) hF_nn fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hF_nn (norm_nonneg _)),
    EuclideanSpace.norm_sq_eq, mul_pow, hF_sq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hrow : ∀ s : Fin m, ((Matrix.toEuclideanLin A x).ofLp s) ^ 2 ≤
      (∑ t : Fin m, (A s t) ^ 2) * (∑ t : Fin m, (x.ofLp t) ^ 2) := fun s ↦ by
    have heq : (Matrix.toEuclideanLin A x).ofLp s = ∑ t : Fin m, A s t * x.ofLp t := by
      change (A.mulVec x.ofLp) s = _
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun t ↦ A s t) (fun t ↦ x.ofLp t)
  calc ∑ s : Fin m, ((Matrix.toEuclideanLin A x).ofLp s) ^ 2
      ≤ ∑ s : Fin m, (∑ t : Fin m, (A s t) ^ 2) * (∑ t : Fin m, (x.ofLp t) ^ 2) :=
        Finset.sum_le_sum fun s _ ↦ hrow s
    _ = (∑ s : Fin m, ∑ t : Fin m, (A s t) ^ 2) * (∑ t : Fin m, (x.ofLp t) ^ 2) := by
        rw [Finset.sum_mul]

/-- Continuity of `lam ↦ mskSpectralRadius Δ2 lam`. -/
theorem continuous_mskSpectralRadius {m : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun lam : Fin m → ℝ ↦ mskSpectralRadius Δ2 lam) := by
  rw [continuous_iff_continuousAt]
  intro lam₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : (Fin m → ℝ) → ℝ := fun lam ↦
    Real.sqrt (∑ s : Fin m, ∑ t : Fin m,
      (symmScaledMatrix Δ2 lam s t - symmScaledMatrix Δ2 lam₀ s t) ^ 2)
  have hg_cont : Continuous g := by
    dsimp only [g, symmScaledMatrix_apply]
    fun_prop
  have hg0 : g lam₀ = 0 := by simp [g]
  have hlim : Filter.Tendsto g (nhds lam₀) (nhds 0) := by
    have h1 : Filter.Tendsto g (nhds lam₀) (nhds (g lam₀)) :=
      (hg_cont.continuousAt (x := lam₀)).tendsto
    rwa [hg0] at h1
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun lam ↦ ?_) hlim
  rw [Real.norm_eq_abs, mskSpectralRadius_def, mskSpectralRadius_def]
  exact (abs_norm_sub_norm_le _ _).trans (by
    simpa only [Matrix.sub_apply] using
      l2_opNorm_le_frobenius (symmScaledMatrix Δ2 lam - symmScaledMatrix Δ2 lam₀))

/-- Uniform $2p$-th overlap moment bound over all empirical species weights `lamN N species`
bounded below by `cLam > 0` and with spectral radius bounded by `ρMax` satisfying
`(2 * γ + 4 * α * βMax ^ 2) * ρMax ≤ θ < 1`, and over all `0 ≤ β' ≤ βMax` and `h : ℝ`. -/
theorem overlap_coord_moment_le_of_spectral_bound {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) (hΔ2_symm : Δ2.IsSymm)
    (hΔ2_ne : ∃ s t, Δ2 s t ≠ 0) {cLam ρMax βMax γ θ : ℝ}
    (hcLam : 0 < cLam) (hρMax : 0 < ρMax) (hγ : 0 < γ)
    (hθ_eq : (2 * γ + 4 * indefiniteIndicator Δ2 * βMax ^ 2) * ρMax ≤ θ)
    (hθ : θ < 1) (p : ℕ) (s : Fin m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, cLam ≤ lamN N species t) →
      mskSpectralRadius Δ2 (lamN N species) ≤ ρMax →
      ∀ {β' : ℝ}, 0 ≤ β' → β' ≤ βMax →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → Fin N → Fin N → ℝ},
        IsMskDisorder Δ2 species P g → ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 (lamN N species) β' h
        ∫ ω, (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            replicaWeight h (mskField β' N (g ω)) σ₁ *
              replicaWeight h (mskField β' N (g ω)) σ₂ *
              ((Δ2 * Matrix.diagonal (lamN N species)).mulVec
                (fun t ↦ speciesOverlap species σ₁ σ₂ t - q t) s) ^ (2 * p)) ∂P ≤
          C / (N : ℝ) ^ p := by
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ
  set C : ℝ := (ρMax / cLam) ^ p * ((p.factorial : ℝ) / γ ^ p *
    ((1 - θ) ^ m) ^ (-(1 / 2 : ℝ)))
  have hC_nn : 0 ≤ C := by
    have : 0 ≤ ((1 - θ) ^ m) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (pow_nonneg h1mθ_pos.le m) _
    positivity
  refine ⟨C, hC_nn, fun {N} hN {species} hlamN_lb hρ_le {β'} hβ'0 hβ'max {Ω} _ {P} {g} hg h ↦ ?_⟩
  let lamN' := lamN N species
  have hlamN_pos : ∀ t, 0 < lamN' t := fun t ↦ lt_of_lt_of_le hcLam (hlamN_lb t)
  have hρ_pos : 0 < mskSpectralRadius Δ2 lamN' := mskSpectralRadius_pos Δ2 hlamN_pos hΔ2_ne
  have hβc_pos : 0 < βc Δ2 lamN' := βc_pos Δ2 hlamN_pos hΔ2_ne
  have hβc_sq : (βc Δ2 lamN') ^ 2 * mskSpectralRadius Δ2 lamN' = 1 :=
    βc_sq_mul_mskSpectralRadius hρ_pos
  have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
  have h2γ4αβ_le : (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) * mskSpectralRadius Δ2 lamN' ≤
      θ := by
    have hβsq : β' ^ 2 ≤ βMax ^ 2 := pow_le_pow_left₀ hβ'0 hβ'max 2
    have hcoeff_nn : 0 ≤ 2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2 := by positivity
    calc (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) * mskSpectralRadius Δ2 lamN'
        ≤ (2 * γ + 4 * indefiniteIndicator Δ2 * βMax ^ 2) * mskSpectralRadius Δ2 lamN' := by
          gcongr
      _ ≤ (2 * γ + 4 * indefiniteIndicator Δ2 * βMax ^ 2) * ρMax := by gcongr
      _ ≤ θ := hθ_eq
  have hlt_inv : 2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2 < (βc Δ2 lamN') ^ 2 := by
    have hmul : (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) * mskSpectralRadius Δ2 lamN' <
        (βc Δ2 lamN') ^ 2 * mskSpectralRadius Δ2 lamN' := by linarith
    exact lt_of_mul_lt_mul_right hmul hρ_pos.le
  have h4αβ_lt : 4 * indefiniteIndicator Δ2 * β' ^ 2 < (βc Δ2 lamN') ^ 2 := by linarith
  have hβ'_lt : β' < β₀ Δ2 lamN' := by
    rw [β₀_def, lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)]
    have hmul_sq : (β' * Real.sqrt (4 * indefiniteIndicator Δ2)) ^ 2 < (βc Δ2 lamN') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hα_pos.le]; linarith
    by_contra hnot
    push Not at hnot
    have := pow_le_pow_left₀ (by positivity : 0 ≤ βc Δ2 lamN') hnot 2
    linarith
  have hγ_lt : 2 * γ < (βc Δ2 lamN') ^ 2 - 4 * indefiniteIndicator Δ2 * β' ^ 2 := by linarith
  have hcs_le : symmProfileAbs Δ2 lamN' s s / lamN' s ≤ ρMax / cLam := by
    have hdiag := symmProfileAbs_diag_le_mskSpectralRadius hΔ2_symm lamN' s
    exact div_le_div₀ hρMax.le (hdiag.trans hρ_le) hcLam (hlamN_lb s)
  have hpow_le : (symmProfileAbs Δ2 lamN' s s / lamN' s) ^ p ≤ (ρMax / cLam) ^ p :=
    pow_le_pow_left₀ (div_nonneg (symmProfileAbs_diag_nonneg Δ2 lamN' s) (hlamN_pos s).le) hcs_le p
  let hM := symmProfile_isHermitian hΔ2_symm (lam := lamN')
  have hinv_sq : (βc Δ2 lamN')⁻¹ ^ 2 = mskSpectralRadius Δ2 lamN' := by
    rw [βc_def, inv_inv, Real.sq_sqrt hρ_pos.le]
  have hdet_lb : (1 - θ) ^ m ≤ (1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) •
      symmProfileAbs Δ2 lamN').det := by
    rw [det_one_sub_smul_symmProfileAbs hΔ2_symm]
    calc (1 - θ) ^ m = ∏ _j : Fin m, (1 - θ) := by simp
      _ ≤ ∏ j : Fin m,
            (1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) * |hM.eigenvalues j|) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ h1mθ_pos.le) fun j _ ↦ ?_
          have heig : |hM.eigenvalues j| ≤ mskSpectralRadius Δ2 lamN' := by
            simpa only [hinv_sq] using abs_eigenvalues_symmProfile_le_inv_sq_βc hΔ2_symm lamN' j
          have hmul : (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) * |hM.eigenvalues j| ≤
              (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) * mskSpectralRadius Δ2 lamN' :=
            mul_le_mul_of_nonneg_left heig (by positivity)
          linarith
  have hdet_rpow_le :
      ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) • symmProfileAbs Δ2 lamN').det) ^
        (-(1 / 2 : ℝ)) ≤
      ((1 - θ) ^ m) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (pow_pos h1mθ_pos m) hdet_lb (by norm_num)
  have hmom := overlap_coord_moment_le_explicit hN hΔ2 hΔ2_symm hlamN_pos hg hβ'0 hβ'_lt h hγ hγ_lt
    p s
  dsimp only at hmom
  have hdet_pos : 0 < (1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) •
      symmProfileAbs Δ2 lamN').det := lt_of_lt_of_le (pow_pos h1mθ_pos m) hdet_lb
  have hrpow_nn : 0 ≤ ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) •
      symmProfileAbs Δ2 lamN').det) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hdet_pos.le _
  have hC_ge :
      (symmProfileAbs Δ2 lamN' s s / lamN' s) ^ p * ((p.factorial : ℝ) / γ ^ p *
        ((1 - (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) •
          symmProfileAbs Δ2 lamN').det) ^ (-(1 / 2 : ℝ))) ≤ C := by
    dsimp only [C]
    exact mul_le_mul hpow_le (mul_le_mul_of_nonneg_left hdet_rpow_le (by positivity))
      (by positivity) (by positivity)
  exact hmom.trans (div_le_div_of_nonneg_right hC_ge (by positivity))

end OverlapMomentBounds

end Papers.arxiv_2308_09099
