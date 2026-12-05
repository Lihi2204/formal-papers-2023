module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02856.ThermalWeights

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Master Single-Particle Thermal Density-Matrix Locality Theorem

This module proves the master single-particle thermal off-diagonal decay theorem
`thermal_matrixElement_sq_le_of_symbol_bound` for `H = (∇†)^α ∇^α + V` on `ℓ²(ℤ)` with an
arbitrary nonnegative potential `V : ℤ → ℝ` (`∀ k, 0 ≤ V k`, without any upper bound on `V`),
corresponding to Appendix A (`\label{eqn:walkode}`, lines 670–729) of
`main.tex` (`arXiv:2310.02856v1`).

Using the bounded Davies clamped exponential weights `clampedExpWeight R (μ/2)` from
`ThermalWeights`, a Grönwall differential inequality establishes `R`-uniform exponential tails for
`e^{-s H} |m⟩`, allowing a controlled `R → ∞` commutator-error limit against the exact torus-Fourier
dispersion bound from `ThermalFourier`.

## Main declarations

* `norm_twistedLaplacian_le`: operator norm bound `‖twistedLaplacian μ‖ ≤ 2 + 2 exp(|μ| / 2)`.
* `thermal_matrixElement_sq_le_of_symbol_bound`: master off-diagonal bound
  `‖⟪|n⟩, e^{-β H} |m⟩⟫‖² ≤ exp(B β - μ |n - m|)` from any dispersion symbol upper bound `B ≥ 0`.

## Source correspondence

Corresponds to Appendix A (lines 670–729) of `main.tex`
(`arXiv:2310.02856v1`).

## Formalization Notes

None in this module (the `α = 3` Eq. A10 prefactor erratum and its specializations live in
`ThermalFourier` and `ThermalDecayBounds`).
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal LinearPMap

namespace Papers.arxiv_2310_02856

/-! ### 1. Twisted Laplacian Norm Bound and Davies Differential Inequality -/

section MasterDecay

/-- Operator norm bound `‖twistedLaplacian μ‖ ≤ 2 + 2 * exp(|μ| / 2)` on `ℓ²(ℤ)`. -/
theorem norm_twistedLaplacian_le (μ : ℝ) :
    ‖twistedLaplacian μ‖ ≤ 2 + 2 * Real.exp (|μ| / 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
  rw [twistedLaplacian_def, sub_apply, sub_apply, smul_apply, smul_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  have he1 : Real.exp (-μ / 2) ≤ Real.exp (|μ| / 2) :=
    Real.exp_le_exp.mpr (by linarith [neg_le_abs μ])
  have he2 : Real.exp (μ / 2) ≤ Real.exp (|μ| / 2) :=
    Real.exp_le_exp.mpr (by linarith [le_abs_self μ])
  calc ‖(2 : ℂ) • ψ -
          ((Real.exp (-μ / 2) : ℝ) : ℂ) • lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ -
          ((Real.exp (μ / 2) : ℝ) : ℂ) • lpShiftEquiv (Equiv.addRight (1 : ℤ)).symm ψ‖
      ≤ ‖(2 : ℂ) • ψ‖ +
          ‖((Real.exp (-μ / 2) : ℝ) : ℂ) • lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ‖ +
          ‖((Real.exp (μ / 2) : ℝ) : ℂ) • lpShiftEquiv (Equiv.addRight (1 : ℤ)).symm ψ‖ := by
        linarith [norm_sub_le ((2 : ℂ) • ψ -
            ((Real.exp (-μ / 2) : ℝ) : ℂ) • lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ)
          (((Real.exp (μ / 2) : ℝ) : ℂ) • lpShiftEquiv (Equiv.addRight (1 : ℤ)).symm ψ),
          norm_sub_le ((2 : ℂ) • ψ)
            (((Real.exp (-μ / 2) : ℝ) : ℂ) • lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ)]
    _ = (2 + Real.exp (-μ / 2) + Real.exp (μ / 2)) * ‖ψ‖ := by
        simp only [norm_smul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _), norm_lpShiftEquiv_apply]
        ring
    _ ≤ (2 + 2 * Real.exp (|μ| / 2)) * ‖ψ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg ψ)

private lemma hasDerivAt_clamped_norm_sq (α : ℕ) (V : ℤ → ℝ) (hV : ∀ k, 0 ≤ V k)
    (R : ℕ) (μ : ℝ) (φ : lp (fun _ : ℤ ↦ ℂ) 2) {s : ℝ} (hs : 0 < s) :
    let H := latticeHamiltonian α (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let hH := isSelfAdjoint_latticeHamiltonian α (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let ϕ_s := clampedExpWeight R (μ / 2) (thermalSemigroup H hH s φ)
    let A_R := clampedTwistedLaplacian R μ ^ α
    ∃ D : ℝ,
      HasDerivAt
        (fun t : ℝ ↦ ‖clampedExpWeight R (μ / 2) (thermalSemigroup H hH t φ)‖ ^ 2) D s ∧
      D ≤ -(⟪ϕ_s, (A_R + ContinuousLinearMap.adjoint A_R) ϕ_s⟫_ℂ).re := by
  intro H hH ϕ_s A_R
  have hH0 := isNonnegative_latticeHamiltonian α (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hV
  set W := clampedExpWeight R (μ / 2)
  set ψ_s := thermalSemigroup H hH s φ
  have hdom : ψ_s ∈ H.domain := thermalSemigroup_mem_domain hH hH0 hs φ
  have hd_ψ : HasDerivAt (fun t : ℝ ↦ thermalSemigroup H hH t φ) (-H ⟨ψ_s, hdom⟩) s :=
    hasDerivAt_thermalSemigroup hH hH0 hs φ
  have hd_u :
      HasDerivAt (fun t : ℝ ↦ W (thermalSemigroup H hH t φ)) (W (-H ⟨ψ_s, hdom⟩)) s :=
    (W.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd_ψ
  have hd_in := hd_u.inner ℂ hd_u
  have hd_re := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd_in).congr_deriv
    (by simp only [Complex.reCLM_apply]; rw [add_comm])
  have hfun_eq : (fun t : ℝ ↦ ‖W (thermalSemigroup H hH t φ)‖ ^ 2) =
      Complex.reCLM ∘ fun t : ℝ ↦
        ⟪W (thermalSemigroup H hH t φ), W (thermalSemigroup H hH t φ)⟫_ℂ := by
    ext t
    simp only [Function.comp_apply, Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  refine ⟨(⟪W (-H ⟨ψ_s, hdom⟩), ϕ_s⟫_ℂ + ⟪ϕ_s, W (-H ⟨ψ_s, hdom⟩)⟫_ℂ).re, ?_, ?_⟩
  · rw [hfun_eq]
    exact hd_re
  · have hdom' : ψ_s ∈ (lpRealDiag V).domain := hdom
    have hH_expand : H ⟨ψ_s, hdom⟩ = (latticeLaplacian ^ α) ψ_s + lpRealDiag V ⟨ψ_s, hdom'⟩ := by
      have hH_app := latticeHamiltonian_apply α (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ⟨ψ_s, hdom'⟩
      rw [latticeKinetic_const_one] at hH_app
      exact hH_app
    have hW_kin : W ((latticeLaplacian ^ α) ψ_s) = A_R ϕ_s := by
      have hpre : ψ_s = clampedExpWeight R (-μ / 2) ϕ_s :=
        (clampedExpWeight_apply_neg R (μ / 2) ψ_s).symm.trans (by
          rw [show -(μ / 2) = -μ / 2 by ring])
      dsimp only [A_R]
      rw [← clampedTwistedLaplacian_pow_eq, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ← hpre]
    have hϕ_dom : ϕ_s ∈ (lpRealDiag V).domain :=
      clampedExpWeight_mem_lpRealDiag_domain V R (μ / 2) hdom'
    have hW_pot : W (lpRealDiag V ⟨ψ_s, hdom'⟩) = lpRealDiag V ⟨ϕ_s, hϕ_dom⟩ :=
      lpRealDiag_clampedExpWeight_eq V R (μ / 2) ⟨ψ_s, hdom'⟩
    have hpot_nn : 0 ≤ (⟪ϕ_s, lpRealDiag V ⟨ϕ_s, hϕ_dom⟩⟫_ℂ).re :=
      (isNonnegative_lpRealDiag hV).re_inner_nonneg ⟨ϕ_s, hϕ_dom⟩
    have hsym (v : lp (fun _ : ℤ ↦ ℂ) 2) :
        (⟪v, ϕ_s⟫_ℂ + ⟪ϕ_s, v⟫_ℂ).re = 2 * (⟪ϕ_s, v⟫_ℂ).re := by
      rw [← inner_conj_symm v ϕ_s, Complex.add_re, Complex.conj_re]
      ring
    have hadj_re :
        2 * (⟪ϕ_s, A_R ϕ_s⟫_ℂ).re =
          (⟪ϕ_s, (A_R + ContinuousLinearMap.adjoint A_R) ϕ_s⟫_ℂ).re := by
      rw [add_apply, inner_add_right, Complex.add_re, ContinuousLinearMap.adjoint_inner_right,
        ← inner_conj_symm (A_R ϕ_s) ϕ_s, Complex.conj_re]
      ring
    rw [hsym, map_neg, hH_expand, map_add, hW_kin, hW_pot, inner_neg_right, inner_add_right,
      Complex.neg_re, Complex.add_re]
    linarith

private lemma clamped_norm_sq_uniform_le (α : ℕ) (V : ℤ → ℝ) (hV : ∀ k, 0 ≤ V k)
    (R : ℕ) (μ : ℝ) (φ : lp (fun _ : ℤ ↦ ℂ) 2) {s : ℝ} (hs : 0 ≤ s) :
    let H := latticeHamiltonian α (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let hH := isSelfAdjoint_latticeHamiltonian α (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let M₀ : ℝ := (2 + 2 * Real.exp (|μ| / 2)) ^ α
    ‖clampedExpWeight R (μ / 2) (thermalSemigroup H hH s φ)‖ ^ 2 ≤
      Real.exp (2 * M₀ * s) * ‖clampedExpWeight R (μ / 2) φ‖ ^ 2 := by
  intro H hH M₀
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let g : ℝ → ℝ := fun t ↦ ‖clampedExpWeight R (μ / 2) (thermalSemigroup H hH t φ)‖ ^ 2
  have hcont : ContinuousOn g (Set.Icc 0 s) :=
    (((clampedExpWeight R (μ / 2)).continuous.comp
      (continuous_thermalSemigroup H hH φ)).norm.pow 2).continuousOn
  have hdiff : ∀ t ∈ Set.Ioo 0 s, ∃ D : ℝ, HasDerivAt g D t ∧ D ≤ 2 * M₀ * g t := by
    intro t ht
    obtain ⟨D, hD, hD_le⟩ := hasDerivAt_clamped_norm_sq α V hV R μ φ ht.1
    refine ⟨D, hD, hD_le.trans ?_⟩
    set ϕ_t := clampedExpWeight R (μ / 2) (thermalSemigroup H hH t φ)
    set A_R := clampedTwistedLaplacian R μ ^ α
    have hnorm_AR : ‖A_R‖ ≤ M₀ := by
      dsimp only [A_R, M₀]
      exact (norm_op_pow_le α).trans
        (pow_le_pow_left₀ (norm_nonneg _) (norm_clampedTwistedLaplacian_le R μ) α)
    have hnorm_adj : ‖ContinuousLinearMap.adjoint A_R‖ ≤ M₀ := by
      rwa [ContinuousLinearMap.adjoint.norm_map]
    calc -(⟪ϕ_t, (A_R + ContinuousLinearMap.adjoint A_R) ϕ_t⟫_ℂ).re
        ≤ ‖⟪ϕ_t, (A_R + ContinuousLinearMap.adjoint A_R) ϕ_t⟫_ℂ‖ :=
          (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖ϕ_t‖ * ‖(A_R + ContinuousLinearMap.adjoint A_R) ϕ_t‖ := norm_inner_le_norm _ _
      _ ≤ ‖ϕ_t‖ * ((‖A_R‖ + ‖ContinuousLinearMap.adjoint A_R‖) * ‖ϕ_t‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
      _ ≤ ‖ϕ_t‖ * ((M₀ + M₀) * ‖ϕ_t‖) := by gcongr
      _ = 2 * M₀ * g t := by dsimp only [g, ϕ_t]; ring
  choose g' hg' using fun t : Set.Ioo 0 s ↦ hdiff t.1 t.2
  let g'_ext : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Ioo 0 s then g' ⟨t, ht⟩ else 0
  have hgron := gronwall_linear_inhomog (g := g) (g' := g'_ext) (B := 2 * M₀) (ε := 0)
    (by positivity) le_rfl hs hcont
    (fun t ht ↦ by
      dsimp only [g'_ext]
      rw [dite_eq_left ht]
      exact (hg' ⟨t, ht⟩).1)
    (fun t ht ↦ by
      dsimp only [g'_ext]
      rw [dite_eq_left ht, add_zero]
      exact (hg' ⟨t, ht⟩).2)
  rw [zero_mul, add_zero] at hgron
  have hg0 : g 0 = ‖clampedExpWeight R (μ / 2) φ‖ ^ 2 := by
    dsimp only [g]; rw [thermalSemigroup_zero, ContinuousLinearMap.id_apply]
  rw [hg0] at hgron
  calc g s = Real.exp (2 * M₀ * s) * (Real.exp (-(2 * M₀) * s) * g s) := by
          rw [← mul_assoc, ← Real.exp_add, show 2 * M₀ * s + -(2 * M₀) * s = 0 by ring,
            Real.exp_zero, one_mul]
    _ ≤ Real.exp (2 * M₀ * s) * ‖clampedExpWeight R (μ / 2) φ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hgron (Real.exp_nonneg _)

private lemma uniform_exponential_tail_ket (α : ℕ) (V : ℤ → ℝ) (hV : ∀ k, 0 ≤ V k)
    (μ β : ℝ) (_hβ : 0 ≤ β) (m : ℤ) :
    let H := latticeHamiltonian α (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let hH := isSelfAdjoint_latticeHamiltonian α (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ (R : ℕ) (s : ℝ), s ∈ Set.Icc 0 β → ∀ k : ℤ,
        ‖clampedExpWeight R (μ / 2) (thermalSemigroup H hH s (lpKet ℤ m)) k‖ ^ 2 ≤
          C₁ * Real.exp (-|(k : ℝ)|) := by
  intro H hH
  set μ₁ : ℝ := |μ| + 1
  have hμ₁_pos : 0 < μ₁ := by positivity
  set M₁ : ℝ := (2 + 2 * Real.exp (μ₁ / 2)) ^ α
  let C₁ : ℝ := Real.exp (2 * M₁ * β + μ₁ * |(m : ℝ)|)
  refine ⟨C₁, Real.exp_nonneg _, fun R s hs k ↦ ?_⟩
  have hcoord_unweighted :
      ‖thermalSemigroup H hH s (lpKet ℤ m) k‖ ^ 2 ≤ C₁ * Real.exp (-μ₁ * |(k : ℝ)|) := by
    let Rk : ℕ := k.natAbs
    have hclamp_k : clampInt Rk k = (k : ℝ) := clampInt_eq_of_natAbs_le le_rfl
    let σ : ℝ := if 0 ≤ k then μ₁ else -μ₁
    have hσ_abs : |σ| = μ₁ := by
      dsimp only [σ]
      split_ifs <;> simp [abs_of_pos hμ₁_pos]
    have hσ_k : σ * (k : ℝ) = μ₁ * |(k : ℝ)| := by
      dsimp only [σ]
      split_ifs with hk0
      · have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        rw [abs_of_nonneg hk_nn]
      · push Not at hk0
        have hk_np : (k : ℝ) ≤ 0 := by exact_mod_cast hk0.le
        rw [abs_of_nonpos hk_np]
        ring
    have hket_norm :
        ‖clampedExpWeight Rk (σ / 2) (lpKet ℤ m)‖ ^ 2 ≤ Real.exp (μ₁ * |(m : ℝ)|) := by
      rw [clampedExpWeight_lpKet, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), norm_lpKet, mul_one, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h1 : (2 : ℕ) * (σ / 2 * clampInt Rk m) = σ * clampInt Rk m := by push_cast; ring
      rw [h1]
      calc σ * clampInt Rk m ≤ |σ * clampInt Rk m| := le_abs_self _
        _ = μ₁ * |clampInt Rk m| := by rw [abs_mul, hσ_abs]
        _ ≤ μ₁ * |(m : ℝ)| := mul_le_mul_of_nonneg_left (abs_clampInt_le_abs Rk m) hμ₁_pos.le
    have hunif := clamped_norm_sq_uniform_le α V hV Rk σ (lpKet ℤ m) hs.1
    simp only [hσ_abs] at hunif
    have hexp_s : Real.exp (2 * M₁ * s) ≤ Real.exp (2 * M₁ * β) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    have hg_le_C₁ :
        ‖clampedExpWeight Rk (σ / 2) (thermalSemigroup H hH s (lpKet ℤ m))‖ ^ 2 ≤ C₁ := by
      dsimp only [C₁]
      rw [Real.exp_add]
      exact hunif.trans (mul_le_mul hexp_s hket_norm (sq_nonneg _) (Real.exp_nonneg _))
    have hpt :
        Real.exp (μ₁ * |(k : ℝ)|) * ‖thermalSemigroup H hH s (lpKet ℤ m) k‖ ^ 2 ≤
          ‖clampedExpWeight Rk (σ / 2) (thermalSemigroup H hH s (lpKet ℤ m))‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_coord_le_norm (clampedExpWeight Rk (σ / 2) (thermalSemigroup H hH s (lpKet ℤ m))) k)
        2
      rw [clampedExpWeight_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_nat_mul, hclamp_k] at h1
      have h2 : (2 : ℕ) * (σ / 2 * (k : ℝ)) = μ₁ * |(k : ℝ)| := by
        calc (2 : ℕ) * (σ / 2 * (k : ℝ)) = σ * (k : ℝ) := by push_cast; ring
          _ = μ₁ * |(k : ℝ)| := hσ_k
      rwa [h2] at h1
    calc ‖thermalSemigroup H hH s (lpKet ℤ m) k‖ ^ 2
        = Real.exp (-μ₁ * |(k : ℝ)|) *
            (Real.exp (μ₁ * |(k : ℝ)|) * ‖thermalSemigroup H hH s (lpKet ℤ m) k‖ ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add,
            show -μ₁ * |(k : ℝ)| + μ₁ * |(k : ℝ)| = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-μ₁ * |(k : ℝ)|) * C₁ :=
          mul_le_mul_of_nonneg_left (hpt.trans hg_le_C₁) (Real.exp_nonneg _)
      _ = C₁ * Real.exp (-μ₁ * |(k : ℝ)|) := mul_comm _ _
  rw [clampedExpWeight_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, ← Real.exp_nat_mul]
  have h2 : (2 : ℕ) * (μ / 2 * clampInt R k) = μ * clampInt R k := by push_cast; ring
  rw [h2]
  have hclamp_le : μ * clampInt R k ≤ |μ| * |(k : ℝ)| := by
    calc μ * clampInt R k ≤ |μ * clampInt R k| := le_abs_self _
      _ = |μ| * |clampInt R k| := abs_mul _ _
      _ ≤ |μ| * |(k : ℝ)| := mul_le_mul_of_nonneg_left (abs_clampInt_le_abs R k) (abs_nonneg _)
  calc Real.exp (μ * clampInt R k) * ‖thermalSemigroup H hH s (lpKet ℤ m) k‖ ^ 2
      ≤ Real.exp (|μ| * |(k : ℝ)|) * (C₁ * Real.exp (-μ₁ * |(k : ℝ)|)) :=
        mul_le_mul (Real.exp_le_exp.mpr hclamp_le) hcoord_unweighted (sq_nonneg _)
          (Real.exp_nonneg _)
    _ = C₁ * (Real.exp (|μ| * |(k : ℝ)|) * Real.exp (-μ₁ * |(k : ℝ)|)) := by ring
    _ = C₁ * Real.exp (-|(k : ℝ)|) := by
        rw [← Real.exp_add]
        congr 2
        dsimp only [μ₁]
        ring

private lemma summable_exp_neg_half_abs_int :
    Summable (fun k : ℤ ↦ Real.exp (-|(k : ℝ)| / 2)) := by
  let d : ℕ → ℝ := fun n ↦ (Real.exp (-1 / 2)) ^ n
  have hd : Summable d :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by norm_num))
  have hdZ : Summable (fun k : ℤ ↦ d k.natAbs) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hd, by simpa using hd⟩
  refine hdZ.congr fun k ↦ ?_
  dsimp only [d]
  rw [← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs]
  congr 1
  ring

/-- **Master single-particle thermal matrix-element decay theorem**: for any `α : ℕ`, any
nonnegative potential `V : ℤ → ℝ` (`∀ k, 0 ≤ V k`, with **no** upper bound on `V`), any dispersion
symbol upper bound `-2 Re((twistedSymbolReal μ x)^α) ≤ B` with `0 ≤ B`, any `β > 0`, and any sites
`n, m : ℤ`,
`‖⟪|n⟩, e^{-β H} |m⟩⟫‖² ≤ exp(B * β - μ * |n - m|)`. -/
theorem thermal_matrixElement_sq_le_of_symbol_bound (α : ℕ) (V : ℤ → ℝ) (hV : ∀ k, 0 ≤ V k)
    {μ B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ x : ℝ, -2 * ((twistedSymbolReal μ x) ^ α).re ≤ B)
    {β : ℝ} (hβ : 0 < β) (n m : ℤ) :
    let H := latticeHamiltonian α (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    let hH := isSelfAdjoint_latticeHamiltonian α (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    ‖⟪lpKet ℤ n, thermalSemigroup H hH β (lpKet ℤ m)⟫_ℂ‖ ^ 2 ≤
      Real.exp (B * β - μ * |(n - m : ℝ)|) := by
  intro H hH
  have hmain : ∀ p q : ℤ,
      ‖⟪lpKet ℤ p, thermalSemigroup H hH β (lpKet ℤ q)⟫_ℂ‖ ^ 2 ≤
        Real.exp (B * β - μ * ((p : ℝ) - (q : ℝ))) := by
    intro p q
    obtain ⟨C₁, hC₁_nn, htail⟩ := uniform_exponential_tail_ket α V hV μ β hβ.le q
    set M₀ : ℝ := (2 + 2 * Real.exp (|μ| / 2)) ^ α
    set S₀ : ℝ := ∑' k : ℤ, Real.exp (-|(k : ℝ)| / 2)
    have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun _ ↦ Real.exp_nonneg _
    let C₂ : ℝ := Real.exp (2 * M₀ * β + |μ| * |(q : ℝ)|)
    let C_err : ℝ := 4 * M₀ * Real.sqrt C₂ * Real.sqrt (C₁ * S₀)
    have hC_err_nn : 0 ≤ C_err := by positivity
    let ε_seq : ℕ → ℝ := fun R ↦ C_err * Real.exp (-((R - α : ℕ) : ℝ) / 4)
    have hR_bound : ∀ R : ℕ, max α (max p.natAbs q.natAbs) ≤ R →
        Real.exp (-B * β) * Real.exp (μ * (p : ℝ)) *
            ‖⟪lpKet ℤ p, thermalSemigroup H hH β (lpKet ℤ q)⟫_ℂ‖ ^ 2 ≤
          Real.exp (μ * (q : ℝ)) + ε_seq R * β := by
      intro R hR
      have hR_α : α ≤ R := (le_max_left _ _).trans hR
      have hR_pq : max p.natAbs q.natAbs ≤ R := (le_max_right _ _).trans hR
      have hpR : p.natAbs ≤ R := (le_max_left _ _).trans hR_pq
      have hqR : q.natAbs ≤ R := (le_max_right _ _).trans hR_pq
      let g_R : ℝ → ℝ :=
        fun s ↦ ‖clampedExpWeight R (μ / 2) (thermalSemigroup H hH s (lpKet ℤ q))‖ ^ 2
      have hcont_g : ContinuousOn g_R (Set.Icc 0 β) :=
        (((clampedExpWeight R (μ / 2)).continuous.comp
          (continuous_thermalSemigroup H hH (lpKet ℤ q))).norm.pow 2).continuousOn
      have hg_R_le_C₂ : ∀ s ∈ Set.Icc 0 β, g_R s ≤ C₂ := by
        intro s hs
        have hunif := clamped_norm_sq_uniform_le α V hV R μ (lpKet ℤ q) hs.1
        rw [norm_sq_clampedExpWeight_half_lpKet hqR μ] at hunif
        refine hunif.trans ?_
        dsimp only [C₂]
        rw [Real.exp_add]
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
          (Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul μ (q : ℝ))))
          (Real.exp_nonneg _) (Real.exp_nonneg _)
      let Q_R : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
        lpBoundedDiag (a := (0 : ℝ)) (b := (1 : ℝ))
          (fun k : ℤ ↦ if k.natAbs + α ≤ R then (0 : ℝ) else 1) le_rfl
          (fun k ↦ by split_ifs <;> norm_num)
          (fun k ↦ by split_ifs <;> norm_num)
      have hQ_norm : ∀ s ∈ Set.Icc 0 β,
          ‖Q_R (clampedExpWeight R (μ / 2) (thermalSemigroup H hH s (lpKet ℤ q)))‖ ≤
            Real.sqrt (C₁ * S₀) * Real.exp (-((R - α : ℕ) : ℝ) / 4) := by
        intro s hs
        set ϕ := clampedExpWeight R (μ / 2) (thermalSemigroup H hH s (lpKet ℤ q))
        have hQ_idem : Q_R (Q_R ϕ) = Q_R ϕ := by
          ext k; simp only [Q_R, lpBoundedDiag_apply]; split_ifs <;> simp
        have hQ_sq : ‖Q_R ϕ‖ ^ 2 =
            ∑' k : ℤ, (if k.natAbs + α ≤ R then (0 : ℝ) else 1) * ‖ϕ k‖ ^ 2 := by
          have h1 : ⟪ϕ, Q_R ϕ⟫_ℂ = ⟪Q_R ϕ, Q_R ϕ⟫_ℂ := by
            conv_lhs => rw [← hQ_idem, ← ContinuousLinearMap.adjoint_inner_left,
              adjoint_lpBoundedDiag]
          have hre := congrArg Complex.re h1
          rw [re_inner_lpBoundedDiag_eq_tsum, inner_self_eq_norm_sq_to_K] at hre
          exact_mod_cast hre.symm
        have hterm_le (k : ℤ) :
            (if k.natAbs + α ≤ R then (0 : ℝ) else 1) * ‖ϕ k‖ ^ 2 ≤
              (C₁ * Real.exp (-((R - α : ℕ) : ℝ) / 2)) * Real.exp (-|(k : ℝ)| / 2) := by
          split_ifs with hk
          · rw [zero_mul]; positivity
          · rw [one_mul, mul_assoc]
            refine (htail R s hs k).trans (mul_le_mul_of_nonneg_left ?_ hC₁_nn)
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hk_ge : ((R - α : ℕ) : ℝ) ≤ |(k : ℝ)| := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]
              exact_mod_cast (by omega : R - α ≤ k.natAbs)
            linarith
        have hsum_lhs : Summable (fun k : ℤ ↦
            (if k.natAbs + α ≤ R then (0 : ℝ) else 1) * ‖ϕ k‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) hterm_le
            (summable_exp_neg_half_abs_int.mul_left _)
        have hsq_bound : ‖Q_R ϕ‖ ^ 2 ≤
            (Real.sqrt (C₁ * S₀) * Real.exp (-((R - α : ℕ) : ℝ) / 4)) ^ 2 := by
          rw [hQ_sq]
          calc ∑' k : ℤ, (if k.natAbs + α ≤ R then (0 : ℝ) else 1) * ‖ϕ k‖ ^ 2
              ≤ ∑' k : ℤ, (C₁ * Real.exp (-((R - α : ℕ) : ℝ) / 2)) *
                  Real.exp (-|(k : ℝ)| / 2) :=
                hsum_lhs.tsum_le_tsum hterm_le (summable_exp_neg_half_abs_int.mul_left _)
            _ = (C₁ * S₀) * Real.exp (-((R - α : ℕ) : ℝ) / 2) := by
                rw [tsum_mul_left]; dsimp only [S₀]; ring
            _ = (Real.sqrt (C₁ * S₀) * Real.exp (-((R - α : ℕ) : ℝ) / 4)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (mul_nonneg hC₁_nn hS₀_nn), ← Real.exp_nat_mul]
                congr 2; push_cast; ring
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_bound
      have hdiff_R : ∀ s ∈ Set.Ioo 0 β,
          ∃ D : ℝ, HasDerivAt g_R D s ∧ D ≤ B * g_R s + ε_seq R := by
        intro s hs
        obtain ⟨D, hD, hD_le⟩ := hasDerivAt_clamped_norm_sq α V hV R μ (lpKet ℤ q) hs.1
        refine ⟨D, hD, hD_le.trans ?_⟩
        set ϕ := clampedExpWeight R (μ / 2) (thermalSemigroup H hH s (lpKet ℤ q))
        set A_R := clampedTwistedLaplacian R μ ^ α
        let T_lim := (twistedLaplacian μ ^ α) +
          (ContinuousLinearMap.adjoint (twistedLaplacian μ) ^ α)
        let E_R := (A_R + ContinuousLinearMap.adjoint A_R) - T_lim
        have hE_int : ∀ k : ℤ, k.natAbs + α ≤ R → E_R ϕ k = 0 := by
          intro k hk
          have hadj_AR : ContinuousLinearMap.adjoint A_R = clampedTwistedLaplacian R (-μ) ^ α := by
            dsimp only [A_R]
            rw [← ContinuousLinearMap.star_eq_adjoint, star_pow,
              ContinuousLinearMap.star_eq_adjoint, adjoint_clampedTwistedLaplacian]
          dsimp only [E_R, T_lim]
          rw [sub_apply, add_apply, add_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add,
            Pi.add_apply, lp.coeFn_add, Pi.add_apply, hadj_AR, adjoint_twistedLaplacian,
            clampedTwistedLaplacian_pow_agree_interior R (-μ) α ϕ hk]
          dsimp only [A_R]
          rw [clampedTwistedLaplacian_pow_agree_interior R μ α ϕ hk]
          ring
        have hQE : Q_R (E_R ϕ) = E_R ϕ := by
          ext k
          simp only [Q_R, lpBoundedDiag_apply]
          split_ifs with hk
          · rw [hE_int k hk, Complex.ofReal_zero, zero_mul]
          · rw [Complex.ofReal_one, one_mul]
        have hinner_E : ⟪ϕ, E_R ϕ⟫_ℂ = ⟪Q_R ϕ, E_R ϕ⟫_ℂ := by
          conv_lhs => rw [← hQE, ← ContinuousLinearMap.adjoint_inner_left, adjoint_lpBoundedDiag]
        have hnorm_ER : ‖E_R‖ ≤ 4 * M₀ := by
          have h1 : ‖A_R‖ ≤ M₀ :=
            (norm_op_pow_le α).trans
              (pow_le_pow_left₀ (norm_nonneg _) (norm_clampedTwistedLaplacian_le R μ) α)
          have h2 : ‖ContinuousLinearMap.adjoint A_R‖ ≤ M₀ := by
            rwa [ContinuousLinearMap.adjoint.norm_map]
          have h3 : ‖twistedLaplacian μ ^ α‖ ≤ M₀ :=
            (norm_op_pow_le α).trans
              (pow_le_pow_left₀ (norm_nonneg _) (norm_twistedLaplacian_le μ) α)
          have h4 : ‖ContinuousLinearMap.adjoint (twistedLaplacian μ) ^ α‖ ≤ M₀ := by
            rw [← ContinuousLinearMap.star_eq_adjoint, ← star_pow, norm_star]
            exact h3
          calc ‖E_R‖ ≤ ‖A_R + ContinuousLinearMap.adjoint A_R‖ + ‖T_lim‖ := norm_sub_le _ _
            _ ≤ ‖A_R‖ + ‖ContinuousLinearMap.adjoint A_R‖ +
                  (‖twistedLaplacian μ ^ α‖ +
                    ‖ContinuousLinearMap.adjoint (twistedLaplacian μ) ^ α‖) :=
                add_le_add (norm_add_le _ _) (norm_add_le _ _)
            _ ≤ 4 * M₀ := by linarith
        have hϕ_norm : ‖ϕ‖ ≤ Real.sqrt C₂ := by
          have hgs := hg_R_le_C₂ s ⟨hs.1.le, hs.2.le⟩
          rw [← Real.sqrt_sq (norm_nonneg ϕ)]
          exact Real.sqrt_le_sqrt hgs
        have herr_bound : -(⟪ϕ, E_R ϕ⟫_ℂ).re ≤ ε_seq R := by
          calc -(⟪ϕ, E_R ϕ⟫_ℂ).re
              ≤ ‖⟪ϕ, E_R ϕ⟫_ℂ‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
            _ = ‖⟪Q_R ϕ, E_R ϕ⟫_ℂ‖ := by rw [hinner_E]
            _ ≤ ‖Q_R ϕ‖ * ‖E_R ϕ‖ := norm_inner_le_norm _ _
            _ ≤ (Real.sqrt (C₁ * S₀) * Real.exp (-((R - α : ℕ) : ℝ) / 4)) *
                  ((4 * M₀) * Real.sqrt C₂) := by
                refine mul_le_mul (hQ_norm s ⟨hs.1.le, hs.2.le⟩) ?_ (norm_nonneg _)
                  (by positivity)
                exact (ContinuousLinearMap.le_opNorm E_R ϕ).trans
                  (mul_le_mul hnorm_ER hϕ_norm (norm_nonneg ϕ) (by positivity))
            _ = ε_seq R := by dsimp only [ε_seq, C_err]; ring
        have hparseval := neg_re_inner_twistedLaplacian_pow_add_adjoint_le hB ϕ
        have hsplit : (A_R + ContinuousLinearMap.adjoint A_R) ϕ = T_lim ϕ + E_R ϕ := by
          dsimp only [E_R]; rw [sub_apply]; abel
        rw [hsplit, inner_add_right, Complex.add_re, neg_add]
        linarith
      choose g_R' hg_R' using fun s : Set.Ioo 0 β ↦ hdiff_R s.1 s.2
      let g_R'_ext : ℝ → ℝ := fun s ↦ if hs : s ∈ Set.Ioo 0 β then g_R' ⟨s, hs⟩ else 0
      have hgron := gronwall_linear_inhomog (g := g_R) (g' := g_R'_ext) (B := B) (ε := ε_seq R)
        hB_nn (by positivity) hβ.le hcont_g
        (fun s hs ↦ by
          dsimp only [g_R'_ext]
          rw [dite_eq_left hs]
          exact (hg_R' ⟨s, hs⟩).1)
        (fun s hs ↦ by
          dsimp only [g_R'_ext]
          rw [dite_eq_left hs]
          exact (hg_R' ⟨s, hs⟩).2)
      have hg0 : g_R 0 = Real.exp (μ * (q : ℝ)) := by
        dsimp only [g_R]
        rw [thermalSemigroup_zero, ContinuousLinearMap.id_apply,
          norm_sq_clampedExpWeight_half_lpKet hqR μ]
      have hgβ : Real.exp (μ * (p : ℝ)) *
          ‖⟪lpKet ℤ p, thermalSemigroup H hH β (lpKet ℤ q)⟫_ℂ‖ ^ 2 ≤ g_R β :=
        exp_mul_norm_sq_inner_lpKet_le_clampedExpWeight hpR μ
          (thermalSemigroup H hH β (lpKet ℤ q))
      rw [hg0] at hgron
      calc Real.exp (-B * β) * Real.exp (μ * (p : ℝ)) *
              ‖⟪lpKet ℤ p, thermalSemigroup H hH β (lpKet ℤ q)⟫_ℂ‖ ^ 2
          = Real.exp (-B * β) *
              (Real.exp (μ * (p : ℝ)) *
                ‖⟪lpKet ℤ p, thermalSemigroup H hH β (lpKet ℤ q)⟫_ℂ‖ ^ 2) := mul_assoc _ _ _
        _ ≤ Real.exp (-B * β) * g_R β := mul_le_mul_of_nonneg_left hgβ (Real.exp_nonneg _)
        _ ≤ Real.exp (μ * (q : ℝ)) + ε_seq R * β := hgron
    have hlim_le :
        Real.exp (-B * β) * Real.exp (μ * (p : ℝ)) *
            ‖⟪lpKet ℤ p, thermalSemigroup H hH β (lpKet ℤ q)⟫_ℂ‖ ^ 2 ≤
          Real.exp (μ * (q : ℝ)) := by
      set L := Real.exp (-B * β) * Real.exp (μ * (p : ℝ)) *
        ‖⟪lpKet ℤ p, thermalSemigroup H hH β (lpKet ℤ q)⟫_ℂ‖ ^ 2
      set U := Real.exp (μ * (q : ℝ))
      by_contra! hlt
      set δ : ℝ := L - U
      have hδ : 0 < δ := sub_pos.mpr hlt
      let K : ℝ := C_err * β
      have hK_nn : 0 ≤ K := mul_nonneg hC_err_nn hβ.le
      let R₀ : ℕ := max α (max p.natAbs q.natAbs)
      let k : ℕ := Nat.ceil (4 * K / δ) + 1
      let R : ℕ := R₀ + k
      have hR_ge : R₀ ≤ R := Nat.le_add_right R₀ k
      have hk_le : k ≤ R - α := by
        have hα0 : α ≤ R₀ := le_max_left _ _
        omega
      have hexp_le : Real.exp (-((R - α : ℕ) : ℝ) / 4) ≤ 4 / ((k : ℝ) + 4) := by
        have hk_cast : (k : ℝ) ≤ ((R - α : ℕ) : ℝ) := Nat.cast_le.mpr hk_le
        have h1 : Real.exp (-((R - α : ℕ) : ℝ) / 4) ≤ Real.exp (-(k : ℝ) / 4) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : ((k : ℝ) + 4) / 4 ≤ Real.exp ((k : ℝ) / 4) := by
          have := Real.add_one_le_exp ((k : ℝ) / 4)
          linarith
        have h3 : Real.exp (-(k : ℝ) / 4) * (((k : ℝ) + 4) / 4) ≤ 1 := by
          calc Real.exp (-(k : ℝ) / 4) * (((k : ℝ) + 4) / 4)
              ≤ Real.exp (-(k : ℝ) / 4) * Real.exp ((k : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
            _ = 1 := by
                rw [← Real.exp_add, show -(k : ℝ) / 4 + (k : ℝ) / 4 = 0 by ring, Real.exp_zero]
        have h4 : Real.exp (-((R - α : ℕ) : ℝ) / 4) * (((k : ℝ) + 4) / 4) ≤ 1 :=
          (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h3
        rw [le_div_iff₀ (by positivity)]
        linarith
      have herr_lt : ε_seq R * β < δ := by
        have hceil : 4 * K / δ < (k : ℝ) := by
          dsimp only [k]
          push_cast
          linarith [Nat.le_ceil (4 * K / δ)]
        have h4K : 4 * K < δ * ((k : ℝ) + 4) := by
          have := (div_lt_iff₀ hδ).mp hceil
          nlinarith
        calc ε_seq R * β
            = K * Real.exp (-((R - α : ℕ) : ℝ) / 4) := by dsimp only [ε_seq, K]; ring
          _ ≤ K * (4 / ((k : ℝ) + 4)) := mul_le_mul_of_nonneg_left hexp_le hK_nn
          _ = 4 * K / ((k : ℝ) + 4) := by ring
          _ < δ := (div_lt_iff₀ (by positivity)).mpr h4K
      have hRb := hR_bound R hR_ge
      linarith
    calc ‖⟪lpKet ℤ p, thermalSemigroup H hH β (lpKet ℤ q)⟫_ℂ‖ ^ 2
        = Real.exp (B * β - μ * (p : ℝ)) *
            (Real.exp (-B * β) * Real.exp (μ * (p : ℝ)) *
              ‖⟪lpKet ℤ p, thermalSemigroup H hH β (lpKet ℤ q)⟫_ℂ‖ ^ 2) := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
            show B * β - μ * (p : ℝ) + -B * β + μ * (p : ℝ) = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ Real.exp (B * β - μ * (p : ℝ)) * Real.exp (μ * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hlim_le (Real.exp_nonneg _)
      _ = Real.exp (B * β - μ * ((p : ℝ) - (q : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
  exact thermalSemigroup_matrixElement_sq_abs_of_ordered hH hmain n m

end MasterDecay

end Papers.arxiv_2310_02856
end
