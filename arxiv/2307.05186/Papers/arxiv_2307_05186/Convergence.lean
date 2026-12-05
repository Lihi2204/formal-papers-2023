module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, Filippo
   Zanetti, "A regularized Interior Point Method for sparse Optimal Transport on Graphs",
   arXiv:2307.05186, https://arxiv.org/abs/2307.05186v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05186.Basic

/-!
# Well-Definedness and Convergence of the Proximal-Stabilized Interior Point Method

Formalization of well-definedness and global convergence for the inner PS-IPM algorithm from
Section 3 of `arXiv:2307.05186v1`:

1. **Five step test functions and lower bounds**: `nbhdLowerFn`, `nbhdUpperFn`, `armijoFn`,
   `dualInfeasFn`, `primalInfeasFn`, with `_def` unfoldings and lower bounds (`nbhdLowerFn_ge`,
   `nbhdUpperFn_ge`, `armijoFn_eq`, `dualInfeasFn_ge`, `primalInfeasFn_ge`).
2. **Admissibility, boundary non-stopping, and uniform step criterion**: `IsStepAdmissible`,
   `NotBoundaryPPMSolution`, `uniformBoundStep` (`_pos`, `_le_one`),
   `step_preserves_nbhd_of_bound`, and single-step well-definedness `ipm_well_defined`.
3. **Iterate sequences and RHS bounds**: `IsIPMIterateSeq` (`.mem_nbhd`, `.dotProduct_step_le`,
   `.dotProduct_antitone`, `.dotProduct_le_init`) and `uniform_boundedness_rhs`.
4. **Global convergence via SPD Schur quadratic form**: uniform Newton-direction boundedness
   (`uniform_boundedness_newton_direction`, Claim 1) proved directly from
   `H = ρ • 1 + ipmScalingInvDiag x s + δ⁻¹ • (Aᵀ * A)`, establishing
   `ipm_convergence_dotProduct`, `ipm_convergence_compMeasure`,
   `ipm_convergence_vecNorm_primalResidual`, `ipm_convergence_primalResidual`,
   `ipm_convergence_vecNorm_dualResidual`, and `ipm_convergence_dualResidual`.
5. **Concrete `K₂` witness**: `exists_k2_ipm_well_defined_witness`.

## Main declarations

- `Papers.arxiv_2307_05186.nbhdLowerFn`, `Papers.arxiv_2307_05186.nbhdUpperFn`,
  `Papers.arxiv_2307_05186.armijoFn`, `Papers.arxiv_2307_05186.dualInfeasFn`,
  `Papers.arxiv_2307_05186.primalInfeasFn`,
  `Papers.arxiv_2307_05186.nbhdLowerFn_ge`,
  `Papers.arxiv_2307_05186.nbhdUpperFn_ge`,
  `Papers.arxiv_2307_05186.armijoFn_eq`,
  `Papers.arxiv_2307_05186.dualInfeasFn_ge`,
  `Papers.arxiv_2307_05186.primalInfeasFn_ge`.
- `Papers.arxiv_2307_05186.IsStepAdmissible`,
  `Papers.arxiv_2307_05186.NotBoundaryPPMSolution`,
  `Papers.arxiv_2307_05186.uniformBoundStep`,
  `Papers.arxiv_2307_05186.uniformBoundStep_pos`,
  `Papers.arxiv_2307_05186.uniformBoundStep_le_one`,
  `Papers.arxiv_2307_05186.step_preserves_nbhd_of_bound`,
  `Papers.arxiv_2307_05186.ipm_well_defined`.
- `Papers.arxiv_2307_05186.IsIPMIterateSeq`,
  `Papers.arxiv_2307_05186.IsIPMIterateSeq.mem_nbhd`,
  `Papers.arxiv_2307_05186.IsIPMIterateSeq.dotProduct_step_le`,
  `Papers.arxiv_2307_05186.IsIPMIterateSeq.dotProduct_antitone`,
  `Papers.arxiv_2307_05186.IsIPMIterateSeq.dotProduct_le_init`,
  `Papers.arxiv_2307_05186.uniform_boundedness_rhs`,
  `Papers.arxiv_2307_05186.uniform_boundedness_newton_direction`.
- `Papers.arxiv_2307_05186.ipm_convergence_dotProduct`,
  `Papers.arxiv_2307_05186.ipm_convergence_compMeasure`,
  `Papers.arxiv_2307_05186.ipm_convergence_vecNorm_primalResidual`,
  `Papers.arxiv_2307_05186.ipm_convergence_primalResidual`,
  `Papers.arxiv_2307_05186.ipm_convergence_vecNorm_dualResidual`,
  `Papers.arxiv_2307_05186.ipm_convergence_dualResidual`,
  `Papers.arxiv_2307_05186.ipm_convergence_solution`,
  `Papers.arxiv_2307_05186.exists_k2_ipm_well_defined_witness`.

## Source correspondence

Corresponds to `arXiv:2307.05186v1`, Section 3 (lines 433–708):
- Algorithm 2:
  `IsStepAdmissible`, `NotBoundaryPPMSolution`, `IsIPMIterateSeq`.
- Theorem 1 (, –):
  `nbhdLowerFn`, `nbhdUpperFn`, `armijoFn`, `dualInfeasFn`, `primalInfeasFn`, `nbhdLowerFn_ge`,
  `nbhdUpperFn_ge`, `armijoFn_eq`, `dualInfeasFn_ge`, `primalInfeasFn_ge`,
  `step_preserves_nbhd_of_bound`, `ipm_well_defined`.
- Corollary 1: `uniform_boundedness_rhs`.
- Theorem 2: `uniform_boundedness_newton_direction`, `uniformBoundStep`,
  `ipm_convergence_*`, `ipm_convergence_solution`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2307_05186

open Optimization.InteriorPoint ProbabilityTheory

/-! ### 1. Five Step Test Functions and Lower Bounds -/

section StepTestFunctions

variable {m n : Type*}

/-- Complementarity lower-bound test function `f_i(α)` measuring the central-path lower margin. -/
noncomputable def nbhdLowerFn [Fintype n] (γUnder : ℝ) (x s dx ds : n → ℝ) (i : n)
    (α : ℝ) : ℝ :=
  (x i + α * dx i) * (s i + α * ds i) - γUnder * compMeasure (x + α • dx) (s + α • ds)

/-- Definitional unfolding of `nbhdLowerFn`. -/
theorem nbhdLowerFn_def [Fintype n] (γUnder : ℝ) (x s dx ds : n → ℝ) (i : n) (α : ℝ) :
    nbhdLowerFn γUnder x s dx ds i α =
      (x i + α * dx i) * (s i + α * ds i) - γUnder * compMeasure (x + α • dx) (s + α • ds) :=
  rfl

/-- Complementarity upper-bound test function `\bar{f}_i(α)` measuring the central-path upper
margin. -/
noncomputable def nbhdUpperFn [Fintype n] (γBar : ℝ) (x s dx ds : n → ℝ) (i : n) (α : ℝ) : ℝ :=
  γBar * compMeasure (x + α • dx) (s + α • ds) - (x i + α * dx i) * (s i + α * ds i)

/-- Definitional unfolding of `nbhdUpperFn`. -/
theorem nbhdUpperFn_def [Fintype n] (γBar : ℝ) (x s dx ds : n → ℝ) (i : n) (α : ℝ) :
    nbhdUpperFn γBar x s dx ds i α =
      γBar * compMeasure (x + α • dx) (s + α • ds) - (x i + α * dx i) * (s i + α * ds i) :=
  rfl

/-- Armijo-type complementarity decrease test function `h(α)`. -/
def armijoFn [Fintype n] (σBar : ℝ) (x s dx ds : n → ℝ) (α : ℝ) : ℝ :=
  (1 - (1 - σBar) * α) * (x ⬝ᵥ s) - (x + α • dx) ⬝ᵥ (s + α • ds)

/-- Definitional unfolding of `armijoFn`. -/
theorem armijoFn_def [Fintype n] (σBar : ℝ) (x s dx ds : n → ℝ) (α : ℝ) :
    armijoFn σBar x s dx ds α =
      (1 - (1 - σBar) * α) * (x ⬝ᵥ s) - (x + α • dx) ⬝ᵥ (s + α • ds) := rfl

/-- Dual residual neighbourhood test function `g_d(α)`. -/
noncomputable def dualInfeasFn [Fintype m] [Fintype n] (A : Matrix m n ℝ) (c : n → ℝ) (ρ : ℝ)
    (xk : n → ℝ) (γD : ℝ) (x : n → ℝ) (y : m → ℝ) (s dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ)
    (α : ℝ) : ℝ :=
  (x + α • dx) ⬝ᵥ (s + α • ds) -
    γD * vecNorm (ppmDualResidual A c ρ xk (x + α • dx) (y + α • dy) (s + α • ds))

/-- Definitional unfolding of `dualInfeasFn`. -/
theorem dualInfeasFn_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (c : n → ℝ) (ρ : ℝ)
    (xk : n → ℝ) (γD : ℝ) (x : n → ℝ) (y : m → ℝ) (s dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ)
    (α : ℝ) :
    dualInfeasFn A c ρ xk γD x y s dx dy ds α = (x + α • dx) ⬝ᵥ (s + α • ds) -
      γD * vecNorm (ppmDualResidual A c ρ xk (x + α • dx) (y + α • dy) (s + α • ds)) := rfl

/-- Primal residual neighbourhood test function `g_p(α)`. -/
noncomputable def primalInfeasFn [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (δ : ℝ)
    (yk : m → ℝ) (γP : ℝ) (x : n → ℝ) (y : m → ℝ) (s dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ)
    (α : ℝ) : ℝ :=
  (x + α • dx) ⬝ᵥ (s + α • ds) -
    γP * vecNorm (ppmPrimalResidual A b δ yk (x + α • dx) (y + α • dy))

/-- Definitional unfolding of `primalInfeasFn`. -/
theorem primalInfeasFn_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (δ : ℝ)
    (yk : m → ℝ) (γP : ℝ) (x : n → ℝ) (y : m → ℝ) (s dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ)
    (α : ℝ) :
    primalInfeasFn A b δ yk γP x y s dx dy ds α = (x + α • dx) ⬝ᵥ (s + α • ds) -
      γP * vecNorm (ppmPrimalResidual A b δ yk (x + α • dx) (y + α • dy)) := rfl

section StepTestBounds

variable [Fintype m] [Fintype n] [Nonempty n]
  {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
  {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}

private theorem compMeasure_step_eq
    (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) (α : ℝ) :
    compMeasure (x + α • dx) (s + α • ds) =
      (1 + α * (σ - 1)) * compMeasure x s + α ^ 2 * compMeasure dx ds := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [compMeasure_eq_div, compMeasure_eq_div, compMeasure_eq_div, dotProduct_step_quad hstep α]
  field_simp

/-- Exact quadratic identity for `armijoFn` along an inexact Newton step. -/
theorem armijoFn_eq (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds)
    (σBar α : ℝ) :
    armijoFn σBar x s dx ds α = α * (σBar - σ) * (x ⬝ᵥ s) - α ^ 2 * (dx ⬝ᵥ ds) := by
  rw [armijoFn_def, dotProduct_step_quad hstep α]; ring

section NbhdTestBounds

variable {γBar γUnder γP γD : ℝ}

/-- Lower bound on `nbhdLowerFn` along an inexact Newton step from `InInfeasibleNbhd` for `α ≤ 1`.
-/
theorem nbhdLowerFn_ge (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s)
    (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) {α : ℝ} (hα1 : α ≤ 1)
    (i : n) : α ^ 2 * (dx i * ds i - γUnder * compMeasure dx ds) +
      α * σ * (1 - γUnder) * compMeasure x s ≤ nbhdLowerFn γUnder x s dx ds i α := by
  have hid : nbhdLowerFn γUnder x s dx ds i α =
      (1 - α) * (x i * s i - γUnder * compMeasure x s) + α ^ 2 * (dx i * ds i - γUnder *
        compMeasure dx ds) + α * σ * (1 - γUnder) * compMeasure x s := by
    rw [nbhdLowerFn_def, coord_step_quad hstep α i, compMeasure_step_eq hstep α]; ring
  linarith [mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr (hnbhd.comp_lower i))]

/-- Lower bound on `nbhdUpperFn` along an inexact Newton step from `InInfeasibleNbhd` for `α ≤ 1`.
-/
theorem nbhdUpperFn_ge (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s)
    (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) {α : ℝ} (hα1 : α ≤ 1)
    (i : n) : α ^ 2 * (γBar * compMeasure dx ds - dx i * ds i) +
      α * σ * (γBar - 1) * compMeasure x s ≤ nbhdUpperFn γBar x s dx ds i α := by
  have hid : nbhdUpperFn γBar x s dx ds i α =
      (1 - α) * (γBar * compMeasure x s - x i * s i) + α ^ 2 * (γBar * compMeasure dx ds -
        dx i * ds i) + α * σ * (γBar - 1) * compMeasure x s := by
    rw [nbhdUpperFn_def, coord_step_quad hstep α i, compMeasure_step_eq hstep α]; ring
  linarith [mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr (hnbhd.comp_upper i))]

/-- Lower bound on `dualInfeasFn` along an inexact Newton step from `InInfeasibleNbhd` for
`α ≤ 1`. -/
theorem dualInfeasFn_ge (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s)
    (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) {α : ℝ} (hα1 : α ≤ 1) :
    α * σ * (x ⬝ᵥ s) + α ^ 2 * (dx ⬝ᵥ ds) ≤ dualInfeasFn A c ρ xk γD x y s dx dy ds α := by
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hnorm : vecNorm (ppmDualResidual A c ρ xk (x + α • dx) (y + α • dy) (s + α • ds)) =
      (1 - α) * vecNorm (ppmDualResidual A c ρ xk x y s) := by
    rw [ppmDualResidual_step hstep α, vecNorm_smul, abs_of_nonneg h1mα]
  have hid : dualInfeasFn A c ρ xk γD x y s dx dy ds α = (1 - α) * (x ⬝ᵥ s - γD *
      vecNorm (ppmDualResidual A c ρ xk x y s)) + α * σ * (x ⬝ᵥ s) + α ^ 2 * (dx ⬝ᵥ ds) := by
    rw [dualInfeasFn_def, dotProduct_step_quad hstep α, hnorm]; ring
  linarith [mul_nonneg h1mα (sub_nonneg.mpr hnbhd.dual_bound)]

/-- Lower bound on `primalInfeasFn` along an inexact Newton step from `InInfeasibleNbhd` for
`0 ≤ α ≤ 1` and `vecNorm ζ ≤ cInexact * (x ⬝ᵥ s)`. -/
theorem primalInfeasFn_ge (hγP : 0 ≤ γP)
    (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s)
    (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) {cInexact : ℝ}
    (hζ : vecNorm ζ ≤ cInexact * (x ⬝ᵥ s)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α * (σ - γP * cInexact) * (x ⬝ᵥ s) + α ^ 2 * (dx ⬝ᵥ ds) ≤
      primalInfeasFn A b δ yk γP x y s dx dy ds α := by
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hnorm_le : vecNorm (ppmPrimalResidual A b δ yk (x + α • dx) (y + α • dy)) ≤
      (1 - α) * vecNorm (ppmPrimalResidual A b δ yk x y) + α * (cInexact * (x ⬝ᵥ s)) := by
    rw [ppmPrimalResidual_step hstep α]
    have htri := vecNorm_add_le ((1 - α) • ppmPrimalResidual A b δ yk x y) (α • ζ)
    rw [vecNorm_smul, vecNorm_smul, abs_of_nonneg h1mα, abs_of_nonneg hα0] at htri
    exact htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hζ hα0))
  have hge1 : (x + α • dx) ⬝ᵥ (s + α • ds) - γP * ((1 - α) *
      vecNorm (ppmPrimalResidual A b δ yk x y) + α * (cInexact * (x ⬝ᵥ s))) ≤
      primalInfeasFn A b δ yk γP x y s dx dy ds α := by
    rw [primalInfeasFn_def]; linarith [mul_le_mul_of_nonneg_left hnorm_le hγP]
  have hid : (x + α • dx) ⬝ᵥ (s + α • ds) - γP * ((1 - α) *
      vecNorm (ppmPrimalResidual A b δ yk x y) + α * (cInexact * (x ⬝ᵥ s))) =
      (1 - α) * (x ⬝ᵥ s - γP * vecNorm (ppmPrimalResidual A b δ yk x y)) +
        α * (σ - γP * cInexact) * (x ⬝ᵥ s) + α ^ 2 * (dx ⬝ᵥ ds) := by
    rw [dotProduct_step_quad hstep α]; ring
  linarith [mul_nonneg h1mα (sub_nonneg.mpr hnbhd.primal_bound)]

end NbhdTestBounds

end StepTestBounds

end StepTestFunctions

/-! ### 2. Admissibility, Boundary Non-Stopping, and Uniform Step Criterion -/

section Admissibility

variable {m n : Type*}

/-- Single-step admissibility: `(x + α • dx, y + α • dy, s + α • ds)` lies in `InInfeasibleNbhd`
and satisfies `(x + α • dx) ⬝ᵥ (s + α • ds) ≤ (1 - (1 - σBar) * α) * (x ⬝ᵥ s)`. -/
def IsStepAdmissible [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ρ δ : ℝ) (xk : n → ℝ) (yk : m → ℝ) (γBar γUnder γP γD σBar : ℝ)
    (x : n → ℝ) (y : m → ℝ) (s dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ) (α : ℝ) : Prop :=
  InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD (x + α • dx) (y + α • dy) (s + α • ds) ∧
    (x + α • dx) ⬝ᵥ (s + α • ds) ≤ (1 - (1 - σBar) * α) * (x ⬝ᵥ s)

/-- Definitional unfolding of `IsStepAdmissible`. -/
theorem isStepAdmissible_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ρ δ : ℝ) (xk : n → ℝ) (yk : m → ℝ) (γBar γUnder γP γD σBar : ℝ)
    (x : n → ℝ) (y : m → ℝ) (s dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ) (α : ℝ) :
    IsStepAdmissible A b c ρ δ xk yk γBar γUnder γP γD σBar x y s dx dy ds α =
      (InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD (x + α • dx) (y + α • dy)
          (s + α • ds) ∧ (x + α • dx) ⬝ᵥ (s + α • ds) ≤ (1 - (1 - σBar) * α) * (x ⬝ᵥ s)) :=
  rfl

/-- Characterization of `IsStepAdmissible`. -/
@[simp, grind =] theorem isStepAdmissible_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σBar : ℝ} {x : n → ℝ} {y : m → ℝ} {s dx : n → ℝ} {dy : m → ℝ}
    {ds : n → ℝ} {α : ℝ} :
    IsStepAdmissible A b c ρ δ xk yk γBar γUnder γP γD σBar x y s dx dy ds α ↔
      InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD (x + α • dx) (y + α • dy)
          (s + α • ds) ∧ (x + α • dx) ⬝ᵥ (s + α • ds) ≤ (1 - (1 - σBar) * α) * (x ⬝ᵥ s) :=
  Iff.rfl

/-- An admissible step keeps the stepped iterate in `InInfeasibleNbhd`. -/
theorem IsStepAdmissible.nbhd [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ} {γBar γUnder γP γD σBar : ℝ}
    {x : n → ℝ} {y : m → ℝ} {s dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} {α : ℝ}
    (h : IsStepAdmissible A b c ρ δ xk yk γBar γUnder γP γD σBar x y s dx dy ds α) :
    InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD (x + α • dx) (y + α • dy) (s + α • ds) :=
  h.1

/-- An admissible step achieves the Armijo-type complementarity decrease. -/
theorem IsStepAdmissible.dotProduct_le [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ} {γBar γUnder γP γD σBar : ℝ}
    {x : n → ℝ} {y : m → ℝ} {s dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} {α : ℝ}
    (h : IsStepAdmissible A b c ρ δ xk yk γBar γUnder γP γD σBar x y s dx dy ds α) :
    (x + α • dx) ⬝ᵥ (s + α • ds) ≤ (1 - (1 - σBar) * α) * (x ⬝ᵥ s) := h.2

/-- Orthant-boundary non-stopping condition: at any `αStar > 0` where `x + αStar • dx ≥ 0` and
`s + αStar • ds ≥ 0` with a zero coordinate, the boundary triple is not a PPM solution. -/
def NotBoundaryPPMSolution [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ρ δ : ℝ) (xk : n → ℝ) (yk : m → ℝ) (x : n → ℝ) (y : m → ℝ) (s dx : n → ℝ) (dy : m → ℝ)
    (ds : n → ℝ) : Prop :=
  ∀ αStar : ℝ, 0 < αStar → (∀ i, 0 ≤ x i + αStar * dx i) → (∀ i, 0 ≤ s i + αStar * ds i) →
    (∃ i, x i + αStar * dx i = 0 ∨ s i + αStar * ds i = 0) →
    ¬ IsPPMSolution A b c ρ δ xk yk (x + αStar • dx) (y + αStar • dy) (s + αStar • ds)

/-- Definitional unfolding of `NotBoundaryPPMSolution`. -/
theorem notBoundaryPPMSolution_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ρ δ : ℝ) (xk : n → ℝ) (yk : m → ℝ) (x : n → ℝ) (y : m → ℝ)
    (s dx : n → ℝ) (dy : m → ℝ) (ds : n → ℝ) :
    NotBoundaryPPMSolution A b c ρ δ xk yk x y s dx dy ds =
      (∀ αStar : ℝ, 0 < αStar → (∀ i, 0 ≤ x i + αStar * dx i) →
        (∀ i, 0 ≤ s i + αStar * ds i) → (∃ i, x i + αStar * dx i = 0 ∨ s i + αStar * ds i = 0) →
        ¬ IsPPMSolution A b c ρ δ xk yk (x + αStar • dx) (y + αStar • dy) (s + αStar • ds)) :=
  rfl

/-- Characterization of `NotBoundaryPPMSolution`. -/
@[simp, grind =] theorem notBoundaryPPMSolution_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ} {x : n → ℝ} {y : m → ℝ}
    {s dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} :
    NotBoundaryPPMSolution A b c ρ δ xk yk x y s dx dy ds ↔
      ∀ αStar : ℝ, 0 < αStar → (∀ i, 0 ≤ x i + αStar * dx i) →
        (∀ i, 0 ≤ s i + αStar * ds i) → (∃ i, x i + αStar * dx i = 0 ∨ s i + αStar * ds i = 0) →
        ¬ IsPPMSolution A b c ρ δ xk yk (x + αStar • dx) (y + αStar • dy) (s + αStar • ds) :=
  Iff.rfl

/-- Uniform stepsize lower bound from quadratic bound `C`, complementarity lower bound `εLow`,
dimension `nReal`, and PS-IPM parameters. -/
noncomputable def uniformBoundStep (C εLow nReal γBar γUnder γP σ σBar cInexact : ℝ) : ℝ :=
  min 1 (min (σ * (1 - γUnder) * (εLow / nReal) / C)
    (min (σ * (γBar - 1) * (εLow / nReal) / C) (min ((σBar - σ) * εLow / C)
      (min (σ * εLow / C) ((σ - γP * cInexact) * εLow / C)))))

/-- Definitional unfolding of `uniformBoundStep`. -/
theorem uniformBoundStep_def (C εLow nReal γBar γUnder γP σ σBar cInexact : ℝ) :
    uniformBoundStep C εLow nReal γBar γUnder γP σ σBar cInexact =
      min 1 (min (σ * (1 - γUnder) * (εLow / nReal) / C)
        (min (σ * (γBar - 1) * (εLow / nReal) / C) (min ((σBar - σ) * εLow / C)
          (min (σ * εLow / C) ((σ - γP * cInexact) * εLow / C))))) := rfl

/-- `uniformBoundStep` is strictly positive whenever `0 < C`, `0 < εLow`, `0 < nReal`,
`1 < γBar`, `γUnder < 1`, `0 < σ < σBar`, and `γP * cInexact < σ`. -/
theorem uniformBoundStep_pos {C εLow nReal γBar γUnder γP σ σBar cInexact : ℝ}
    (hC : 0 < C) (hε : 0 < εLow) (hn : 0 < nReal) (hγBar : 1 < γBar) (hγUnder1 : γUnder < 1)
    (hσ : 0 < σ) (hσσBar : σ < σBar) (hinex : γP * cInexact < σ) :
    0 < uniformBoundStep C εLow nReal γBar γUnder γP σ σBar cInexact := by
  rw [uniformBoundStep_def]; have hεn : 0 < εLow / nReal := div_pos hε hn
  refine lt_min zero_lt_one (lt_min (div_pos (mul_pos (mul_pos hσ (by linarith)) hεn) hC)
    (lt_min (div_pos (mul_pos (mul_pos hσ (by linarith)) hεn) hC) (lt_min (div_pos (mul_pos
      (by linarith) hε) hC) (lt_min (div_pos (mul_pos hσ hε) hC)
      (div_pos (mul_pos (by linarith) hε) hC)))))

/-- `uniformBoundStep` is at most `1`. -/
theorem uniformBoundStep_le_one (C εLow nReal γBar γUnder γP σ σBar cInexact : ℝ) :
    uniformBoundStep C εLow nReal γBar γUnder γP σ σBar cInexact ≤ 1 :=
  min_le_left _ _

private theorem coord_nonneg_of_le_neg_div {a d t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hle : d < 0 → t ≤ -a / d) : 0 ≤ a + t * d := by
  by_cases hd : d < 0
  · have hmul : t * (-d) ≤ (-a / d) * (-d) :=
      mul_le_mul_of_nonneg_right (hle hd) (neg_pos.mpr hd).le
    have hsimp : (-a / d) * (-d) = a := by field_simp [hd.ne]
    linarith
  · exact add_nonneg ha.le (mul_nonneg ht (le_of_not_gt hd))

private theorem coord_pos_of_lt_neg_div {a d t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hlt : d < 0 → t < -a / d) : 0 < a + t * d := by
  by_cases hd : d < 0
  · have hmul : t * (-d) < (-a / d) * (-d) := mul_lt_mul_of_pos_right (hlt hd) (neg_pos.mpr hd)
    have hsimp : (-a / d) * (-d) = a := by field_simp [hd.ne]
    linarith
  · linarith [mul_nonneg ht (le_of_not_gt hd)]

private theorem quad_linear_nonneg (r : ℝ) {a C q r' : ℝ} (ha0 : 0 ≤ a) (hC : 0 < C)
    (haC : a ≤ r / C) (hq : -C ≤ q) (hrr : r ≤ r') : 0 ≤ a ^ 2 * q + a * r' := by
  have h1 : a * C ≤ r := (le_div_iff₀ hC).mp haC
  have h2 : a ^ 2 * (-C) ≤ a ^ 2 * q := mul_le_mul_of_nonneg_left hq (sq_nonneg a)
  have h3 : 0 ≤ a * (r' - a * C) := mul_nonneg ha0 (by linarith)
  nlinarith

private theorem boundary_avoidance_of_testFns [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σBar : ℝ} {x : n → ℝ} {y : m → ℝ} {s dx : n → ℝ} {dy : m → ℝ}
    {ds : n → ℝ} {αHat : ℝ} (hγUnder : 0 < γUnder) (hγP : 0 < γP) (hγD : 0 < γD)
    (hx_pos : ∀ i, 0 < x i) (hs_pos : ∀ i, 0 < s i)
    (hnot : NotBoundaryPPMSolution A b c ρ δ xk yk x y s dx dy ds)
    (hf : ∀ α, 0 ≤ α → α ≤ αHat → ∀ i, 0 ≤ nbhdLowerFn γUnder x s dx ds i α)
    (hfBar : ∀ α, 0 ≤ α → α ≤ αHat → ∀ i, 0 ≤ nbhdUpperFn γBar x s dx ds i α)
    (hh : ∀ α, 0 ≤ α → α ≤ αHat → 0 ≤ armijoFn σBar x s dx ds α)
    (hgd : ∀ α, 0 ≤ α → α ≤ αHat → 0 ≤ dualInfeasFn A c ρ xk γD x y s dx dy ds α)
    (hgp : ∀ α, 0 ≤ α → α ≤ αHat → 0 ≤ primalInfeasFn A b δ yk γP x y s dx dy ds α) :
    (∀ i, dx i < 0 → αHat < -x i / dx i) ∧ (∀ i, ds i < 0 → αHat < -s i / ds i) ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ αHat →
        IsStepAdmissible A b c ρ δ xk yk γBar γUnder γP γD σBar x y s dx dy ds α := by
  classical
  have hbound : (∀ i, dx i < 0 → αHat < -x i / dx i) ∧
      (∀ i, ds i < 0 → αHat < -s i / ds i) := by
    by_contra hnot_bd
    have hex : (∃ i, dx i < 0 ∧ -x i / dx i ≤ αHat) ∨
        (∃ i, ds i < 0 ∧ -s i / ds i ≤ αHat) :=
      (not_and_or.mp hnot_bd).elim (fun h ↦ by push Not at h; exact Or.inl h)
        fun h ↦ by push Not at h; exact Or.inr h
    let Sx := (Finset.univ.filter (fun j : n ↦ dx j < 0)).image (fun j ↦ -x j / dx j)
    let Ss := (Finset.univ.filter (fun j : n ↦ ds j < 0)).image (fun j ↦ -s j / ds j)
    let S : Finset ℝ := Sx ∪ Ss
    have hmem_x : ∀ j, dx j < 0 → -x j / dx j ∈ S := fun j hj ↦ Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)
    have hmem_s : ∀ j, ds j < 0 → -s j / ds j ∈ S := fun j hj ↦ Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)
    have hS_ne : S.Nonempty := hex.elim (fun ⟨i, hi, _⟩ ↦ ⟨_, hmem_x i hi⟩)
      fun ⟨i, hi, _⟩ ↦ ⟨_, hmem_s i hi⟩
    set αStar : ℝ := S.min' hS_ne; have hαStar_mem : αStar ∈ S := Finset.min'_mem S hS_ne
    have hαStar_pos : 0 < αStar := by
      rcases Finset.mem_union.mp hαStar_mem with hm | hm <;>
        · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm
          first
          | exact hjeq ▸ div_pos_of_neg_of_neg (neg_lt_zero.mpr (hx_pos j))
              (Finset.mem_filter.mp hj).2
          | exact hjeq ▸ div_pos_of_neg_of_neg (neg_lt_zero.mpr (hs_pos j))
              (Finset.mem_filter.mp hj).2
    have hαStar_le : αStar ≤ αHat := hex.elim (fun ⟨i, hdi, hi⟩ ↦ (Finset.min'_le S _
      (hmem_x i hdi)).trans hi) fun ⟨i, hdi, hi⟩ ↦ (Finset.min'_le S _ (hmem_s i hdi)).trans hi
    have hx_nn : ∀ j, 0 ≤ x j + αStar * dx j := fun j ↦ coord_nonneg_of_le_neg_div
      (hx_pos j) hαStar_pos.le fun hj ↦ Finset.min'_le S _ (hmem_x j hj)
    have hs_nn : ∀ j, 0 ≤ s j + αStar * ds j := fun j ↦ coord_nonneg_of_le_neg_div
      (hs_pos j) hαStar_pos.le fun hj ↦ Finset.min'_le S _ (hmem_s j hj)
    have hzero_coord : ∃ l : n, x l + αStar * dx l = 0 ∨ s l + αStar * ds l = 0 := by
      rcases Finset.mem_union.mp hαStar_mem with hx_mem | hs_mem
      · obtain ⟨l, hl, hleq⟩ := Finset.mem_image.mp hx_mem
        exact ⟨l, Or.inl (by rw [← hleq]; field_simp [(Finset.mem_filter.mp hl).2.ne]; ring)⟩
      · obtain ⟨l, hl, hleq⟩ := Finset.mem_image.mp hs_mem
        exact ⟨l, Or.inr (by rw [← hleq]; field_simp [(Finset.mem_filter.mp hl).2.ne]; ring)⟩
    obtain ⟨l, hl⟩ := hzero_coord
    have hprod_zero : (x l + αStar * dx l) * (s l + αStar * ds l) = 0 :=
      hl.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    have hdot_nn : 0 ≤ (x + αStar • dx) ⬝ᵥ (s + αStar • ds) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx_nn j) (hs_nn j)
    have hfl := hf αStar hαStar_pos.le hαStar_le l
    rw [nbhdLowerFn_def, hprod_zero, compMeasure_eq_div] at hfl
    have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hdiv_le : (x + αStar • dx) ⬝ᵥ (s + αStar • ds) / (Fintype.card n : ℝ) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hγUnder
    rw [div_le_iff₀ hn_pos, zero_mul] at hdiv_le
    have hdot_eq : (x + αStar • dx) ⬝ᵥ (s + αStar • ds) = 0 := le_antisymm hdiv_le hdot_nn
    have hgdl := hgd αStar hαStar_pos.le hαStar_le; rw [dualInfeasFn_def, hdot_eq] at hgdl
    have hrd_zero : ppmDualResidual A c ρ xk (x + αStar • dx) (y + αStar • dy)
        (s + αStar • ds) = 0 := by
      rw [← vecNorm_eq_zero_iff]
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hγD) (vecNorm_nonneg _)
    have hgpl := hgp αStar hαStar_pos.le hαStar_le; rw [primalInfeasFn_def, hdot_eq] at hgpl
    have hrp_zero : ppmPrimalResidual A b δ yk (x + αStar • dx) (y + αStar • dy) = 0 := by
      rw [← vecNorm_eq_zero_iff]
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hγP) (vecNorm_nonneg _)
    exact hnot αStar hαStar_pos hx_nn hs_nn ⟨l, hl⟩
      (isPPMSolution_iff.mpr ⟨hrp_zero, hrd_zero, hdot_eq, hx_nn, hs_nn⟩)
  refine ⟨hbound.1, hbound.2, fun α hα0 hα ↦ ?_⟩
  rw [isStepAdmissible_iff, inInfeasibleNbhd_iff]
  refine ⟨⟨fun i ↦ coord_pos_of_lt_neg_div (hx_pos i) hα0 fun hdx ↦ lt_of_le_of_lt hα
    (hbound.1 i hdx), fun i ↦ coord_pos_of_lt_neg_div (hs_pos i) hα0 fun hds ↦ lt_of_le_of_lt hα
    (hbound.2 i hds), fun i ↦ ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · have h := hf α hα0 hα i; rw [nbhdLowerFn_def] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢; linarith
  · have h := hfBar α hα0 hα i; rw [nbhdUpperFn_def] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢; linarith
  · have h := hgp α hα0 hα; rw [primalInfeasFn_def] at h; linarith
  · have h := hgd α hα0 hα; rw [dualInfeasFn_def] at h; linarith
  · have h := hh α hα0 hα; rw [armijoFn_def] at h; linarith

/-- Neighbourhood preservation and boundary avoidance on `[0, uniformBoundStep ...]` under any
uniform bound `C > 0` on the quadratic cross-terms and positive lower bound `εLow ≤ x ⬝ᵥ s`. -/
theorem step_preserves_nbhd_of_bound [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ σBar cInexact C εLow : ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {ζ : m → ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγUnder1 : γUnder < 1)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hσσBar : σ < σBar)
    (hinex : γP * cInexact < σ) (hC : 0 < C) (hε : 0 < εLow) (hε_le : εLow ≤ x ⬝ᵥ s)
    (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s)
    (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds)
    (hζ : vecNorm ζ ≤ cInexact * (x ⬝ᵥ s))
    (hnot : NotBoundaryPPMSolution A b c ρ δ xk yk x y s dx dy ds)
    (hq1 : ∀ i, |dx i * ds i - γUnder * compMeasure dx ds| ≤ C)
    (hq2 : ∀ i, |γBar * compMeasure dx ds - dx i * ds i| ≤ C) (hq3 : |dx ⬝ᵥ ds| ≤ C) :
    let αHat := uniformBoundStep C εLow (Fintype.card n : ℝ) γBar γUnder γP σ σBar cInexact
    0 < αHat ∧ αHat ≤ 1 ∧ (∀ i, dx i < 0 → αHat < -x i / dx i) ∧
      (∀ i, ds i < 0 → αHat < -s i / ds i) ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ αHat →
        IsStepAdmissible A b c ρ δ xk yk γBar γUnder γP γD σBar x y s dx dy ds α := by
  dsimp only; set nR := (Fintype.card n : ℝ)
  set αHat := uniformBoundStep C εLow nR γBar γUnder γP σ σBar cInexact
  have hn_pos : 0 < nR := Nat.cast_pos.mpr Fintype.card_pos
  have hαHat_pos : 0 < αHat := uniformBoundStep_pos hC hε hn_pos hγBar hγUnder1 hσ hσσBar hinex
  have hαHat_le1 : αHat ≤ 1 := uniformBoundStep_le_one _ _ _ _ _ _ _ _ _
  have hcomp_ge : εLow / nR ≤ compMeasure x s := by
    rw [compMeasure_eq_div]; exact div_le_div_of_nonneg_right hε_le hn_pos.le
  have hf_nn : ∀ α, 0 ≤ α → α ≤ αHat → ∀ i, 0 ≤ nbhdLowerFn γUnder x s dx ds i α := by
    intro α hα0 hα i
    have hq := quad_linear_nonneg (σ * (1 - γUnder) * (εLow / nR)) hα0 hC
      (hα.trans (min_le_of_right_le (min_le_left _ _))) (abs_le.mp (hq1 i)).1
      (mul_le_mul_of_nonneg_left hcomp_ge (mul_nonneg hσ.le (by linarith)))
    linarith [nbhdLowerFn_ge hnbhd hstep (hα.trans hαHat_le1) i]
  have hfBar_nn : ∀ α, 0 ≤ α → α ≤ αHat → ∀ i, 0 ≤ nbhdUpperFn γBar x s dx ds i α := by
    intro α hα0 hα i
    have hq := quad_linear_nonneg (σ * (γBar - 1) * (εLow / nR)) hα0 hC
      (hα.trans (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))))
      (abs_le.mp (hq2 i)).1 (mul_le_mul_of_nonneg_left hcomp_ge (mul_nonneg hσ.le (by linarith)))
    linarith [nbhdUpperFn_ge hnbhd hstep (hα.trans hαHat_le1) i]
  have hh_nn : ∀ α, 0 ≤ α → α ≤ αHat → 0 ≤ armijoFn σBar x s dx ds α := by
    intro α hα0 hα
    have hq := quad_linear_nonneg ((σBar - σ) * εLow) hα0 hC (hα.trans (min_le_of_right_le
      (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))))
      (neg_le_neg (abs_le.mp hq3).2) (mul_le_mul_of_nonneg_left hε_le (by linarith))
    rw [armijoFn_eq hstep σBar α]; linarith
  have hgd_nn : ∀ α, 0 ≤ α → α ≤ αHat → 0 ≤ dualInfeasFn A c ρ xk γD x y s dx dy ds α := by
    intro α hα0 hα
    have hq := quad_linear_nonneg (σ * εLow) hα0 hC (hα.trans (min_le_of_right_le
      (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))))))
      (abs_le.mp hq3).1 (mul_le_mul_of_nonneg_left hε_le hσ.le)
    linarith [dualInfeasFn_ge hnbhd hstep (hα.trans hαHat_le1)]
  have hgp_nn : ∀ α, 0 ≤ α → α ≤ αHat → 0 ≤ primalInfeasFn A b δ yk γP x y s dx dy ds α := by
    intro α hα0 hα
    have hq := quad_linear_nonneg ((σ - γP * cInexact) * εLow) hα0 hC (hα.trans
      (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
        (min_le_right _ _)))))) (abs_le.mp hq3).1 (mul_le_mul_of_nonneg_left hε_le (by linarith))
    linarith [primalInfeasFn_ge hγP.le hnbhd hstep hζ hα0 (hα.trans hαHat_le1)]
  obtain ⟨hb1, hb2, hadm⟩ := boundary_avoidance_of_testFns hγUnder hγP hγD hnbhd.x_pos hnbhd.s_pos
    hnot hf_nn hfBar_nn hh_nn hgd_nn hgp_nn
  exact ⟨hαHat_pos, hαHat_le1, hb1, hb2, hadm⟩

end Admissibility

/-! ### 3. Well-Definedness of a Single Inner IPM Step -/

section WellDefined

variable {m n : Type*}

/-- Well-definedness of a single inner PS-IPM iteration: from any iterate in `InInfeasibleNbhd`
that does not stop at an orthant-boundary PPM solution, there exists `0 < αHat ≤ 1` strictly below
every finite orthant-boundary hit such that `IsStepAdmissible` holds on `[0, αHat]`. -/
theorem ipm_well_defined [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ σBar cInexact : ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {ζ : m → ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγUnder1 : γUnder < 1)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hσσBar : σ < σBar)
    (hinex : γP * cInexact < σ)
    (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s)
    (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds)
    (hζ : vecNorm ζ ≤ cInexact * (x ⬝ᵥ s))
    (hnot : NotBoundaryPPMSolution A b c ρ δ xk yk x y s dx dy ds) :
    ∃ αHat : ℝ, 0 < αHat ∧ αHat ≤ 1 ∧
      (∀ i, dx i < 0 → αHat < -x i / dx i) ∧ (∀ i, ds i < 0 → αHat < -s i / ds i) ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ αHat →
        IsStepAdmissible A b c ρ δ xk yk γBar γUnder γP γD σBar x y s dx dy ds α := by
  let s1 := ∑ i : n, |dx i * ds i - γUnder * compMeasure dx ds|
  let s2 := ∑ i : n, |γBar * compMeasure dx ds - dx i * ds i|
  let C : ℝ := 1 + s1 + s2 + |dx ⬝ᵥ ds|
  have hs1 : 0 ≤ s1 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs2 : 0 ≤ s2 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC : 0 < C := by positivity
  exact ⟨uniformBoundStep C (x ⬝ᵥ s) (Fintype.card n : ℝ) γBar γUnder γP σ σBar cInexact,
    step_preserves_nbhd_of_bound hγBar hγUnder hγUnder1 hγP hγD hσ hσσBar hinex hC
      hnbhd.dotProduct_pos le_rfl hnbhd hstep hζ hnot
      (fun i ↦ by linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (dx j * ds j -
        γUnder * compMeasure dx ds)) (Finset.mem_univ i), abs_nonneg (dx ⬝ᵥ ds)])
      (fun i ↦ by linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (γBar * compMeasure dx ds -
        dx j * ds j)) (Finset.mem_univ i), abs_nonneg (dx ⬝ᵥ ds)]) (by linarith)⟩

end WellDefined

/-! ### 4. Inner IPM Iterate Sequence and Uniform Boundedness of Right-Hand Sides -/

section IterateSequence

variable {m n : Type*}

/-- Infinite iterate sequence `(x j, y j, s j)` with Newton steps `(dx j, dy j, ds j)`, primal
perturbations `ζ j`, and maximal admissible stepsizes `α j ∈ [0, 1]` without boundary stopping. -/
def IsIPMIterateSeq [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (ρ δ : ℝ) (xk : n → ℝ) (yk : m → ℝ) (γBar γUnder γP γD σ σBar cInexact : ℝ)
    (x s dx ds : ℕ → n → ℝ) (y dy ζ : ℕ → m → ℝ) (α : ℕ → ℝ) : Prop :=
  InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD (x 0) (y 0) (s 0) ∧
    ∀ j : ℕ, IsInexactNewtonStep A b c ρ δ xk yk (x j) (y j) (s j) σ (ζ j) (dx j) (dy j) (ds j) ∧
      vecNorm (ζ j) ≤ cInexact * (x j ⬝ᵥ s j) ∧
      NotBoundaryPPMSolution A b c ρ δ xk yk (x j) (y j) (s j) (dx j) (dy j) (ds j) ∧
      0 ≤ α j ∧ α j ≤ 1 ∧ (∀ t : ℝ, 0 ≤ t → t ≤ α j → IsStepAdmissible A b c ρ δ xk yk
        γBar γUnder γP γD σBar (x j) (y j) (s j) (dx j) (dy j) (ds j) t) ∧
      (∀ a : ℝ, 0 ≤ a → a ≤ 1 → (∀ t : ℝ, 0 ≤ t → t ≤ a → IsStepAdmissible A b c ρ δ xk yk
        γBar γUnder γP γD σBar (x j) (y j) (s j) (dx j) (dy j) (ds j) t) → a ≤ α j) ∧
      x (j + 1) = x j + α j • dx j ∧ y (j + 1) = y j + α j • dy j ∧ s (j + 1) = s j + α j • ds j

/-- Definitional unfolding of `IsIPMIterateSeq`. -/
theorem isIPMIterateSeq_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ρ δ : ℝ) (xk : n → ℝ) (yk : m → ℝ) (γBar γUnder γP γD σ σBar cInexact : ℝ)
    (x s dx ds : ℕ → n → ℝ) (y dy ζ : ℕ → m → ℝ) (α : ℕ → ℝ) :
    IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact x s dx ds y dy ζ α =
      (InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD (x 0) (y 0) (s 0) ∧
        ∀ j : ℕ, IsInexactNewtonStep A b c ρ δ xk yk (x j) (y j) (s j) σ (ζ j) (dx j) (dy j)
            (ds j) ∧ vecNorm (ζ j) ≤ cInexact * (x j ⬝ᵥ s j) ∧
          NotBoundaryPPMSolution A b c ρ δ xk yk (x j) (y j) (s j) (dx j) (dy j) (ds j) ∧
          0 ≤ α j ∧ α j ≤ 1 ∧ (∀ t : ℝ, 0 ≤ t → t ≤ α j → IsStepAdmissible A b c ρ δ xk yk
            γBar γUnder γP γD σBar (x j) (y j) (s j) (dx j) (dy j) (ds j) t) ∧
          (∀ a : ℝ, 0 ≤ a → a ≤ 1 → (∀ t : ℝ, 0 ≤ t → t ≤ a → IsStepAdmissible A b c ρ δ xk yk
            γBar γUnder γP γD σBar (x j) (y j) (s j) (dx j) (dy j) (ds j) t) → a ≤ α j) ∧
          x (j + 1) = x j + α j • dx j ∧ y (j + 1) = y j + α j • dy j ∧
          s (j + 1) = s j + α j • ds j) := rfl

/-- Characterization of `IsIPMIterateSeq`. -/
@[simp, grind =] theorem isIPMIterateSeq_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ σBar cInexact : ℝ} {x s dx ds : ℕ → n → ℝ}
    {y dy ζ : ℕ → m → ℝ} {α : ℕ → ℝ} :
    IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact x s dx ds y dy ζ α ↔
      InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD (x 0) (y 0) (s 0) ∧
        ∀ j : ℕ, IsInexactNewtonStep A b c ρ δ xk yk (x j) (y j) (s j) σ (ζ j) (dx j) (dy j)
            (ds j) ∧ vecNorm (ζ j) ≤ cInexact * (x j ⬝ᵥ s j) ∧
          NotBoundaryPPMSolution A b c ρ δ xk yk (x j) (y j) (s j) (dx j) (dy j) (ds j) ∧
          0 ≤ α j ∧ α j ≤ 1 ∧ (∀ t : ℝ, 0 ≤ t → t ≤ α j → IsStepAdmissible A b c ρ δ xk yk
            γBar γUnder γP γD σBar (x j) (y j) (s j) (dx j) (dy j) (ds j) t) ∧
          (∀ a : ℝ, 0 ≤ a → a ≤ 1 → (∀ t : ℝ, 0 ≤ t → t ≤ a → IsStepAdmissible A b c ρ δ xk yk
            γBar γUnder γP γD σBar (x j) (y j) (s j) (dx j) (dy j) (ds j) t) → a ≤ α j) ∧
          x (j + 1) = x j + α j • dx j ∧ y (j + 1) = y j + α j • dy j ∧
          s (j + 1) = s j + α j • ds j := Iff.rfl

section IterateSeqProps

variable [Fintype m] [Fintype n]
  {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
  {γBar γUnder γP γD σ σBar cInexact : ℝ} {x s dx ds : ℕ → n → ℝ} {y dy ζ : ℕ → m → ℝ}
  {α : ℕ → ℝ}

/-- Every iterate `(x j, y j, s j)` of `IsIPMIterateSeq` remains in `InInfeasibleNbhd`. -/
theorem IsIPMIterateSeq.mem_nbhd
    (h : IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact x s dx ds y dy ζ α) :
    ∀ j : ℕ, InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD (x j) (y j) (s j) := by
  intro j; induction j with
  | zero => exact h.1
  | succ k _ =>
    obtain ⟨_, _, _, hα0, _, hadm, _, hx, hy, hs⟩ := h.2 k
    rw [hx, hy, hs]; exact (hadm (α k) hα0 le_rfl).nbhd

/-- At every step `j`, `x (j + 1) ⬝ᵥ s (j + 1) ≤ (1 - (1 - σBar) * α j) * (x j ⬝ᵥ s j)`. -/
theorem IsIPMIterateSeq.dotProduct_step_le
    (h : IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact x s dx ds y dy ζ α)
    (j : ℕ) : x (j + 1) ⬝ᵥ s (j + 1) ≤ (1 - (1 - σBar) * α j) * (x j ⬝ᵥ s j) := by
  obtain ⟨_, _, _, hα0, _, hadm, _, hx, _, hs⟩ := h.2 j
  rw [hx, hs]; exact (hadm (α j) hα0 le_rfl).dotProduct_le

/-- Whenever `σBar ≤ 1`, `j ↦ x j ⬝ᵥ s j` is antitone along any `IsIPMIterateSeq`. -/
theorem IsIPMIterateSeq.dotProduct_antitone (hσBar1 : σBar ≤ 1)
    (h : IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact x s dx ds y dy ζ α) :
    Antitone (fun j ↦ x j ⬝ᵥ s j) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  obtain ⟨_, _, _, hα0, _, _, _, _, _, _⟩ := h.2 j
  have hnbhd := h.mem_nbhd j
  have hdot_nn : 0 ≤ x j ⬝ᵥ s j :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnbhd.x_pos i).le (hnbhd.s_pos i).le
  have hcoef : 1 - (1 - σBar) * α j ≤ 1 := by linarith [mul_nonneg (sub_nonneg.mpr hσBar1) hα0]
  exact (h.dotProduct_step_le j).trans (by simpa using mul_le_mul_of_nonneg_right hcoef hdot_nn)

/-- Whenever `σBar ≤ 1`, every iterate satisfies `x j ⬝ᵥ s j ≤ x 0 ⬝ᵥ s 0`. -/
theorem IsIPMIterateSeq.dotProduct_le_init (hσBar1 : σBar ≤ 1)
    (h : IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact x s dx ds y dy ζ α)
    (j : ℕ) : x j ⬝ᵥ s j ≤ x 0 ⬝ᵥ s 0 :=
  h.dotProduct_antitone hσBar1 (Nat.zero_le j)

/-- Uniform boundedness of the primal, dual, and complementarity right-hand sides along any
`IsIPMIterateSeq` with `0 < γP`, `0 < γD`, `0 ≤ σ`, and `σBar ≤ 1`. -/
theorem uniform_boundedness_rhs [Nonempty n] (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 ≤ σ)
    (hσBar1 : σBar ≤ 1)
    (hseq : IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact
      x s dx ds y dy ζ α) :
    ∀ j : ℕ, vecNorm (rhsPrimal A b δ yk (x j) (y j)) ≤ (x 0 ⬝ᵥ s 0) / γP ∧
      vecNorm (rhsDual A c ρ xk (x j) (y j) (s j)) ≤ (x 0 ⬝ᵥ s 0) / γD ∧
      vecNorm (rhsComp (x j) (s j) σ) ≤
        (γBar + σ) / Real.sqrt (Fintype.card n : ℝ) * (x 0 ⬝ᵥ s 0) := by
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqn_pos : 0 < Real.sqrt (Fintype.card n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hγBar_pos : 0 < γBar := by
    obtain ⟨i0⟩ := ‹Nonempty n›; have h0 := hseq.mem_nbhd 0
    exact pos_of_mul_pos_left
      (lt_of_lt_of_le (mul_pos (h0.x_pos i0) (h0.s_pos i0)) (h0.comp_upper i0))
      h0.compMeasure_pos.le
  intro j; have hnbhd := hseq.mem_nbhd j; have hinit := hseq.dotProduct_le_init hσBar1 j
  refine ⟨?_, ?_, ?_⟩
  · rw [rhsPrimal_def, vecNorm_neg, le_div_iff₀ hγP, mul_comm]; exact hnbhd.primal_bound.trans hinit
  · rw [rhsDual_def, vecNorm_neg, le_div_iff₀ hγD, mul_comm]; exact hnbhd.dual_bound.trans hinit
  · set μ := compMeasure (x j) (s j); have hdot_pos : 0 < x j ⬝ᵥ s j := hnbhd.dotProduct_pos
    have hsplit : rhsComp (x j) (s j) σ = (fun _ ↦ σ * μ) + (fun i ↦ -(x j i * s j i)) := by
      ext i; simp only [rhsComp_apply, Pi.add_apply]; ring
    have ht1 : vecNorm (fun _ : n ↦ σ * μ) ≤
        σ / Real.sqrt (Fintype.card n : ℝ) * (x j ⬝ᵥ s j) :=
      le_of_sq_le_sq (by
        rw [vecNorm_sq, mul_pow, div_pow, Real.sq_sqrt hn_pos.le]
        simp only [dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          show μ = (x j ⬝ᵥ s j) / (Fintype.card n : ℝ) from compMeasure_eq_div _ _]
        field_simp [hn_pos.ne']; exact le_rfl)
        (mul_nonneg (div_nonneg hσ hsqn_pos.le) hdot_pos.le)
    have ht2 : vecNorm (fun i : n ↦ -(x j i * s j i)) ≤
        γBar / Real.sqrt (Fintype.card n : ℝ) * (x j ⬝ᵥ s j) := by
      rw [show (fun i : n ↦ -(x j i * s j i)) = -(fun i ↦ x j i * s j i) from rfl, vecNorm_neg]
      refine le_of_sq_le_sq (by
        rw [vecNorm_sq, mul_pow, div_pow, Real.sq_sqrt hn_pos.le]; simp only [dotProduct]
        calc ∑ i : n, (x j i * s j i) * (x j i * s j i) ≤ ∑ _i : n, (γBar * μ) * (γBar * μ) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul (hnbhd.comp_upper i) (hnbhd.comp_upper i)
                (mul_nonneg (hnbhd.x_pos i).le (hnbhd.s_pos i).le)
                (mul_nonneg hγBar_pos.le hnbhd.compMeasure_pos.le)
          _ = γBar ^ 2 / (Fintype.card n : ℝ) * (x j ⬝ᵥ s j) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  show μ = (x j ⬝ᵥ s j) / (Fintype.card n : ℝ) from compMeasure_eq_div _ _]
                field_simp [hn_pos.ne'])
        (mul_nonneg (div_nonneg hγBar_pos.le hsqn_pos.le) hdot_pos.le)
    calc vecNorm (rhsComp (x j) (s j) σ)
        ≤ vecNorm (fun _ : n ↦ σ * μ) + vecNorm (fun i : n ↦ -(x j i * s j i)) :=
          hsplit ▸ vecNorm_add_le _ _
      _ ≤ (γBar + σ) / Real.sqrt (Fintype.card n : ℝ) * (x j ⬝ᵥ s j) := by
          linarith [add_le_add ht1 ht2, show (γBar + σ) / Real.sqrt (Fintype.card n : ℝ) *
            (x j ⬝ᵥ s j) = σ / Real.sqrt (Fintype.card n : ℝ) * (x j ⬝ᵥ s j) +
              γBar / Real.sqrt (Fintype.card n : ℝ) * (x j ⬝ᵥ s j) by ring]
      _ ≤ (γBar + σ) / Real.sqrt (Fintype.card n : ℝ) * (x 0 ⬝ᵥ s 0) :=
          mul_le_mul_of_nonneg_left hinit (by positivity)

end IterateSeqProps

end IterateSequence

/-! ### 5. Global Convergence via the SPD Schur Quadratic Form -/

section GlobalConvergence

variable {m n : Type*}

private noncomputable def frobNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2)

private theorem frobNorm_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

private theorem vecNorm_mulVec_le_frobNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (v : n → ℝ) : vecNorm (A *ᵥ v) ≤ frobNorm A * vecNorm v := by
  have hfrob_sq : frobNorm A ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq : vecNorm (A *ᵥ v) ^ 2 ≤ (frobNorm A * vecNorm v) ^ 2 := by
    rw [vecNorm_sq, mul_pow, hfrob_sq, vecNorm_sq]; simp only [dotProduct, Matrix.mulVec]
    calc
      ∑ i : m, (∑ j : n, A i j * v j) * (∑ j : n, A i j * v j)
          = ∑ i : m, (∑ j : n, A i j * v j) ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq _).symm
      _ ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * (∑ j : n, v j ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ v
      _ = (∑ i : m, ∑ j : n, A i j ^ 2) * (∑ j : n, v j * v j) := by
            rw [← Finset.sum_mul]; simp only [sq]
  exact le_of_sq_le_sq hsq (mul_nonneg (frobNorm_nonneg A) (vecNorm_nonneg v))

private theorem vecNorm_transpose_mulVec_le_frobNorm [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (w : m → ℝ) : vecNorm (Aᵀ *ᵥ w) ≤ frobNorm A * vecNorm w := by
  have hfrob : frobNorm Aᵀ = frobNorm A := by
    simp only [frobNorm, Matrix.transpose_apply]; rw [Finset.sum_comm]
  rw [← hfrob]; exact vecNorm_mulVec_le_frobNorm Aᵀ w

private theorem dotProduct_le_vecNorm_mul [Fintype n] (u v : n → ℝ) :
    u ⬝ᵥ v ≤ vecNorm u * vecNorm v := by
  simpa only [dotProduct, vecNorm_def, sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v

private theorem abs_dotProduct_le_vecNorm_mul [Fintype n] (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
  rw [abs_le]
  exact ⟨by have h := dotProduct_le_vecNorm_mul (-u) v; rw [neg_dotProduct, vecNorm_neg] at h
            linarith, dotProduct_le_vecNorm_mul u v⟩

private theorem abs_apply_le_vecNorm [Fintype n] (v : n → ℝ) (i : n) : |v i| ≤ vecNorm v := by
  have hsq : |v i| ^ 2 ≤ vecNorm v ^ 2 := by
    rw [sq_abs, vecNorm_sq, dotProduct, show v i ^ 2 = v i * v i from sq _]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (vecNorm_nonneg v)

private theorem schur_quad_dx_identity [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {σ : ℝ} {ζ : m → ℝ}
    {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ} (hδ : δ ≠ 0) (hx : ∀ i, x i ≠ 0)
    (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds) :
    (ρ • (1 : Matrix n n ℝ) + ipmScalingInvDiag x s + δ⁻¹ • (Aᵀ * A)) *ᵥ dx =
      (rhsDual A c ρ xk x y s + δ⁻¹ • (Aᵀ *ᵥ (rhsPrimal A b δ yk x y + ζ))) +
        fun i ↦ rhsComp x s σ i / x i := by
  ext i; have hd := congrFun hstep.dual_eq i
  have hp := congrFun (congrArg (fun v ↦ Aᵀ *ᵥ v) hstep.primal_eq) i
  have hc_i := hstep.comp_eq i; have hx_ne : x i ≠ 0 := hx i
  have hc_div : (s i / x i) * dx i + ds i = rhsComp x s σ i / x i := by field_simp [hx_ne]; linarith
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ipmScalingInvDiag_def,
    Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
  have hAA : ((Aᵀ * A) *ᵥ dx) i = (Aᵀ *ᵥ (A *ᵥ dx)) i := by rw [Matrix.mulVec_mulVec]
  have hp_div : δ⁻¹ * (Aᵀ *ᵥ (A *ᵥ dx)) i + (Aᵀ *ᵥ dy) i =
      δ⁻¹ * ((Aᵀ *ᵥ rhsPrimal A b δ yk x y) i + (Aᵀ *ᵥ ζ) i) := by
    have h1 : δ⁻¹ * ((Aᵀ *ᵥ (A *ᵥ dx)) i + δ * (Aᵀ *ᵥ dy) i) =
        δ⁻¹ * (Aᵀ *ᵥ (A *ᵥ dx)) i + (Aᵀ *ᵥ dy) i := by field_simp [hδ]
    linarith [congrArg (δ⁻¹ * ·) hp]
  have hrhs_at : (Aᵀ *ᵥ (rhsPrimal A b δ yk x y + ζ)) i =
      (Aᵀ *ᵥ rhsPrimal A b δ yk x y) i + (Aᵀ *ᵥ ζ) i := by rw [Matrix.mulVec_add, Pi.add_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd; rw [hAA, hrhs_at]; linarith

private theorem rhsComp_sqrt_vecNorm_le [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ d₀ : ℝ} {x : n → ℝ} {y : m → ℝ} {s : n → ℝ}
    (hγUnder : 0 < γUnder) (hσ : 0 ≤ σ) (hd₀ : 0 < d₀)
    (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s) (hdot_le : x ⬝ᵥ s ≤ d₀) :
    vecNorm (fun i ↦ rhsComp x s σ i / Real.sqrt (x i * s i)) ≤
      (σ / Real.sqrt γUnder + 1) * Real.sqrt d₀ := by
  set μ := compMeasure x s; have hμ_pos := hnbhd.compMeasure_pos
  have hdot_pos := hnbhd.dotProduct_pos
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw_split : (fun i ↦ rhsComp x s σ i / Real.sqrt (x i * s i)) =
      (fun i ↦ σ * μ / Real.sqrt (x i * s i)) + (fun i ↦ -Real.sqrt (x i * s i)) := by
    ext i; have hpos := mul_pos (hnbhd.x_pos i) (hnbhd.s_pos i)
    simp only [rhsComp_apply, Pi.add_apply]; rw [sub_div, ← sub_eq_add_neg]; congr 1
    rw [div_eq_iff (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hpos.le]
  have ht1 : vecNorm (fun i ↦ σ * μ / Real.sqrt (x i * s i)) ≤
      (σ / Real.sqrt γUnder) * Real.sqrt d₀ := le_of_sq_le_sq (by
    rw [vecNorm_sq, mul_pow, div_pow, Real.sq_sqrt hγUnder.le, Real.sq_sqrt hd₀.le]
    simp only [dotProduct]
    calc ∑ i : n, σ * μ / Real.sqrt (x i * s i) * (σ * μ / Real.sqrt (x i * s i))
        = ∑ i : n, (σ * μ) ^ 2 / (x i * s i) := Finset.sum_congr rfl fun i _ ↦ by
          rw [div_mul_div_comm, ← sq,
            Real.mul_self_sqrt (mul_pos (hnbhd.x_pos i) (hnbhd.s_pos i)).le]
      _ ≤ ∑ _i : n, (σ * μ) ^ 2 / (γUnder * μ) := Finset.sum_le_sum fun i _ ↦
          div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hγUnder hμ_pos) (hnbhd.comp_lower i)
      _ = (σ ^ 2 / γUnder) * (x ⬝ᵥ s) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            show μ = (x ⬝ᵥ s) / (Fintype.card n : ℝ) from compMeasure_eq_div _ _]
          field_simp [hn_pos.ne', hdot_pos.ne', hγUnder.ne']
      _ ≤ (σ ^ 2 / γUnder) * d₀ :=
          mul_le_mul_of_nonneg_left hdot_le (div_nonneg (sq_nonneg σ) hγUnder.le)) (by positivity)
  have ht2 : vecNorm (fun i ↦ -Real.sqrt (x i * s i)) ≤ Real.sqrt d₀ := by
    rw [show (fun i ↦ -Real.sqrt (x i * s i)) = -(fun i ↦ Real.sqrt (x i * s i)) from rfl,
      vecNorm_neg]
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [vecNorm_sq, Real.sq_sqrt hd₀.le]; simp only [dotProduct]
    have hsum_eq : ∑ i : n, Real.sqrt (x i * s i) * Real.sqrt (x i * s i) = x ⬝ᵥ s :=
      Finset.sum_congr rfl fun i _ ↦ Real.mul_self_sqrt (mul_pos (hnbhd.x_pos i) (hnbhd.s_pos i)).le
    exact hsum_eq ▸ hdot_le
  calc vecNorm (fun i ↦ rhsComp x s σ i / Real.sqrt (x i * s i))
      ≤ vecNorm (fun i ↦ σ * μ / Real.sqrt (x i * s i)) +
          vecNorm (fun i ↦ -Real.sqrt (x i * s i)) :=
        hw_split ▸ vecNorm_add_le _ _
    _ ≤ (σ / Real.sqrt γUnder + 1) * Real.sqrt d₀ := by linarith

private theorem schur_quad_dx_bound [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ cInexact d₀ : ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {ζ : m → ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hγUnder : 0 < γUnder) (hγP : 0 < γP) (hγD : 0 < γD)
    (hσ : 0 ≤ σ) (hc : 0 ≤ cInexact) (hd₀ : 0 < d₀)
    (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s) (hdot_le : x ⬝ᵥ s ≤ d₀)
    (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds)
    (hζ : vecNorm ζ ≤ cInexact * (x ⬝ᵥ s)) :
    vecNorm dx ≤ (d₀ / γD + δ⁻¹ * frobNorm A * (d₀ / γP + cInexact * d₀)) / ρ +
      ((σ / Real.sqrt γUnder + 1) * Real.sqrt d₀) / Real.sqrt (2 * ρ) := by
  classical
  let H := ρ • (1 : Matrix n n ℝ) + ipmScalingInvDiag x s + δ⁻¹ • (Aᵀ * A)
  let r1 := rhsDual A c ρ xk x y s + δ⁻¹ • (Aᵀ *ᵥ (rhsPrimal A b δ yk x y + ζ))
  let r2 : n → ℝ := fun i ↦ rhsComp x s σ i / x i
  have hHdx : H *ᵥ dx = r1 + r2 := schur_quad_dx_identity hδ.ne' (fun i ↦ (hnbhd.x_pos i).ne') hstep
  let u : n → ℝ := fun i ↦ Real.sqrt (s i / x i) * dx i
  let w : n → ℝ := fun i ↦ rhsComp x s σ i / Real.sqrt (x i * s i)
  have hlhs_ge : ρ * vecNorm dx ^ 2 + vecNorm u ^ 2 ≤ dx ⬝ᵥ (H *ᵥ dx) := by
    rw [vecNorm_sq, vecNorm_sq]
    simp only [H, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ipmScalingInvDiag_def,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hu_eq : dx ⬝ᵥ (Matrix.diagonal (fun j ↦ s j / x j) *ᵥ dx) = u ⬝ᵥ u := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq := Real.mul_self_sqrt (div_pos (hnbhd.s_pos i) (hnbhd.x_pos i)).le
      calc dx i * (s i / x i * dx i) = (Real.sqrt (s i / x i) * Real.sqrt (s i / x i)) *
          (dx i * dx i) := by rw [hsq]; ring
        _ = u i * u i := by simp only [u]; ring
    have hAtA_nn : 0 ≤ (dx ⬝ᵥ ((Aᵀ * A) *ᵥ dx)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    rw [hu_eq]; linarith [mul_nonneg (inv_nonneg.mpr hδ.le) hAtA_nn]
  have huw_eq : dx ⬝ᵥ r2 = u ⬝ᵥ w := Finset.sum_congr rfl fun i _ ↦ by
    have hxi := hnbhd.x_pos i; have hsi := hnbhd.s_pos i; simp only [r2, u, w]
    rw [Real.sqrt_div hsi.le, Real.sqrt_mul hxi.le]
    have hsx_ne : Real.sqrt (x i) ≠ 0 := (Real.sqrt_pos.mpr hxi).ne'
    have hss_ne : Real.sqrt (s i) ≠ 0 := (Real.sqrt_pos.mpr hsi).ne'
    calc dx i * (rhsComp x s σ i / x i) = dx i * (rhsComp x s σ i /
          (Real.sqrt (x i) * Real.sqrt (x i))) := by rw [Real.mul_self_sqrt hxi.le]
      _ = Real.sqrt (s i) / Real.sqrt (x i) * dx i *
          (rhsComp x s σ i / (Real.sqrt (x i) * Real.sqrt (s i))) := by field_simp
  have hrhs_le : dx ⬝ᵥ (H *ᵥ dx) ≤ vecNorm dx * vecNorm r1 + vecNorm u * vecNorm w := by
    rw [hHdx, dotProduct_add, huw_eq]
    exact add_le_add (dotProduct_le_vecNorm_mul dx r1) (dotProduct_le_vecNorm_mul u w)
  have hquad_dx : vecNorm dx * vecNorm r1 ≤ (ρ / 2) * vecNorm dx ^ 2 + vecNorm r1 ^ 2 / (2 * ρ) :=
    le_of_mul_le_mul_left (by
      calc 2 * ρ * (vecNorm dx * vecNorm r1) ≤ ρ ^ 2 * vecNorm dx ^ 2 + vecNorm r1 ^ 2 := by
            linarith [sq_nonneg (ρ * vecNorm dx - vecNorm r1)]
        _ = 2 * ρ * (ρ / 2 * vecNorm dx ^ 2 + vecNorm r1 ^ 2 / (2 * ρ)) := by field_simp [hρ.ne'])
      (by linarith)
  have hdx_raw : vecNorm dx ≤ vecNorm r1 / ρ + vecNorm w / Real.sqrt (2 * ρ) := by
    have hcomb : (ρ / 2) * vecNorm dx ^ 2 ≤ vecNorm r1 ^ 2 / (2 * ρ) + vecNorm w ^ 2 / 4 := by
      linarith [sq_nonneg (vecNorm u - vecNorm w / 2)]
    have h2ρ : 0 < 2 * ρ := by linarith
    have hdiv_le : vecNorm dx ^ 2 ≤ vecNorm r1 ^ 2 / ρ ^ 2 + vecNorm w ^ 2 / (2 * ρ) :=
      le_of_mul_le_mul_left (by
        calc ρ / 2 * vecNorm dx ^ 2 ≤ vecNorm r1 ^ 2 / (2 * ρ) + vecNorm w ^ 2 / 4 := hcomb
          _ = ρ / 2 * (vecNorm r1 ^ 2 / ρ ^ 2 + vecNorm w ^ 2 / (2 * ρ)) := by
              field_simp [hρ.ne']; ring)
        (by linarith)
    have hcross : 0 ≤ 2 * (vecNorm r1 / ρ) * (vecNorm w / Real.sqrt (2 * ρ)) :=
      mul_nonneg (mul_nonneg zero_le_two (div_nonneg (vecNorm_nonneg r1) hρ.le))
        (div_nonneg (vecNorm_nonneg w) (Real.sqrt_nonneg _))
    have hsq : vecNorm dx ^ 2 ≤ (vecNorm r1 / ρ + vecNorm w / Real.sqrt (2 * ρ)) ^ 2 := by
      calc vecNorm dx ^ 2 ≤ vecNorm r1 ^ 2 / ρ ^ 2 + vecNorm w ^ 2 / (2 * ρ) := hdiv_le
        _ = (vecNorm r1 / ρ) ^ 2 + (vecNorm w / Real.sqrt (2 * ρ)) ^ 2 := by
            rw [div_pow, div_pow, Real.sq_sqrt h2ρ.le]
        _ ≤ (vecNorm r1 / ρ + vecNorm w / Real.sqrt (2 * ρ)) ^ 2 := by linarith
    exact le_of_sq_le_sq hsq (add_nonneg (div_nonneg (vecNorm_nonneg r1) hρ.le)
      (div_nonneg (vecNorm_nonneg w) (Real.sqrt_nonneg _)))
  have hξp : vecNorm (rhsPrimal A b δ yk x y) ≤ d₀ / γP := by
    rw [rhsPrimal_def, vecNorm_neg, le_div_iff₀ hγP, mul_comm]
    exact hnbhd.primal_bound.trans hdot_le
  have hξd : vecNorm (rhsDual A c ρ xk x y s) ≤ d₀ / γD := by
    rw [rhsDual_def, vecNorm_neg, le_div_iff₀ hγD, mul_comm]; exact hnbhd.dual_bound.trans hdot_le
  have hζ_le : vecNorm ζ ≤ cInexact * d₀ := hζ.trans (mul_le_mul_of_nonneg_left hdot_le hc)
  have hnA : 0 ≤ frobNorm A := frobNorm_nonneg A
  have hr1_le : vecNorm r1 ≤ d₀ / γD + δ⁻¹ * frobNorm A * (d₀ / γP + cInexact * d₀) := by
    have hsm : vecNorm (δ⁻¹ • (Aᵀ *ᵥ (rhsPrimal A b δ yk x y + ζ))) ≤
        δ⁻¹ * frobNorm A * (d₀ / γP + cInexact * d₀) := by
      rw [vecNorm_smul, abs_of_pos (inv_pos.mpr hδ)]
      calc δ⁻¹ * vecNorm (Aᵀ *ᵥ (rhsPrimal A b δ yk x y + ζ))
          ≤ δ⁻¹ * (frobNorm A * vecNorm (rhsPrimal A b δ yk x y + ζ)) :=
            mul_le_mul_of_nonneg_left (vecNorm_transpose_mulVec_le_frobNorm A _)
              (inv_nonneg.mpr hδ.le)
        _ ≤ δ⁻¹ * (frobNorm A * (d₀ / γP + cInexact * d₀)) := by
            gcongr; exact (vecNorm_add_le _ _).trans (add_le_add hξp hζ_le)
        _ = δ⁻¹ * frobNorm A * (d₀ / γP + cInexact * d₀) := by ring
    exact (vecNorm_add_le _ _).trans (add_le_add hξd hsm)
  exact hdx_raw.trans (add_le_add (div_le_div_of_nonneg_right hr1_le hρ.le)
    (div_le_div_of_nonneg_right (rhsComp_sqrt_vecNorm_le hγUnder hσ hd₀ hnbhd hdot_le)
      (Real.sqrt_nonneg _)))

private theorem schur_quad_dy_ds_bound [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ cInexact d₀ Cdx : ℝ}
    {x : n → ℝ} {y : m → ℝ} {s : n → ℝ} {ζ : m → ℝ} {dx : n → ℝ} {dy : m → ℝ} {ds : n → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hγP : 0 < γP) (hγD : 0 < γD) (hc : 0 ≤ cInexact)
    (hnbhd : InInfeasibleNbhd A b c ρ δ xk yk γBar γUnder γP γD x y s) (hdot_le : x ⬝ᵥ s ≤ d₀)
    (hstep : IsInexactNewtonStep A b c ρ δ xk yk x y s σ ζ dx dy ds)
    (hζ : vecNorm ζ ≤ cInexact * (x ⬝ᵥ s)) (hdx : vecNorm dx ≤ Cdx) :
    let Cdy := (d₀ / γP + cInexact * d₀ + frobNorm A * Cdx) / δ
    vecNorm dy ≤ Cdy ∧ vecNorm ds ≤ ρ * Cdx + frobNorm A * Cdy + d₀ / γD := by
  dsimp only
  have hξp : vecNorm (rhsPrimal A b δ yk x y) ≤ d₀ / γP := by
    rw [rhsPrimal_def, vecNorm_neg, le_div_iff₀ hγP, mul_comm]
    exact hnbhd.primal_bound.trans hdot_le
  have hξd : vecNorm (rhsDual A c ρ xk x y s) ≤ d₀ / γD := by
    rw [rhsDual_def, vecNorm_neg, le_div_iff₀ hγD, mul_comm]; exact hnbhd.dual_bound.trans hdot_le
  have hζ_le : vecNorm ζ ≤ cInexact * d₀ := hζ.trans (mul_le_mul_of_nonneg_left hdot_le hc)
  have hdy : vecNorm dy ≤ (d₀ / γP + cInexact * d₀ + frobNorm A * Cdx) / δ := by
    have hdy_eq : dy = δ⁻¹ • (rhsPrimal A b δ yk x y + ζ - A *ᵥ dx) := by
      ext i; have hp := congrFun hstep.primal_eq i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
      field_simp [hδ.ne']; linarith
    have hsub : vecNorm (rhsPrimal A b δ yk x y + ζ + -(A *ᵥ dx)) ≤
        d₀ / γP + cInexact * d₀ + frobNorm A * Cdx := by
      have h1 := (vecNorm_add_le (rhsPrimal A b δ yk x y + ζ) (-(A *ᵥ dx))).trans
        (add_le_add (vecNorm_add_le _ _) (by rw [vecNorm_neg]))
      have h2 := (vecNorm_mulVec_le_frobNorm A dx).trans
        (mul_le_mul_of_nonneg_left hdx (frobNorm_nonneg A))
      linarith
    rw [hdy_eq, vecNorm_smul, abs_of_pos (inv_pos.mpr hδ), sub_eq_add_neg]
    calc δ⁻¹ * vecNorm (rhsPrimal A b δ yk x y + ζ + -(A *ᵥ dx))
        ≤ δ⁻¹ * (d₀ / γP + cInexact * d₀ + frobNorm A * Cdx) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hδ.le)
      _ = (d₀ / γP + cInexact * d₀ + frobNorm A * Cdx) / δ := by ring
  have hds : vecNorm ds ≤
      ρ * Cdx + frobNorm A * ((d₀ / γP + cInexact * d₀ + frobNorm A * Cdx) / δ) + d₀ / γD := by
    have hds_eq : ds = ρ • dx + -(Aᵀ *ᵥ dy) + -(rhsDual A c ρ xk x y s) := by
      ext i; have hd := congrFun hstep.dual_eq i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hd ⊢
      linarith
    have htri : vecNorm ds ≤
        ρ * vecNorm dx + vecNorm (Aᵀ *ᵥ dy) + vecNorm (rhsDual A c ρ xk x y s) := by
      rw [hds_eq]
      have h1 := (vecNorm_add_le (ρ • dx + -(Aᵀ *ᵥ dy)) (-(rhsDual A c ρ xk x y s))).trans
        (add_le_add (vecNorm_add_le _ _) le_rfl)
      rw [vecNorm_smul, abs_of_pos hρ, vecNorm_neg, vecNorm_neg] at h1; exact h1
    have h2 := (vecNorm_transpose_mulVec_le_frobNorm A dy).trans
      (mul_le_mul_of_nonneg_left hdy (frobNorm_nonneg A))
    linarith [mul_le_mul_of_nonneg_left hdx hρ.le]
  exact ⟨hdy, hds⟩

private theorem quadratic_cross_bound [Fintype n] [Nonempty n] {dx ds : n → ℝ}
    {γBar γUnder Cdx Cds : ℝ} (hγUnder : 0 < γUnder) (hγUnder1 : γUnder < 1) (hγBar : 1 < γBar)
    (hCdx : 0 ≤ Cdx) (hCds : 0 ≤ Cds) (hdx : vecNorm dx ≤ Cdx) (hds : vecNorm ds ≤ Cds) :
    let C2 := max 1 ((1 + γBar) * Cdx * Cds)
    (∀ i, |dx i * ds i - γUnder * compMeasure dx ds| ≤ C2) ∧
      (∀ i, |γBar * compMeasure dx ds - dx i * ds i| ≤ C2) ∧ |dx ⬝ᵥ ds| ≤ C2 := by
  dsimp only
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  have hdot_le : |dx ⬝ᵥ ds| ≤ Cdx * Cds :=
    (abs_dotProduct_le_vecNorm_mul dx ds).trans (mul_le_mul hdx hds (vecNorm_nonneg _) hCdx)
  have hcomp_le : |compMeasure dx ds| ≤ Cdx * Cds := by
    rw [compMeasure_eq_div, abs_div, abs_of_pos hn_pos]
    exact (div_le_self (abs_nonneg _) hn_ge1).trans hdot_le
  have hcoord_le : ∀ i, |dx i * ds i| ≤ Cdx * Cds := fun i ↦ by
    rw [abs_mul]
    exact (mul_le_mul (abs_apply_le_vecNorm dx i) (abs_apply_le_vecNorm ds i)
      (abs_nonneg _) (vecNorm_nonneg _)).trans (mul_le_mul hdx hds (vecNorm_nonneg _) hCdx)
  have hbase_nn : 0 ≤ Cdx * Cds := mul_nonneg hCdx hCds
  have hle1 : (1 + γUnder) * (Cdx * Cds) ≤ (1 + γBar) * Cdx * Cds := by
    have h := mul_le_mul_of_nonneg_right (by linarith : 1 + γUnder ≤ 1 + γBar) hbase_nn; linarith
  have hle2 : Cdx * Cds ≤ (1 + γBar) * Cdx * Cds := by
    have h := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + γBar) hbase_nn; linarith
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, hdot_le.trans (hle2.trans (le_max_right _ _))⟩
  · calc |dx i * ds i - γUnder * compMeasure dx ds|
        ≤ |dx i * ds i| + γUnder * |compMeasure dx ds| := by
          simpa only [abs_mul γUnder, abs_of_pos hγUnder] using
            abs_sub (dx i * ds i) (γUnder * compMeasure dx ds)
      _ ≤ (1 + γUnder) * (Cdx * Cds) := by
          linarith [hcoord_le i, mul_le_mul_of_nonneg_left hcomp_le hγUnder.le]
      _ ≤ max 1 ((1 + γBar) * Cdx * Cds) := hle1.trans (le_max_right _ _)
  · calc |γBar * compMeasure dx ds - dx i * ds i|
        ≤ γBar * |compMeasure dx ds| + |dx i * ds i| := by
          simpa only [abs_mul γBar, abs_of_pos (by linarith : 0 < γBar)] using
            abs_sub (γBar * compMeasure dx ds) _
      _ ≤ (1 + γBar) * Cdx * Cds := by
          linarith [hcoord_le i, mul_le_mul_of_nonneg_left hcomp_le (by linarith : 0 ≤ γBar)]
      _ ≤ max 1 ((1 + γBar) * Cdx * Cds) := le_max_right _ _

private theorem geometric_dotProduct_le [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ σBar cInexact : ℝ} {x s dx ds : ℕ → n → ℝ}
    {y dy ζ : ℕ → m → ℝ} {α : ℕ → ℝ} (hσBar0 : 0 ≤ σBar) (hσBar1 : σBar < 1) {αStar : ℝ}
    (hαStar_nn : 0 ≤ αStar) (hαStar_le1 : αStar ≤ 1) (hα_ge : ∀ j, αStar ≤ α j)
    (hseq : IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact
      x s dx ds y dy ζ α) :
    ∀ j : ℕ, x j ⬝ᵥ s j ≤ (1 - (1 - σBar) * αStar) ^ j * (x 0 ⬝ᵥ s 0) := by
  intro j; have h1mσ : 0 < 1 - σBar := by linarith
  have h1mr_nn : 0 ≤ 1 - (1 - σBar) * αStar := by nlinarith
  induction j with
  | zero => simp
  | succ k ih =>
    have hnbhd := hseq.mem_nbhd k
    have hdot_nn : 0 ≤ x k ⬝ᵥ s k :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnbhd.x_pos i).le (hnbhd.s_pos i).le
    have hcoef : 1 - (1 - σBar) * α k ≤ 1 - (1 - σBar) * αStar := by
      linarith [mul_le_mul_of_nonneg_left (hα_ge k) h1mσ.le]
    calc x (k + 1) ⬝ᵥ s (k + 1) ≤ (1 - (1 - σBar) * α k) * (x k ⬝ᵥ s k) :=
          hseq.dotProduct_step_le k
      _ ≤ (1 - (1 - σBar) * αStar) * (x k ⬝ᵥ s k) := mul_le_mul_of_nonneg_right hcoef hdot_nn
      _ ≤ (1 - (1 - σBar) * αStar) * ((1 - (1 - σBar) * αStar) ^ k * (x 0 ⬝ᵥ s 0)) :=
          mul_le_mul_of_nonneg_left ih h1mr_nn
      _ = (1 - (1 - σBar) * αStar) ^ (k + 1) * (x 0 ⬝ᵥ s 0) := by rw [pow_succ']; ring

/-- **Claim 1 (`main.tex:671`, uniform boundedness of Newton search directions)**: along any
`IsIPMIterateSeq`, the Newton directions `(dx j, dy j, ds j)` are uniformly bounded in Euclidean
norm for all `j : ℕ`. -/
theorem uniform_boundedness_newton_direction [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ σBar cInexact : ℝ} {x s dx ds : ℕ → n → ℝ}
    {y dy ζ : ℕ → m → ℝ} {α : ℕ → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hγUnder : 0 < γUnder)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hσBar1 : σBar ≤ 1)
    (hseq : IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact
      x s dx ds y dy ζ α) :
    ∃ C1 > 0, ∀ j : ℕ,
      vecNorm (dx j) ≤ C1 ∧ vecNorm (dy j) ≤ C1 ∧ vecNorm (ds j) ≤ C1 ∧
        vecNorm (dx j) + vecNorm (dy j) + vecNorm (ds j) ≤ C1 := by
  have hd₀_pos := (hseq.mem_nbhd 0).dotProduct_pos
  have hc_nn := nonneg_of_mul_nonneg_left ((vecNorm_nonneg (ζ 0)).trans (hseq.2 0).2.1) hd₀_pos
  let d₀ := x 0 ⬝ᵥ s 0
  let nA := frobNorm A
  let Cdx := (d₀ / γD + δ⁻¹ * nA * (d₀ / γP + cInexact * d₀)) / ρ +
    ((σ / Real.sqrt γUnder + 1) * Real.sqrt d₀) / Real.sqrt (2 * ρ)
  let Cdy := (d₀ / γP + cInexact * d₀ + nA * Cdx) / δ
  let Cds := ρ * Cdx + nA * Cdy + d₀ / γD
  let C1 := max 1 (Cdx + Cdy + Cds)
  have hnA_nn : 0 ≤ nA := frobNorm_nonneg A
  have hCdx_nn : 0 ≤ Cdx := by positivity
  have hCdy_nn : 0 ≤ Cdy := by positivity
  have hCds_nn : 0 ≤ Cds := by positivity
  refine ⟨C1, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun j ↦ ?_⟩
  obtain ⟨hstep_j, hζ_j, _⟩ := hseq.2 j
  have hnbhd_j := hseq.mem_nbhd j
  have hinit_j := hseq.dotProduct_le_init hσBar1 j
  have hdx_j := schur_quad_dx_bound hρ hδ hγUnder hγP hγD hσ.le hc_nn hd₀_pos
    hnbhd_j hinit_j hstep_j hζ_j
  obtain ⟨hdy_j, hds_j⟩ :=
    schur_quad_dy_ds_bound hρ hδ hγP hγD hc_nn hnbhd_j hinit_j hstep_j hζ_j hdx_j
  have hsum : vecNorm (dx j) + vecNorm (dy j) + vecNorm (ds j) ≤ C1 :=
    (add_le_add (add_le_add hdx_j hdy_j) hds_j).trans (le_max_right _ _)
  exact ⟨hdx_j.trans (by linarith [le_max_right (1 : ℝ) (Cdx + Cdy + Cds)]),
    hdy_j.trans (by linarith [le_max_right (1 : ℝ) (Cdx + Cdy + Cds)]),
    hds_j.trans (by linarith [le_max_right (1 : ℝ) (Cdx + Cdy + Cds)]), hsum⟩

/-- Global convergence of the complementarity product `x j ⬝ᵥ s j` to `0` along any
`IsIPMIterateSeq`. -/
theorem ipm_convergence_dotProduct [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
    {γBar γUnder γP γD σ σBar cInexact : ℝ} {x s dx ds : ℕ → n → ℝ}
    {y dy ζ : ℕ → m → ℝ} {α : ℕ → ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγUnder1 : γUnder < 1)
    (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hσσBar : σ < σBar) (hσBar1 : σBar < 1)
    (hinex : γP * cInexact < σ) (hseq : IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD
      σ σBar cInexact x s dx ds y dy ζ α) :
    Filter.Tendsto (fun j ↦ x j ⬝ᵥ s j) Filter.atTop (nhds 0) := by
  have hd₀_pos := (hseq.mem_nbhd 0).dotProduct_pos
  have hanti := hseq.dotProduct_antitone hσBar1.le
  by_contra hnot_tend
  rw [Metric.tendsto_atTop] at hnot_tend; push Not at hnot_tend
  obtain ⟨εStar, hεStar_pos, hεStar_inf⟩ := hnot_tend
  have hεStar_le : ∀ j : ℕ, εStar ≤ x j ⬝ᵥ s j := fun j ↦ by
    obtain ⟨k, hjk, hk⟩ := hεStar_inf j
    rw [Real.dist_eq, sub_zero, abs_of_pos (hseq.mem_nbhd k).dotProduct_pos] at hk
    exact hk.trans (hanti hjk)
  obtain ⟨C1, hC1_pos, hdir_le⟩ :=
    uniform_boundedness_newton_direction hρ hδ hγUnder hγP hγD hσ hσBar1.le hseq
  let d₀ := x 0 ⬝ᵥ s 0
  let C2 := max 1 ((1 + γBar) * C1 * C1)
  have hC2_pos : 0 < C2 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let αStar := uniformBoundStep C2 εStar (Fintype.card n : ℝ) γBar γUnder γP σ σBar cInexact
  have hαStar_pos := uniformBoundStep_pos hC2_pos hεStar_pos hn_pos hγBar hγUnder1 hσ hσσBar hinex
  have hαStar_le1 := uniformBoundStep_le_one C2 εStar (Fintype.card n : ℝ) γBar γUnder γP σ σBar
    cInexact
  have hα_ge : ∀ j : ℕ, αStar ≤ α j := fun j ↦ by
    obtain ⟨hstep_j, hζ_j, hnot_j, _, _, _, hmax_j, _, _, _⟩ := hseq.2 j
    obtain ⟨hdx_j, _, hds_j, _⟩ := hdir_le j
    obtain ⟨hq1, hq2, hq3⟩ :=
      quadratic_cross_bound hγUnder hγUnder1 hγBar hC1_pos.le hC1_pos.le hdx_j hds_j
    obtain ⟨_, _, _, _, hadm⟩ := step_preserves_nbhd_of_bound hγBar hγUnder hγUnder1 hγP hγD
      hσ hσσBar hinex hC2_pos hεStar_pos (hεStar_le j) (hseq.mem_nbhd j) hstep_j hζ_j hnot_j
      hq1 hq2 hq3
    exact hmax_j αStar hαStar_pos.le hαStar_le1 hadm
  have hgeom := geometric_dotProduct_le (by linarith : 0 ≤ σBar) hσBar1 hαStar_pos.le
    hαStar_le1 hα_ge hseq
  set r : ℝ := 1 - (1 - σBar) * αStar
  have hr_nn : 0 ≤ r := by nlinarith
  have hr_lt1 : r < 1 := by linarith [mul_pos (by linarith : 0 < 1 - σBar) hαStar_pos]
  have htend_rhs : Filter.Tendsto (fun j : ℕ ↦ r ^ j * d₀) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).mul_const d₀
  rw [Metric.tendsto_atTop] at htend_rhs; obtain ⟨J, hJ⟩ := htend_rhs εStar hεStar_pos
  have hJ_bound := hJ J le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr_nn J) hd₀_pos.le)]
    at hJ_bound
  linarith [hεStar_le J, hgeom J]

private theorem tendsto_vecNorm_of_dotProduct_le {k : Type*} [Fintype k] {v : ℕ → k → ℝ}
    {d : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ) (hd : Filter.Tendsto d Filter.atTop (nhds 0))
    (hb : ∀ j, γ * vecNorm (v j) ≤ d j) :
    Filter.Tendsto (fun j ↦ vecNorm (v j)) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_div] using hd.div_const γ) (fun j ↦ vecNorm_nonneg _) (fun j ↦ ?_)
  rw [le_div_iff₀ hγ, mul_comm]; exact hb j

private theorem tendsto_pi_zero_of_vecNorm [Fintype m] {v : ℕ → m → ℝ}
    (hv : Filter.Tendsto (fun j ↦ vecNorm (v j)) Filter.atTop (nhds 0)) :
    Filter.Tendsto v Filter.atTop (nhds 0) := by
  rw [tendsto_pi_nhds]; intro i; rw [Pi.zero_apply, tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun _ ↦ abs_nonneg _) (fun j ↦ abs_apply_le_vecNorm _ i)

section ConvergenceCorollaries

variable [Fintype m] [Fintype n] [Nonempty n]
  {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ρ δ : ℝ} {xk : n → ℝ} {yk : m → ℝ}
  {γBar γUnder γP γD σ σBar cInexact : ℝ} {x s dx ds : ℕ → n → ℝ}
  {y dy ζ : ℕ → m → ℝ} {α : ℕ → ℝ}
  (hρ : 0 < ρ) (hδ : 0 < δ) (hγBar : 1 < γBar) (hγUnder : 0 < γUnder) (hγUnder1 : γUnder < 1)
  (hγP : 0 < γP) (hγD : 0 < γD) (hσ : 0 < σ) (hσσBar : σ < σBar) (hσBar1 : σBar < 1)
  (hinex : γP * cInexact < σ)
  (hseq : IsIPMIterateSeq A b c ρ δ xk yk γBar γUnder γP γD σ σBar cInexact
    x s dx ds y dy ζ α)

include hρ hδ hγBar hγUnder hγUnder1 hγP hγD hσ hσσBar hσBar1 hinex hseq

/-- Global convergence of `compMeasure (x j) (s j)` to `0` along any `IsIPMIterateSeq`. -/
theorem ipm_convergence_compMeasure :
    Filter.Tendsto (fun j ↦ compMeasure (x j) (s j)) Filter.atTop (nhds 0) := by
  have hdot := ipm_convergence_dotProduct hρ hδ hγBar hγUnder hγUnder1 hγP hγD hσ hσσBar hσBar1
    hinex hseq
  simp_rw [compMeasure_eq_div]; simpa only [zero_div] using hdot.div_const (Fintype.card n : ℝ)

/-- Global convergence of `vecNorm (ppmPrimalResidual ...)` to `0` along any `IsIPMIterateSeq`. -/
theorem ipm_convergence_vecNorm_primalResidual :
    Filter.Tendsto (fun j ↦ vecNorm (ppmPrimalResidual A b δ yk (x j) (y j)))
      Filter.atTop (nhds 0) :=
  tendsto_vecNorm_of_dotProduct_le hγP (ipm_convergence_dotProduct hρ hδ hγBar hγUnder hγUnder1
    hγP hγD hσ hσσBar hσBar1 hinex hseq) fun j ↦ (hseq.mem_nbhd j).primal_bound

/-- Global convergence of the primal PPM residual vector to `0` along any `IsIPMIterateSeq`. -/
theorem ipm_convergence_primalResidual :
    Filter.Tendsto (fun j ↦ ppmPrimalResidual A b δ yk (x j) (y j)) Filter.atTop (nhds 0) :=
  tendsto_pi_zero_of_vecNorm (ipm_convergence_vecNorm_primalResidual hρ hδ hγBar hγUnder hγUnder1
    hγP hγD hσ hσσBar hσBar1 hinex hseq)

/-- Global convergence of `vecNorm (ppmDualResidual ...)` to `0` along any `IsIPMIterateSeq`. -/
theorem ipm_convergence_vecNorm_dualResidual :
    Filter.Tendsto (fun j ↦ vecNorm (ppmDualResidual A c ρ xk (x j) (y j) (s j)))
      Filter.atTop (nhds 0) :=
  tendsto_vecNorm_of_dotProduct_le hγD (ipm_convergence_dotProduct hρ hδ hγBar hγUnder hγUnder1
    hγP hγD hσ hσσBar hσBar1 hinex hseq) fun j ↦ (hseq.mem_nbhd j).dual_bound

/-- Global convergence of the dual PPM residual vector to `0` along any `IsIPMIterateSeq`. -/
theorem ipm_convergence_dualResidual :
    Filter.Tendsto (fun j ↦ ppmDualResidual A c ρ xk (x j) (y j) (s j)) Filter.atTop (nhds 0) :=
  tendsto_pi_zero_of_vecNorm (ipm_convergence_vecNorm_dualResidual hρ hδ hγBar hγUnder hγUnder1
    hγP hγD hσ hσσBar hσBar1 hinex hseq)

/-- **Theorem 2 (, iterate convergence)**: along any `IsIPMIterateSeq`,
the primal–dual iterates `(x j, y j, s j)` converge to the unique solution `(xStar, yStar, sStar)`
of the regularized PPM subproblem. -/
theorem ipm_convergence_solution :
    ∃! sol : (n → ℝ) × (m → ℝ) × (n → ℝ),
      IsPPMSolution A b c ρ δ xk yk sol.1 sol.2.1 sol.2.2 ∧
      Filter.Tendsto x Filter.atTop (nhds sol.1) ∧
      Filter.Tendsto y Filter.atTop (nhds sol.2.1) ∧
      Filter.Tendsto s Filter.atTop (nhds sol.2.2) := by
  obtain ⟨⟨xStar, yStar, sStar⟩, hsol, huniq⟩ := existsUnique_isPPMSolution A b c hρ hδ xk yk
  dsimp only at hsol
  have hid : ∀ j : ℕ,
      (ρ / 2) * vecNorm (x j - xStar) ^ 2 + (δ / 2) * vecNorm (y j - yStar) ^ 2 ≤
        x j ⬝ᵥ s j +
          (2 * ρ)⁻¹ * vecNorm (ppmDualResidual A c ρ xk (x j) (y j) (s j)) ^ 2 +
          (2 * δ)⁻¹ * vecNorm (ppmPrimalResidual A b δ yk (x j) (y j)) ^ 2 := fun j ↦ by
    set rd := ppmDualResidual A c ρ xk (x j) (y j) (s j)
    set rp := ppmPrimalResidual A b δ yk (x j) (y j)
    have hnbhd := hseq.mem_nbhd j
    have hd_diff : rd = ρ • (x j - xStar) - Aᵀ *ᵥ (y j - yStar) - (s j - sStar) := by
      ext i
      have h0 := congrFun hsol.dualResidual_eq_zero i
      simp only [rd, ppmDualResidual_apply, Pi.zero_apply] at h0 ⊢
      simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hp_diff : rp = A *ᵥ (x j - xStar) + δ • (y j - yStar) := by
      ext v
      have h0 := congrFun hsol.primalResidual_eq_zero v
      simp only [rp, ppmPrimalResidual_apply, Pi.zero_apply] at h0 ⊢
      simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hinner_eq : (x j - xStar) ⬝ᵥ rd + (y j - yStar) ⬝ᵥ rp =
        ρ * vecNorm (x j - xStar) ^ 2 + δ * vecNorm (y j - yStar) ^ 2 -
          (x j - xStar) ⬝ᵥ (s j - sStar) := by
      rw [hd_diff, hp_diff, dotProduct_sub, dotProduct_sub, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, vecNorm_sq, vecNorm_sq]
      have hAT : (x j - xStar) ⬝ᵥ (Aᵀ *ᵥ (y j - yStar)) =
          (y j - yStar) ⬝ᵥ (A *ᵥ (x j - xStar)) := by
        rw [dotProduct_comm _ (Aᵀ *ᵥ _), Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
          dotProduct_comm]
      linarith
    have hcomp_ge : -(x j ⬝ᵥ s j) ≤ -((x j - xStar) ⬝ᵥ (s j - sStar)) := by
      have hexp : (x j - xStar) ⬝ᵥ (s j - sStar) =
          x j ⬝ᵥ s j + xStar ⬝ᵥ sStar - x j ⬝ᵥ sStar - xStar ⬝ᵥ s j := by
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
      have hxs1 : 0 ≤ x j ⬝ᵥ sStar :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnbhd.x_pos i).le (hsol.s_nonneg i)
      have hxs2 : 0 ≤ xStar ⬝ᵥ s j :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hsol.x_nonneg i) (hnbhd.s_pos i).le
      rw [hexp, hsol.dotProduct_eq_zero]
      linarith
    have hcs_x : (x j - xStar) ⬝ᵥ rd ≤
        (ρ / 2) * vecNorm (x j - xStar) ^ 2 + (2 * ρ)⁻¹ * vecNorm rd ^ 2 := by
      have h1 := dotProduct_le_vecNorm_mul (x j - xStar) rd
      have hsq : 0 ≤ (ρ * vecNorm (x j - xStar) - vecNorm rd) ^ 2 := sq_nonneg _
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * ρ)
      have hmul : 2 * ρ * ((x j - xStar) ⬝ᵥ rd) ≤
          ρ ^ 2 * vecNorm (x j - xStar) ^ 2 + vecNorm rd ^ 2 := by
        linarith
      have hid1 : 2 * ρ * ((ρ / 2) * vecNorm (x j - xStar) ^ 2 + (2 * ρ)⁻¹ * vecNorm rd ^ 2) =
          ρ ^ 2 * vecNorm (x j - xStar) ^ 2 + vecNorm rd ^ 2 := by
        field_simp [hρ.ne']
      exact le_of_mul_le_mul_left (hmul.trans_eq hid1.symm) (by linarith)
    have hcs_y : (y j - yStar) ⬝ᵥ rp ≤
        (δ / 2) * vecNorm (y j - yStar) ^ 2 + (2 * δ)⁻¹ * vecNorm rp ^ 2 := by
      have h1 := dotProduct_le_vecNorm_mul (y j - yStar) rp
      have hsq : 0 ≤ (δ * vecNorm (y j - yStar) - vecNorm rp) ^ 2 := sq_nonneg _
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * δ)
      have hmul : 2 * δ * ((y j - yStar) ⬝ᵥ rp) ≤
          δ ^ 2 * vecNorm (y j - yStar) ^ 2 + vecNorm rp ^ 2 := by
        linarith
      have hid1 : 2 * δ * ((δ / 2) * vecNorm (y j - yStar) ^ 2 + (2 * δ)⁻¹ * vecNorm rp ^ 2) =
          δ ^ 2 * vecNorm (y j - yStar) ^ 2 + vecNorm rp ^ 2 := by
        field_simp [hδ.ne']
      exact le_of_mul_le_mul_left (hmul.trans_eq hid1.symm) (by linarith)
    linarith
  have hdot_t := ipm_convergence_dotProduct hρ hδ hγBar hγUnder hγUnder1 hγP hγD hσ hσσBar hσBar1
    hinex hseq
  have hrd_t := ipm_convergence_vecNorm_dualResidual hρ hδ hγBar hγUnder hγUnder1 hγP hγD hσ
    hσσBar hσBar1 hinex hseq
  have hrp_t := ipm_convergence_vecNorm_primalResidual hρ hδ hγBar hγUnder hγUnder1 hγP hγD hσ
    hσσBar hσBar1 hinex hseq
  have hrhs_t : Filter.Tendsto (fun j : ℕ ↦
      x j ⬝ᵥ s j +
        (2 * ρ)⁻¹ * vecNorm (ppmDualResidual A c ρ xk (x j) (y j) (s j)) ^ 2 +
        (2 * δ)⁻¹ * vecNorm (ppmPrimalResidual A b δ yk (x j) (y j)) ^ 2)
      Filter.atTop (nhds 0) := by
    have hd2 : Filter.Tendsto
        (fun j : ℕ ↦ (2 * ρ)⁻¹ * vecNorm (ppmDualResidual A c ρ xk (x j) (y j) (s j)) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using
        ((hrd_t.pow 2).const_mul (2 * ρ)⁻¹)
    have hp2 : Filter.Tendsto
        (fun j : ℕ ↦ (2 * δ)⁻¹ * vecNorm (ppmPrimalResidual A b δ yk (x j) (y j)) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using
        ((hrp_t.pow 2).const_mul (2 * δ)⁻¹)
    simpa only [add_zero] using (hdot_t.add hd2).add hp2
  have hnorm_x_sq : Filter.Tendsto (fun j ↦ vecNorm (x j - xStar) ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using hrhs_t.div_const (ρ / 2))
      (fun j ↦ sq_nonneg _) (fun j ↦ ?_)
    rw [le_div_iff₀ (by positivity), mul_comm]
    have hnn_y : 0 ≤ (δ / 2) * vecNorm (y j - yStar) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    linarith [hid j]
  have hnorm_y_sq : Filter.Tendsto (fun j ↦ vecNorm (y j - yStar) ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using hrhs_t.div_const (δ / 2))
      (fun j ↦ sq_nonneg _) (fun j ↦ ?_)
    rw [le_div_iff₀ (by positivity), mul_comm]
    have hnn_x : 0 ≤ (ρ / 2) * vecNorm (x j - xStar) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    linarith [hid j]
  have hnorm_x : Filter.Tendsto (fun j ↦ vecNorm (x j - xStar)) Filter.atTop (nhds 0) := by
    simpa only [Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_zero] using hnorm_x_sq.sqrt
  have hnorm_y : Filter.Tendsto (fun j ↦ vecNorm (y j - yStar)) Filter.atTop (nhds 0) := by
    simpa only [Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_zero] using hnorm_y_sq.sqrt
  have hx_tend : Filter.Tendsto x Filter.atTop (nhds xStar) := by
    rw [tendsto_pi_nhds]; intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_x
      (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using abs_apply_le_vecNorm (x j - xStar) i
  have hy_tend : Filter.Tendsto y Filter.atTop (nhds yStar) := by
    rw [tendsto_pi_nhds]; intro v
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_y
      (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using abs_apply_le_vecNorm (y j - yStar) v
  have hs_tend : Filter.Tendsto s Filter.atTop (nhds sStar) := by
    have hs_eq : ∀ j : ℕ, ∀ i : n,
        s j i = ρ * (x j i - xk i) - (Aᵀ *ᵥ y j) i + c i -
          ppmDualResidual A c ρ xk (x j) (y j) (s j) i := fun j i ↦ by
      simp only [ppmDualResidual_apply]; ring
    have hsStar_eq : ∀ i : n,
        sStar i = ρ * (xStar i - xk i) - (Aᵀ *ᵥ yStar) i + c i - 0 := fun i ↦ by
      have h0 := congrFun (isPPMSolution_iff_ppmNaturalResidual_eq_zero.mp hsol).2.2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
      linarith
    have hrd_pi := ipm_convergence_dualResidual hρ hδ hγBar hγUnder hγUnder1 hγP hγD hσ hσσBar
      hσBar1 hinex hseq
    rw [tendsto_pi_nhds]; intro i
    rw [hsStar_eq i]
    have hxi : Filter.Tendsto (fun j ↦ x j i) Filter.atTop (nhds (xStar i)) :=
      (tendsto_pi_nhds.mp hx_tend) i
    have hyi : Filter.Tendsto (fun j ↦ (Aᵀ *ᵥ y j) i) Filter.atTop (nhds ((Aᵀ *ᵥ yStar) i)) := by
      simp only [Matrix.mulVec, dotProduct]
      have hsum : ∀ (S : Finset m),
          Filter.Tendsto (fun j ↦ ∑ v ∈ S, Aᵀ i v * y j v) Filter.atTop
            (nhds (∑ v ∈ S, Aᵀ i v * yStar v)) := fun S ↦ by
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | @insert v S hv ih =>
          simp only [Finset.sum_insert hv]
          exact (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hy_tend) v)).add ih
      exact hsum Finset.univ
    have hrdi : Filter.Tendsto (fun j ↦ ppmDualResidual A c ρ xk (x j) (y j) (s j) i)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pi_nhds.mp hrd_pi) i
    refine (((((hxi.sub tendsto_const_nhds).const_mul ρ).sub hyi).add
      tendsto_const_nhds).sub hrdi).congr fun j ↦ ?_
    exact (hs_eq j i).symm
  refine ⟨(xStar, yStar, sStar), ⟨hsol, hx_tend, hy_tend, hs_tend⟩, ?_⟩
  rintro sol' ⟨hsol', _⟩
  exact huniq sol' hsol'

end ConvergenceCorollaries

end GlobalConvergence

/-! ### 6. Concrete `K₂` Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on `K₂` (`Fin 2` vertices, `Fin 1` directed edge `0 → 1`) with
`ρ = 1`, `δ = 1`, jointly satisfying `IsProbDist`, `IsBeckmannFeasible`, `InInfeasibleNbhd`,
`IsInexactNewtonStep`, `NotBoundaryPPMSolution` (with a finite orthant-boundary hit `ds 0 < 0`),
and `ipm_well_defined`. -/
theorem exists_k2_ipm_well_defined_witness :
    let src : Fin 1 → Fin 2 := fun _ ↦ 0
    let dst : Fin 1 → Fin 2 := fun _ ↦ 1
    let A : Matrix (Fin 2) (Fin 1) ℝ := graphIncMatrix src dst
    ∃ (ρ₀ ρ₁ : Fin 2 → ℝ) (c xk x s dx ds : Fin 1 → ℝ) (yk y dy ζ : Fin 2 → ℝ)
      (γBar γUnder γP γD σ σBar cInexact αHat : ℝ),
      IsProbDist ρ₀ ∧ IsProbDist ρ₁ ∧ IsBeckmannFeasible A ρ₀ ρ₁ x ∧
        1 < γBar ∧ 0 < γUnder ∧ γUnder < 1 ∧ 0 < γP ∧ 0 < γD ∧
        0 < σ ∧ σ < σBar ∧ σBar < 1 ∧ 0 ≤ cInexact ∧ γP * cInexact < σ ∧
        InInfeasibleNbhd A (ρ₁ - ρ₀) c 1 1 xk yk γBar γUnder γP γD x y s ∧
        IsInexactNewtonStep A (ρ₁ - ρ₀) c 1 1 xk yk x y s σ ζ dx dy ds ∧
        vecNorm ζ ≤ cInexact * (x ⬝ᵥ s) ∧
        NotBoundaryPPMSolution A (ρ₁ - ρ₀) c 1 1 xk yk x y s dx dy ds ∧ (∃ i, ds i < 0) ∧
        0 < αHat ∧ αHat ≤ 1 ∧
        (∀ i, dx i < 0 → αHat < -x i / dx i) ∧ (∀ i, ds i < 0 → αHat < -s i / ds i) ∧
        ∀ α : ℝ, 0 ≤ α → α ≤ αHat →
          IsStepAdmissible A (ρ₁ - ρ₀) c 1 1 xk yk γBar γUnder γP γD σBar
            x y s dx dy ds α := by
  dsimp only
  let src : Fin 1 → Fin 2 := fun _ ↦ 0; let dst : Fin 1 → Fin 2 := fun _ ↦ 1
  let A := graphIncMatrix src dst
  let ρ₀ : Fin 2 → ℝ := fun v ↦ if v = 0 then 1 else 0
  let ρ₁ : Fin 2 → ℝ := fun v ↦ if v = 1 then 1 else 0
  let c : Fin 1 → ℝ := fun _ ↦ 1; let xk : Fin 1 → ℝ := fun _ ↦ 1
  let x : Fin 1 → ℝ := fun _ ↦ 1; let s : Fin 1 → ℝ := fun _ ↦ 2
  let yk : Fin 2 → ℝ := 0; let y : Fin 2 → ℝ := 0; let dx : Fin 1 → ℝ := 0
  let ds : Fin 1 → ℝ := fun _ ↦ -1; let dy : Fin 2 → ℝ := 0; let ζ : Fin 2 → ℝ := 0
  have hAx : A *ᵥ x = ρ₁ - ρ₀ := by
    ext v; fin_cases v <;> simp [A, src, dst, x, ρ₀, ρ₁, Matrix.mulVec, dotProduct]
  have hprimal : ppmPrimalResidual A (ρ₁ - ρ₀) 1 yk x y = 0 := by
    ext v; have hv := congrFun hAx v
    simp only [ppmPrimalResidual_apply, y, yk, Pi.zero_apply, mul_zero, add_zero, hv, sub_self]
  have hdual : ppmDualResidual A c 1 xk x y s = fun _ ↦ -1 := by
    ext j; simp [ppmDualResidual_apply, x, xk, y, s, c]; norm_num
  have hcomp : compMeasure x s = 2 := by rw [compMeasure_eq_div]; simp [x, s, dotProduct]
  have hdot : x ⬝ᵥ s = 2 := by simp [x, s, dotProduct]
  have hnbhd : InInfeasibleNbhd A (ρ₁ - ρ₀) c 1 1 xk yk 2 (1 / 2) 1 1 x y s := by
    have hdn : vecNorm (ppmDualResidual A c 1 xk x y s) = 1 := by
      rw [hdual, vecNorm_def]; simp [dotProduct]
    rw [inInfeasibleNbhd_iff, hprimal, vecNorm_zero, hdn, hcomp, hdot]
    exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, fun _ ↦ by simp only [x, s]; norm_num,
      by norm_num, by norm_num⟩
  have hstep : IsInexactNewtonStep A (ρ₁ - ρ₀) c 1 1 xk yk x y s (1 / 2) ζ dx dy ds := by
    rw [isInexactNewtonStep_iff, rhsDual_def, rhsPrimal_def, hdual, hprimal, neg_zero]
    refine ⟨by ext j; fin_cases j; simp [A, dx, dy, ds],
      by ext v; fin_cases v <;> simp [A, dx, dy, ζ], fun j ↦ ?_⟩
    fin_cases j; simp only [x, s, dx, ds, rhsComp_apply, hcomp]; norm_num
  have hζ : vecNorm ζ ≤ (1 / 4 : ℝ) * (x ⬝ᵥ s) := by
    rw [show ζ = 0 from rfl, vecNorm_zero, hdot]; norm_num
  have hnot : NotBoundaryPPMSolution A (ρ₁ - ρ₀) c 1 1 xk yk x y s dx dy ds := by
    rw [notBoundaryPPMSolution_iff]
    rintro αStar _ _ _ ⟨_, hxi | hsi⟩ hsol
    · simp only [x, dx, Pi.zero_apply, mul_zero, add_zero, one_ne_zero] at hxi
    · have hres := hsol.dualResidual_eq_zero
      rw [ppmDualResidual_step hstep αStar, show αStar = 2 by simp only [s, ds] at hsi; linarith,
        hdual] at hres
      have h0 := congrFun hres 0; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      norm_num at h0
  obtain ⟨αHat, hαHat_pos, hαHat_le1, hbx, hbs, hadm⟩ :=
    ipm_well_defined (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 3 / 4) (by norm_num : (1 : ℝ) * (1 / 4) < 1 / 2)
      hnbhd hstep hζ hnot
  exact ⟨ρ₀, ρ₁, c, xk, x, s, dx, ds, yk, y, dy, ζ, 2, 1 / 2, 1, 1, 1 / 2, 3 / 4, 1 / 4, αHat,
    isProbDist_iff.mpr ⟨fun v ↦ by fin_cases v <;> simp [ρ₀], by simp [ρ₀]⟩,
    isProbDist_iff.mpr ⟨fun v ↦ by fin_cases v <;> simp [ρ₁], by simp [ρ₁]⟩,
    ⟨hAx, fun _ ↦ zero_le_one⟩, by norm_num, by norm_num, by norm_num, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hnbhd, hstep, hζ, hnot, ⟨0, by simp [ds]⟩, hαHat_pos, hαHat_le1, hbx, hbs, hadm⟩

end Witness

end Papers.arxiv_2307_05186
