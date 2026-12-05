module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Grabovsky, Lev Truskinovsky, "A class
   of nonlinear elasticity problems with no local but many global minimizers",
   arXiv:2301.01870 (v1), https://arxiv.org/abs/2301.01870. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01870.NoMetastability

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multiplicity of Global Minimizers, Free-Boundary Reduction, and Concentric Spheres

This module formalizes Section 4 (`\label{sec:attainment}`, `\eqref{globmin}`–`\eqref{inverse}`,
`\eqref{rotinvsol}`) of Yury Grabovsky and Lev Truskinovsky, *A class of nonlinear elasticity
problems with no local but many global minimizers* (`arXiv:2301.01870v1`), under standard Lean
axioms:

1. **Differential operators and Hadamard Euler–Lagrange reduction (`\eqref{zequil}`,
   `\eqref{LMtrick}`)**:
   - `vecDiv`, `vecLaplacian`, `scalarGrad`, `scalarLaplacian`: divergence, vector Laplacian,
     scalar gradient, and scalar Laplacian on $\mathbb{R}^d$.
   - `gradMatrix_hadamardLinearizedEnergy` and
     `div_piolaKirchhoff_hadamardLinearizedEnergy_eq_zequil`:
     reduction of $\mathrm{Div}\, W_{0,\mathbf{H}}(\mathbf{H}_0 + \nabla\varphi) = 0$ to
     $\mu \Delta \varphi + \nabla \Phi'(\mathrm{Div}\,u) = \mu \nabla(\mathrm{Div}\,\varphi)$
     (`\eqref{zequil}`).
   - `trace_sq_sub_frobInner_eq_two_j2_sub_skew` and `integral_skew_add_phiDeriv_div_eq_zero`:
     algebraic identity $|\mathrm{Div}\,\varphi|^2 - |\nabla\varphi|^2 = 2 J_2(\nabla\varphi) -
     \frac{1}{2}|\nabla\varphi - (\nabla\varphi)^{\mathsf{T}}|^2$ and the integrated-by-parts
     identity `\eqref{LMtrick}`.
2. **Convexity inequality (`\eqref{keyineq}`), gradient symmetry (`\eqref{divcurl}`), volume
   fraction (`\eqref{vf}`), uniqueness outside $(\theta_1, \theta_2)$, and free-boundary Poisson
   equation (`\eqref{inverse}`)**:
   - `integral_phiDeriv_mul_div_nonneg`: Jensen/supporting-hyperplane inequality `\eqref{keyineq}`.
   - `jacobianMatrix_pert_isSymm_ae`: proof that $\nabla\varphi = (\nabla\varphi)^{\mathsf{T}}$ a.e.
   - `volumeFraction_eq_of_two_phase_div` and `div_eq_trace_of_not_mem_Ioo_of_two_phase`:
     volume fraction $\omega = (\mathrm{Tr}\,\mathbf{H}_0 - \theta_2)/(\theta_1 - \theta_2)$
     (`\eqref{vf}`) and uniqueness of the affine minimizer when
     $\mathrm{Tr}\,\mathbf{H}_0 \notin (\theta_1, \theta_2)$.
   - `scalarLaplacian_eq_freeBoundary_poisson`: free-boundary Poisson equation
     $\Delta h = (\theta_1 - \theta_2)(\chi_A - \omega)$ (`\eqref{inverse}`).
3. **Explicit multi-ball solutions (`\eqref{rotinvsol}`, lines 1272–1356)**:
   - Formalized in `Papers.arxiv_2301_01870.ConcentricSpheres` (`concentricSpherePotential`,
     `complementaryShellPotential`, `hashinBallPotential`).
-/

@[expose] public section

namespace Papers.arxiv_2301_01870

open Filter MeasureTheory Metric Set Topology
open scoped Matrix NNReal Topology

/-! ### 1. Differential Operators and Hadamard Equilibrium Reduction (`\eqref{zequil}`) -/

section DifferentialOperators

/-- Divergence $\mathrm{Div}\,\varphi(x) = \mathrm{Tr}(D\varphi(x))$ of a vector field
$\varphi : \mathbb{R}^d \to \mathbb{R}^d$. -/
noncomputable def vecDiv {d : ℕ} (φ : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  (jacobianMatrix φ x).trace

/-- Componentwise vector Laplacian $(\Delta\varphi)_i(x) = \sum_{j=1}^d \partial_j^2 \varphi_i(x)$
of a vector field $\varphi : \mathbb{R}^d \to \mathbb{R}^d$. -/
noncomputable def vecLaplacian {d : ℕ} (φ : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i ↦ ∑ j : Fin d, fderiv ℝ (fun z ↦ jacobianMatrix φ z i j) x (Pi.single j 1)

/-- Euclidean gradient $(\nabla h)_i(x) = \partial_i h(x)$ of a scalar function
$h : \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def scalarGrad {d : ℕ} (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ fderiv ℝ h x (Pi.single i 1)

/-- Definitional formula for `scalarGrad`. -/
lemma scalarGrad_def {d : ℕ} (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    scalarGrad h x = fun i ↦ fderiv ℝ h x (Pi.single i 1) := rfl

/-- Scalar Laplacian $\Delta h(x) = \sum_{i=1}^d \partial_i^2 h(x)$ of a scalar function
$h : \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def scalarLaplacian {d : ℕ} (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun z ↦ scalarGrad h z i) x (Pi.single i 1)

/-- Definitional formula for `scalarLaplacian`. -/
lemma scalarLaplacian_def {d : ℕ} (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    scalarLaplacian h x =
      ∑ i : Fin d, fderiv ℝ (fun z ↦ scalarGrad h z i) x (Pi.single i 1) := rfl

/-- Row-wise divergence $(\mathrm{Div}\,P)_i(x) = \sum_{j=1}^d \partial_j P_{ij}(x)$ of a matrix
field $P : \mathbb{R}^d \to \mathbb{R}^{d \times d}$. -/
noncomputable def matDiv {d : ℕ} (P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ ∑ j : Fin d, fderiv ℝ (fun z ↦ P z i j) x (Pi.single j 1)

/-- The divergence of `scalarGrad h` coincides with `scalarLaplacian h` wherever `scalarGrad h` is
differentiable. -/
theorem vecDiv_scalarGrad_eq_scalarLaplacian {d : ℕ} {h : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hh : DifferentiableAt ℝ (scalarGrad h) x) :
    vecDiv (scalarGrad h) x = scalarLaplacian h x := by
  simp only [vecDiv, scalarLaplacian, jacobianMatrix_apply, Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp
    x hh.hasFDerivAt).fderiv
  have hp' := congr_arg (fun L ↦ L (Pi.single i (1 : ℝ))) hp
  exact hp'.symm

/-- Symmetry of the Hessian matrix $D(\nabla h)(x)$ for a $C^2$ scalar potential $h$. -/
theorem isSymm_jacobianMatrix_scalarGrad {d : ℕ} {h : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hh : ContDiffAt ℝ 2 h x) :
    (jacobianMatrix (scalarGrad h) x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, jacobianMatrix_apply]
  have hdf : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hgrad_diff : DifferentiableAt ℝ (scalarGrad h) x :=
    differentiableAt_pi.mpr fun k ↦ hdf.clm_apply (differentiableAt_const (Pi.single k 1))
  have hproj : ∀ k : Fin d, fderiv ℝ (scalarGrad h) x (Pi.single j 1) k =
      fderiv ℝ (fun z ↦ scalarGrad h z k) x (Pi.single j 1) := by
    intro k
    have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).hasFDerivAt.comp
      x hgrad_diff.hasFDerivAt).fderiv
    have hp' := congr_arg (fun L ↦ L (Pi.single j (1 : ℝ))) hp
    simpa [Function.comp_def] using hp'.symm
  have hproj' : ∀ k : Fin d, fderiv ℝ (scalarGrad h) x (Pi.single i 1) k =
      fderiv ℝ (fun z ↦ scalarGrad h z k) x (Pi.single i 1) := by
    intro k
    have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).hasFDerivAt.comp
      x hgrad_diff.hasFDerivAt).fderiv
    have hp' := congr_arg (fun L ↦ L (Pi.single i (1 : ℝ))) hp
    simpa [Function.comp_def] using hp'.symm
  have h1 : fderiv ℝ (fun z ↦ fderiv ℝ h z (Pi.single i 1)) x (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ h) x (Pi.single j 1) (Pi.single i 1) := by
    have hclm := (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) x)).fderiv
    rw [hclm]
    simp
  have h2 : fderiv ℝ (fun z ↦ fderiv ℝ h z (Pi.single j 1)) x (Pi.single i 1) =
      fderiv ℝ (fderiv ℝ h) x (Pi.single i 1) (Pi.single j 1) := by
    have hclm := (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) x)).fderiv
    rw [hclm]
    simp
  rw [hproj i, hproj' j]
  dsimp only [scalarGrad]
  rw [h1, h2]
  exact ((hh.isSymmSndFDerivAt (by simp)).eq (Pi.single j 1) (Pi.single i 1)).symm

private lemma hasDerivAt_frobInner_devStrain_self {d : ℕ} (hd : 0 < d)
    (H E : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun t : ℝ ↦ Matrix.frobInner (devStrain d (H + t • E)) (devStrain d (H + t • E)))
      (Matrix.frobInner ((H + Hᵀ) - ((2 / (d : ℝ)) * H.trace) • (1 : Matrix (Fin d) (Fin d) ℝ)) E)
      0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hlin : ∀ t : ℝ, devStrain d (H + t • E) = devStrain d H + t • devStrain d E := by
    intro t
    ext i j
    simp only [devStrain_def, linStrain_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have hquad : ∀ t : ℝ,
      Matrix.frobInner (devStrain d (H + t • E)) (devStrain d (H + t • E)) =
        Matrix.frobInner (devStrain d H) (devStrain d H) +
          t * (2 * Matrix.frobInner (devStrain d H) (devStrain d E)) +
          t ^ 2 * Matrix.frobInner (devStrain d E) (devStrain d E) := by
    intro t
    rw [hlin t, Matrix.frobInner_add_left, Matrix.frobInner_add_right, Matrix.frobInner_add_right,
      Matrix.frobInner_smul_left, Matrix.frobInner_smul_right, Matrix.frobInner_smul_left,
      Matrix.frobInner_smul_right, Matrix.frobInner_comm (devStrain d E) (devStrain d H)]
    ring
  have hderiv : HasDerivAt (fun t : ℝ ↦
      Matrix.frobInner (devStrain d H) (devStrain d H) +
        t * (2 * Matrix.frobInner (devStrain d H) (devStrain d E)) +
        t ^ 2 * Matrix.frobInner (devStrain d E) (devStrain d E))
      (2 * Matrix.frobInner (devStrain d H) (devStrain d E)) 0 := by
    have hd1 := ((hasDerivAt_id' (0 : ℝ)).mul_const
      (2 * Matrix.frobInner (devStrain d H) (devStrain d E))).const_add
      (Matrix.frobInner (devStrain d H) (devStrain d H))
    have hd2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const
      (Matrix.frobInner (devStrain d E) (devStrain d E))
    convert hd1.add hd2 using 1
    norm_num
  have hinner : 2 * Matrix.frobInner (devStrain d H) (devStrain d E) =
      Matrix.frobInner ((H
        + Hᵀ) - ((2 / (d : ℝ)) * H.trace) • (1 : Matrix (Fin d) (Fin d) ℝ)) E := by
    simp only [Matrix.frobInner_eq_sum, devStrain_def, linStrain_def, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.trace, Matrix.diag_apply]
    have htr_dev : ∑ i : Fin d, ((1 / 2 : ℝ) * (H i i + H i i) -
        (1 / (d : ℝ)) * (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) * 1) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have h1 : ∑ i : Fin d, (1 / 2 : ℝ) * (H i i + H i i) = ∑ i : Fin d, H i i :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1]
      field_simp [hd_ne]
      ring
    have hsym : ∀ i j : Fin d,
        ((1 / 2 : ℝ) * (H i j + H j i) - (1 / (d : ℝ)) *
          (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) * (if i = j then 1 else 0)) *
          ((1 / 2 : ℝ) * (E i j + E j i)) =
        ((1 / 2 : ℝ) * (H i j + H j i) - (1 / (d : ℝ)) *
          (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) * (if i = j then 1 else 0)) *
          E i j +
        (1 / 2 : ℝ) * (((1 / 2 : ℝ) * (H i j + H j i) -
          (1 / (d : ℝ)) * (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) * (if i = j then 1 else 0)) *
          E j i -
          ((1 / 2 : ℝ) * (H j i + H i j) -
            (1 / (d : ℝ)) * (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) *
              (if j = i then 1 else 0)) * E i j) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp [hij, Ne.symm hij]; ring
    have hdiag : ∑ i : Fin d, ∑ j : Fin d,
        ((1 / 2 : ℝ) * (H i j + H j i) - (1 / (d : ℝ)) *
          (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) * (if i = j then 1 else 0)) *
          ((1 / (d : ℝ)) * (∑ k : Fin d, (1 / 2 : ℝ) * (E k k + E k k)) *
            (if i = j then 1 else 0)) = 0 := by
      have h1 : ∀ i : Fin d, ∑ j : Fin d,
          ((1 / 2 : ℝ) * (H i j + H j i) - (1 / (d : ℝ)) *
            (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) * (if i = j then 1 else 0)) *
            ((1 / (d : ℝ)) * (∑ k : Fin d, (1 / 2 : ℝ) * (E k k + E k k)) *
              (if i = j then 1 else 0)) =
          ((1 / 2 : ℝ) * (H i i + H i i) - (1 / (d : ℝ)) *
            (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) * 1) *
            ((1 / (d : ℝ)) * (∑ k : Fin d, (1 / 2 : ℝ) * (E k k + E k k))) := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      simp_rw [h1, ← Finset.sum_mul, htr_dev, zero_mul]
    calc 2 * ∑ i : Fin d, ∑ j : Fin d,
          ((1 / 2 : ℝ) * (H i j + H j i) - (1 / (d : ℝ)) *
            (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) * (if i = j then 1 else 0)) *
            ((1 / 2 : ℝ) * (E i j + E j i) - (1 / (d : ℝ)) *
              (∑ k : Fin d, (1 / 2 : ℝ) * (E k k + E k k)) * (if i = j then 1 else 0))
        = 2 * (∑ i : Fin d, ∑ j : Fin d,
            ((1 / 2 : ℝ) * (H i j + H j i) - (1 / (d : ℝ)) *
              (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) * (if i = j then 1 else 0)) *
              ((1 / 2 : ℝ) * (E i j + E j i)) -
          ∑ i : Fin d, ∑ j : Fin d,
            ((1 / 2 : ℝ) * (H i j + H j i) - (1 / (d : ℝ)) *
              (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) * (if i = j then 1 else 0)) *
              ((1 / (d : ℝ)) * (∑ k : Fin d, (1 / 2 : ℝ) * (E k k + E k k)) *
                (if i = j then 1 else 0))) := by
            simp only [mul_sub, Finset.sum_sub_distrib]
      _ = 2 * ∑ i : Fin d, ∑ j : Fin d,
            ((1 / 2 : ℝ) * (H i j + H j i) - (1 / (d : ℝ)) *
              (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) * (if i = j then 1 else 0)) *
              E i j := by
            rw [hdiag, sub_zero]
            congr 1
            simp_rw [hsym, Finset.sum_add_distrib]
            have hanti : ∑ i : Fin d, ∑ j : Fin d,
                (1 / 2 : ℝ) * (((1 / 2 : ℝ) * (H i j + H j i) -
                  (1 / (d : ℝ)) * (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) *
                    (if i = j then 1 else 0)) * E j i -
                  ((1 / 2 : ℝ) * (H j i + H i j) -
                    (1 / (d : ℝ)) * (∑ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k)) *
                      (if j = i then 1 else 0)) * E i j) = 0 := by
              simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
              rw [Finset.sum_comm]
              ring
            rw [hanti, add_zero]
      _ = ∑ i : Fin d, ∑ j : Fin d,
            ((H i j + H j i) - (2 / (d : ℝ)) * (∑ k : Fin d, H k k) * (if i = j then 1 else 0)) *
              E i j := by
            have hhalf : ∀ k : Fin d, (1 / 2 : ℝ) * (H k k + H k k) = H k k := fun k ↦ by ring
            simp_rw [hhalf]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hinner]
  exact hderiv.congr_of_eventuallyEq (Eventually.of_forall hquad)

/-- Explicit first Piola–Kirchhoff stress tensor of the linearized Hadamard energy $W_0$:
$$W_{0,\mathbf{H}}(\mathbf{H}) = \left(\Phi'(\mathrm{Tr}\,\mathbf{H})
  - 2\mu\,\mathrm{Tr}\,\mathbf{H}\right)\mathbf{I}_d + \mu(\mathbf{H} + \mathbf{H}^{\mathsf{T}}),$$
where $\Phi(\theta) = f(\theta) + \frac{d-1}{d}\mu\theta^2$. -/
theorem gradMatrix_hadamardLinearizedEnergy {d : ℕ} (hd : 0 < d) {f : ℝ → ℝ} {μ : ℝ}
    {H : Matrix (Fin d) (Fin d) ℝ} {f' : ℝ} (hf : HasDerivAt f f' H.trace) :
    gradMatrix (hadamardLinearizedEnergy d f μ) H =
      ((f' + 2 * (((d : ℝ) - 1) / d) * μ * H.trace) - 2 * μ * H.trace) •
          (1 : Matrix (Fin d) (Fin d) ℝ) +
        μ • (H + Hᵀ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext i j
  let E : Matrix (Fin d) (Fin d) ℝ := Matrix.single i j 1
  have htr_lin : HasDerivAt (fun t : ℝ ↦ (H + t • E).trace) E.trace 0 := by
    have heq : (fun t : ℝ ↦ (H + t • E).trace) = fun t : ℝ ↦ H.trace + t * E.trace := by
      ext t; simp [Matrix.trace_add, Matrix.trace_smul]
    rw [heq]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const E.trace).const_add H.trace
  have hf0 : HasDerivAt f f' (H + (0 : ℝ) • E).trace := by simpa using hf
  have h1 : HasDerivAt (fun t : ℝ ↦ f (H + t • E).trace) (f' * E.trace) 0 := by
    simpa only [Function.comp_def] using hf0.comp (0 : ℝ) htr_lin
  have h2 := (hasDerivAt_frobInner_devStrain_self hd H E).const_mul μ
  have htot : HasDerivAt (fun t : ℝ ↦ hadamardLinearizedEnergy d f μ (H + t • E))
      (f' * E.trace + μ * Matrix.frobInner
        ((H + Hᵀ) - ((2 / (d : ℝ)) * H.trace) • (1 : Matrix (Fin d) (Fin d) ℝ)) E) 0 := by
    convert h1.add h2 using 1
    ext t
    rw [hadamardLinearizedEnergy_def]
    simp
  have hdiff : DifferentiableAt ℝ (hadamardLinearizedEnergy d f μ) H := by
    let gPi : (Fin d → Fin d → ℝ) → ℝ := fun A ↦
      f (∑ k : Fin d, A k k) + μ * ∑ a : Fin d, ∑ b : Fin d,
        ((1 / 2 : ℝ) * (A a b + A b a) -
          (1 / (d : ℝ)) * (∑ k : Fin d, A k k) * (if a = b then 1 else 0)) *
        ((1 / 2 : ℝ) * (A a b + A b a) -
          (1 / (d : ℝ)) * (∑ k : Fin d, A k k) * (if a = b then 1 else 0))
    have hcomp_eq : hadamardLinearizedEnergy d f μ = fun M : Matrix (Fin d) (Fin d) ℝ ↦ gPi M := by
      ext M
      rw [hadamardLinearizedEnergy_def]
      simp only [gPi, Matrix.frobInner_eq_sum, devStrain_def,
        linStrain_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply]
      have hhalf : ∀ k : Fin d, (1 / 2 : ℝ) * (M k k + M k k) = M k k := fun k ↦ by ring
      simp_rw [hhalf]
    let H' : Fin d → Fin d → ℝ := H
    have hgPi_diff : DifferentiableAt ℝ gPi H' := by
      have htrPi : DifferentiableAt ℝ (fun A : Fin d → Fin d → ℝ ↦ ∑ k : Fin d, A k k) H' := by
        fun_prop
      have hfPi : DifferentiableAt ℝ (fun A : Fin d → Fin d → ℝ ↦ f (∑ k : Fin d, A k k)) H' := by
        have hfH : DifferentiableAt ℝ f (∑ k : Fin d, H' k k) := by
          simpa [H', Matrix.trace, Matrix.diag_apply] using hf.differentiableAt
        exact hfH.comp H' htrPi
      have hdevPi : DifferentiableAt ℝ (fun A : Fin d → Fin d → ℝ ↦
          μ * ∑ a : Fin d, ∑ b : Fin d,
            ((1 / 2 : ℝ) * (A a b + A b a) -
              (1 / (d : ℝ)) * (∑ k : Fin d, A k k) * (if a = b then 1 else 0)) *
            ((1 / 2 : ℝ) * (A a b + A b a) -
              (1 / (d : ℝ)) * (∑ k : Fin d, A k k) * (if a = b then 1 else 0))) H' := by
        fun_prop
      exact hfPi.add hdevPi
    rw [hcomp_eq]
    rcases hgPi_diff with ⟨f', hf'⟩
    let fMat : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      { toFun := f'
        map_add' := f'.map_add'
        map_smul' := f'.map_smul'
        cont := f'.cont }
    exact ⟨fMat, hf'⟩
  have hdir := hasDerivAt_add_smul_frobInner_gradMatrix hdiff E
  have heq_deriv : Matrix.frobInner (gradMatrix (hadamardLinearizedEnergy d f μ) H) E =
      f' * E.trace + μ * Matrix.frobInner
        ((H + Hᵀ) - ((2 / (d : ℝ)) * H.trace) • (1 : Matrix (Fin d) (Fin d) ℝ)) E :=
    hdir.unique htot
  have hleft : Matrix.frobInner (gradMatrix (hadamardLinearizedEnergy d f μ) H) E =
      gradMatrix (hadamardLinearizedEnergy d f μ) H i j := by
    simp only [Matrix.frobInner_eq_sum, E, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · intro a _ hai
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hai]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hright : Matrix.frobInner
      ((H + Hᵀ) - ((2 / (d : ℝ)) * H.trace) • (1 : Matrix (Fin d) (Fin d) ℝ)) E =
      (H i j + H j i) - (2 / (d : ℝ)) * H.trace * (if i = j then 1 else 0) := by
    simp only [Matrix.frobInner_eq_sum, E, Matrix.single_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · intro a _ hai
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hai]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have htrE : E.trace = if i = j then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, E, Matrix.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hki : k = i
        · subst hki; simp [Ne.symm hij]
        · simp [Ne.symm hki]
  simp only [hleft, hright, htrE] at heq_deriv
  rw [heq_deriv]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; field_simp [hd_ne]; ring
  · simp only [hij, ↓reduceIte]; ring

/-- Row-wise divergence of the linearized Hadamard first Piola–Kirchhoff stress at
$\mathbf{H}(z) = \mathbf{H}_0 + \nabla\varphi(z)$ for $u(z) = \mathbf{H}_0 z + \varphi(z)$:
$$\mathrm{Div}\,W_{0,\mathbf{H}}(\mathbf{H}_0 + \nabla\varphi) =
\mu\Delta\varphi + \nabla\Phi'(\mathrm{Div}\,u) - \mu\nabla(\mathrm{Div}\,\varphi),$$
where $\Phi(\theta) = f(\theta) + \frac{d-1}{d}\mu\theta^2$. -/
theorem matDiv_piolaKirchhoff_hadamardLinearizedEnergy {d : ℕ} (hd : 0 < d) {f : ℝ → ℝ} (μ : ℝ)
    (H₀ : Matrix (Fin d) (Fin d) ℝ) {φ : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f ((H₀ + jacobianMatrix φ x).trace))
    (hφ : ContDiffAt ℝ 2 φ x) :
    let Φ : ℝ → ℝ := fun θ ↦ f θ + (((d : ℝ) - 1) / d) * μ * θ ^ 2
    let u : (Fin d → ℝ) → Fin d → ℝ := fun z ↦ H₀ *ᵥ z + φ z
    matDiv (fun z ↦ piolaKirchhoff (hadamardLinearizedEnergy d f μ)
      (H₀ + jacobianMatrix φ z)) x =
      μ • vecLaplacian φ x + scalarGrad (fun z ↦ deriv Φ (vecDiv u z)) x -
        μ • scalarGrad (vecDiv φ) x := by
  intro Φ u
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hφ_ev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 φ z := hφ.eventually (by decide)
  have hf_ev : ∀ᶠ θ in 𝓝 ((H₀ + jacobianMatrix φ x).trace), ContDiffAt ℝ 2 f θ :=
    hf.eventually (by decide)
  have hjac_cont : ContinuousAt (jacobianMatrix φ) x := by
    have hfd_cont : ContinuousAt (fderiv ℝ φ) x :=
      (hφ.fderiv_right (m := 1) le_rfl).continuousAt
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ)
      i).continuous.continuousAt.comp (hfd_cont.clm_apply continuousAt_const)
  have htr_cont : ContinuousAt (fun z ↦ (H₀ + jacobianMatrix φ z).trace) x := by
    let trPi : (Fin d → Fin d → ℝ) → ℝ := fun A ↦ H₀.trace + ∑ i : Fin d, A i i
    have htrPi_cont : Continuous trPi := by fun_prop
    have heq_tr : (fun z ↦ (H₀ + jacobianMatrix φ z).trace) =
        fun z ↦ trPi (jacobianMatrix φ z) := by
      ext z; simp [trPi, Matrix.trace, Matrix.diag_apply, Finset.sum_add_distrib]
    rw [heq_tr]
    exact htrPi_cont.continuousAt.comp hjac_cont
  have hfz_ev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 f ((H₀ + jacobianMatrix φ z).trace) :=
    htr_cont.preimage_mem_nhds hf_ev
  have hu_div : ∀ z, DifferentiableAt ℝ φ z → vecDiv u z = H₀.trace + vecDiv φ z := by
    intro z hz
    have hlin : HasFDerivAt (fun w : Fin d → ℝ ↦ H₀ *ᵥ w)
        (Matrix.mulVecLin H₀).toContinuousLinearMap z :=
      (Matrix.mulVecLin H₀).toContinuousLinearMap.hasFDerivAt
    have hfd : fderiv ℝ u z = (Matrix.mulVecLin H₀).toContinuousLinearMap + fderiv ℝ φ z :=
      (hlin.add hz.hasFDerivAt).fderiv
    have hjac : jacobianMatrix u z = H₀ + jacobianMatrix φ z := by
      ext a b
      simp [jacobianMatrix_apply, hfd]
    simp [vecDiv, hjac, Matrix.trace_add]
  have hΦ_deriv : ∀ θ, DifferentiableAt ℝ f θ →
      HasDerivAt Φ (deriv f θ + 2 * (((d : ℝ) - 1) / d) * μ * θ) θ := by
    intro θ hθ
    have hpoly : HasDerivAt (fun t : ℝ ↦ (((d : ℝ) - 1) / d) * μ * t ^ 2)
        (2 * (((d : ℝ) - 1) / d) * μ * θ) θ := by
      convert ((hasDerivAt_pow 2 θ).const_mul ((((d : ℝ) - 1) / d) * μ)) using 1
      ring
    exact hθ.hasDerivAt.add hpoly
  have hP_ev : ∀ i j : Fin d,
      (fun z ↦ piolaKirchhoff (hadamardLinearizedEnergy d f μ)
        (H₀ + jacobianMatrix φ z) i j) =ᶠ[𝓝 x]
      fun z ↦ (deriv Φ (vecDiv u z) - 2 * μ * (H₀.trace + vecDiv φ z)) *
          (if i = j then 1 else 0) +
        μ * (H₀ i j + H₀ j i + jacobianMatrix φ z i j + jacobianMatrix φ z j i) := by
    intro i j
    filter_upwards [hφ_ev, hfz_ev] with z hzφ hzf
    have hzφ1 : DifferentiableAt ℝ φ z := hzφ.differentiableAt (by decide)
    have hzf1 : DifferentiableAt ℝ f ((H₀ + jacobianMatrix φ z).trace) :=
      hzf.differentiableAt (by decide)
    have huz : vecDiv u z = H₀.trace + vecDiv φ z := hu_div z hzφ1
    have htr_eq : (H₀ + jacobianMatrix φ z).trace = vecDiv u z := by
      rw [huz]; simp [vecDiv, Matrix.trace_add]
    have hΦd : deriv Φ (vecDiv u z) =
        deriv f ((H₀ + jacobianMatrix φ z).trace) +
          2 * (((d : ℝ) - 1) / d) * μ * (H₀ + jacobianMatrix φ z).trace := by
      rw [htr_eq]
      exact (hΦ_deriv (vecDiv u z) (htr_eq ▸ hzf1)).deriv
    rw [piolaKirchhoff_def, gradMatrix_hadamardLinearizedEnergy hd hzf1.hasDerivAt,
      hΦd, htr_eq, huz]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
      smul_eq_mul]
    ring
  have hjac_diff : ∀ a b : Fin d, DifferentiableAt ℝ (fun z ↦ jacobianMatrix φ z a b) x := by
    intro a b
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a).differentiableAt.comp
      x (hfd_diff.clm_apply (differentiableAt_const (Pi.single b 1))))
  have hvdiv_diff : DifferentiableAt ℝ (vecDiv φ) x :=
    DifferentiableAt.fun_sum (u := Finset.univ) fun k _ ↦ hjac_diff k k
  have hudiv_diff : DifferentiableAt ℝ (vecDiv u) x := by
    have hev_u : vecDiv u =ᶠ[𝓝 x] fun z ↦ H₀.trace + vecDiv φ z := by
      filter_upwards [hφ_ev] with z hzφ
      exact hu_div z (hzφ.differentiableAt (by decide))
    exact (hev_u.differentiableAt_iff).mpr (hvdiv_diff.const_add H₀.trace)
  have hdΦ_diff : DifferentiableAt ℝ (fun z ↦ deriv Φ (vecDiv u z)) x := by
    have htr_u : vecDiv u x = (H₀ + jacobianMatrix φ x).trace := by
      rw [hu_div x (hφ.differentiableAt (by decide))]
      simp [vecDiv, Matrix.trace_add]
    have hf_c2 : ContDiffAt ℝ 2 f (vecDiv u x) := htr_u.symm ▸ hf
    have hΦ_c2 : ContDiffAt ℝ 2 Φ (vecDiv u x) := hf_c2.add (by fun_prop)
    have hdΦ_c1 : DifferentiableAt ℝ (deriv Φ) (vecDiv u x) :=
      ((hΦ_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const (1 : ℝ))
    exact hdΦ_c1.comp x hudiv_diff
  have hclairaut : ∀ i j : Fin d,
      fderiv ℝ (fun z ↦ jacobianMatrix φ z j i) x (Pi.single j 1) =
        fderiv ℝ (fun z ↦ jacobianMatrix φ z j j) x (Pi.single i 1) := by
    intro i j
    let proj_j := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j
    have hφj : ContDiffAt ℝ 2 (fun z ↦ φ z j) x := proj_j.contDiff.contDiffAt.comp x hφ
    have hfdj : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ φ z j)) x :=
      (hφj.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hjac_eq : ∀ z, ContDiffAt ℝ 2 φ z →
        ∀ a, jacobianMatrix φ z j a = fderiv ℝ (fun w ↦ φ w j) z (Pi.single a 1) := by
      intro z hzφ a
      have hc : HasFDerivAt (fun w ↦ φ w j) (proj_j.comp (fderiv ℝ φ z)) z :=
        proj_j.hasFDerivAt.comp z (hzφ.differentiableAt (by decide)).hasFDerivAt
      have heq_f := congr_arg (fun L ↦ L (Pi.single a (1 : ℝ))) hc.fderiv
      simpa [proj_j, jacobianMatrix_apply] using heq_f.symm
    have hev_j : ∀ a, (fun z ↦ jacobianMatrix φ z j a) =ᶠ[𝓝 x]
        fun z ↦ fderiv ℝ (fun w ↦ φ w j) z (Pi.single a 1) := by
      intro a
      filter_upwards [hφ_ev] with z hzφ
      exact hjac_eq z hzφ a
    have h1 : fderiv ℝ (fun z ↦ jacobianMatrix φ z j i) x (Pi.single j 1) =
        fderiv ℝ (fderiv ℝ (fun z ↦ φ z j)) x (Pi.single j 1) (Pi.single i 1) := by
      rw [(hev_j i).fderiv_eq]
      have hclm := (hfdj.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) x)).fderiv
      rw [hclm]; simp
    have h2 : fderiv ℝ (fun z ↦ jacobianMatrix φ z j j) x (Pi.single i 1) =
        fderiv ℝ (fderiv ℝ (fun z ↦ φ z j)) x (Pi.single i 1) (Pi.single j 1) := by
      rw [(hev_j j).fderiv_eq]
      have hclm := (hfdj.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) x)).fderiv
      rw [hclm]; simp
    rw [h1, h2]
    exact (hφj.isSymmSndFDerivAt (by simp)).eq (Pi.single j 1) (Pi.single i 1)
  ext i
  simp only [matDiv, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun z ↦ piolaKirchhoff (hadamardLinearizedEnergy d f μ)
        (H₀ + jacobianMatrix φ z) i j) x (Pi.single j 1) =
      (fderiv ℝ (fun z ↦ deriv Φ (vecDiv u z)) x (Pi.single j 1) -
          2 * μ * fderiv ℝ (vecDiv φ) x (Pi.single j 1)) * (if i = j then 1 else 0) +
        μ * (fderiv ℝ (fun z ↦ jacobianMatrix φ z i j) x (Pi.single j 1) +
          fderiv ℝ (fun z ↦ jacobianMatrix φ z j j) x (Pi.single i 1)) := by
    intro j
    rw [(hP_ev i j).fderiv_eq]
    have hdA := ((hdΦ_diff.hasFDerivAt.sub
      ((hvdiv_diff.hasFDerivAt.const_add H₀.trace).const_mul (2 * μ))).mul_const
      (if i = j then (1 : ℝ) else 0))
    have hdB := (((hjac_diff i j).hasFDerivAt.const_add (H₀ i j + H₀ j i)).add
      (hjac_diff j i).hasFDerivAt).const_mul μ
    have htot := congr_arg (fun L ↦ L (Pi.single j (1 : ℝ))) (hdA.add hdB).fderiv
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hclairaut i j] at htot
    convert htot using 1
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc]
  have hs1 : ∑ j : Fin d, fderiv ℝ (fun z ↦ deriv Φ (vecDiv u z)) x (Pi.single j 1) *
      (if i = j then (1 : ℝ) else 0) = scalarGrad (fun z ↦ deriv Φ (vecDiv u z)) x i := by
    rw [Finset.sum_eq_single i]
    · simp [scalarGrad]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hs2 : ∑ j : Fin d, fderiv ℝ (vecDiv φ) x (Pi.single j 1) *
      (if i = j then (1 : ℝ) else 0) = scalarGrad (vecDiv φ) x i := by
    rw [Finset.sum_eq_single i]
    · simp [scalarGrad]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hs3 : ∑ j : Fin d, fderiv ℝ (fun z ↦ jacobianMatrix φ z j j) x (Pi.single i 1) =
      scalarGrad (vecDiv φ) x i := by
    have hsum_fd : HasFDerivAt (vecDiv φ)
        (∑ j : Fin d, fderiv ℝ (fun z ↦ jacobianMatrix φ z j j) x) x :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hjac_diff j j).hasFDerivAt
    have h1 := congr_arg (fun L ↦ L (Pi.single i (1 : ℝ))) hsum_fd.fderiv
    simpa only [sum_apply, scalarGrad] using h1.symm
  rw [hs1, hs2, Finset.sum_add_distrib, hs3]
  dsimp only [vecLaplacian]
  ring

/-- **Equilibrium PDE reduction for the linearized Hadamard material (`\eqref{zequil}`)**:
For $u(z) = \mathbf{H}_0 z + \varphi(z)$ and $\Phi(\theta) = f(\theta) + \frac{d-1}{d}\mu\theta^2$,
the divergence-free equilibrium equation
$\mathrm{Div}\,W_{0,\mathbf{H}}(\mathbf{H}_0 + \nabla\varphi) = \mathbf{0}$ is equivalent to
$$\mu \Delta \varphi + \nabla \Phi'(\mathrm{Div}\,u) = \mu \nabla(\mathrm{Div}\,\varphi).$$ -/
theorem div_piolaKirchhoff_hadamardLinearizedEnergy_eq_zequil {d : ℕ} (hd : 0 < d)
    {f : ℝ → ℝ} (μ : ℝ) (H₀ : Matrix (Fin d) (Fin d) ℝ)
    {φ : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f ((H₀ + jacobianMatrix φ x).trace))
    (hφ : ContDiffAt ℝ 2 φ x) :
    let Φ : ℝ → ℝ := fun θ ↦ f θ + (((d : ℝ) - 1) / d) * μ * θ ^ 2
    let u : (Fin d → ℝ) → Fin d → ℝ := fun z ↦ H₀ *ᵥ z + φ z
    matDiv (fun z ↦ piolaKirchhoff (hadamardLinearizedEnergy d f μ)
      (H₀ + jacobianMatrix φ z)) x = 0 ↔
      μ • vecLaplacian φ x + scalarGrad (fun z ↦ deriv Φ (vecDiv u z)) x =
        μ • scalarGrad (vecDiv φ) x := by
  intro Φ u
  rw [matDiv_piolaKirchhoff_hadamardLinearizedEnergy hd μ H₀ hf hφ, sub_eq_zero]

/-- **Algebraic $J_2$ and skew-gradient identity (`\eqref{LMtrick}` integrand, line 1171)**:
$$|\mathrm{Div}\,\varphi|^2 - |\nabla\varphi|^2 =
2 J_2(\nabla\varphi) - \frac{1}{2}|\nabla\varphi - (\nabla\varphi)^{\mathsf{T}}|^2.$$ -/
theorem trace_sq_sub_frobInner_eq_two_j2_sub_skew {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) :
    (G.trace) ^ 2 - Matrix.frobInner G G =
      2 * j2Invariant G - (1 / 2 : ℝ) * Matrix.frobInner (G - Gᵀ) (G - Gᵀ) := by
  have hskew : Matrix.frobInner (G - Gᵀ) (G - Gᵀ) =
      2 * Matrix.frobInner G G - 2 * (G * G).trace := by
    rw [Matrix.frobInner_sub_left, Matrix.frobInner_sub_right, Matrix.frobInner_sub_right,
      Matrix.frobInner_transpose, Matrix.frobInner_comm Gᵀ G]
    have htr : Matrix.frobInner G Gᵀ = (G * G).trace := by
      simp only [Matrix.frobInner_eq_sum, Matrix.transpose_apply, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply]
    rw [htr]
    ring
  rw [j2Invariant_def, hskew]
  ring

/-- **Integrated-by-parts $J_2$ identity (`\eqref{LMtrick}`)**:
From the integrated-by-parts equilibrium identity
$$\int_{\Omega} \left\{\mu\left(|\mathrm{Div}\,\varphi|^2 - |\nabla\varphi|^2\right) -
\Phi'(\mathrm{Div}\,u)\,\mathrm{Div}\,\varphi\right\} dx = 0$$
and the null-Lagrangian identity $\int_{\Omega} J_2(\nabla\varphi)\, dx = 0$, it follows that
$$\int_{\Omega} \left\{\frac{\mu}{2}|\nabla\varphi - (\nabla\varphi)^{\mathsf{T}}|^2 +
\Phi'(\mathrm{Div}\,u)\,\mathrm{Div}\,\varphi\right\} dx = 0.$$ -/
theorem integral_skew_add_phiDeriv_div_eq_zero {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {u φ : (Fin d → ℝ) → (Fin d → ℝ)} {phiDeriv : ℝ → ℝ} {μ : ℝ}
    (hibp : ∫ x in Ω,
      (μ * ((vecDiv φ x) ^ 2 - Matrix.frobInner (jacobianMatrix φ x) (jacobianMatrix φ x)) -
        phiDeriv (vecDiv u x) * vecDiv φ x) = 0)
    (hj2_zero : ∫ x in Ω, j2Invariant (jacobianMatrix φ x) = 0)
    (hskew_int : IntegrableOn
      (fun x ↦ (μ / 2) * Matrix.frobInner
        (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ)
        (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ)) Ω)
    (hj2_int : IntegrableOn (fun x ↦ j2Invariant (jacobianMatrix φ x)) Ω)
    (hphi_int : IntegrableOn (fun x ↦ phiDeriv (vecDiv u x) * vecDiv φ x) Ω) :
    ∫ x in Ω,
      ((μ / 2) * Matrix.frobInner
        (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ)
        (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) +
        phiDeriv (vecDiv u x) * vecDiv φ x) = 0 := by
  have hpoint : ∀ x : Fin d → ℝ,
      μ * ((vecDiv φ x) ^ 2 - Matrix.frobInner (jacobianMatrix φ x) (jacobianMatrix φ x)) -
        phiDeriv (vecDiv u x) * vecDiv φ x =
      (2 * μ) * j2Invariant (jacobianMatrix φ x) -
        ((μ / 2) * Matrix.frobInner
          (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ)
          (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) +
          phiDeriv (vecDiv u x) * vecDiv φ x) := by
    intro x
    dsimp only [vecDiv]
    rw [trace_sq_sub_frobInner_eq_two_j2_sub_skew]
    ring
  have hsum_int : IntegrableOn
      (fun x ↦ (μ / 2) * Matrix.frobInner
        (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ)
        (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) +
        phiDeriv (vecDiv u x) * vecDiv φ x) Ω := hskew_int.add hphi_int
  simp_rw [hpoint] at hibp
  rw [integral_sub (hj2_int.const_mul (2 * μ)) hsum_int,
    integral_const_mul, hj2_zero, mul_zero, zero_sub, neg_eq_zero] at hibp
  exact hibp

end DifferentialOperators

/-! ### 2. Convexity Inequality (`\eqref{keyineq}`), Volume Fraction (`\eqref{vf}`),
and Free-Boundary Poisson Equation (`\eqref{inverse}`) -/

section FreeBoundaryReduction

/-- **Convexity and Jensen inequality (`\eqref{keyineq}`)**:
If $\Phi^{**}$ is globally convex, $\Phi^{**}(\theta) \le \Phi(\theta)$, $\Phi(\mathrm{Div}\,u) =
\Phi^{**}(\mathrm{Div}\,u)$ a.e. on $\Omega$ (`\eqref{helpful}`),
  $\Phi^{**}(\mathrm{Tr}\,\mathbf{H}_0)
\ge \Phi'(\mathrm{Div}\,u)\,\mathrm{Div}\,\varphi + \Phi(\mathrm{Div}\,u)$ a.e. on $\Omega$, and
$\frac{1}{|\Omega|}\int_\Omega \mathrm{Div}\,u\, dx = \mathrm{Tr}\,\mathbf{H}_0$ (`\eqref{thav}`),
  then
$$\int_{\Omega} \Phi'(\mathrm{Div}\,u(x))\,\mathrm{Div}\,\varphi(x)\, dx \ge 0.$$ -/
theorem integral_phiDeriv_mul_div_nonneg {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volume.real Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {u φ : (Fin d → ℝ) → (Fin d → ℝ)} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    {phiPot phiEnv phiDeriv : ℝ → ℝ}
    (henv_conv : ConvexOn ℝ Set.univ phiEnv)
    (henv_cont : Continuous phiEnv)
    (hdiv_rel : ∀ x ∈ Ω, vecDiv u x = H₀.trace + vecDiv φ x)
    (hhelpful : ∀ᵐ x ∂volume.restrict Ω, phiPot (vecDiv u x) = phiEnv (vecDiv u x))
    (htang : ∀ᵐ x ∂volume.restrict Ω,
      phiEnv H₀.trace ≥
        phiDeriv (vecDiv u x) * (H₀.trace - vecDiv u x) + phiPot (vecDiv u x))
    (hmean : (1 / volume.real Ω) * ∫ x in Ω, vecDiv u x = H₀.trace)
    (hdiv_int : IntegrableOn (vecDiv u) Ω)
    (henv_int : IntegrableOn (fun x ↦ phiEnv (vecDiv u x)) Ω)
    (hpair_int : IntegrableOn (fun x ↦ phiDeriv (vecDiv u x) * vecDiv φ x) Ω) :
    0 ≤ ∫ x in Ω, phiDeriv (vecDiv u x) * vecDiv φ x := by
  have hΩ_ne_zero : volume Ω ≠ 0 := by
    intro h0
    rw [Measure.real, h0, ENNReal.toReal_zero] at hΩ_pos
    exact lt_irrefl 0 hΩ_pos
  let μ₀ : Measure (Fin d → ℝ) := (volume Ω)⁻¹ • volume.restrict Ω
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    simp only [μ₀, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hΩ_ne_zero hΩ_fin
  have : IsProbabilityMeasure μ₀ := ⟨hμ₀_univ⟩
  have hdiv_int_μ₀ : Integrable (vecDiv u) μ₀ :=
    hdiv_int.smul_measure (ENNReal.inv_ne_top.mpr hΩ_ne_zero)
  have henv_int_μ₀ : Integrable (fun x ↦ phiEnv (vecDiv u x)) μ₀ :=
    henv_int.smul_measure (ENNReal.inv_ne_top.mpr hΩ_ne_zero)
  have hmean_μ₀ : ∫ x, vecDiv u x ∂μ₀ = H₀.trace := by
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, smul_eq_mul, ← one_div]
    exact hmean
  have hjensen := henv_conv.map_integral_le henv_cont.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ Set.mem_univ _) hdiv_int_μ₀ henv_int_μ₀
  rw [hmean_μ₀, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, smul_eq_mul] at hjensen
  have hpoint : ∀ᵐ x ∂volume.restrict Ω,
      phiEnv (vecDiv u x) - phiEnv H₀.trace ≤ phiDeriv (vecDiv u x) * vecDiv φ x := by
    filter_upwards [ae_restrict_mem hΩ_meas, hhelpful, htang] with x hxΩ hh ht
    have hdiff : H₀.trace - vecDiv u x = -(vecDiv φ x) := by linarith [hdiv_rel x hxΩ]
    rw [hdiff, hh] at ht
    linarith
  have hsub_int : IntegrableOn (fun x ↦ phiEnv (vecDiv u x) - phiEnv H₀.trace) Ω :=
    henv_int.sub (integrableOn_const hΩ_fin)
  have hmono := integral_mono_ae hsub_int hpair_int hpoint
  rw [integral_sub henv_int (integrableOn_const hΩ_fin), setIntegral_const,
    smul_eq_mul] at hmono
  have hjensen' : volume.real Ω * phiEnv H₀.trace ≤ ∫ x in Ω, phiEnv (vecDiv u x) := by
    have h := mul_le_mul_of_nonneg_left hjensen hΩ_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hΩ_pos.ne', one_mul] at h
  linarith

/-- **Gradient symmetry of the equilibrium perturbation (`\eqref{divcurl}`)**:
For $\mu > 0$, combining `\eqref{LMtrick}` and `\eqref{keyineq}` forces
$\nabla\varphi(x) = (\nabla\varphi(x))^{\mathsf{T}}$ for a.e. $x \in \Omega$. -/
theorem jacobianMatrix_pert_isSymm_ae {d : ℕ} {Ω : Set (Fin d → ℝ)}
    {u φ : (Fin d → ℝ) → (Fin d → ℝ)} {phiDeriv : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hLM : ∫ x in Ω,
      ((μ / 2) * Matrix.frobInner
        (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ)
        (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) +
        phiDeriv (vecDiv u x) * vecDiv φ x) = 0)
    (hkey : 0 ≤ ∫ x in Ω, phiDeriv (vecDiv u x) * vecDiv φ x)
    (hskew_int : IntegrableOn
      (fun x ↦ (μ / 2) * Matrix.frobInner
        (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ)
        (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ)) Ω)
    (hphi_int : IntegrableOn (fun x ↦ phiDeriv (vecDiv u x) * vecDiv φ x) Ω) :
    ∀ᵐ x ∂volume.restrict Ω, (jacobianMatrix φ x).IsSymm := by
  rw [integral_add hskew_int hphi_int] at hLM
  have hnonneg : ∀ x : Fin d → ℝ, 0 ≤ (μ / 2) * Matrix.frobInner
      (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ)
      (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) := fun x ↦
    mul_nonneg (by positivity) (Matrix.frobInner_self_nonneg _)
  have hint_le : ∫ x in Ω, (μ / 2) * Matrix.frobInner
      (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ)
      (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) ≤ 0 := by linarith
  have hint_ge : 0 ≤ ∫ x in Ω, (μ / 2) * Matrix.frobInner
      (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ)
      (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) :=
    integral_nonneg_of_ae (Eventually.of_forall hnonneg)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnonneg)
    hskew_int).mp (le_antisymm hint_le hint_ge)
  filter_upwards [hae0] with x hx
  simp only [Pi.zero_apply] at hx
  have hf0 : Matrix.frobInner (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ)
      (jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) = 0 :=
    (mul_eq_zero.mp hx).resolve_left (by positivity)
  rw [Matrix.frobInner_eq_sum] at hf0
  ext i j
  rw [Matrix.transpose_apply, eq_comm, ← sub_eq_zero]
  have hle_j : ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) i j) *
      ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) i j) ≤
      ∑ b : Fin d, ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) i b) *
        ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) i b) :=
    Finset.single_le_sum (f := fun b ↦ ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) i b) *
      ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) i b))
      (fun b _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
  have hle_i : ∑ b : Fin d, ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) i b) *
      ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) i b) ≤
      ∑ a : Fin d, ∑ b : Fin d, ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) a b) *
        ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) a b) :=
    Finset.single_le_sum (f := fun a ↦ ∑ b : Fin d,
      ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) a b) *
        ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) a b))
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  have hnn : 0 ≤ ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) i j) *
      ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) i j) := mul_self_nonneg _
  have hsq0 : ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) i j) *
      ((jacobianMatrix φ x - (jacobianMatrix φ x)ᵀ) i j) = 0 := by linarith
  simpa [Matrix.sub_apply, Matrix.transpose_apply] using mul_self_eq_zero.mp hsq0

/-- **Volume fraction formula (`\eqref{vf}`)**:
If $\mathrm{Div}\,u(x) = \theta_1 \chi_A(x) + \theta_2 \chi_{\Omega \setminus A}(x)$ a.e. on
$\Omega$ ($A \subseteq \Omega$, $\theta_1 \ne \theta_2$) and
$\frac{1}{|\Omega|}\int_\Omega \mathrm{Div}\,u\, dx = \mathrm{Tr}\,\mathbf{H}_0$, then the volume
fraction $\omega = |A|/|\Omega|$ is uniquely determined by
$$\omega = \frac{\mathrm{Tr}\,\mathbf{H}_0 - \theta_2}{\theta_1 - \theta_2}.$$ -/
theorem volumeFraction_eq_of_two_phase_div {d : ℕ} {Ω A : Set (Fin d → ℝ)}
    (hA_sub : A ⊆ Ω) (hA_meas : MeasurableSet A) (hΩ_meas : MeasurableSet Ω)
    (hΩ_pos : 0 < volume.real Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {u : (Fin d → ℝ) → (Fin d → ℝ)} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    {θ₁ θ₂ : ℝ} (hθ_ne : θ₁ ≠ θ₂)
    (htwo : ∀ᵐ x ∂volume.restrict Ω,
      vecDiv u x = θ₁ * A.indicator 1 x + θ₂ * (Ω \ A).indicator 1 x)
    (hmean : (1 / volume.real Ω) * ∫ x in Ω, vecDiv u x = H₀.trace) :
    volume.real A / volume.real Ω = (H₀.trace - θ₂) / (θ₁ - θ₂) := by
  have hA_fin : volume A ≠ ⊤ := ne_top_of_le_ne_top hΩ_fin (measure_mono hA_sub)
  have hdiff_fin : volume (Ω \ A) ≠ ⊤ :=
    ne_top_of_le_ne_top hΩ_fin (measure_mono Set.sdiff_subset)
  have h1 : ∫ x in Ω, θ₁ * A.indicator (1 : (Fin d → ℝ) → ℝ) x = θ₁ * volume.real A := by
    rw [integral_const_mul, integral_indicator hA_meas, Measure.restrict_restrict hA_meas,
      Set.inter_eq_left.mpr hA_sub]
    simp only [setIntegral_const, Pi.one_apply, smul_eq_mul, mul_one]
  have h2 : ∫ x in Ω, θ₂ * (Ω \ A).indicator (1 : (Fin d → ℝ) → ℝ) x =
      θ₂ * volume.real (Ω \ A) := by
    rw [integral_const_mul, integral_indicator (hΩ_meas.diff hA_meas),
      Measure.restrict_restrict (hΩ_meas.diff hA_meas),
      Set.inter_eq_left.mpr Set.sdiff_subset]
    simp only [setIntegral_const, Pi.one_apply, smul_eq_mul, mul_one]
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ_fin⟩
  have h1_int : IntegrableOn (fun x ↦ θ₁ * A.indicator (1 : (Fin d → ℝ) → ℝ) x) Ω :=
    ((integrable_const (1 : ℝ) : Integrable (1 : (Fin d → ℝ) → ℝ) (volume.restrict Ω)).indicator
      hA_meas).const_mul θ₁
  have h2_int : IntegrableOn (fun x ↦ θ₂ * (Ω \ A).indicator (1 : (Fin d → ℝ) → ℝ) x) Ω :=
    ((integrable_const (1 : ℝ) : Integrable (1 : (Fin d → ℝ) → ℝ) (volume.restrict Ω)).indicator
      (hΩ_meas.diff hA_meas)).const_mul θ₂
  have hdiff_real : volume.real (Ω \ A) = volume.real Ω - volume.real A := by
    simp only [Measure.real, measure_sdiff hA_sub hA_meas.nullMeasurableSet hA_fin]
    exact ENNReal.toReal_sub_of_le (measure_mono hA_sub) hΩ_fin
  have hint_eq : ∫ x in Ω, vecDiv u x =
      θ₁ * volume.real A + θ₂ * (volume.real Ω - volume.real A) := by
    rw [integral_congr_ae htwo, integral_add h1_int h2_int, h1, h2, hdiff_real]
  have htrace : H₀.trace * volume.real Ω =
      θ₁ * volume.real A + θ₂ * (volume.real Ω - volume.real A) := by
    rw [← hint_eq, ← hmean]
    field_simp [hΩ_pos.ne']
  have hsub_ne : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr hθ_ne
  rw [div_eq_div_iff hΩ_pos.ne' hsub_ne]
  linarith

/-- **Uniqueness of pure phase outside the binodal interval $(\theta_1, \theta_2)$**:
If $\theta_1 < \theta_2$, $\omega \in [0, 1]$, and $\mathrm{Tr}\,\mathbf{H}_0 =
\omega \theta_1 + (1 - \omega)\theta_2 \notin (\theta_1, \theta_2)$, then either
$\omega = 0$ ($\mathrm{Tr}\,\mathbf{H}_0 = \theta_2$) or $\omega = 1$
($\mathrm{Tr}\,\mathbf{H}_0 = \theta_1$). -/
theorem volumeFraction_boundary_of_not_mem_Ioo {θ₁ θ₂ ω trH : ℝ}
    (hθ : θ₁ < θ₂) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (htr : trH = ω * θ₁ + (1 - ω) * θ₂)
    (hout : trH ∉ Set.Ioo θ₁ θ₂) :
    (ω = 0 ∧ trH = θ₂) ∨ (ω = 1 ∧ trH = θ₁) := by
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hout
  rcases hout with hle | hge
  · have hω_ge : 1 ≤ ω := by nlinarith
    have hω_eq : ω = 1 := le_antisymm hω1 hω_ge
    exact Or.inr ⟨hω_eq, by rw [htr, hω_eq]; ring⟩
  · have hω_le : ω ≤ 0 := by nlinarith
    have hω_eq : ω = 0 := le_antisymm hω_le hω0
    exact Or.inl ⟨hω_eq, by rw [htr, hω_eq]; ring⟩

/-- **Free-boundary Poisson equation (`\eqref{inverse}`)**:
For $u(x) = \mathbf{H}_0 x + \nabla h(x)$ with $\mathrm{Tr}\,\mathbf{H}_0 =
\omega \theta_1 + (1 - \omega)\theta_2$, the two-phase trace condition
$\mathrm{Div}\,u(x) = \theta_1 \chi_A(x)
  + \theta_2 \chi_{\Omega \setminus A}(x)$ ($A \subseteq \Omega$)
is equivalent on $\Omega$ to the free-boundary Poisson equation
$$\Delta h(x) = (\theta_1 - \theta_2)\left(\chi_A(x) - \omega\right).$$ -/
theorem scalarLaplacian_eq_freeBoundary_poisson {d : ℕ} {Ω A : Set (Fin d → ℝ)}
    (hA_sub : A ⊆ Ω) {h : (Fin d → ℝ) → ℝ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    {θ₁ θ₂ ω : ℝ}
    (htr : H₀.trace = ω * θ₁ + (1 - ω) * θ₂)
    {x : Fin d → ℝ} (hx : x ∈ Ω)
    (hgrad_diff : DifferentiableAt ℝ (scalarGrad h) x)
    (hdiv : vecDiv (fun z ↦ H₀ *ᵥ z + scalarGrad h z) x =
      θ₁ * A.indicator 1 x + θ₂ * (Ω \ A).indicator 1 x) :
    scalarLaplacian h x = (θ₁ - θ₂) * (A.indicator 1 x - ω) := by
  have _ := hA_sub
  have hlin_diff : DifferentiableAt ℝ (fun z : Fin d → ℝ ↦ H₀ *ᵥ z) x :=
    H₀.mulVecLin.toContinuousLinearMap.differentiableAt
  have hfd_tot : fderiv ℝ (fun z ↦ H₀ *ᵥ z + scalarGrad h z) x =
      H₀.mulVecLin.toContinuousLinearMap + fderiv ℝ (scalarGrad h) x := by
    change fderiv ℝ ((fun z : Fin d → ℝ ↦ H₀ *ᵥ z) + scalarGrad h) x = _
    rw [fderiv_add hlin_diff hgrad_diff]
    congr 1
    exact H₀.mulVecLin.toContinuousLinearMap.fderiv
  have hvec : vecDiv (fun z ↦ H₀ *ᵥ z + scalarGrad h z) x =
      H₀.trace + scalarLaplacian h x := by
    dsimp only [vecDiv, scalarLaplacian]
    simp only [Matrix.trace, Matrix.diag_apply, jacobianMatrix_apply, hfd_tot,
      add_apply, Pi.add_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply]
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hproj : fderiv ℝ (fun z ↦ scalarGrad h z i) x =
          (ContinuousLinearMap.proj i).comp (fderiv ℝ (scalarGrad h) x) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp x
          hgrad_diff.hasFDerivAt).fderiv
      rw [hproj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  have hdiff_ind : (Ω \ A).indicator (1 : (Fin d → ℝ) → ℝ) x = 1 - A.indicator 1 x := by
    by_cases hxA : x ∈ A
    · have hnot : x ∉ Ω \ A := fun hmem ↦ hmem.2 hxA
      simp [hxA, hnot]
    · have hmem : x ∈ Ω \ A := ⟨hx, hxA⟩
      simp [hxA, hmem]
  rw [hvec, hdiff_ind, htr] at hdiv
  linarith

end FreeBoundaryReduction

end Papers.arxiv_2301_01870
