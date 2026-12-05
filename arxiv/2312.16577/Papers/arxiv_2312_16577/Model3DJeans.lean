module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. N. Koutsokostas, S. Sypsas, O. Evnin, T.
   P. Horikis, D. J. Frantzeskakis, "Nonlinear instability and solitons in a self-gravitating
   fluid", arXiv:2312.16577 (v1), https://arxiv.org/abs/2312.16577v1, DOI:
   https://doi.org/10.1002/mma.9912. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2312_16577.Model1DRiemann
public import Papers.arxiv_2312_16577.Model3DEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Linearized 3D Jeans Wave Equation, Dispersion Relation, and Growth Rate

Formalization of the linear Jeans instability analysis in Section 2 of G. N. Koutsokostas, S.
Sypsas, O. Evnin, T. P. Horikis, and D. J. Frantzeskakis, *Nonlinear instability and solitons in a
self-gravitating fluid*, `arXiv:2312.16577v1` (compiled source `fluid14.tex`, Section 2, lines
489–545), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16577.linearizedEulerPoisson3D_wave_eq`: reduction of the linearized 3D
  Euler–Poisson system (`4a`–`4c`) to the Klein–Gordon/Jeans wave PDE (`leq`).
- `Papers.arxiv_2312_16577.planeWave3D`, `Papers.arxiv_2312_16577.jeansDispersion3D_iff`: 3D
  plane-wave solutions and the Jeans dispersion relation $\omega^2 = \|\mathbf{k}\|^2 - 1$
  (`ldrj`).
- `Papers.arxiv_2312_16577.jeansGrowthRate`,
  `Papers.arxiv_2312_16577.jeansDispersion_unstable_iff`,
  `Papers.arxiv_2312_16577.jeansDispersion_stable_iff`,
  `Papers.arxiv_2312_16577.jeansGrowthRate_pos_of_abs_lt_one`,
  `Papers.arxiv_2312_16577.jeansGrowthRate_strictAntiOn`,
  `Papers.arxiv_2312_16577.jeansGrowthRate_strictMax_at_zero`,
  `Papers.arxiv_2312_16577.jeansGrowthRate_eq_zero_of_abs_eq_one`,
  `Papers.arxiv_2312_16577.jeansUnstableMode3D`,
  `Papers.arxiv_2312_16577.jeansUnstableMode3D_solves_wave_eq`: Jeans growth rate
  $\mathrm{Im}\,\omega(k) = \sqrt{1 - k^2}$ (`Jgr`), monotonicity on $[0, 1]$ (`Fig. imoF`), and
  exponentially growing Jeans-unstable modes.

## Source correspondence

Formalizes `fluid14.tex` (Section 2, lines 489–545): equations
`\label{leq}`, exponentially growing Jeans modes (lines 512–516),
and Figure `\label{imoF}` (`imomegagas.eps`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16577

open InnerProductSpace
open scoped Gradient Laplacian

private lemma div3D_gradient_eq_laplacian {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ 2 ψ) (r : Vec3) :
    div3D (grad3D ψ) r = (Δ ψ) r := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (v := EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [div3D_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set ei := EuclideanSpace.basisFun (Fin 3) ℝ i
  have h1 : ∀ y : Vec3, inner ℝ (grad3D ψ y) ei = fderiv ℝ ψ y ei :=
    fun y ↦ inner_gradient_left
  have hdiff_grad : DifferentiableAt ℝ (grad3D ψ) r := by
    have hgrad_eq : grad3D ψ = (toDual ℝ Vec3).symm ∘ fderiv ℝ ψ :=
      funext fun y ↦ (toDual ℝ Vec3).injective (by simp [grad3D_apply, toDual_gradient])
    rw [hgrad_eq]
    have hcd : ContDiff ℝ 1 ((toDual ℝ Vec3).symm ∘ fderiv ℝ ψ) :=
      (toDual ℝ Vec3).symm.contDiff.comp (hψ.fderiv_right (by norm_num))
    exact hcd.differentiable (by norm_num) r
  have hd :
      HasFDerivAt (fun y ↦ inner ℝ (grad3D ψ y) ei)
        ((innerSL ℝ ei).comp (fderiv ℝ (grad3D ψ) r)) r := by
    simpa [Function.comp_def] using (innerSL ℝ ei).hasFDerivAt.comp r hdiff_grad.hasFDerivAt
  have hd2 :
      HasFDerivAt (fun y ↦ fderiv ℝ ψ y ei)
        ((ContinuousLinearMap.apply ℝ ℝ ei).comp (fderiv ℝ (fderiv ℝ ψ) r)) r := by
    have hcd_fd : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ ψ) r :=
      hcd_fd.differentiable (by norm_num) r
    exact (ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp r hdiff_fd.hasFDerivAt
  have hfun : (fun y ↦ inner ℝ (grad3D ψ y) ei) = (fun y ↦ fderiv ℝ ψ y ei) := funext h1
  rw [hfun] at hd
  have happ := ContinuousLinearMap.ext_iff.mp (hd.unique hd2) ei
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.apply_apply] at happ
  rw [real_inner_comm, happ]
  exact (iteratedFDeriv_two_apply ψ r ![ei, ei]).symm

private lemma partialT3D_div3D_eq_div3D_partialT3D {U : Vec3 × ℝ → Vec3} (hU : ContDiff ℝ 2 U)
    (r : Vec3) (t : ℝ) :
    partialT3D (fun r' t' ↦ div3D (fun x ↦ U (x, t')) r') r t =
      div3D (fun r' ↦ partialT3D (fun x s ↦ U (x, s)) r' t) r := by
  simp only [partialT3D_apply, div3D_apply]
  have hdiff_U : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hfx :
      ∀ (i : Fin 3) (r' : Vec3) (t' : ℝ),
        inner ℝ (fderiv ℝ (fun x ↦ U (x, t')) r' (EuclideanSpace.basisFun (Fin 3) ℝ i))
          (EuclideanSpace.basisFun (Fin 3) ℝ i) =
        inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (fderiv ℝ U (r', t') (EuclideanSpace.basisFun (Fin 3) ℝ i, 0)) := by
    intro i r' t'
    set ei := EuclideanSpace.basisFun (Fin 3) ℝ i
    have harg : HasFDerivAt (fun x : Vec3 ↦ (x, t')) (ContinuousLinearMap.inl ℝ Vec3 ℝ) r' :=
      (hasFDerivAt_id r').prodMk (hasFDerivAt_const t' r')
    have hcomp := (hU.differentiable (by norm_num) (r', t')).hasFDerivAt.comp r' harg
    have hfd : fderiv ℝ (fun x ↦ U (x, t')) r' ei = fderiv ℝ U (r', t') (ei, 0) := by
      have hfd' : fderiv ℝ (U ∘ fun x : Vec3 ↦ (x, t')) r' =
          (fderiv ℝ U (r', t')).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ) := hcomp.fderiv
      simpa [Function.comp_def] using ContinuousLinearMap.ext_iff.mp hfd' ei
    rw [hfd, real_inner_comm]
  have hterm :
      ∀ i : Fin 3,
        deriv (fun t' ↦ inner ℝ (fderiv ℝ (fun x ↦ U (x, t')) r
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) (EuclideanSpace.basisFun (Fin 3) ℝ i)) t =
        inner ℝ (fderiv ℝ (fun r' ↦ deriv (fun s ↦ U (r', s)) t) r
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    intro i
    set ei := EuclideanSpace.basisFun (Fin 3) ℝ i
    have hft : ∀ r' : Vec3, deriv (fun s ↦ U (r', s)) t = fderiv ℝ U (r', t) (0, 1) := by
      intro r'
      have harg : HasDerivAt (fun s : ℝ ↦ (r', s)) ((0 : Vec3), (1 : ℝ)) t :=
        (hasDerivAt_const t r').prodMk (hasDerivAt_id t)
      exact ((hU.differentiable (by norm_num) (r', t)).hasFDerivAt.comp_hasDerivAt t harg).deriv
    have hL :
        HasDerivAt (fun t' ↦ inner ℝ ei (fderiv ℝ U (r, t') (ei, 0)))
          (inner ℝ ei (fderiv ℝ (fderiv ℝ U) (r, t) (0, 1) (ei, 0))) t := by
      have harg : HasDerivAt (fun t' : ℝ ↦ (r, t')) ((0 : Vec3), (1 : ℝ)) t :=
        (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
      have hd1 :=
        (hdiff_U.differentiable (by norm_num) (r, t)).hasFDerivAt.comp_hasDerivAt t harg
      have hd2 :=
        (ContinuousLinearMap.apply ℝ Vec3 (ei, 0)).hasFDerivAt.comp_hasDerivAt t hd1
      exact (innerSL ℝ ei).hasFDerivAt.comp_hasDerivAt t hd2
    have hR :
        HasFDerivAt (fun r' ↦ fderiv ℝ U (r', t) (0, 1))
          ((ContinuousLinearMap.apply ℝ Vec3 (0, 1)).comp
            ((fderiv ℝ (fderiv ℝ U) (r, t)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ))) r := by
      have harg : HasFDerivAt (fun r' : Vec3 ↦ (r', t)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) r :=
        (hasFDerivAt_id r).prodMk (hasFDerivAt_const t r)
      have hd1 := (hdiff_U.differentiable (by norm_num) (r, t)).hasFDerivAt.comp r harg
      exact (ContinuousLinearMap.apply ℝ Vec3 (0, 1)).hasFDerivAt.comp r hd1
    have hfnL :
        (fun t' ↦ inner ℝ (fderiv ℝ (fun x ↦ U (x, t')) r ei) ei) =
          fun t' ↦ inner ℝ ei (fderiv ℝ U (r, t') (ei, 0)) :=
      funext fun t' ↦ hfx i r t'
    have hfnR : (fun r' ↦ deriv (fun s ↦ U (r', s)) t) = fun r' ↦ fderiv ℝ U (r', t) (0, 1) :=
      funext hft
    rw [hfnL, hL.deriv, hfnR, hR.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.inl_apply]
    have hsymm := (hU.contDiffAt (x := (r, t)).isSymmSndFDerivAt (by norm_num)).eq (0, 1) (ei, 0)
    rw [hsymm, real_inner_comm]
  have hdiff_i :
      ∀ i : Fin 3,
        DifferentiableAt ℝ (fun t' ↦ inner ℝ (fderiv ℝ (fun x ↦ U (x, t')) r
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) (EuclideanSpace.basisFun (Fin 3) ℝ i)) t := by
    intro i
    set ei := EuclideanSpace.basisFun (Fin 3) ℝ i
    have hfn :
        (fun t' ↦ inner ℝ (fderiv ℝ (fun x ↦ U (x, t')) r ei) ei) =
          fun t' ↦ inner ℝ ei (fderiv ℝ U (r, t') (ei, 0)) :=
      funext fun t' ↦ hfx i r t'
    rw [hfn]
    refine (innerSL ℝ ei).differentiableAt.comp t ?_
    have harg : HasDerivAt (fun t' : ℝ ↦ (r, t')) ((0 : Vec3), (1 : ℝ)) t :=
      (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
    have hd1 :=
      (hdiff_U.differentiable (by norm_num) (r, t)).hasFDerivAt.comp_hasDerivAt t harg
    have hd2 :=
      (ContinuousLinearMap.apply ℝ Vec3 (ei, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t hd1
    simpa [Function.comp_def] using hd2.differentiableAt
  have hsum :
      deriv (∑ i ∈ (Finset.univ : Finset (Fin 3)),
        fun t' ↦ inner ℝ (fderiv ℝ (fun x ↦ U (x, t')) r (EuclideanSpace.basisFun (Fin 3) ℝ i))
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) t =
      ∑ i ∈ (Finset.univ : Finset (Fin 3)),
        deriv (fun t' ↦ inner ℝ (fderiv ℝ (fun x ↦ U (x, t')) r
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) (EuclideanSpace.basisFun (Fin 3) ℝ i)) t :=
    deriv_sum (fun i _ ↦ hdiff_i i)
  change deriv (∑ i ∈ (Finset.univ : Finset (Fin 3)),
    fun t' ↦ inner ℝ (fderiv ℝ (fun x ↦ U (x, t')) r (EuclideanSpace.basisFun (Fin 3) ℝ i))
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) t = _
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Any $C^2$ solution $(\rho_1, p_1, \mathbf{u}_1, \Phi_1)$ of the linearized 3D system
(`4a`–`4c`) satisfies the Klein–Gordon/Jeans wave equation
$\partial_t^2 \rho_1 - \Delta \rho_1 - \rho_1 = 0$ (`leq`). -/
theorem linearizedEulerPoisson3D_wave_eq {ρ₁ p₁ : Vec3 → ℝ → ℝ} {u₁ : Vec3 → ℝ → Vec3}
    {Φ₁ : Vec3 → ℝ → ℝ}
    (hlin : LinearizedEulerPoisson3D ρ₁ p₁ u₁ Φ₁)
    (hρ₁_space : ∀ t, ContDiff ℝ 2 (fun r ↦ ρ₁ r t))
    (hΦ₁_space : ∀ t, ContDiff ℝ 2 (fun r ↦ Φ₁ r t))
    (hu₁ : ContDiff ℝ 2 (Function.uncurry u₁)) :
    ∀ r t, partialT3D (partialT3D ρ₁) r t - laplacian3D ρ₁ r t - ρ₁ r t = 0 := by
  obtain ⟨h4a, h4b, h4c, hp1⟩ := hlin
  intro r t
  have h1 : partialT3D ρ₁ r = fun t' ↦ -div3D (fun r' ↦ u₁ r' t') r :=
    funext fun t' ↦ by linarith [h4a r t']
  have h2 :
      partialT3D (partialT3D ρ₁) r t =
        -partialT3D (fun r' t' ↦ div3D (fun x ↦ u₁ x t') r') r t := by
    simp only [partialT3D_apply, h1]; exact deriv.neg
  have hcomm :
      partialT3D (fun r' t' ↦ div3D (fun x ↦ u₁ x t') r') r t =
        div3D (fun r' ↦ partialT3D u₁ r' t) r :=
    partialT3D_div3D_eq_div3D_partialT3D hu₁ r t
  have h3 :
      (fun r' ↦ partialT3D u₁ r' t) =
        fun r' ↦ -grad3D (fun x ↦ p₁ x t) r' - grad3D (fun x ↦ Φ₁ x t) r' :=
    funext fun r' ↦ h4b r' t
  have hp1t : (fun x ↦ p₁ x t) = fun x ↦ ρ₁ x t := funext fun x ↦ hp1 x t
  have hgrad_p : ContDiff ℝ 1 (grad3D (fun x ↦ p₁ x t)) := by
    rw [hp1t]
    have hgrad_eq : grad3D (fun x ↦ ρ₁ x t) = (toDual ℝ Vec3).symm ∘ fderiv ℝ (fun x ↦ ρ₁ x t) :=
      funext fun y ↦ (toDual ℝ Vec3).injective (by simp [grad3D_apply, toDual_gradient])
    rw [hgrad_eq]
    exact (toDual ℝ Vec3).symm.contDiff.comp ((hρ₁_space t).fderiv_right (by norm_num))
  have hgrad_Φ : ContDiff ℝ 1 (grad3D (fun x ↦ Φ₁ x t)) := by
    have hgrad_eq : grad3D (fun x ↦ Φ₁ x t) = (toDual ℝ Vec3).symm ∘ fderiv ℝ (fun x ↦ Φ₁ x t) :=
      funext fun y ↦ (toDual ℝ Vec3).injective (by simp [grad3D_apply, toDual_gradient])
    rw [hgrad_eq]
    exact (toDual ℝ Vec3).symm.contDiff.comp ((hΦ₁_space t).fderiv_right (by norm_num))
  have hdiv_sub :
      div3D (fun r' ↦ -grad3D (fun x ↦ p₁ x t) r' - grad3D (fun x ↦ Φ₁ x t) r') r =
        -div3D (grad3D (fun x ↦ p₁ x t)) r - div3D (grad3D (fun x ↦ Φ₁ x t)) r := by
    simp only [div3D_apply]
    have hsub :
        ∀ i : Fin 3,
          inner ℝ (fderiv ℝ (fun r' ↦ -grad3D (fun x ↦ p₁ x t) r' - grad3D (fun x ↦ Φ₁ x t) r') r
            (EuclideanSpace.basisFun (Fin 3) ℝ i)) (EuclideanSpace.basisFun (Fin 3) ℝ i) =
          -inner ℝ (fderiv ℝ (grad3D (fun x ↦ p₁ x t)) r (EuclideanSpace.basisFun (Fin 3) ℝ i))
            (EuclideanSpace.basisFun (Fin 3) ℝ i) -
          inner ℝ (fderiv ℝ (grad3D (fun x ↦ Φ₁ x t)) r (EuclideanSpace.basisFun (Fin 3) ℝ i))
            (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
      intro i
      have hfd_sub :
          fderiv ℝ (fun r' ↦ -grad3D (fun x ↦ p₁ x t) r' - grad3D (fun x ↦ Φ₁ x t) r') r =
            -fderiv ℝ (grad3D (fun x ↦ p₁ x t)) r - fderiv ℝ (grad3D (fun x ↦ Φ₁ x t)) r := by
        have := fderiv_fun_sub (hgrad_p.differentiable (by norm_num) r).neg
          (hgrad_Φ.differentiable (by norm_num) r)
        rwa [fderiv_neg] at this
      rw [hfd_sub]
      simp [inner_sub_left, inner_neg_left]
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [h2, hcomm, h3, hdiv_sub, hp1t,
    div3D_gradient_eq_laplacian (hρ₁_space t) r,
    div3D_gradient_eq_laplacian (hΦ₁_space t) r]
  have hlapΦ : (Δ (fun x ↦ Φ₁ x t)) r = ρ₁ r t := h4c r t
  have hlapρ : (Δ (fun x ↦ ρ₁ x t)) r = laplacian3D ρ₁ r t := rfl
  rw [hlapΦ, hlapρ]
  ring

/-- Real-valued 3D plane wave
$\rho_1(\mathbf{r}, t) = \mathrm{Re}(A \exp(i(\mathbf{k}\cdot\mathbf{r} - \omega t)))$. -/
@[expose]
noncomputable def planeWave3D (A : ℂ) (k : Vec3) (ω : ℝ) (r : Vec3) (t : ℝ) : ℝ :=
  planeWave1D A 1 ω (inner ℝ k r) t

@[simp]
theorem planeWave3D_apply (A : ℂ) (k : Vec3) (ω : ℝ) (r : Vec3) (t : ℝ) :
    planeWave3D A k ω r t =
      (A * Complex.exp (Complex.I * ((inner ℝ k r - ω * t : ℝ) : ℂ))).re := by
  simp [planeWave3D, planeWave1D_apply]

private lemma partialT3D_partialT3D_planeWave3D (A : ℂ) (k : Vec3) (ω : ℝ) (r : Vec3) (t : ℝ) :
    partialT3D (partialT3D (planeWave3D A k ω)) r t = -(ω ^ 2) * planeWave3D A k ω r t := by
  have h1 : partialT3D (planeWave3D A k ω) r = partialT (planeWave1D A 1 ω) (inner ℝ k r) := rfl
  rw [partialT3D_apply, h1]
  exact partialT_partialT_planeWave1D A 1 ω (inner ℝ k r) t

private lemma laplacian3D_planeWave3D (A : ℂ) (k : Vec3) (ω : ℝ) (r : Vec3) (t : ℝ) :
    laplacian3D (planeWave3D A k ω) r t = -(‖k‖ ^ 2) * planeWave3D A k ω r t := by
  simp only [laplacian3D_apply]
  set F : ℝ → ℝ := fun s ↦ planeWave1D A 1 ω s t
  set q : Vec3 → ℝ := fun r' ↦ inner ℝ k r'
  have hcomp : (fun r' ↦ planeWave3D A k ω r' t) = F ∘ q := rfl
  have hF_cd : ContDiff ℝ 2 F := by
    have hlin : ContDiff ℝ 2 (fun s : ℝ ↦ ((1 * s - ω * t : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_id.const_smul (1 : ℝ)).sub contDiff_const)
    exact Complex.reCLM.contDiff.comp (contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul hlin)))
  have hq_cd : ContDiff ℝ 2 q := (innerSL ℝ k).contDiff
  rw [hcomp, ContDiffAt.laplacian_comp hF_cd.contDiffAt hq_cd.contDiffAt]
  have hgrad_q : ∇ q r = k :=
    (toDual ℝ Vec3).injective (by rw [toDual_gradient]; exact (innerSL ℝ k).fderiv)
  have hlap_q : (Δ q) r = 0 := by
    rw [← div3D_gradient_eq_laplacian hq_cd r]
    have hgrad_const : grad3D q = fun _ ↦ k :=
      funext fun r' ↦ (toDual ℝ Vec3).injective
        (by rw [grad3D_apply, toDual_gradient]; exact (innerSL ℝ k).fderiv)
    rw [hgrad_const]
    simp [div3D_apply]
  have hd2F : deriv (deriv F) (q r) = -F (q r) := by
    change partialX (partialX (planeWave1D A 1 ω)) (q r) t = -F (q r)
    rw [partialX_partialX_planeWave1D]
    dsimp [F]
    ring
  rw [hgrad_q, hlap_q, hd2F]
  dsimp [F, q]
  simp only [planeWave3D_apply, mul_zero, add_zero, one_mul]
  ring

/-- A nontrivial 3D plane wave solves the linearized Klein–Gordon/Jeans PDE (`leq`) if and only
if $\omega^2 = \|\mathbf{k}\|^2 - 1$ (`ldrj`, with dimensionless Jeans wavenumber $k_J = 1$). -/
theorem jeansDispersion3D_iff {A : ℂ} {k : Vec3} {ω : ℝ}
    (hnontriv : ∃ r₀ t₀, planeWave3D A k ω r₀ t₀ ≠ 0) :
    (∀ r t,
      partialT3D (partialT3D (planeWave3D A k ω)) r t -
        laplacian3D (planeWave3D A k ω) r t - planeWave3D A k ω r t = 0) ↔
      ω ^ 2 = ‖k‖ ^ 2 - 1 := by
  have hwave :
      ∀ r t,
        partialT3D (partialT3D (planeWave3D A k ω)) r t -
          laplacian3D (planeWave3D A k ω) r t - planeWave3D A k ω r t =
        (‖k‖ ^ 2 - 1 - ω ^ 2) * planeWave3D A k ω r t := by
    intro r t
    rw [partialT3D_partialT3D_planeWave3D, laplacian3D_planeWave3D]
    ring
  constructor
  · intro hpde
    obtain ⟨r₀, t₀, hne⟩ := hnontriv
    have h0 := hpde r₀ t₀
    rw [hwave r₀ t₀, mul_eq_zero] at h0
    rcases h0 with hdisp | hzero
    · linarith
    · exact False.elim (hne hzero)
  · intro hdisp r t
    rw [hwave r t, hdisp, sub_self, zero_mul]

/-- The linear Jeans instability growth rate
$\mathrm{Im}\omega(k) = \sqrt{1 - k^2}$ (`Jgr`). -/
@[expose]
noncomputable def jeansGrowthRate (k : ℝ) : ℝ :=
  Real.sqrt (1 - k ^ 2)

@[simp]
theorem jeansGrowthRate_apply (k : ℝ) : jeansGrowthRate k = Real.sqrt (1 - k ^ 2) := rfl

/-- The squared frequency $\omega^2 = k^2 - 1$ is strictly negative (linear Jeans instability)
if and only if $|k| < 1$. -/
theorem jeansDispersion_unstable_iff (k : ℝ) : k ^ 2 - 1 < 0 ↔ |k| < 1 := by
  rw [sub_lt_zero, sq_lt_one_iff_abs_lt_one]

/-- The squared frequency $\omega^2 = k^2 - 1$ is nonnegative (linear stability) if and only if
$1 \le |k|$. -/
theorem jeansDispersion_stable_iff (k : ℝ) : 0 ≤ k ^ 2 - 1 ↔ 1 ≤ |k| := by
  rw [← not_lt, jeansDispersion_unstable_iff, not_lt]

/-- Inside the Jeans instability band $|k| < 1$, the growth rate $\sqrt{1 - k^2}$ is strictly
positive and its square equals $1 - k^2$. -/
theorem jeansGrowthRate_pos_of_abs_lt_one {k : ℝ} (hk : |k| < 1) :
    0 < jeansGrowthRate k ∧ jeansGrowthRate k ^ 2 = 1 - k ^ 2 := by
  have h1 : 0 < 1 - k ^ 2 := by
    have := (jeansDispersion_unstable_iff k).mpr hk
    linarith
  exact ⟨Real.sqrt_pos.mpr h1, Real.sq_sqrt h1.le⟩

/-- On $[0, 1]$, the Jeans growth rate $\mathrm{Im}\,\omega(k) = \sqrt{1 - k^2}$ is strictly
decreasing (`Fig. imoF`). -/
theorem jeansGrowthRate_strictAntiOn : StrictAntiOn jeansGrowthRate (Set.Icc 0 1) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  rw [jeansGrowthRate_apply, jeansGrowthRate_apply]
  have hsq : k₁ ^ 2 < k₂ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hk₁.1, abs_of_nonneg hk₂.1]; exact hlt)
  have hnonneg : 0 ≤ 1 - k₂ ^ 2 := by nlinarith [hk₂.1, hk₂.2]
  exact Real.sqrt_lt_sqrt hnonneg (by linarith)

/-- The Jeans growth rate achieves its strict global maximum $1$ at $k = 0$. -/
theorem jeansGrowthRate_strictMax_at_zero {k : ℝ} (hk : k ≠ 0) :
    jeansGrowthRate k < jeansGrowthRate 0 ∧ jeansGrowthRate 0 = 1 := by
  have h0 : jeansGrowthRate 0 = 1 := by simp [jeansGrowthRate]
  refine ⟨?_, h0⟩
  rw [h0, jeansGrowthRate_apply]
  have hlt : 1 - k ^ 2 < 1 := by
    have hpos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    linarith
  exact (Real.sqrt_lt' (by positivity)).mpr (by linarith)

/-- At the Jeans threshold $|k| = 1$, the growth rate vanishes. -/
theorem jeansGrowthRate_eq_zero_of_abs_eq_one {k : ℝ} (hk : |k| = 1) :
    jeansGrowthRate k = 0 := by
  have hk2 : k ^ 2 = 1 := by
    rw [← sq_abs, hk, one_pow]
  simp [jeansGrowthRate, hk2]

/-- Exponentially growing Jeans-unstable 3D mode
$\rho_1(\mathbf{r}, t) = \mathrm{Re}(A \exp(\gamma t + i\,\mathbf{k}\cdot\mathbf{r}))$
(lines 514–516). -/
@[expose]
noncomputable def jeansUnstableMode3D (A : ℂ) (k : Vec3) (γ : ℝ) (r : Vec3) (t : ℝ) : ℝ :=
  (A * Complex.exp (((γ * t : ℝ) : ℂ) + Complex.I * ((inner ℝ k r : ℝ) : ℂ))).re

theorem jeansUnstableMode3D_def :
    jeansUnstableMode3D = fun (A : ℂ) (k : Vec3) (γ : ℝ) (r : Vec3) (t : ℝ) ↦
      (A * Complex.exp (((γ * t : ℝ) : ℂ) + Complex.I * ((inner ℝ k r : ℝ) : ℂ))).re :=
  rfl

@[simp]
theorem jeansUnstableMode3D_apply (A : ℂ) (k : Vec3) (γ : ℝ) (r : Vec3) (t : ℝ) :
    jeansUnstableMode3D A k γ r t =
      (A * Complex.exp (((γ * t : ℝ) : ℂ) + Complex.I * ((inner ℝ k r : ℝ) : ℂ))).re :=
  rfl

private lemma partialT3D_jeansUnstableMode3D (A : ℂ) (k : Vec3) (γ : ℝ) (r : Vec3) (t : ℝ) :
    partialT3D (jeansUnstableMode3D A k γ) r t = jeansUnstableMode3D (A * (γ : ℂ)) k γ r t := by
  simp only [partialT3D_apply, jeansUnstableMode3D_apply]
  have h1 : HasDerivAt (fun t' : ℝ ↦ ((γ * t' : ℝ) : ℂ) + Complex.I * ((inner ℝ k r : ℝ) : ℂ))
      (γ : ℂ) t := by
    have ht : HasDerivAt (fun t' : ℝ ↦ γ * t') γ t := by
      simpa using (hasDerivAt_id t).const_mul γ
    exact ht.ofReal_comp.add_const _
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((h1.cexp).const_mul A)
  change HasDerivAt (jeansUnstableMode3D A k γ r) _ t at h2
  rw [h2.deriv, Complex.reCLM_apply]
  congr 1
  ring

private lemma partialT3D_partialT3D_jeansUnstableMode3D (A : ℂ) (k : Vec3) (γ : ℝ)
    (r : Vec3) (t : ℝ) :
    partialT3D (partialT3D (jeansUnstableMode3D A k γ)) r t =
      γ ^ 2 * jeansUnstableMode3D A k γ r t := by
  have hfun : partialT3D (jeansUnstableMode3D A k γ) = jeansUnstableMode3D (A * (γ : ℂ)) k γ := by
    ext r' t'; exact partialT3D_jeansUnstableMode3D A k γ r' t'
  rw [hfun, partialT3D_jeansUnstableMode3D, jeansUnstableMode3D_apply, jeansUnstableMode3D_apply]
  have halg : A * (γ : ℂ) * (γ : ℂ) = (((γ ^ 2 : ℝ) : ℂ)) * A := by push_cast; ring
  have hre : ((γ ^ 2 : ℝ) : ℂ).re = γ ^ 2 := rfl
  have him : ((γ ^ 2 : ℝ) : ℂ).im = 0 := rfl
  rw [halg, mul_assoc, Complex.mul_re, hre, him]
  ring

private lemma laplacian3D_jeansUnstableMode3D (A : ℂ) (k : Vec3) (γ : ℝ) (r : Vec3) (t : ℝ) :
    laplacian3D (jeansUnstableMode3D A k γ) r t =
      -(‖k‖ ^ 2) * jeansUnstableMode3D A k γ r t := by
  simp only [laplacian3D_apply]
  let Z : ℂ := A * Complex.exp ((γ * t : ℝ) : ℂ)
  have h_eq : (fun r' ↦ jeansUnstableMode3D A k γ r' t) =
      fun r' ↦ planeWave1D Z 1 0 (inner ℝ k r') 0 := by
    ext r'
    simp only [jeansUnstableMode3D_apply, planeWave1D_apply, Z, Complex.exp_add]
    push_cast
    ring_nf
  rw [h_eq]
  have hlap := laplacian3D_planeWave3D Z k 0 r 0
  simp only [laplacian3D_apply, planeWave3D_apply] at hlap
  have h_eq0 : (fun r' ↦ planeWave1D Z 1 0 (inner ℝ k r') 0) =
      fun r' ↦ (Z * Complex.exp (Complex.I * ((inner ℝ k r' - 0 * 0 : ℝ) : ℂ))).re := by
    ext r'; simp [planeWave1D_apply]
  rw [← h_eq0] at hlap
  have h_eq_rev : planeWave1D Z 1 0 (inner ℝ k r) 0 = jeansUnstableMode3D A k γ r t := by
    have := congrFun h_eq r
    simpa [jeansUnstableMode3D_apply] using this.symm
  rw [hlap, ← h_eq_rev, planeWave1D_apply]
  simp

/-- For $|\mathbf{k}| < 1$ with growth rate $\gamma = \mathrm{Im}\,\omega(\|\mathbf{k}\|) =
\sqrt{1 - \|\mathbf{k}\|^2}$, the exponentially growing mode `jeansUnstableMode3D` solves the
linearized 3D Jeans wave PDE (`leq`, lines 512–520). -/
theorem jeansUnstableMode3D_solves_wave_eq (A : ℂ) {k : Vec3} (hk : ‖k‖ < 1) :
    let γ := jeansGrowthRate ‖k‖
    ∀ r t,
      partialT3D (partialT3D (jeansUnstableMode3D A k γ)) r t -
        laplacian3D (jeansUnstableMode3D A k γ) r t -
        jeansUnstableMode3D A k γ r t = 0 := by
  dsimp only
  have hγ2 : jeansGrowthRate ‖k‖ ^ 2 = 1 - ‖k‖ ^ 2 :=
    (jeansGrowthRate_pos_of_abs_lt_one (by simpa [abs_of_nonneg (norm_nonneg k)] using hk)).2
  intro r t
  rw [partialT3D_partialT3D_jeansUnstableMode3D, laplacian3D_jeansUnstableMode3D, hγ2]
  ring

end Papers.arxiv_2312_16577
