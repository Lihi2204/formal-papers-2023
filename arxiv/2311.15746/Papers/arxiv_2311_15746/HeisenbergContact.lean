module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.HeisenbergCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic

/-!
# Heisenberg Contact Geometry, Lie Bracket, and Sub-Laplacian Fundamental Solution

Formalization of the symmetric-coordinate Heisenberg contact 1-form $\tau$, commutator identity
$[X, Y] = Z = \partial_z$, sub-Laplacian $\Delta_H = X^2 + Y^2$, and fundamental solution
$U = -k / \rho^2$ (together with the negative check for the alternative $z^2 / 16$ vertical
coefficient).

## Main declarations

- `Papers.arxiv_2311_15746.HeisenbergKepler.tauForm`, `tauForm_vecX`, `tauForm_vecY`,
  `tauForm_vecT`, `mem_ker_tauForm_iff`, `tauForm_symmLeftMul`,
  `mfderiv_symmToNil_mem_horizontalDistribution_iff`.
- `derivX_derivY_sub_derivY_derivX`, `subLaplacian`, `rhoSq`, `keplerPotential`,
  `wrongPotential`, `subLaplacian_keplerPotential_eq_zero`, `subLaplacian_wrongPotential_ne_zero`,
  `differentiableAt_keplerPotential`, `derivX_keplerPotential`, `derivY_keplerPotential`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3, Footnote 1): `tauForm`,
`derivX_derivY_sub_derivY_derivX`, `subLaplacian`, `keplerPotential`, `wrongPotential`,
`subLaplacian_keplerPotential_eq_zero`, `subLaplacian_wrongPotential_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_15746

open Set
open scoped ContDiff Manifold Topology

namespace HeisenbergKepler

/-! ### 1. Contact Structure, Lie Bracket, and Sub-Laplacian Fundamental Solution -/

section ContactAndSubLaplacian

private lemma fderiv_apply_eq_of_hasDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x v : E} {d : F} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) d 0) : fderiv ℝ f x v = d := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt (0 : ℝ) hline).unique hd

private lemma differentiableAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hx : g x ≠ 0) : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hx)

private lemma hasDerivAt_prod_add_smul (p v : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ (p + t • v).1) v.1 0 ∧
      HasDerivAt (fun t : ℝ ↦ (p + t • v).2.1) v.2.1 0 ∧
      HasDerivAt (fun t : ℝ ↦ (p + t • v).2.2) v.2.2 0 :=
  ⟨by simpa [smul_eq_mul] using
      (hasDerivAt_const (0 : ℝ) p.1).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const v.1),
   by simpa [smul_eq_mul] using
      (hasDerivAt_const (0 : ℝ) p.2.1).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1),
   by simpa [smul_eq_mul] using
      (hasDerivAt_const (0 : ℝ) p.2.2).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2)⟩

private lemma differentiableAt_prod3 (p : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1) p ∧
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p ∧
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p :=
  ⟨differentiableAt_fst, differentiableAt_fst.comp p differentiableAt_snd,
    differentiableAt_snd.comp p differentiableAt_snd⟩

/-- Left-invariant contact 1-form `τ = dz + (y dx - x dy) / 2` in symmetric Heisenberg
coordinates on `ℝ × ℝ × ℝ`. -/
noncomputable def tauForm (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (p.2.1 / 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (-p.1 / 2) •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

lemma tauForm_def (p : ℝ × ℝ × ℝ) :
    tauForm p =
      (p.2.1 / 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (-p.1 / 2) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) := by rfl

@[simp, grind =] lemma tauForm_apply (p v : ℝ × ℝ × ℝ) :
    tauForm p v = v.2.2 + (p.2.1 * v.1 - p.1 * v.2.1) / 2 := by
  rw [tauForm_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul]
  ring

/-- The contact 1-form `tauForm p` annihilates `Heisenberg.vecX p`. -/
theorem tauForm_vecX (p : ℝ × ℝ × ℝ) : tauForm p (Heisenberg.vecX p) = 0 := by
  rw [tauForm_apply, Heisenberg.vecX_def]; ring

/-- The contact 1-form `tauForm p` annihilates `Heisenberg.vecY p`. -/
theorem tauForm_vecY (p : ℝ × ℝ × ℝ) : tauForm p (Heisenberg.vecY p) = 0 := by
  rw [tauForm_apply, Heisenberg.vecY_def]; ring

/-- The contact 1-form `tauForm p` pairs to `1` with the Reeb field `Heisenberg.vecT p`. -/
theorem tauForm_vecT (p : ℝ × ℝ × ℝ) : tauForm p (Heisenberg.vecT p) = 1 := by
  rw [tauForm_apply, Heisenberg.vecT_def]; ring

/-- Kernel characterization: `v` lies in `ker (tauForm p)` iff it is a linear combination of
`Heisenberg.vecX p` and `Heisenberg.vecY p`. -/
theorem mem_ker_tauForm_iff (p v : ℝ × ℝ × ℝ) :
    v ∈ LinearMap.ker (tauForm p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) ↔
      ∃ a b : ℝ, v = a • Heisenberg.vecX p + b • Heisenberg.vecY p := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, tauForm_apply]
  constructor
  · intro hv
    refine ⟨v.1, v.2.1, ?_⟩
    ext <;> simp only [Heisenberg.vecX_def, Heisenberg.vecY_def, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
  · rintro ⟨a, b, rfl⟩
    simp only [Heisenberg.vecX_def, Heisenberg.vecY_def, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

/-- Left-invariance of `tauForm` under `Heisenberg.symmLeftMul`. -/
theorem tauForm_symmLeftMul (p q v : ℝ × ℝ × ℝ) :
    tauForm (Heisenberg.symmLeftMul p q) (fderiv ℝ (Heisenberg.symmLeftMul p) q v) =
      tauForm q v := by
  have hdiff : DifferentiableAt ℝ (Heisenberg.symmLeftMul p) q :=
    (Heisenberg.contDiff_symmLeftMul p).differentiable one_ne_zero q
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_prod_add_smul q v
  have ha : HasDerivAt (fun t : ℝ ↦ (Heisenberg.symmLeftMul p (q + t • v)).1) v.1 0 := by
    have heq : (fun t : ℝ ↦ (Heisenberg.symmLeftMul p (q + t • v)).1) =
        fun t ↦ p.1 + (q + t • v).1 := funext fun t ↦ by
      rw [Heisenberg.symmLeftMul_def, Heisenberg.symmMul_fst]
    rw [heq]; exact ((hasDerivAt_const (0 : ℝ) p.1).fun_add h1).congr_deriv (zero_add v.1)
  have hb : HasDerivAt (fun t : ℝ ↦ (Heisenberg.symmLeftMul p (q + t • v)).2.1) v.2.1 0 := by
    have heq : (fun t : ℝ ↦ (Heisenberg.symmLeftMul p (q + t • v)).2.1) =
        fun t ↦ p.2.1 + (q + t • v).2.1 := funext fun t ↦ by
      rw [Heisenberg.symmLeftMul_def, Heisenberg.symmMul_snd_fst]
    rw [heq]; exact ((hasDerivAt_const (0 : ℝ) p.2.1).fun_add h2).congr_deriv (zero_add v.2.1)
  have hc : HasDerivAt (fun t : ℝ ↦ (Heisenberg.symmLeftMul p (q + t • v)).2.2)
      (v.2.2 + (p.1 * v.2.1 - v.1 * p.2.1) / 2) 0 := by
    have heq : (fun t : ℝ ↦ (Heisenberg.symmLeftMul p (q + t • v)).2.2) = fun t ↦
        p.2.2 + (q + t • v).2.2 + (p.1 * (q + t • v).2.1 - (q + t • v).1 * p.2.1) / 2 :=
      funext fun t ↦ by rw [Heisenberg.symmLeftMul_def, Heisenberg.symmMul_snd_snd]
    rw [heq]
    exact (((hasDerivAt_const (0 : ℝ) p.2.2).fun_add h3).fun_add
      (((h2.const_mul p.1).fun_sub (h1.mul_const p.2.1)).div_const 2)).congr_deriv (by ring)
  have hprod : HasDerivAt (fun t : ℝ ↦ Heisenberg.symmLeftMul p (q + t • v))
      (v.1, v.2.1, v.2.2 + (p.1 * v.2.1 - v.1 * p.2.1) / 2) 0 := ha.prodMk (hb.prodMk hc)
  rw [fderiv_apply_eq_of_hasDerivAt hdiff hprod, tauForm_apply, tauForm_apply,
    Heisenberg.symmLeftMul_def, Heisenberg.symmMul_snd_fst, Heisenberg.symmMul_fst]
  ring

/-- The differential of `Heisenberg.symmToNil` sends a tangent vector `v` into
`TauCeti.Nil.horizontalDistribution (Heisenberg.symmToNil p)` iff `tauForm p v = 0`. -/
theorem mfderiv_symmToNil_mem_horizontalDistribution_iff (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg.symmToNil p v ∈
        TauCeti.Nil.horizontalDistribution (Heisenberg.symmToNil p) ↔
      tauForm p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v) = 0 := by
  let xL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let yL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let zL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    xL.prod (yL.prod (zL + (p.2.1 / 2) • xL + (p.1 / 2) • yL))
  have hfderiv : HasFDerivAt
      (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1, q.2.2 + q.1 * q.2.1 / 2)) L p := by
    have hxy := ((xL.hasFDerivAt (x := p)).fun_mul (yL.hasFDerivAt (x := p))).mul_const (2⁻¹ : ℝ)
    have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2 + q.1 * q.2.1 / 2)
        (zL + (p.2.1 / 2) • xL + (p.1 / 2) • yL) p := by
      refine ((zL.hasFDerivAt (x := p)).fun_add hxy).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun w ↦ ?_
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul, xL, yL, zL]
      ring
    exact (xL.hasFDerivAt (x := p)).prodMk ((yL.hasFDerivAt (x := p)).prodMk h3)
  let g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun q ↦ (q.1, q.2.1, q.2.2 + q.1 * q.2.1 / 2)
  have heq : ⇑Heisenberg.symmToNil = TauCeti.Nil.toProd.symm ∘ g := by
    funext q; apply TauCeti.Nil.ext <;> simp [g]
  have hmf : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) g p L := hfderiv.hasMFDerivAt
  have htp : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (TauCeti.Nil.toProd.symm : ℝ × ℝ × ℝ → TauCeti.Nil) (g p) :=
    (TauCeti.Nil.contMDiff_toProd_symm (n := 1)).mdifferentiableAt one_ne_zero
  have hmd_symm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg.symmToNil p := by
    rw [heq]; exact htp.comp p hmf.mdifferentiableAt
  have hmd_tp : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      TauCeti.Nil.toProd (Heisenberg.symmToNil p) :=
    (TauCeti.Nil.contMDiff_toProd (n := 1)).mdifferentiableAt one_ne_zero
  have hcomp_eq : TauCeti.Nil.toProd ∘ Heisenberg.symmToNil = g := funext fun q ↦ by simp [g]
  have heval : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (Heisenberg.symmToNil p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg.symmToNil p v) =
      L (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v) := by
    rw [← TauCeti.Nil.mfderiv_toProd_apply (Heisenberg.symmToNil p),
      ← ContinuousLinearMap.comp_apply, ← mfderiv_comp p hmd_tp hmd_symm, hcomp_eq, hmf.mfderiv]
    rfl
  have hx : (Heisenberg.symmToNil p).x = p.1 := by simp
  rw [TauCeti.Nil.mem_horizontalDistribution_iff, tauForm_apply, hx, heval]
  simp only [L, ContinuousLinearMap.prod_apply, add_apply, smul_apply, xL, yL, zL,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd',
    Function.comp_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- Lie bracket identity `[X, Y] = Z = ∂_z` on `C^2` functions in symmetric Heisenberg
coordinates. -/
theorem derivX_derivY_sub_derivY_derivX {f : (ℝ × ℝ × ℝ) → ℝ} {p : ℝ × ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    Heisenberg.derivX (Heisenberg.derivY f) p - Heisenberg.derivY (Heisenberg.derivX f) p =
      Heisenberg.derivT f p := by
  have hf' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  let xL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let yL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let LX : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod ((-(2⁻¹ : ℝ)) • yL))
  let LY : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod ((2⁻¹ : ℝ) • xL))
  have hX : HasFDerivAt Heisenberg.vecX LX p := by
    have heq : Heisenberg.vecX = fun q ↦ (1, 0, 0) + LX q := funext fun q ↦ by
      ext <;> simp [LX, Heisenberg.vecX_def, yL]; ring
    have h : HasFDerivAt (fun q ↦ (1, 0, 0) + LX q) (0 + LX) p :=
      (hasFDerivAt_const (1, 0, 0) p).fun_add (LX.hasFDerivAt (x := p))
    rw [← heq, zero_add] at h
    exact h
  have hY : HasFDerivAt Heisenberg.vecY LY p := by
    have heq : Heisenberg.vecY = fun q ↦ (0, 1, 0) + LY q := funext fun q ↦ by
      ext <;> simp [LY, Heisenberg.vecY_def, xL]; ring
    have h : HasFDerivAt (fun q ↦ (0, 1, 0) + LY q) (0 + LY) p :=
      (hasFDerivAt_const (0, 1, 0) p).fun_add (LY.hasFDerivAt (x := p))
    rw [← heq, zero_add] at h
    exact h
  have hdY : Heisenberg.derivY f = fun q ↦ fderiv ℝ f q (Heisenberg.vecY q) :=
    funext fun q ↦ Heisenberg.derivY_def f q
  have hdX : Heisenberg.derivX f = fun q ↦ fderiv ℝ f q (Heisenberg.vecX q) :=
    funext fun q ↦ Heisenberg.derivX_def f q
  have hXY : Heisenberg.derivX (Heisenberg.derivY f) p =
      fderiv ℝ (fderiv ℝ f) p (Heisenberg.vecX p) (Heisenberg.vecY p) +
        fderiv ℝ f p (LY (Heisenberg.vecX p)) := by
    rw [Heisenberg.derivX_def, hdY, (hf'.clm_apply hY).fderiv]
    simp [add_comm]
  have hYX : Heisenberg.derivY (Heisenberg.derivX f) p =
      fderiv ℝ (fderiv ℝ f) p (Heisenberg.vecY p) (Heisenberg.vecX p) +
        fderiv ℝ f p (LX (Heisenberg.vecY p)) := by
    rw [Heisenberg.derivY_def, hdX, (hf'.clm_apply hX).fderiv]
    simp [add_comm]
  have hsymm : fderiv ℝ (fderiv ℝ f) p (Heisenberg.vecX p) (Heisenberg.vecY p) =
      fderiv ℝ (fderiv ℝ f) p (Heisenberg.vecY p) (Heisenberg.vecX p) :=
    (hf.isSymmSndFDerivAt (by simp)).eq (Heisenberg.vecX p) (Heisenberg.vecY p)
  have hdiff_vec : LY (Heisenberg.vecX p) - LX (Heisenberg.vecY p) = Heisenberg.vecT p := by
    ext
    · simp [LX, LY, Heisenberg.vecX_def, Heisenberg.vecY_def, Heisenberg.vecT_def]
    · simp [LX, LY, Heisenberg.vecX_def, Heisenberg.vecY_def, Heisenberg.vecT_def]
    · simp [LX, LY, Heisenberg.vecX_def, Heisenberg.vecY_def, Heisenberg.vecT_def, xL, yL]
      norm_num
  rw [hXY, hYX, hsymm, Heisenberg.derivT_def, ← hdiff_vec, map_sub]
  ring

/-- Sub-Laplacian `Δ_H f = X^2 f + Y^2 f` on `ℝ × ℝ × ℝ`. -/
noncomputable def subLaplacian (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Heisenberg.derivX (Heisenberg.derivX f) p + Heisenberg.derivY (Heisenberg.derivY f) p

lemma subLaplacian_def (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    subLaplacian f p =
      Heisenberg.derivX (Heisenberg.derivX f) p + Heisenberg.derivY (Heisenberg.derivY f) p :=
  by rfl

@[simp, grind =] lemma subLaplacian_apply (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    subLaplacian f p =
      Heisenberg.derivX (Heisenberg.derivX f) p + Heisenberg.derivY (Heisenberg.derivY f) p :=
  by rfl

/-- Squared Korányi gauge `ρ(x, y, z)^2 = √((x^2 + y^2)^2 + 16 z^2)`. -/
noncomputable def rhoSq (p : ℝ × ℝ × ℝ) : ℝ :=
  √((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2)

lemma rhoSq_def (p : ℝ × ℝ × ℝ) :
    rhoSq p = √((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2) := by rfl

/-- `rhoSq p` equals the square of `Heisenberg.koranyiNormSymm p`. -/
theorem rhoSq_eq_koranyiNormSymm_sq (p : ℝ × ℝ × ℝ) :
    rhoSq p = Heisenberg.koranyiNormSymm p ^ 2 := by
  rw [rhoSq_def, Heisenberg.koranyiNormSymm_def, Real.sqrt_eq_rpow]
  have hnn : 0 ≤ (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2 := by positivity
  rw [← Real.rpow_natCast (_ ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hnn]
  norm_num

/-- `rhoSq p` is strictly positive away from the origin. -/
theorem rhoSq_pos_of_ne_zero {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) : 0 < rhoSq p := by
  rw [rhoSq_def, Real.sqrt_pos]
  by_contra hle
  push Not at hle
  have hsq1 : 0 ≤ (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ 16 * p.2.2 ^ 2 := by positivity
  have h1 : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 = 0 := by linarith
  have h2 : p.2.2 ^ 2 = 0 := by linarith
  have hxy : p.1 ^ 2 + p.2.1 ^ 2 = 0 := sq_eq_zero_iff.mp h1
  exact hp (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.2.1]))
    (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1])) (sq_eq_zero_iff.mp h2)))

/-- Gravitational Kepler potential `U(x, y, z) = -k / √((x^2 + y^2)^2 + 16 z^2)` on `ℝ^3`. -/
noncomputable def keplerPotential (k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  -k / √((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2)

lemma keplerPotential_def (k : ℝ) (p : ℝ × ℝ × ℝ) :
    keplerPotential k p = -k / √((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2) := by rfl

/-- Expression of `keplerPotential` in terms of `rhoSq`. -/
theorem keplerPotential_eq_neg_div_rhoSq (k : ℝ) (p : ℝ × ℝ × ℝ) :
    keplerPotential k p = -k / rhoSq p := by rfl

/-- Expression of `keplerPotential` in terms of `Heisenberg.koranyiNormSymm`. -/
theorem keplerPotential_eq_neg_div_koranyiNormSymm_sq (k : ℝ) (p : ℝ × ℝ × ℝ) :
    keplerPotential k p = -k / Heisenberg.koranyiNormSymm p ^ 2 := by
  rw [keplerPotential_eq_neg_div_rhoSq, rhoSq_eq_koranyiNormSymm_sq]

/-- Parabolic dilation scaling `keplerPotential k (δ_r p) = keplerPotential k p / r ^ 2`
for `r ≠ 0`. -/
theorem keplerPotential_symmDilation (k : ℝ) {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ × ℝ) :
    keplerPotential k (Heisenberg.symmDilation r p) = keplerPotential k p / r ^ 2 := by
  rw [keplerPotential_def, keplerPotential_def, Heisenberg.symmDilation_fst,
    Heisenberg.symmDilation_snd_fst, Heisenberg.symmDilation_snd_snd]
  have heq : ((r * p.1) ^ 2 + (r * p.2.1) ^ 2) ^ 2 + 16 * (r ^ 2 * p.2.2) ^ 2 =
      (r ^ 2) ^ 2 * ((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2) := by ring
  rw [heq, Real.sqrt_mul (sq_nonneg (r ^ 2)), Real.sqrt_sq (sq_nonneg r)]
  field_simp [hr]

/-- Rotational invariance of `keplerPotential` around the vertical axis. -/
theorem keplerPotential_symmRot (k θ : ℝ) (p : ℝ × ℝ × ℝ) :
    keplerPotential k (Heisenberg.symmRot θ p) = keplerPotential k p := by
  rw [keplerPotential_def, keplerPotential_def, Heisenberg.symmRot_fst,
    Heisenberg.symmRot_snd_fst, Heisenberg.symmRot_snd_snd]
  have hxy : (Real.cos θ * p.1 - Real.sin θ * p.2.1) ^ 2 +
      (Real.sin θ * p.1 + Real.cos θ * p.2.1) ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 := by
    linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * Real.cos_sq_add_sin_sq θ
  rw [hxy]

/-- Alternative potential with vertical coefficient `z^2 / 16` instead of `16 z^2`. -/
noncomputable def wrongPotential (k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  -k / √((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + p.2.2 ^ 2 / 16)

lemma wrongPotential_def (k : ℝ) (p : ℝ × ℝ × ℝ) :
    wrongPotential k p = -k / √((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + p.2.2 ^ 2 / 16) := by rfl

private noncomputable def radialZDenom (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + c * p.2.2 ^ 2

private noncomputable def radialZPotential (c k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  -k / √(radialZDenom c p)

private noncomputable def radialZNumX (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * (p.1 ^ 2 + p.2.1 ^ 2) * p.1 - (c / 2) * p.2.1 * p.2.2

private noncomputable def radialZNumY (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  2 * (p.1 ^ 2 + p.2.1 ^ 2) * p.2.1 + (c / 2) * p.1 * p.2.2

private noncomputable def radialZDerivX (c k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  k * radialZNumX c p / (radialZDenom c p * √(radialZDenom c p))

private noncomputable def radialZDerivY (c k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  k * radialZNumY c p / (radialZDenom c p * √(radialZDenom c p))

private lemma radialZDenom_pos {c : ℝ} (hc : 0 < c) {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    0 < radialZDenom c p := by
  by_contra hle
  push Not at hle
  have hsq1 : 0 ≤ (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ c * p.2.2 ^ 2 := mul_nonneg hc.le (sq_nonneg p.2.2)
  have hle' : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + c * p.2.2 ^ 2 ≤ 0 := hle
  have h1 : (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 = 0 := by linarith
  have h2 : c * p.2.2 ^ 2 = 0 := by linarith
  have hxy : p.1 ^ 2 + p.2.1 ^ 2 = 0 := sq_eq_zero_iff.mp h1
  have hz : p.2.2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hc.ne')
  exact hp (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.2.1]))
    (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1])) hz))

private lemma differentiableAt_radialZDenom (c : ℝ) (p : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ (radialZDenom c) p := by
  obtain ⟨hx, hy, hz⟩ := differentiableAt_prod3 p
  exact (((hx.fun_pow 2).fun_add (hy.fun_pow 2)).fun_pow 2).fun_add
    ((hz.fun_pow 2).const_mul c)

private lemma differentiableAt_radialZPotential {c : ℝ} (hc : 0 < c) (k : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : p ≠ 0) : DifferentiableAt ℝ (radialZPotential c k) p := by
  have hpos := radialZDenom_pos hc hp
  exact differentiableAt_fun_div (differentiableAt_const (-k))
    ((differentiableAt_radialZDenom c p).sqrt hpos.ne') (Real.sqrt_ne_zero'.mpr hpos)

private lemma differentiableAt_radialZDerivX {c : ℝ} (hc : 0 < c) (k : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : p ≠ 0) : DifferentiableAt ℝ (radialZDerivX c k) p := by
  have hpos := radialZDenom_pos hc hp
  obtain ⟨hx, hy, hz⟩ := differentiableAt_prod3 p
  have hnum := ((((hx.fun_pow 2).fun_add (hy.fun_pow 2)).const_mul 2).fun_mul hx).fun_sub
    ((hy.const_mul (c / 2)).fun_mul hz)
  have hden := (differentiableAt_radialZDenom c p).fun_mul
    ((differentiableAt_radialZDenom c p).sqrt hpos.ne')
  exact differentiableAt_fun_div (hnum.const_mul k) hden
    (mul_ne_zero hpos.ne' (Real.sqrt_ne_zero'.mpr hpos))

private lemma differentiableAt_radialZDerivY {c : ℝ} (hc : 0 < c) (k : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : p ≠ 0) : DifferentiableAt ℝ (radialZDerivY c k) p := by
  have hpos := radialZDenom_pos hc hp
  obtain ⟨hx, hy, hz⟩ := differentiableAt_prod3 p
  have hnum := ((((hx.fun_pow 2).fun_add (hy.fun_pow 2)).const_mul 2).fun_mul hy).fun_add
    ((hx.const_mul (c / 2)).fun_mul hz)
  have hden := (differentiableAt_radialZDenom c p).fun_mul
    ((differentiableAt_radialZDenom c p).sqrt hpos.ne')
  exact differentiableAt_fun_div (hnum.const_mul k) hden
    (mul_ne_zero hpos.ne' (Real.sqrt_ne_zero'.mpr hpos))

private lemma hasDerivAt_radialZDenom_line (c : ℝ) (p v : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ radialZDenom c (p + t • v))
      (4 * (p.1 ^ 2 + p.2.1 ^ 2) * (p.1 * v.1 + p.2.1 * v.2.1) + 2 * c * p.2.2 * v.2.2) 0 := by
  obtain ⟨hx, hy, hz⟩ := hasDerivAt_prod_add_smul p v
  have hr2 := (hx.fun_pow 2).fun_add (hy.fun_pow 2)
  refine ((hr2.fun_pow 2).fun_add ((hz.fun_pow 2).const_mul c)).congr_deriv ?_
  simp only [zero_smul, add_zero]; ring

private lemma derivX_radialZPotential {c : ℝ} (hc : 0 < c) (k : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : p ≠ 0) : Heisenberg.derivX (radialZPotential c k) p = radialZDerivX c k p := by
  have hpos := radialZDenom_pos hc hp
  have hsne := Real.sqrt_ne_zero'.mpr hpos
  have hD : HasDerivAt (fun t : ℝ ↦ radialZDenom c (p + t • Heisenberg.vecX p))
      (2 * radialZNumX c p) 0 :=
    (hasDerivAt_radialZDenom_line c p (Heisenberg.vecX p)).congr_deriv (by
      simp only [Heisenberg.vecX_def, radialZNumX]; ring)
  have hpot := (hasDerivAt_const (0 : ℝ) (-k)).fun_div
    (hD.sqrt (by simpa using hpos.ne')) (by simpa using hsne)
  rw [Heisenberg.derivX_def]
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_radialZPotential hc k hp)
    (hpot.congr_deriv ?_)
  simp only [zero_smul, add_zero]
  rw [radialZDerivX]
  field_simp [hpos.ne', hsne]
  rw [Real.sq_sqrt hpos.le]
  ring

private lemma derivY_radialZPotential {c : ℝ} (hc : 0 < c) (k : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : p ≠ 0) : Heisenberg.derivY (radialZPotential c k) p = radialZDerivY c k p := by
  have hpos := radialZDenom_pos hc hp
  have hsne := Real.sqrt_ne_zero'.mpr hpos
  have hD : HasDerivAt (fun t : ℝ ↦ radialZDenom c (p + t • Heisenberg.vecY p))
      (2 * radialZNumY c p) 0 :=
    (hasDerivAt_radialZDenom_line c p (Heisenberg.vecY p)).congr_deriv (by
      simp only [Heisenberg.vecY_def, radialZNumY]; ring)
  have hpot := (hasDerivAt_const (0 : ℝ) (-k)).fun_div
    (hD.sqrt (by simpa using hpos.ne')) (by simpa using hsne)
  rw [Heisenberg.derivY_def]
  refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_radialZPotential hc k hp)
    (hpot.congr_deriv ?_)
  simp only [zero_smul, add_zero]
  rw [radialZDerivY]
  field_simp [hpos.ne', hsne]
  rw [Real.sq_sqrt hpos.le]
  ring

private lemma subLaplacian_radialZPotential {c : ℝ} (hc : 0 < c) (k : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : p ≠ 0) :
    subLaplacian (radialZPotential c k) p =
      k * (((c - 16) / 4) * (p.1 ^ 2 + p.2.1 ^ 2) ^ 3 +
        (c * (16 - c) / 2) * (p.1 ^ 2 + p.2.1 ^ 2) * p.2.2 ^ 2) /
        (radialZDenom c p ^ 2 * √(radialZDenom c p)) := by
  have hpos := radialZDenom_pos hc hp
  have hsne := Real.sqrt_ne_zero'.mpr hpos
  have hsq : √(radialZDenom c p) ^ 2 = radialZDenom c p := Real.sq_sqrt hpos.le
  have hevX : Heisenberg.derivX (radialZPotential c k) =ᶠ[𝓝 p] radialZDerivX c k :=
    Filter.mem_of_superset (isOpen_ne.mem_nhds hp) fun q hq ↦ derivX_radialZPotential hc k hq
  have hevY : Heisenberg.derivY (radialZPotential c k) =ᶠ[𝓝 p] radialZDerivY c k :=
    Filter.mem_of_superset (isOpen_ne.mem_nhds hp) fun q hq ↦ derivY_radialZPotential hc k hq
  have hXX : Heisenberg.derivX (Heisenberg.derivX (radialZPotential c k)) p =
      k * ((6 * p.1 ^ 2 + 2 * p.2.1 ^ 2 + (c / 4) * p.2.1 ^ 2) * radialZDenom c p -
        3 * radialZNumX c p ^ 2) / (radialZDenom c p ^ 2 * √(radialZDenom c p)) := by
    rw [Heisenberg.derivX_def, hevX.fderiv_eq]
    obtain ⟨hx, hy, hz⟩ := hasDerivAt_prod_add_smul p (Heisenberg.vecX p)
    have hnum := ((((hx.fun_pow 2).fun_add (hy.fun_pow 2)).const_mul 2).fun_mul
      hx).fun_sub ((hy.const_mul (c / 2)).fun_mul hz)
    have hD : HasDerivAt (fun t : ℝ ↦ radialZDenom c (p + t • Heisenberg.vecX p))
        (2 * radialZNumX c p) 0 :=
      (hasDerivAt_radialZDenom_line c p (Heisenberg.vecX p)).congr_deriv (by
        simp only [Heisenberg.vecX_def, radialZNumX]; ring)
    have hq := (hnum.const_mul k).fun_div (hD.fun_mul (hD.sqrt (by simpa using hpos.ne')))
      (mul_ne_zero (by simpa using hpos.ne') (by simpa using hsne))
    refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_radialZDerivX hc k hp)
      (hq.congr_deriv ?_)
    simp only [Heisenberg.vecX_def, zero_smul, add_zero]
    field_simp [hpos.ne', hsne]
    rw [hsq]
    dsimp only [radialZNumX, radialZDenom]
    ring
  have hYY : Heisenberg.derivY (Heisenberg.derivY (radialZPotential c k)) p =
      k * ((2 * p.1 ^ 2 + 6 * p.2.1 ^ 2 + (c / 4) * p.1 ^ 2) * radialZDenom c p -
        3 * radialZNumY c p ^ 2) / (radialZDenom c p ^ 2 * √(radialZDenom c p)) := by
    rw [Heisenberg.derivY_def, hevY.fderiv_eq]
    obtain ⟨hx, hy, hz⟩ := hasDerivAt_prod_add_smul p (Heisenberg.vecY p)
    have hnum := ((((hx.fun_pow 2).fun_add (hy.fun_pow 2)).const_mul 2).fun_mul
      hy).fun_add ((hx.const_mul (c / 2)).fun_mul hz)
    have hD : HasDerivAt (fun t : ℝ ↦ radialZDenom c (p + t • Heisenberg.vecY p))
        (2 * radialZNumY c p) 0 :=
      (hasDerivAt_radialZDenom_line c p (Heisenberg.vecY p)).congr_deriv (by
        simp only [Heisenberg.vecY_def, radialZNumY]; ring)
    have hq := (hnum.const_mul k).fun_div (hD.fun_mul (hD.sqrt (by simpa using hpos.ne')))
      (mul_ne_zero (by simpa using hpos.ne') (by simpa using hsne))
    refine fderiv_apply_eq_of_hasDerivAt (differentiableAt_radialZDerivY hc k hp)
      (hq.congr_deriv ?_)
    simp only [Heisenberg.vecY_def, zero_smul, add_zero]
    field_simp [hpos.ne', hsne]
    rw [hsq]
    dsimp only [radialZNumY, radialZDenom]
    ring
  rw [subLaplacian_apply, hXX, hYY]
  simp only [radialZDenom, radialZNumX, radialZNumY]
  field_simp [hpos.ne', hsne]
  ring

/-- Fundamental solution theorem: `keplerPotential k` is `Δ_H`-harmonic away from the origin. -/
theorem subLaplacian_keplerPotential_eq_zero (k : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    subLaplacian (keplerPotential k) p = 0 := by
  have heq : keplerPotential k = radialZPotential 16 k := rfl
  rw [heq, subLaplacian_radialZPotential (by norm_num) k hp]
  norm_num

/-- Coefficient check for the alternative potential with vertical term `z^2 / 16`: its
sub-Laplacian does not vanish at `(1, 0, 1)` when `k = 1`. -/
theorem subLaplacian_wrongPotential_ne_zero :
    subLaplacian (wrongPotential 1) (1, 0, 1) ≠ 0 := by
  have heq : wrongPotential 1 = radialZPotential (1 / 16) 1 := funext fun q ↦ by
    simp [wrongPotential_def, radialZPotential, radialZDenom]; ring_nf
  rw [heq, subLaplacian_radialZPotential (by norm_num) 1 (by simp)]
  have hpos := radialZDenom_pos (c := 1 / 16) (by norm_num) (p := (1, 0, 1)) (by simp)
  rw [div_ne_zero_iff]
  exact ⟨by norm_num, mul_ne_zero (pow_ne_zero 2 hpos.ne') (Real.sqrt_ne_zero'.mpr hpos)⟩


/-- `keplerPotential k` is differentiable away from the origin. -/
theorem differentiableAt_keplerPotential (k : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    DifferentiableAt ℝ (keplerPotential k) p :=
  differentiableAt_radialZPotential (by norm_num) k hp

/-- Horizontal derivative `X (keplerPotential k)` away from the origin. -/
theorem derivX_keplerPotential (k : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    Heisenberg.derivX (keplerPotential k) p =
      (2 * k * p.1 * (p.1 ^ 2 + p.2.1 ^ 2) - 8 * k * p.2.1 * p.2.2) /
        (((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2) *
          √((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2)) := by
  have heq : keplerPotential k = radialZPotential 16 k := rfl
  rw [heq, derivX_radialZPotential (by norm_num) k hp, radialZDerivX, radialZNumX, radialZDenom]
  ring

/-- Horizontal derivative `Y (keplerPotential k)` away from the origin. -/
theorem derivY_keplerPotential (k : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) :
    Heisenberg.derivY (keplerPotential k) p =
      (2 * k * p.2.1 * (p.1 ^ 2 + p.2.1 ^ 2) + 8 * k * p.1 * p.2.2) /
        (((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2) *
          √((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2)) := by
  have heq : keplerPotential k = radialZPotential 16 k := rfl
  rw [heq, derivY_radialZPotential (by norm_num) k hp, radialZDerivY, radialZNumY, radialZDenom]
  ring

end ContactAndSubLaplacian

end HeisenbergKepler

end Papers.arxiv_2311_15746
