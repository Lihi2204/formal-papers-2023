module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Kozlov, "Conservation laws of mean
   field games equations", arXiv:2305.06871 (v1), https://arxiv.org/abs/2305.06871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06871.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Variational Formulations and Multi-Dimensional Conservation Laws for MFG Systems

Euler–Lagrange formulations for separable Mean Field Games (MFG) systems in general dimension `d`,
the one-dimensional state-independent specialization, the intermediate variational subclasses
(multi-dimensional state-independent and one-dimensional state-dependent), and the two universal
multi-dimensional conservation laws arising from time-translation and value-shift symmetries.

## Main declarations

- `mpt`, `mpx`, `mgrad`, `mlap`, `mdiv`, `Hp`, `mlap_eq_mdiv_mgrad`, `mpt_mgrad_eq_mpx_mpt`:
  spacetime calculus operators, Laplacian–divergence identity, and Schwarz mixed partial symmetry
  on `ℝ × EuclideanSpace ℝ (Fin d)`.
- `separableMfgF1`, `separableMfgF2`, `IsSeparableMfgSolution`, `separableLagrangian`,
  `separableEulerLagrangeM`, `separableEulerLagrangeU`, `separable_eulerLagrange_eq_mfg`:
  multi-dimensional separable MFG system and its Euler–Lagrange equivalence (Section 2.1).
- `mfgEulerLagrangeM`, `mfgEulerLagrangeU`, `mfg_eulerLagrange_eq_system`: 1D state-independent
  Euler–Lagrange equivalence (Section 2.2).
- `stateIndepMfgF1`, `stateIndepMfgF2`, `stateIndepLagrangian`, `stateIndepEulerLagrangeM`,
  `stateIndepEulerLagrangeU`, `stateIndep_eulerLagrange_eq_mfg`, `oneDimStateDepMfgF1`,
  `oneDimStateDepMfgF2`, `oneDimStateDepLagrangian`, `oneDimStateDepEulerLagrangeM`,
  `oneDimStateDepEulerLagrangeU`, `oneDimStateDep_eulerLagrange_eq_mfg`: other variational cases
  (Section 2.3).
- `separable_conservation_time`, `separable_conservation_valueShift`: multi-dimensional
  conservation laws associated with `X_1 = ∂_t` and `X_2 = ∂_u` (Section 7).

## Source correspondence

Corresponds to Sections 2.1–2.3 and Section 7 of Roman Kozlov, *Conservation laws of mean field
games equations* (`arXiv:2305.06871v1`, `main.tex`, equations
`\label{separable_system}`, and Section 7).
-/

namespace Papers.arxiv_2305_06871

open scoped InnerProductSpace Laplacian Gradient

public section

/-! ### Multi-Dimensional Spacetime Calculus Operators -/

/-- Time partial derivative `∂_t g` on `ℝ × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def mpt {d : ℕ} (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s : ℝ ↦ g (s, q.2)) q.1

/-- Spatial `i`-th partial derivative `∂_{x_i} g` on `ℝ × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def mpx {d : ℕ} (i : Fin d) (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s : ℝ ↦ g (q.1, q.2 + s • EuclideanSpace.single i (1 : ℝ))) 0

/-- Spatial gradient `∇_x g` on `ℝ × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def mgrad {d : ℕ} (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun y ↦ g (q.1, y)) q.2

/-- Spatial Laplacian `Δ_x g` on `ℝ × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def mlap {d : ℕ} (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ (fun y ↦ g (q.1, y)) q.2

/-- Spatial divergence `div_x V = ∑ i, ∂_{x_i} (V_i)` on `ℝ × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def mdiv {d : ℕ} (V : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, mpx i (fun r ↦ V r i) q

/-- Momentum gradient `H_p(x, p) = ∇_p H(x, p)` of a Hamiltonian `H(x, p)`. -/
noncomputable def Hp {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (H x) p

@[simp] lemma mpt_apply {d : ℕ} (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : mpt g (t, x) = deriv (fun s : ℝ ↦ g (s, x)) t := by rfl

@[simp] lemma mpx_apply {d : ℕ} (i : Fin d) (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mpx i g (t, x) = deriv (fun s : ℝ ↦ g (t, x + s • EuclideanSpace.single i (1 : ℝ))) 0 := by rfl

@[simp] lemma mgrad_apply {d : ℕ} (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : mgrad g (t, x) = gradient (fun y ↦ g (t, y)) x := by rfl

@[simp] lemma mlap_apply {d : ℕ} (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : mlap g (t, x) = Δ (fun y ↦ g (t, y)) x := by rfl

@[simp] lemma mdiv_apply {d : ℕ} (V : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : ℝ × EuclideanSpace ℝ (Fin d)) : mdiv V q = ∑ i : Fin d, mpx i (fun r ↦ V r i) q := by rfl

@[simp] lemma Hp_apply {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x p : EuclideanSpace ℝ (Fin d)) : Hp H x p = gradient (H x) p := by rfl

private lemma hasDerivAt_shift_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x

private lemma hasDerivAt_prod_shift_single {d : ℕ} (q : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt (fun s : ℝ ↦ (q.1, q.2 + s • EuclideanSpace.single i (1 : ℝ)))
      ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) 0 :=
  (hasDerivAt_const (0 : ℝ) q.1).prodMk (hasDerivAt_shift_single q.2 i)

private lemma hasDerivAt_mpx_scalar {d : ℕ} {i : Fin d} {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g q) :
    HasDerivAt (fun s : ℝ ↦ g (q.1, q.2 + s • EuclideanSpace.single i (1 : ℝ))) (mpx i g q) 0 := by
  have h0 : (q.1, q.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = q := by simp
  exact ((h0.symm ▸ hg).comp (g := g) 0
    (hasDerivAt_prod_shift_single q i).differentiableAt).hasDerivAt

private lemma hasDerivAt_mpx_coord {d : ℕ} {i : Fin d}
    {V : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ V q) :
    HasDerivAt (fun s : ℝ ↦ V (q.1, q.2 + s • EuclideanSpace.single i (1 : ℝ)) i)
      (mpx i (fun r ↦ V r i) q) 0 := by
  have h0 : (q.1, q.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = q := by simp
  have hVc := (h0.symm ▸ hV).comp (g := V) 0 (hasDerivAt_prod_shift_single q i).differentiableAt
  exact ((PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin d ↦ ℝ) i).differentiableAt.comp 0 hVc).hasDerivAt

private lemma mdiv_smul_add {d : ℕ} (c : ℝ)
    {V W : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ V q) (hW : DifferentiableAt ℝ W q) :
    mdiv (fun r ↦ c • V r + W r) q = c * mdiv V q + mdiv W q := by
  rw [mdiv_apply, mdiv_apply, mdiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let sh (s : ℝ) : ℝ × EuclideanSpace ℝ (Fin d) := (q.1, q.2 + s • EuclideanSpace.single i (1 : ℝ))
  have hfun : (fun s : ℝ ↦ (c • V (sh s) + W (sh s)) i) = fun s : ℝ ↦ c * V (sh s) i + W (sh s) i :=
    funext fun _ ↦ by simp [PiLp.add_apply, PiLp.smul_apply]
  rw [mpx, hfun]
  exact (((hasDerivAt_mpx_coord (i := i) hV).const_mul c).fun_add
    (hasDerivAt_mpx_coord (i := i) hW)).deriv

private lemma deriv_mfg_m_slot {F : ℝ → ℝ} {a b c m f : ℝ} (hF : HasDerivAt F f m) :
    deriv (fun m' : ℝ ↦ -m' * a + b + m' * c - F m') m = -a + c - f := by
  have h1 : HasDerivAt (fun m' : ℝ ↦ -m' * a) (-a) m := by
    simpa using (hasDerivAt_id m).neg.mul_const a
  have h2 : HasDerivAt (fun m' : ℝ ↦ m' * c) c m := by simpa using (hasDerivAt_id m).mul_const c
  exact (((h1.add_const b).fun_add h2).fun_sub hF).deriv

private lemma deriv_mfg_ut_slot (m b c d ut : ℝ) :
    deriv (fun ut' : ℝ ↦ -m * ut' + b + c - d) ut = -m := by
  have h1 : HasDerivAt (fun ut' : ℝ ↦ -m * ut') (-m) ut := by
    simpa using (hasDerivAt_id ut).const_mul (-m)
  exact (((h1.add_const b).add_const c).sub_const d).deriv

/-- Time partial derivative `mpt` expressed via the Fréchet derivative along `(1, 0)`. -/
theorem mpt_eq_fderiv {d : ℕ} {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g q) :
    mpt g q = fderiv ℝ g q (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, q.2)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact (hg.hasFDerivAt.comp_hasDerivAt q.1 h1).deriv

/-- Spatial partial derivative `mpx i` expressed via the Fréchet derivative along `(0, e_i)`. -/
theorem mpx_eq_fderiv {d : ℕ} {i : Fin d} {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g q) :
    mpx i g q = fderiv ℝ g q (0, EuclideanSpace.single i (1 : ℝ)) := by
  have h0 : (q.1, q.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = q := by simp
  have hg' : HasFDerivAt g (fderiv ℝ g q)
      (q.1, q.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := h0.symm ▸ hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt 0 (hasDerivAt_prod_shift_single q i)).deriv

/-- Spatial partial derivative `mpx i` expressed via the spatial Fréchet derivative along `e_i`. -/
theorem mpx_eq_fderiv_space {d : ℕ} {i : Fin d} {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ (fun y ↦ g (q.1, y)) q.2) :
    mpx i g q = fderiv ℝ (fun y ↦ g (q.1, y)) q.2 (EuclideanSpace.single i (1 : ℝ)) := by
  have h0 : q.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = q.2 := by simp
  have hg' : HasFDerivAt (fun y ↦ g (q.1, y)) (fderiv ℝ (fun y ↦ g (q.1, y)) q.2)
      (q.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := h0.symm ▸ hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt 0 (hasDerivAt_shift_single q.2 i)).deriv

/-- The `i`-th coordinate of the spatial gradient equals the `i`-th spatial partial derivative. -/
theorem mgrad_apply_eq_mpx {d : ℕ} {i : Fin d} {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ (fun y ↦ g (q.1, y)) q.2) :
    mgrad g q i = mpx i g q := by
  rw [mpx_eq_fderiv_space hg]
  have hinner : ⟪gradient (fun y ↦ g (q.1, y)) q.2, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      fderiv ℝ (fun y ↦ g (q.1, y)) q.2 (EuclideanSpace.single i (1 : ℝ)) := inner_gradient_left
  rw [EuclideanSpace.inner_single_right] at hinner
  simpa [mgrad] using hinner

private theorem contDiffAt_gradient_snd {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {d n : ℕ} {Φ : A × EuclideanSpace ℝ (Fin d) → ℝ} {p : A × EuclideanSpace ℝ (Fin d)}
    (hΦ : ContDiffAt ℝ (n + 1 : ℕ) Φ p) :
    ContDiffAt ℝ n (fun r ↦ gradient (fun y ↦ Φ (r.1, y)) r.2) p := by
  let inrL := ContinuousLinearMap.inr ℝ A (EuclideanSpace ℝ (Fin d))
  let toGrad : (A × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (A × EuclideanSpace ℝ (Fin d)) ℝ).flip inrL)
  have hev : (fun r ↦ gradient (fun y ↦ Φ (r.1, y)) r.2) =ᶠ[nhds p]
      fun r ↦ toGrad (fderiv ℝ Φ r) := by
    filter_upwards [(hΦ.eventually (by simp)).mono fun _ hr ↦ hr.differentiableAt (by simp)]
      with r hr
    have hinr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (r.1, y)) inrL r.2 :=
      (hasFDerivAt_const r.1 r.2).prodMk (hasFDerivAt_id r.2)
    have hf : fderiv ℝ (fun y ↦ Φ (r.1, y)) r.2 = (fderiv ℝ Φ r).comp inrL :=
      (hr.hasFDerivAt.comp r.2 hinr).fderiv
    simp [gradient, toGrad, hf]
  exact (toGrad.contDiff.contDiffAt.comp p (hΦ.fderiv_right (by norm_cast))).congr_of_eventuallyEq
    hev

/-- `mpt g` is `C^n` at `q` whenever `g` is `C^{n+1}` at `q`. -/
theorem contDiffAt_mpt {d n : ℕ} {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ (n + 1 : ℕ) g q) :
    ContDiffAt ℝ n (mpt g) q :=
  ((hg.fderiv_right (by norm_cast)).clm_apply contDiffAt_const).congr_of_eventuallyEq
    (((hg.eventually (by simp)).mono fun _ hr ↦ hr.differentiableAt (by simp)).mono
      fun _ hr ↦ mpt_eq_fderiv hr)

/-- `mgrad g` is `C^n` at `q` whenever `g` is `C^{n+1}` at `q`. -/
theorem contDiffAt_mgrad {d n : ℕ} {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ (n + 1 : ℕ) g q) :
    ContDiffAt ℝ n (mgrad g) q := contDiffAt_gradient_snd hg

/-- `Function.uncurry (Hp H)` is `C^n` at `(x, p)` whenever `Function.uncurry H` is `C^{n+1}`. -/
theorem contDiffAt_Hp {d n : ℕ} {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x p : EuclideanSpace ℝ (Fin d)} (hH : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry H) (x, p)) :
    ContDiffAt ℝ n (Function.uncurry (Hp H)) (x, p) := contDiffAt_gradient_snd hH

private lemma contDiffAt_Hp_comp {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {q : ℝ × EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u q) (hH : ContDiffAt ℝ 2 (Function.uncurry H) (q.2, mgrad u q)) :
    ContDiffAt ℝ 1 (fun r ↦ Hp H r.2 (mgrad u r)) q :=
  (contDiffAt_Hp (n := 1) hH).comp (g := Function.uncurry (Hp H)) q
    (contDiffAt_snd.prodMk (contDiffAt_mgrad (n := 1) hu))

/-- The spatial Laplacian equals the spatial divergence of the spatial gradient for `C^2` maps. -/
theorem mlap_eq_mdiv_mgrad {d : ℕ} {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g q) :
    mlap g q = mdiv (mgrad g) q := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ g (q.1, y)
  have hφ : ContDiffAt ℝ 2 φ q.2 := hg.comp q.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) q.2 :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [mlap, mdiv_apply,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hφ']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i (1 : ℝ))) =ᶠ[nhds q.2]
      fun y ↦ mgrad g (q.1, y) i := Filter.Eventually.of_forall fun y ↦ by
    have hinner : ⟪gradient φ y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
        fderiv ℝ φ y (EuclideanSpace.single i (1 : ℝ)) := inner_gradient_left
    rw [EuclideanSpace.inner_single_right] at hinner
    simpa [φ, mgrad_apply] using hinner.symm
  have hgm : DifferentiableAt ℝ (fun y ↦ mgrad g (q.1, y) i) q.2 :=
    (hφ'.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hev.symm
  rw [EuclideanSpace.basisFun_apply, mpx_eq_fderiv_space hgm, hev.fderiv_eq]

/-- Schwarz symmetry on `ℝ × EuclideanSpace ℝ (Fin d)`: `∂_t (∇_x g)_i = ∂_{x_i} (∂_t g)`. -/
theorem mpt_mgrad_eq_mpx_mpt {d : ℕ} {i : Fin d} {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g q) :
    mpt (fun r ↦ mgrad g r i) q = mpx i (mpt g) q := by
  let v₁ : ℝ × EuclideanSpace ℝ (Fin d) := (1, 0)
  let v₂ : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single i (1 : ℝ))
  have hdiff : ∀ᶠ r in nhds q, DifferentiableAt ℝ g r :=
    (hg.eventually (by simp)).mono fun _ hr ↦ hr.differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) q :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hgrad_ev : (fun r ↦ mgrad g r i) =ᶠ[nhds q] fun r ↦ fderiv ℝ g r v₂ :=
    hdiff.mono fun r hr ↦ by
      dsimp only
      have hsp : DifferentiableAt ℝ (fun y ↦ g (r.1, y)) r.2 :=
        hr.comp r.2 ((differentiableAt_const r.1).prodMk differentiableAt_id)
      rw [mgrad_apply_eq_mpx hsp, mpx_eq_fderiv hr]
  have hd1 := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const v₁ q)).congr_of_eventuallyEq
    (hdiff.mono fun _ hr ↦ mpt_eq_fderiv hr)
  have hd2 := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const v₂ q)).congr_of_eventuallyEq hgrad_ev
  rw [mpt_eq_fderiv hd2.differentiableAt, hd2.fderiv,
    mpx_eq_fderiv hd1.differentiableAt, hd1.fderiv]
  simpa using (hg.isSymmSndFDerivAt (by simp)).eq v₁ v₂

/-! ### Multi-Dimensional Separable MFG System and Euler–Lagrange Equations -/

/-- First (Hamilton–Jacobi–Bellman) equation of the multi-dimensional separable MFG system:
`-u_t - ε Δu + H(x, ∇u) - f(x, m)`. -/
noncomputable def separableMfgF1 {d : ℕ} (ε : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  -mpt u q - ε * mlap u q + H q.2 (mgrad u q) - f q.2 (m q)

/-- Second (Fokker–Planck / Kolmogorov) equation of the multi-dimensional separable MFG system:
`m_t - ε Δm - div(m H_p(x, ∇u))`. -/
noncomputable def separableMfgF2 {d : ℕ} (ε : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  mpt m q - ε * mlap m q - mdiv (fun r ↦ m r • Hp H r.2 (mgrad u r)) q

/-- Classical `C^2` solution predicate for the multi-dimensional separable MFG system on `U`. -/
def IsSeparableMfgSolution {d : ℕ} (ε : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (U : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u U ∧ ContDiffOn ℝ 2 m U ∧
    ∀ q ∈ U, separableMfgF1 ε H f u m q = 0 ∧ separableMfgF2 ε H u m q = 0

/-- First-order Lagrangian `L = -m u_t + ε ⟪∇m, ∇u⟫ + m H(x, ∇u) - F(x, m)` for the
multi-dimensional separable MFG system. -/
noncomputable def separableLagrangian {d : ℕ} (ε : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d))
    (_uVal mVal utVal _mtVal : ℝ) (gradU gradM : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -mVal * utVal + ε * ⟪gradM, gradU⟫_ℝ + mVal * H q.2 gradU - F q.2 mVal

/-- Euler–Lagrange expression `δL/δm = ∂L/∂m - D_t(∂L/∂m_t) - ∑ i, D_{x_i}(∂L/∂m_{x_i})`
for `separableLagrangian`. -/
noncomputable def separableEulerLagrangeM {d : ℕ} (ε : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun m' : ℝ ↦ separableLagrangian ε H F q (u q) m' (mpt u q) (mpt m q)
      (mgrad u q) (mgrad m q)) (m q) -
    mpt (fun r ↦ deriv (fun mt' : ℝ ↦ separableLagrangian ε H F r (u r) (m r) (mpt u r) mt'
      (mgrad u r) (mgrad m r)) (mpt m r)) q -
    ∑ i : Fin d, mpx i (fun r ↦ deriv (fun s : ℝ ↦ separableLagrangian ε H F r (u r) (m r)
      (mpt u r) (mpt m r) (mgrad u r) (mgrad m r + s • EuclideanSpace.single i (1 : ℝ))) 0) q

/-- Euler–Lagrange expression `δL/δu = ∂L/∂u - D_t(∂L/∂u_t) - ∑ i, D_{x_i}(∂L/∂u_{x_i})`
for `separableLagrangian`. -/
noncomputable def separableEulerLagrangeU {d : ℕ} (ε : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun u' : ℝ ↦ separableLagrangian ε H F q u' (m q) (mpt u q) (mpt m q)
      (mgrad u q) (mgrad m q)) (u q) -
    mpt (fun r ↦ deriv (fun ut' : ℝ ↦ separableLagrangian ε H F r (u r) (m r) ut' (mpt m r)
      (mgrad u r) (mgrad m r)) (mpt u r)) q -
    ∑ i : Fin d, mpx i (fun r ↦ deriv (fun s : ℝ ↦ separableLagrangian ε H F r (u r) (m r)
      (mpt u r) (mpt m r) (mgrad u r + s • EuclideanSpace.single i (1 : ℝ)) (mgrad m r)) 0) q

@[simp] lemma separableMfgF1_apply {d : ℕ} (ε : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    separableMfgF1 ε H f u m q = -mpt u q - ε * mlap u q + H q.2 (mgrad u q) - f q.2 (m q) := by
  rfl

@[simp] lemma separableMfgF2_apply {d : ℕ} (ε : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    separableMfgF2 ε H u m q =
      mpt m q - ε * mlap m q - mdiv (fun r ↦ m r • Hp H r.2 (mgrad u r)) q := by rfl

@[simp] lemma isSeparableMfgSolution_iff {d : ℕ} {ε : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} {u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSeparableMfgSolution ε H f U u m ↔
      ContDiffOn ℝ 2 u U ∧ ContDiffOn ℝ 2 m U ∧
        ∀ q ∈ U, separableMfgF1 ε H f u m q = 0 ∧ separableMfgF2 ε H u m q = 0 := by rfl

@[simp] lemma separableLagrangian_apply {d : ℕ} (ε : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d))
    (uVal mVal utVal mtVal : ℝ) (gradU gradM : EuclideanSpace ℝ (Fin d)) :
    separableLagrangian ε H F q uVal mVal utVal mtVal gradU gradM =
      -mVal * utVal + ε * ⟪gradM, gradU⟫_ℝ + mVal * H q.2 gradU - F q.2 mVal := by rfl

private lemma deriv_separableLagrangian_gradM {d : ℕ} (ε : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (r : ℝ × EuclideanSpace ℝ (Fin d))
    (uVal mVal utVal mtVal : ℝ) (gradU gradM : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    deriv (fun s : ℝ ↦ separableLagrangian ε H F r uVal mVal utVal mtVal
        gradU (gradM + s • EuclideanSpace.single i (1 : ℝ))) 0 = ε * gradU i := by
  let c := -mVal * utVal + ε * ⟪gradM, gradU⟫_ℝ + mVal * H r.2 gradU - F r.2 mVal
  rw [show (fun s : ℝ ↦ separableLagrangian ε H F r uVal mVal utVal mtVal
      gradU (gradM + s • EuclideanSpace.single i (1 : ℝ))) = fun s ↦ c + (ε * gradU i) * s from
    funext fun s ↦ by
      simp only [c, separableLagrangian_apply, inner_add_left, real_inner_smul_left,
        EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]; ring]
  exact (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ε * gradU i)).const_add c :
    HasDerivAt (fun s : ℝ ↦ c + (ε * gradU i) * s) (ε * gradU i) 0).deriv

private lemma deriv_separableLagrangian_gradU {d : ℕ} (ε : ℝ)
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (r : ℝ × EuclideanSpace ℝ (Fin d))
    (uVal mVal utVal mtVal : ℝ) (gradU gradM : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hHr : DifferentiableAt ℝ (H r.2) gradU) :
    deriv (fun s : ℝ ↦ separableLagrangian ε H F r uVal mVal utVal mtVal
        (gradU + s • EuclideanSpace.single i (1 : ℝ)) gradM) 0 =
      ε * gradM i + mVal * Hp H r.2 gradU i := by
  let c := -mVal * utVal + ε * ⟪gradM, gradU⟫_ℝ
  have h1 : HasDerivAt (fun s : ℝ ↦ -mVal * utVal +
      ε * ⟪gradM, gradU + s • EuclideanSpace.single i (1 : ℝ)⟫_ℝ) (ε * gradM i) 0 := by
    rw [show (fun s : ℝ ↦ -mVal * utVal +
        ε * ⟪gradM, gradU + s • EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =
      fun s ↦ c + (ε * gradM i) * s from funext fun s ↦ by
        simp only [c, inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
          RCLike.conj_to_real, one_mul]; ring]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ε * gradM i)).const_add c
  have hH0 : HasFDerivAt (H r.2) (fderiv ℝ (H r.2) gradU)
      (gradU + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by simpa using hHr.hasFDerivAt
  have hgrad : fderiv ℝ (H r.2) gradU (EuclideanSpace.single i (1 : ℝ)) = Hp H r.2 gradU i := by
    have hinner : ⟪gradient (H r.2) gradU, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
        fderiv ℝ (H r.2) gradU (EuclideanSpace.single i (1 : ℝ)) := inner_gradient_left
    rw [EuclideanSpace.inner_single_right] at hinner
    simpa [Hp_apply] using hinner.symm
  exact ((h1.fun_add ((hgrad ▸ hH0.comp_hasDerivAt 0
    (hasDerivAt_shift_single gradU i)).const_mul mVal)).sub_const (F r.2 mVal)).deriv

/-- **Section 2.1 (Euler–Lagrange equivalence for the separable MFG system).**
For `C^2` functions `(u, m)` on an open set `U`, `C^2` Hamiltonian `H`, and potential `F` with
`∂F/∂m = f`, the Euler–Lagrange expressions `δL/δm` and `δL/δu` of `separableLagrangian` coincide
with `separableMfgF1` and `separableMfgF2`. -/
theorem separable_eulerLagrange_eq_mfg {d : ℕ} {ε : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} {u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hU : IsOpen U) (hq : q ∈ U)
    (hu : ContDiffOn ℝ 2 u U) (hm : ContDiffOn ℝ 2 m U)
    (hH : ContDiffAt ℝ 2 (Function.uncurry H) (q.2, mgrad u q))
    (hF : HasDerivAt (F q.2) (f q.2 (m q)) (m q)) :
    separableEulerLagrangeM ε H F u m q = separableMfgF1 ε H f u m q ∧
      separableEulerLagrangeU ε H F u m q = separableMfgF2 ε H u m q := by
  have huq : ContDiffAt ℝ 2 u q := hu.contDiffAt (hU.mem_nhds hq)
  have hmq : ContDiffAt ℝ 2 m q := hm.contDiffAt (hU.mem_nhds hq)
  have hguq : ContDiffAt ℝ 1 (mgrad u) q := contDiffAt_mgrad (n := 1) huq
  have hgmq : ContDiffAt ℝ 1 (mgrad m) q := contDiffAt_mgrad (n := 1) hmq
  have hflux_diff : DifferentiableAt ℝ (fun r ↦ m r • Hp H r.2 (mgrad u r)) q :=
    (hmq.differentiableAt (by simp)).smul ((contDiffAt_Hp_comp huq hH).differentiableAt (by simp))
  constructor
  · have hd_m : deriv (fun m' : ℝ ↦ separableLagrangian ε H F q (u q) m' (mpt u q) (mpt m q)
          (mgrad u q) (mgrad m q)) (m q) = -mpt u q + H q.2 (mgrad u q) - f q.2 (m q) :=
      deriv_mfg_m_slot hF
    have hd_mt : mpt (fun r ↦ deriv (fun mt' : ℝ ↦ separableLagrangian ε H F r (u r) (m r)
          (mpt u r) mt' (mgrad u r) (mgrad m r)) (mpt m r)) q = 0 := by
      simp [mpt, separableLagrangian]
    have hd_mx : ∑ i : Fin d, mpx i (fun r ↦ deriv (fun s : ℝ ↦ separableLagrangian ε H F r (u r)
          (m r) (mpt u r) (mpt m r) (mgrad u r)
          (mgrad m r + s • EuclideanSpace.single i (1 : ℝ))) 0) q = ε * mlap u q := by
      rw [mlap_eq_mdiv_mgrad huq, mdiv_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (fun r ↦ deriv (fun s : ℝ ↦ separableLagrangian ε H F r (u r) (m r) (mpt u r)
        (mpt m r) (mgrad u r) (mgrad m r + s • EuclideanSpace.single i (1 : ℝ))) 0) =
        fun r ↦ ε * mgrad u r i from
          funext fun r ↦ deriv_separableLagrangian_gradM ε H F r _ _ _ _ _ _ i]
      exact ((hasDerivAt_mpx_coord (hguq.differentiableAt (by simp))).const_mul ε).deriv
    rw [separableEulerLagrangeM, hd_m, hd_mt, hd_mx, separableMfgF1_apply]
    ring
  · have hd_u : deriv (fun u' : ℝ ↦ separableLagrangian ε H F q u' (m q) (mpt u q) (mpt m q)
          (mgrad u q) (mgrad m q)) (u q) = 0 := deriv_const _ _
    have hd_ut : mpt (fun r ↦ deriv (fun ut' : ℝ ↦ separableLagrangian ε H F r (u r) (m r) ut'
          (mpt m r) (mgrad u r) (mgrad m r)) (mpt u r)) q = -mpt m q := by
      rw [show (fun r ↦ deriv (fun ut' : ℝ ↦ separableLagrangian ε H F r (u r) (m r) ut' (mpt m r)
        (mgrad u r) (mgrad m r)) (mpt u r)) = fun r ↦ -m r from
          funext fun _ ↦ deriv_mfg_ut_slot _ _ _ _ _, mpt, mpt]
      exact deriv.neg
    have hH_ev : ∀ᶠ r in nhds q, DifferentiableAt ℝ (H r.2) (mgrad u r) := by
      have hHdiff := (hH.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)
      filter_upwards [(continuousAt_snd.prodMk hguq.continuousAt).eventually hHdiff] with r hr
      exact hr.comp (mgrad u r) ((differentiableAt_const r.2).prodMk differentiableAt_id)
    have hd_ux : ∑ i : Fin d, mpx i (fun r ↦ deriv (fun s : ℝ ↦ separableLagrangian ε H F r (u r)
          (m r) (mpt u r) (mpt m r) (mgrad u r + s • EuclideanSpace.single i (1 : ℝ))
          (mgrad m r)) 0) q = ε * mlap m q + mdiv (fun r ↦ m r • Hp H r.2 (mgrad u r)) q := by
      rw [mlap_eq_mdiv_mgrad hmq, mdiv_apply, mdiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let sh (s : ℝ) : ℝ × EuclideanSpace ℝ (Fin d) :=
        (q.1, q.2 + s • EuclideanSpace.single i (1 : ℝ))
      have hEv : (fun s : ℝ ↦ deriv (fun s' : ℝ ↦ separableLagrangian ε H F (sh s) (u (sh s))
            (m (sh s)) (mpt u (sh s)) (mpt m (sh s))
            (mgrad u (sh s) + s' • EuclideanSpace.single i (1 : ℝ)) (mgrad m (sh s))) 0) =ᶠ[nhds 0]
          fun s : ℝ ↦ ε * mgrad m (sh s) i + (m (sh s) • Hp H (sh s).2 (mgrad u (sh s))) i := by
        have h0 : sh 0 = q := by simp [sh]
        filter_upwards [(hasDerivAt_prod_shift_single q i).continuousAt.eventually
          (h0.symm ▸ hH_ev)] with s hs
        rw [deriv_separableLagrangian_gradU ε F (sh s) _ _ _ _ _ _ i hs, PiLp.smul_apply,
          smul_eq_mul]
      rw [mpx, hEv.deriv_eq]
      exact (((hasDerivAt_mpx_coord (i := i) (hgmq.differentiableAt (by simp))).const_mul ε).fun_add
        (hasDerivAt_mpx_coord (i := i) hflux_diff)).deriv
    rw [separableEulerLagrangeU, hd_u, hd_ut, hd_ux, separableMfgF2_apply]
    ring

/-! ### Other Variational Cases (Section 2.3) and 1D Euler–Lagrange Equivalence (Section 2.2) -/

/-- First equation of the multi-dimensional state-independent MFG system (`\ref{x_independent}a`):
`-u_t - ε Δu + H(∇u) - f(m)`. -/
noncomputable def stateIndepMfgF1 {d : ℕ} (ε : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ) (f : ℝ → ℝ)
    (u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  -mpt u q - ε * mlap u q + H (mgrad u q) - f (m q)

/-- Second equation of the multi-dimensional state-independent MFG system (`\ref{x_independent}b`):
`m_t - ε Δm - div(m ∇H(∇u))`. -/
noncomputable def stateIndepMfgF2 {d : ℕ} (ε : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  mpt m q - ε * mlap m q - mdiv (fun r ↦ m r • gradient H (mgrad u r)) q

/-- First-order Lagrangian `L = -m u_t + ε ⟪∇m, ∇u⟫ + m H(∇u) - F(m)` for the
multi-dimensional state-independent MFG system. -/
noncomputable def stateIndepLagrangian {d : ℕ} (ε : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : ℝ → ℝ) (_uVal mVal utVal _mtVal : ℝ) (gradU gradM : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -mVal * utVal + ε * ⟪gradM, gradU⟫_ℝ + mVal * H gradU - F mVal

/-- Euler–Lagrange expression `δL/δm` for `stateIndepLagrangian`. -/
noncomputable def stateIndepEulerLagrangeM {d : ℕ} (ε : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : ℝ → ℝ) (u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun m' : ℝ ↦ stateIndepLagrangian ε H F (u q) m' (mpt u q) (mpt m q)
      (mgrad u q) (mgrad m q)) (m q) -
    mpt (fun r ↦ deriv (fun mt' : ℝ ↦ stateIndepLagrangian ε H F (u r) (m r) (mpt u r) mt'
      (mgrad u r) (mgrad m r)) (mpt m r)) q -
    ∑ i : Fin d, mpx i (fun r ↦ deriv (fun s : ℝ ↦ stateIndepLagrangian ε H F (u r) (m r)
      (mpt u r) (mpt m r) (mgrad u r) (mgrad m r + s • EuclideanSpace.single i (1 : ℝ))) 0) q

/-- Euler–Lagrange expression `δL/δu` for `stateIndepLagrangian`. -/
noncomputable def stateIndepEulerLagrangeU {d : ℕ} (ε : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : ℝ → ℝ) (u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun u' : ℝ ↦ stateIndepLagrangian ε H F u' (m q) (mpt u q) (mpt m q)
      (mgrad u q) (mgrad m q)) (u q) -
    mpt (fun r ↦ deriv (fun ut' : ℝ ↦ stateIndepLagrangian ε H F (u r) (m r) ut' (mpt m r)
      (mgrad u r) (mgrad m r)) (mpt u r)) q -
    ∑ i : Fin d, mpx i (fun r ↦ deriv (fun s : ℝ ↦ stateIndepLagrangian ε H F (u r) (m r)
      (mpt u r) (mpt m r) (mgrad u r + s • EuclideanSpace.single i (1 : ℝ)) (mgrad m r)) 0) q

@[simp] lemma stateIndepMfgF1_apply {d : ℕ} (ε : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ) (f : ℝ → ℝ)
    (u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    stateIndepMfgF1 ε H f u m q = -mpt u q - ε * mlap u q + H (mgrad u q) - f (m q) := by rfl

@[simp] lemma stateIndepMfgF2_apply {d : ℕ} (ε : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    stateIndepMfgF2 ε H u m q =
      mpt m q - ε * mlap m q - mdiv (fun r ↦ m r • gradient H (mgrad u r)) q := by rfl

@[simp] lemma stateIndepLagrangian_apply {d : ℕ} (ε : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : ℝ → ℝ) (uVal mVal utVal mtVal : ℝ) (gradU gradM : EuclideanSpace ℝ (Fin d)) :
    stateIndepLagrangian ε H F uVal mVal utVal mtVal gradU gradM =
      -mVal * utVal + ε * ⟪gradM, gradU⟫_ℝ + mVal * H gradU - F mVal := by rfl

/-- **Section 2.3 (Multi-dimensional state-independent Euler–Lagrange equivalence).**
Obtained directly by specializing `separable_eulerLagrange_eq_mfg` to `x`-independent `H, f, F`. -/
theorem stateIndep_eulerLagrange_eq_mfg {d : ℕ} {ε : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {f F : ℝ → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} {u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hU : IsOpen U) (hq : q ∈ U)
    (hu : ContDiffOn ℝ 2 u U) (hm : ContDiffOn ℝ 2 m U)
    (hH : ContDiffAt ℝ 2 H (mgrad u q)) (hF : HasDerivAt F (f (m q)) (m q)) :
    stateIndepEulerLagrangeM ε H F u m q = stateIndepMfgF1 ε H f u m q ∧
      stateIndepEulerLagrangeU ε H F u m q = stateIndepMfgF2 ε H u m q :=
  separable_eulerLagrange_eq_mfg (H := fun _ ↦ H) (f := fun _ ↦ f) (F := fun _ ↦ F)
    hU hq hu hm (hH.comp (q.2, mgrad u q) contDiffAt_snd) hF

/-- First equation of the 1D state-dependent MFG system (`\ref{one_dim_system}a`):
`-u_t - ε u_{xx} + H(x, u_x) - f(x, m)`. -/
noncomputable def oneDimStateDepMfgF1 (ε : ℝ) (H f : ℝ → ℝ → ℝ) (u m : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ :=
  -pt u q - ε * pxx u q + H q.2 (px u q) - f q.2 (m q)

/-- Second equation of the 1D state-dependent MFG system (`\ref{one_dim_system}b`):
`m_t - ε m_{xx} - (m H_{u_x}(x, u_x))_x`. -/
noncomputable def oneDimStateDepMfgF2 (ε : ℝ) (H : ℝ → ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  pt m q - ε * pxx m q - px (fun r ↦ m r * deriv (H r.2) (px u r)) q

/-- First-order Lagrangian `L = -m u_t + ε m_x u_x + m H(x, u_x) - F(x, m)` for the 1D
state-dependent MFG system. -/
def oneDimStateDepLagrangian (ε : ℝ) (H F : ℝ → ℝ → ℝ) (_t x _u m ut _mt ux mx : ℝ) : ℝ :=
  -m * ut + ε * mx * ux + m * H x ux - F x m

/-- Euler–Lagrange expression `δL/δm` for `oneDimStateDepLagrangian`. -/
noncomputable def oneDimStateDepEulerLagrangeM (ε : ℝ) (H F : ℝ → ℝ → ℝ) (u m : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ :=
  deriv (fun m' : ℝ ↦ oneDimStateDepLagrangian ε H F q.1 q.2 (u q) m' (pt u q) (pt m q)
      (px u q) (px m q)) (m q) -
    pt (fun r ↦ deriv (fun mt' : ℝ ↦ oneDimStateDepLagrangian ε H F r.1 r.2 (u r) (m r)
      (pt u r) mt' (px u r) (px m r)) (pt m r)) q -
    px (fun r ↦ deriv (fun mx' : ℝ ↦ oneDimStateDepLagrangian ε H F r.1 r.2 (u r) (m r)
      (pt u r) (pt m r) (px u r) mx') (px m r)) q

/-- Euler–Lagrange expression `δL/δu` for `oneDimStateDepLagrangian`. -/
noncomputable def oneDimStateDepEulerLagrangeU (ε : ℝ) (H F : ℝ → ℝ → ℝ) (u m : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ :=
  deriv (fun u' : ℝ ↦ oneDimStateDepLagrangian ε H F q.1 q.2 u' (m q) (pt u q) (pt m q)
      (px u q) (px m q)) (u q) -
    pt (fun r ↦ deriv (fun ut' : ℝ ↦ oneDimStateDepLagrangian ε H F r.1 r.2 (u r) (m r)
      ut' (pt m r) (px u r) (px m r)) (pt u r)) q -
    px (fun r ↦ deriv (fun ux' : ℝ ↦ oneDimStateDepLagrangian ε H F r.1 r.2 (u r) (m r)
      (pt u r) (pt m r) ux' (px m r)) (px u r)) q

@[simp] lemma oneDimStateDepMfgF1_apply (ε : ℝ) (H f : ℝ → ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    oneDimStateDepMfgF1 ε H f u m q = -pt u q - ε * pxx u q + H q.2 (px u q) - f q.2 (m q) := by
  rfl

@[simp] lemma oneDimStateDepMfgF2_apply (ε : ℝ) (H : ℝ → ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    oneDimStateDepMfgF2 ε H u m q =
      pt m q - ε * pxx m q - px (fun r ↦ m r * deriv (H r.2) (px u r)) q := by rfl

@[simp] lemma oneDimStateDepLagrangian_apply (ε : ℝ) (H F : ℝ → ℝ → ℝ)
    (t x u m ut mt ux mx : ℝ) :
    oneDimStateDepLagrangian ε H F t x u m ut mt ux mx =
      -m * ut + ε * mx * ux + m * H x ux - F x m := by rfl

private lemma hasDerivAt_px_of_diff {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q) :
    HasDerivAt (fun x' : ℝ ↦ g (q.1, x')) (px g q) q.2 := by
  have hlin : DifferentiableAt ℝ (fun x' : ℝ ↦ (q.1, x')) q.2 :=
    (differentiableAt_const q.1).prodMk differentiableAt_id
  have hd : DifferentiableAt ℝ (fun x' : ℝ ↦ g (q.1, x')) q.2 := hg.comp (g := g) q.2 hlin
  exact (show px g q = deriv (fun x' : ℝ ↦ g (q.1, x')) q.2 by rw [px_def]) ▸ hd.hasDerivAt

/-- **Section 2.3 (1D state-dependent Euler–Lagrange equivalence).**
For `C^2` functions `(u, m)` on an open set `U`, `C^2` Hamiltonian `H(x, p)`, and potential
`F(x, m)` with `∂F/∂m = f`, the Euler–Lagrange equations of `oneDimStateDepLagrangian` coincide
with `oneDimStateDepMfgF1` and `oneDimStateDepMfgF2`. -/
theorem oneDimStateDep_eulerLagrange_eq_mfg {ε : ℝ} {H f F : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {u m : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hU : IsOpen U) (hq : q ∈ U)
    (hu : ContDiffOn ℝ 2 u U) (hm : ContDiffOn ℝ 2 m U)
    (hH : ContDiffAt ℝ 2 (Function.uncurry H) (q.2, px u q))
    (hF : HasDerivAt (F q.2) (f q.2 (m q)) (m q)) :
    oneDimStateDepEulerLagrangeM ε H F u m q = oneDimStateDepMfgF1 ε H f u m q ∧
      oneDimStateDepEulerLagrangeU ε H F u m q = oneDimStateDepMfgF2 ε H u m q := by
  have huq : ContDiffAt ℝ 2 u q := hu.contDiffAt (hU.mem_nhds hq)
  have hmq : ContDiffAt ℝ 2 m q := hm.contDiffAt (hU.mem_nhds hq)
  have hpxu : ContDiffAt ℝ 1 (px u) q := contDiffAt_px (m := 1) huq
  have hpxm : ContDiffAt ℝ 1 (px m) q := contDiffAt_px (m := 1) hmq
  have hHp_c1 : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ deriv (H z.1) z.2) (q.2, px u q) := by
    have hev : (fun z : ℝ × ℝ ↦ deriv (H z.1) z.2) =ᶠ[nhds (q.2, px u q)]
        fun z ↦ fderiv ℝ (Function.uncurry H) z (0, 1) := by
      filter_upwards [(hH.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)]
        with z hz
      have h1 : HasDerivAt (fun p' : ℝ ↦ (z.1, p')) ((0 : ℝ), (1 : ℝ)) z.2 :=
        (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
      exact (hz.hasFDerivAt.comp_hasDerivAt z.2 h1).deriv
    exact ((hH.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).congr_of_eventuallyEq hev
  constructor
  · have hd_m : deriv (fun m' : ℝ ↦ oneDimStateDepLagrangian ε H F q.1 q.2 (u q) m' (pt u q)
          (pt m q) (px u q) (px m q)) (m q) = -pt u q + H q.2 (px u q) - f q.2 (m q) :=
      deriv_mfg_m_slot hF
    have hd_mt : pt (fun r ↦ deriv (fun mt' : ℝ ↦ oneDimStateDepLagrangian ε H F r.1 r.2 (u r)
          (m r) (pt u r) mt' (px u r) (px m r)) (pt m r)) q = 0 := by
      simp [pt_def, oneDimStateDepLagrangian]
    have hd_mx : px (fun r ↦ deriv (fun mx' : ℝ ↦ oneDimStateDepLagrangian ε H F r.1 r.2 (u r)
          (m r) (pt u r) (pt m r) (px u r) mx') (px m r)) q = ε * pxx u q := by
      rw [show (fun r ↦ deriv (fun mx' : ℝ ↦ oneDimStateDepLagrangian ε H F r.1 r.2 (u r) (m r)
        (pt u r) (pt m r) (px u r) mx') (px m r)) = fun r ↦ ε * px u r from funext fun r ↦ by
          have hlin : HasDerivAt (fun mx' : ℝ ↦ ε * mx' * px u r) (ε * px u r) (px m r) := by
            simpa [mul_assoc] using ((hasDerivAt_id (px m r)).const_mul ε).mul_const (px u r)
          exact (((hlin.const_add _).add_const _).sub_const _).deriv,
        pxx_def, show px (fun r ↦ ε * px u r) q = deriv (fun x' ↦ ε * px u (q.1, x')) q.2 by
          rw [px_def]]
      exact ((hasDerivAt_px_of_diff (hpxu.differentiableAt (by simp))).const_mul ε).deriv
    rw [oneDimStateDepEulerLagrangeM, hd_m, hd_mt, hd_mx, oneDimStateDepMfgF1_apply]
    ring
  · have hd_u : deriv (fun u' : ℝ ↦ oneDimStateDepLagrangian ε H F q.1 q.2 u' (m q) (pt u q)
          (pt m q) (px u q) (px m q)) (u q) = 0 := deriv_const _ _
    have hd_ut : pt (fun r ↦ deriv (fun ut' : ℝ ↦ oneDimStateDepLagrangian ε H F r.1 r.2 (u r)
          (m r) ut' (pt m r) (px u r) (px m r)) (pt u r)) q = -pt m q := by
      rw [show (fun r ↦ deriv (fun ut' : ℝ ↦ oneDimStateDepLagrangian ε H F r.1 r.2 (u r) (m r)
        ut' (pt m r) (px u r) (px m r)) (pt u r)) = fun r ↦ -m r from
          funext fun _ ↦ deriv_mfg_ut_slot _ _ _ _ _, pt_def, pt_def]
      exact deriv.neg
    have hEv : (fun x' : ℝ ↦ deriv (fun ux' : ℝ ↦ oneDimStateDepLagrangian ε H F q.1 x'
          (u (q.1, x')) (m (q.1, x')) (pt u (q.1, x')) (pt m (q.1, x')) ux'
          (px m (q.1, x'))) (px u (q.1, x'))) =ᶠ[nhds q.2]
        fun x' ↦ ε * px m (q.1, x') + m (q.1, x') * deriv (H x') (px u (q.1, x')) := by
      have hHdiff := (hH.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)
      have hcont : ContinuousAt (fun x' : ℝ ↦ (x', px u (q.1, x'))) q.2 :=
        continuousAt_id.prodMk (hpxu.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
      filter_upwards [hcont.eventually hHdiff] with x' hx'
      have hHx' : DifferentiableAt ℝ (H x') (px u (q.1, x')) :=
        hx'.comp (px u (q.1, x')) ((differentiableAt_const x').prodMk differentiableAt_id)
      have h1 : HasDerivAt (fun ux' : ℝ ↦ ε * px m (q.1, x') * ux')
          (ε * px m (q.1, x')) (px u (q.1, x')) := by
        simpa using (hasDerivAt_id (px u (q.1, x'))).const_mul (ε * px m (q.1, x'))
      exact (((h1.const_add _).fun_add (hHx'.hasDerivAt.const_mul (m (q.1, x')))).sub_const _).deriv
    have hdiff_fl : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ m r * deriv (H r.2) (px u r)) q :=
      (hmq.differentiableAt (by simp)).mul ((hHp_c1.differentiableAt (by simp)).comp
        (g := fun z : ℝ × ℝ ↦ deriv (H z.1) z.2) q
        (differentiableAt_snd.prodMk (hpxu.differentiableAt (by simp))))
    have hd_ux : px (fun r ↦ deriv (fun ux' : ℝ ↦ oneDimStateDepLagrangian ε H F r.1 r.2 (u r)
          (m r) (pt u r) (pt m r) ux' (px m r)) (px u r)) q =
        ε * pxx m q + px (fun r ↦ m r * deriv (H r.2) (px u r)) q := by
      rw [show px (fun r ↦ deriv (fun ux' : ℝ ↦ oneDimStateDepLagrangian ε H F r.1 r.2 (u r)
        (m r) (pt u r) (pt m r) ux' (px m r)) (px u r)) q = deriv (fun x' : ℝ ↦ deriv (fun ux' : ℝ ↦
        oneDimStateDepLagrangian ε H F q.1 x' (u (q.1, x')) (m (q.1, x')) (pt u (q.1, x'))
        (pt m (q.1, x')) ux' (px m (q.1, x'))) (px u (q.1, x'))) q.2 by rw [px_def],
        hEv.deriv_eq, pxx_def]
      exact (((hasDerivAt_px_of_diff (hpxm.differentiableAt (by simp))).const_mul ε).fun_add
        (hasDerivAt_px_of_diff hdiff_fl)).deriv
    rw [oneDimStateDepEulerLagrangeU, hd_u, hd_ut, hd_ux, oneDimStateDepMfgF2_apply]
    ring

/-- Euler–Lagrange expression `δL/δm = ∂L/∂m - D_t(∂L/∂m_t) - D_x(∂L/∂m_x)` for the 1D
state-independent MFG Lagrangian `mfgLagrangian`. -/
noncomputable def mfgEulerLagrangeM (ε : ℝ) (H F : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun m' : ℝ ↦ mfgLagrangian ε H F q.1 q.2 (u q) m' (pt u q) (pt m q) (px u q) (px m q))
      (m q) -
    pt (fun r ↦ deriv (fun mt' : ℝ ↦ mfgLagrangian ε H F r.1 r.2 (u r) (m r) (pt u r) mt'
      (px u r) (px m r)) (pt m r)) q -
    px (fun r ↦ deriv (fun mx' : ℝ ↦ mfgLagrangian ε H F r.1 r.2 (u r) (m r) (pt u r) (pt m r)
      (px u r) mx') (px m r)) q

/-- Euler–Lagrange expression `δL/δu = ∂L/∂u - D_t(∂L/∂u_t) - D_x(∂L/∂u_x)` for the 1D
state-independent MFG Lagrangian `mfgLagrangian`. -/
noncomputable def mfgEulerLagrangeU (ε : ℝ) (H F : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun u' : ℝ ↦ mfgLagrangian ε H F q.1 q.2 u' (m q) (pt u q) (pt m q) (px u q) (px m q))
      (u q) -
    pt (fun r ↦ deriv (fun ut' : ℝ ↦ mfgLagrangian ε H F r.1 r.2 (u r) (m r) ut' (pt m r)
      (px u r) (px m r)) (pt u r)) q -
    px (fun r ↦ deriv (fun ux' : ℝ ↦ mfgLagrangian ε H F r.1 r.2 (u r) (m r) (pt u r) (pt m r)
      ux' (px m r)) (px u r)) q

/-- **Section 2.2 (1D state-independent Euler–Lagrange equivalence).**
For `C^2` functions `(u, m)` on an open set `U`, `C^2` Hamiltonian `H`, and potential `F` with
`F' = f`, the Euler–Lagrange equations of `mfgLagrangian` coincide with `mfgF1` and `mfgF2`. -/
theorem mfg_eulerLagrange_eq_system {ε : ℝ} {H f F : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {u m : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hU : IsOpen U) (hq : q ∈ U)
    (hu : ContDiffOn ℝ 2 u U) (hm : ContDiffOn ℝ 2 m U)
    (hH : ContDiffAt ℝ 2 H (px u q)) (hF : HasDerivAt F (f (m q)) (m q)) :
    mfgEulerLagrangeM ε H F u m q = mfgF1 ε H f u m q ∧
      mfgEulerLagrangeU ε H F u m q = mfgF2 ε H u m q := by
  obtain ⟨hM, hU_eq⟩ := oneDimStateDep_eulerLagrange_eq_mfg (ε := ε) (H := fun _ ↦ H)
    (f := fun _ ↦ f) (F := fun _ ↦ F) hU hq hu hm (hH.comp (q.2, px u q) contDiffAt_snd) hF
  have hM_eq : mfgEulerLagrangeM ε H F u m q =
      oneDimStateDepEulerLagrangeM ε (fun _ ↦ H) (fun _ ↦ F) u m q := by
    simp only [mfgEulerLagrangeM, oneDimStateDepEulerLagrangeM, mfgLagrangian_apply,
      oneDimStateDepLagrangian_apply]
  have hU_el : mfgEulerLagrangeU ε H F u m q =
      oneDimStateDepEulerLagrangeU ε (fun _ ↦ H) (fun _ ↦ F) u m q := by
    simp only [mfgEulerLagrangeU, oneDimStateDepEulerLagrangeU, mfgLagrangian_apply,
      oneDimStateDepLagrangian_apply]
  refine ⟨by rw [hM_eq, hM, oneDimStateDepMfgF1_apply, mfgF1_apply], ?_⟩
  have huq : ContDiffAt ℝ 2 u q := hu.contDiffAt (hU.mem_nhds hq)
  have hmq : ContDiffAt ℝ 2 m q := hm.contDiffAt (hU.mem_nhds hq)
  have hm_x := hasDerivAt_px_of_diff (hmq.differentiableAt (by simp))
  have hux_x : HasDerivAt (fun x' : ℝ ↦ px u (q.1, x')) (pxx u q) q.2 := by
    rw [pxx_def]
    exact hasDerivAt_px_of_diff ((contDiffAt_px (m := 1) huq).differentiableAt (by simp))
  have hH'_d : HasDerivAt (deriv H) (deriv (deriv H) (px u q)) (px u q) :=
    ((hH.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hHc : HasDerivAt (fun x' : ℝ ↦ deriv H (px u (q.1, x')))
      (deriv (deriv H) (px u q) * pxx u q) q.2 := by
    simpa [Function.comp_def] using hH'_d.comp q.2 hux_x
  have hflux : px (fun r ↦ m r * deriv H (px u r)) q =
      px m q * deriv H (px u q) + m q * deriv (deriv H) (px u q) * pxx u q := by
    rw [show px (fun r ↦ m r * deriv H (px u r)) q =
      deriv (fun x' : ℝ ↦ m (q.1, x') * deriv H (px u (q.1, x'))) q.2 by rw [px_def],
      (hm_x.fun_mul hHc).deriv]
    ring
  rw [hU_el, hU_eq, oneDimStateDepMfgF2_apply, hflux, mfgF2_apply]
  ring

/-! ### Multi-Dimensional Conservation Laws (Section 7) -/

/-- **Section 7 (Multi-dimensional value-shift conservation law).**
Any `C^2` solution `(u, m)` of the multi-dimensional separable MFG system satisfies the continuity
conservation law `-D_t[m] + div[ε ∇m + m H_p(x, ∇u)] = 0` associated with `X_2 = ∂_u`. -/
theorem separable_conservation_valueShift {d : ℕ} {ε : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} {u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hU : IsOpen U) (hq : q ∈ U)
    (hsol : IsSeparableMfgSolution ε H f U u m)
    (hH : ContDiffAt ℝ 2 (Function.uncurry H) (q.2, mgrad u q)) :
    -mpt m q + mdiv (fun r ↦ ε • mgrad m r + m r • Hp H r.2 (mgrad u r)) q = 0 := by
  obtain ⟨hu, hm, hEq⟩ := hsol
  have huq : ContDiffAt ℝ 2 u q := hu.contDiffAt (hU.mem_nhds hq)
  have hmq : ContDiffAt ℝ 2 m q := hm.contDiffAt (hU.mem_nhds hq)
  have hflux_diff : DifferentiableAt ℝ (fun r ↦ m r • Hp H r.2 (mgrad u r)) q :=
    (hmq.differentiableAt (by simp)).smul ((contDiffAt_Hp_comp huq hH).differentiableAt (by simp))
  have hdiv := mdiv_smul_add ε ((contDiffAt_mgrad (n := 1) hmq).differentiableAt (by simp))
    hflux_diff
  rw [← mlap_eq_mdiv_mgrad hmq] at hdiv
  have hF2 : separableMfgF2 ε H u m q = 0 := (hEq q hq).2
  rw [separableMfgF2_apply] at hF2
  rw [hdiv]
  linarith

private lemma hasDerivAt_mpt_mgrad_coord {d : ℕ} {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g q) (i : Fin d) :
    HasDerivAt (fun s : ℝ ↦ mgrad g (s, q.2) i) (mpx i (mpt g) q) q.1 := by
  have hg_t : DifferentiableAt ℝ (fun s : ℝ ↦ mgrad g (s, q.2)) q.1 :=
    ((contDiffAt_mgrad (n := 1) hg).differentiableAt (by simp)).comp (g := mgrad g) q.1
      (differentiableAt_id.prodMk (differentiableAt_const q.2))
  exact (mpt_mgrad_eq_mpx_mpt hg) ▸
    ((PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin d ↦ ℝ) i).differentiableAt.comp q.1 hg_t).hasDerivAt

/-- **Section 7 (Multi-dimensional time-translation conservation law).**
Any `C^2` solution `(u, m)` of the multi-dimensional separable MFG system satisfies the energy-like
conservation law
`D_t[ε ⟪∇m, ∇u⟫ + m H(x, ∇u) - F(x, m)] - div[ε (u_t ∇m + m_t ∇u) + (m u_t) H_p(x, ∇u)] = 0`
associated with the variational symmetry `X_1 = ∂_t`. -/
theorem separable_conservation_time {d : ℕ} {ε : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} {u m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hU : IsOpen U) (hq : q ∈ U)
    (hsol : IsSeparableMfgSolution ε H f U u m)
    (hH : ContDiffAt ℝ 2 (Function.uncurry H) (q.2, mgrad u q))
    (hF : HasDerivAt (F q.2) (f q.2 (m q)) (m q)) :
    mpt (fun r ↦ ε * ⟪mgrad m r, mgrad u r⟫_ℝ + m r * H r.2 (mgrad u r) - F r.2 (m r)) q -
      mdiv (fun r ↦ ε • (mpt u r • mgrad m r + mpt m r • mgrad u r) +
        (m r * mpt u r) • Hp H r.2 (mgrad u r)) q = 0 := by
  obtain ⟨hu, hm, hEq⟩ := hsol
  have huq : ContDiffAt ℝ 2 u q := hu.contDiffAt (hU.mem_nhds hq)
  have hmq : ContDiffAt ℝ 2 m q := hm.contDiffAt (hU.mem_nhds hq)
  have hguq : ContDiffAt ℝ 1 (mgrad u) q := contDiffAt_mgrad (n := 1) huq
  have hgmq : ContDiffAt ℝ 1 (mgrad m) q := contDiffAt_mgrad (n := 1) hmq
  have hflux_diff : DifferentiableAt ℝ (fun r ↦ m r • Hp H r.2 (mgrad u r)) q :=
    (hmq.differentiableAt (by simp)).smul ((contDiffAt_Hp_comp huq hH).differentiableAt (by simp))
  have hmt_d : HasDerivAt (fun s : ℝ ↦ m (s, q.2)) (mpt m q) q.1 :=
    ((hmq.differentiableAt (by simp)).comp q.1
      (differentiableAt_id.prodMk (differentiableAt_const q.2))).hasDerivAt
  have hgu_t : DifferentiableAt ℝ (fun s : ℝ ↦ mgrad u (s, q.2)) q.1 :=
    (hguq.differentiableAt (by simp)).comp (g := mgrad u) q.1
      (differentiableAt_id.prodMk (differentiableAt_const q.2))
  set S1 := ∑ i : Fin d, (mpx i (mpt u) q * mgrad m q i + mpx i (mpt m) q * mgrad u q i)
  set S2 := ∑ i : Fin d, mpx i (mpt u) q * Hp H q.2 (mgrad u q) i
  have h_inner_d : HasDerivAt (fun s : ℝ ↦ ε * ⟪mgrad m (s, q.2), mgrad u (s, q.2)⟫_ℝ)
      (ε * S1) q.1 := by
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin d, mgrad m (s, q.2) i * mgrad u (s, q.2) i)
        S1 q.1 := by
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (hasDerivAt_mpt_mgrad_coord hmq i).fun_mul (hasDerivAt_mpt_mgrad_coord huq i)
      have hS1 : (∑ i : Fin d, (mpx i (mpt m) q * mgrad u (q.1, q.2) i +
          mgrad m (q.1, q.2) i * mpx i (mpt u) q)) = S1 :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      exact hS1 ▸ h
    rw [show (fun s : ℝ ↦ ε * ⟪mgrad m (s, q.2), mgrad u (s, q.2)⟫_ℝ) =
      fun s ↦ ε * ∑ i : Fin d, mgrad m (s, q.2) i * mgrad u (s, q.2) i from funext fun _ ↦ by
        rw [PiLp.inner_apply]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]]
    exact hsum.const_mul ε
  have hH_t : HasDerivAt (fun s : ℝ ↦ H q.2 (mgrad u (s, q.2))) S2 q.1 := by
    have hHp_diff : DifferentiableAt ℝ (H q.2) (mgrad u q) :=
      (hH.differentiableAt (by simp)).comp (mgrad u q)
        ((differentiableAt_const q.2).prodMk differentiableAt_id)
    have hv : ∀ i : Fin d, (deriv (fun s : ℝ ↦ mgrad u (s, q.2)) q.1) i = mpx i (mpt u) q :=
      fun i ↦ ((PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        q.1 hgu_t.hasDerivAt).unique (hasDerivAt_mpt_mgrad_coord huq i)
    have hdot : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (gradient (H q.2) (mgrad u q))) (deriv (fun s : ℝ ↦ mgrad u (s, q.2)) q.1) = S2 := by
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, hv i, Hp_apply]
    exact hdot ▸ hHp_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt q.1 hgu_t.hasDerivAt
  have hF_t : HasDerivAt (fun s : ℝ ↦ F q.2 (m (s, q.2))) (f q.2 (m q) * mpt m q) q.1 :=
    hF.comp q.1 hmt_d
  have hDt : mpt (fun r ↦ ε * ⟪mgrad m r, mgrad u r⟫_ℝ + m r * H r.2 (mgrad u r) -
        F r.2 (m r)) q =
      ε * S1 + (mpt m q * H q.2 (mgrad u q) + m q * S2) - f q.2 (m q) * mpt m q :=
    ((h_inner_d.fun_add (hmt_d.fun_mul hH_t)).fun_sub hF_t).deriv
  have hDiv : mdiv (fun r ↦ ε • (mpt u r • mgrad m r + mpt m r • mgrad u r) +
        (m r * mpt u r) • Hp H r.2 (mgrad u r)) q =
      ε * S1 + ε * mpt u q * mlap m q + ε * mpt m q * mlap u q + m q * S2 +
        mpt u q * mdiv (fun r ↦ m r • Hp H r.2 (mgrad u r)) q := by
    rw [mlap_eq_mdiv_mgrad hmq, mlap_eq_mdiv_mgrad huq, mdiv_apply, mdiv_apply, mdiv_apply,
      mdiv_apply]
    have hterm : ∀ i : Fin d,
        mpx i (fun r ↦ (ε • (mpt u r • mgrad m r + mpt m r • mgrad u r) +
            (m r * mpt u r) • Hp H r.2 (mgrad u r)) i) q =
          ε * (mpx i (mpt u) q * mgrad m q i + mpx i (mpt m) q * mgrad u q i) +
            ε * mpt u q * mpx i (fun r ↦ mgrad m r i) q +
            ε * mpt m q * mpx i (fun r ↦ mgrad u r i) q +
            m q * (mpx i (mpt u) q * Hp H q.2 (mgrad u q) i) +
            mpt u q * mpx i (fun r ↦ (m r • Hp H r.2 (mgrad u r)) i) q := fun i ↦ by
      let sh (s : ℝ) : ℝ × EuclideanSpace ℝ (Fin d) :=
        (q.1, q.2 + s • EuclideanSpace.single i (1 : ℝ))
      have h_ut := hasDerivAt_mpx_scalar (i := i) ((contDiffAt_mpt (n := 1) huq).differentiableAt
        (by simp))
      have h_mt := hasDerivAt_mpx_scalar (i := i) ((contDiffAt_mpt (n := 1) hmq).differentiableAt
        (by simp))
      have hcomb := (((h_ut.fun_mul (hasDerivAt_mpx_coord (i := i)
        (hgmq.differentiableAt (by simp)))).fun_add
        (h_mt.fun_mul (hasDerivAt_mpx_coord (i := i)
          (hguq.differentiableAt (by simp))))).const_mul ε).fun_add
        (h_ut.fun_mul (hasDerivAt_mpx_coord (i := i) hflux_diff))
      rw [mpx, show (fun s : ℝ ↦ (ε • (mpt u (sh s) • mgrad m (sh s) + mpt m (sh s) •
            mgrad u (sh s)) + (m (sh s) * mpt u (sh s)) • Hp H (sh s).2 (mgrad u (sh s))) i) =
          fun s : ℝ ↦ ε * (mpt u (sh s) * mgrad m (sh s) i + mpt m (sh s) * mgrad u (sh s) i) +
            mpt u (sh s) * (m (sh s) • Hp H (sh s).2 (mgrad u (sh s))) i from funext fun _ ↦ by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring, hcomb.deriv]
      simp only [zero_smul, add_zero, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp only [S1, S2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hF1 : separableMfgF1 ε H f u m q = 0 := (hEq q hq).1
  have hF2 : separableMfgF2 ε H u m q = 0 := (hEq q hq).2
  rw [separableMfgF1_apply] at hF1
  rw [separableMfgF2_apply] at hF2
  rw [hDt, hDiv]
  have hident :
      ε * S1 + (mpt m q * H q.2 (mgrad u q) + m q * S2) - f q.2 (m q) * mpt m q -
        (ε * S1 + ε * mpt u q * mlap m q + ε * mpt m q * mlap u q + m q * S2 +
          mpt u q * mdiv (fun r ↦ m r • Hp H r.2 (mgrad u r)) q) =
        mpt m q * (-mpt u q - ε * mlap u q + H q.2 (mgrad u q) - f q.2 (m q)) +
          mpt u q * (mpt m q - ε * mlap m q -
            mdiv (fun r ↦ m r • Hp H r.2 (mgrad u r)) q) := by ring
  rw [hident, hF1, hF2]
  ring

end

end Papers.arxiv_2305_06871
