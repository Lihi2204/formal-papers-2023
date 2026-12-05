module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongzhichao Wan, Jieao Zhu, Linglong Dai,
   "Can Continuous Aperture MIMO Achieve Much Better Performance than Discrete MIMO?",
   arXiv:2301.08411 (v1), https://arxiv.org/abs/2301.08411. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_08411/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 2.1: Free-Space Dyadic and Scalar Green's Functions

This module formalizes Section 2.1 (eqs. (3) and (5)) of Wan–Zhu–Dai (`arXiv:2301.08411v1`) under
standard Lean axioms:

- **Dyadic Green's matrix** (`helmholtzPotential`, `dyadicGreen`): differential consistency
  `dyadicGreen_eq_hessian` for eq. (3).
- **1D scalar Green's function** (`greenScalar`, `greenProfile`): translation invariance,
  symmetry, reduction `greenScalar_eq_dyadicGreen_22` to the `(2, 2)` entry of `dyadicGreen`,
  real analyticity (`ContDiff ℝ ⊤`), uniform positive lower bounds on `[0, l]^2`, uniform upper
  bound, and uniform $L^\infty$ bounds on all derivatives.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_08411

open Complex Filter Set
open scoped ContDiff Matrix Topology

section GreenFunctions

private def euclidNorm3 (p : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ k : Fin 3, (p k) ^ 2)

private lemma euclidNorm3_sq (p : Fin 3 → ℝ) :
    (euclidNorm3 p) ^ 2 = ∑ k : Fin 3, (p k) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma euclidNorm3_pos_of_ne_zero {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    0 < euclidNorm3 p := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hp
  exact Real.sqrt_pos.2 <|
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk⟩

/-- Scalar Helmholtz fundamental kernel $e^{\mathrm{j} \kappa_0 \|\mathbf{r} - \mathbf{s}\|} /
\|\mathbf{r} - \mathbf{s}\|$ appearing in eq. (3). -/
def helmholtzPotential (κ₀ : ℝ) (r s : Fin 3 → ℝ) : ℂ :=
  let dist : ℝ := Real.sqrt (∑ k : Fin 3, (r k - s k) ^ 2)
  Complex.exp (Complex.I * (κ₀ : ℂ) * (dist : ℂ)) / (dist : ℂ)

theorem helmholtzPotential_def (κ₀ : ℝ) (r s : Fin 3 → ℝ) :
    helmholtzPotential κ₀ r s =
      Complex.exp (Complex.I * (κ₀ : ℂ) * (Real.sqrt (∑ k : Fin 3, (r k - s k) ^ 2) : ℂ)) /
        (Real.sqrt (∑ k : Fin 3, (r k - s k) ^ 2) : ℂ) := by rw [helmholtzPotential]

/-- Free-space dyadic Green's matrix $\mathbf{G}(\mathbf{r}, \mathbf{s}) \in
\mathbb{C}^{3\times 3}$ from eq. (3) at wavenumber $\kappa_0$ and free-space impedance $Z_0$. -/
def dyadicGreen (κ₀ Z₀ : ℝ) (r s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let p : Fin 3 → ℝ := r - s
  let dist : ℝ := Real.sqrt (∑ k : Fin 3, (p k) ^ 2)
  let pHat : Fin 3 → ℝ := fun k ↦ p k / dist
  let coeff : ℂ := Complex.I * (κ₀ : ℂ) * (Z₀ : ℂ) / (4 * Real.pi) *
    (Complex.exp (Complex.I * (κ₀ : ℂ) * (dist : ℂ)) / (dist : ℂ))
  let u1 : ℂ := Complex.I / ((κ₀ : ℂ) * (dist : ℂ))
  let u2 : ℂ := 1 / ((κ₀ : ℂ) * (dist : ℂ)) ^ 2
  Matrix.of fun i j ↦ coeff *
    (((if i = j then (1 : ℂ) else 0) - ((pHat i : ℂ) * (pHat j : ℂ))) +
      (u1 - u2) * ((if i = j then (1 : ℂ) else 0) - 3 * ((pHat i : ℂ) * (pHat j : ℂ))))

theorem dyadicGreen_def (κ₀ Z₀ : ℝ) (r s : Fin 3 → ℝ) :
    dyadicGreen κ₀ Z₀ r s =
      let p : Fin 3 → ℝ := r - s; let dist : ℝ := Real.sqrt (∑ k : Fin 3, (p k) ^ 2)
      let pHat : Fin 3 → ℝ := fun k ↦ p k / dist
      let coeff : ℂ := Complex.I * (κ₀ : ℂ) * (Z₀ : ℂ) / (4 * Real.pi) *
        (Complex.exp (Complex.I * (κ₀ : ℂ) * (dist : ℂ)) / (dist : ℂ))
      let u1 : ℂ := Complex.I / ((κ₀ : ℂ) * (dist : ℂ))
      let u2 : ℂ := 1 / ((κ₀ : ℂ) * (dist : ℂ)) ^ 2
      Matrix.of fun i j ↦ coeff *
        (((if i = j then (1 : ℂ) else 0) - ((pHat i : ℂ) * (pHat j : ℂ))) +
          (u1 - u2) *
            ((if i = j then (1 : ℂ) else 0) - 3 * ((pHat i : ℂ) * (pHat j : ℂ)))) := by
  rw [dyadicGreen]

@[simp]
theorem dyadicGreen_apply (κ₀ Z₀ : ℝ) (r s : Fin 3 → ℝ) (i j : Fin 3) :
    dyadicGreen κ₀ Z₀ r s i j =
      let p : Fin 3 → ℝ := r - s; let dist : ℝ := Real.sqrt (∑ k : Fin 3, (p k) ^ 2)
      let pHat : Fin 3 → ℝ := fun k ↦ p k / dist
      let coeff : ℂ := Complex.I * (κ₀ : ℂ) * (Z₀ : ℂ) / (4 * Real.pi) *
        (Complex.exp (Complex.I * (κ₀ : ℂ) * (dist : ℂ)) / (dist : ℂ))
      let u1 : ℂ := Complex.I / ((κ₀ : ℂ) * (dist : ℂ))
      let u2 : ℂ := 1 / ((κ₀ : ℂ) * (dist : ℂ)) ^ 2
      coeff *
        (((if i = j then (1 : ℂ) else 0) - ((pHat i : ℂ) * (pHat j : ℂ))) +
          (u1 - u2) *
            ((if i = j then (1 : ℂ) else 0) - 3 * ((pHat i : ℂ) * (pHat j : ℂ)))) := by
  rw [dyadicGreen]; rfl

private lemma hasFDerivAt_euclidDist (s u : Fin 3 → ℝ) (hus : u ≠ s) :
    HasFDerivAt (fun w : Fin 3 → ℝ ↦ euclidNorm3 (w - s))
      (∑ k : Fin 3, ((u k - s k) / euclidNorm3 (u - s)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) u := by
  have hsq : HasFDerivAt (fun w : Fin 3 → ℝ ↦ ∑ k : Fin 3, (w k - s k) ^ 2)
      (∑ k : Fin 3, (2 * (u k - s k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) u :=
    HasFDerivAt.fun_sum fun k _ ↦ by
      simpa [smul_smul, mul_comm] using
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.sub_const
          (s k)).pow 2)
  have hr : euclidNorm3 (u - s) ≠ 0 := (euclidNorm3_pos_of_ne_zero (sub_ne_zero.2 hus)).ne'
  have hsqrt := hsq.sqrt (by rw [← euclidNorm3_sq]; exact pow_ne_zero 2 hr)
  rw [show (fun w : Fin 3 → ℝ ↦ Real.sqrt (∑ k : Fin 3, (w k - s k) ^ 2)) =
      fun w ↦ euclidNorm3 (w - s) from
    funext fun w ↦ by simp [euclidNorm3, Pi.sub_apply]] at hsqrt
  convert hsqrt using 1; ext v
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrt : Real.sqrt (∑ k : Fin 3, (u k - s k) ^ 2) = euclidNorm3 (u - s) := rfl
  rw [hrt]; field_simp [hr]

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x :=
  ((Complex.ofRealCLM.hasDerivAt (x := x)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

private lemma hasDerivAt_cexp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (Complex.exp (c * (x : ℂ)) * c) x := by
  simpa [mul_one] using ((hasDerivAt_ofReal x).const_mul c).cexp

private lemma fderiv_helmholtzPotential_eq (κ₀ : ℝ) (s u : Fin 3 → ℝ) (hus : u ≠ s)
    (j : Fin 3) :
    fderiv ℝ (fun w ↦ helmholtzPotential κ₀ w s) u (Pi.single j 1) =
      ((Complex.I * (κ₀ : ℂ) * (euclidNorm3 (u - s) : ℂ) - 1) /
          (euclidNorm3 (u - s) : ℂ) ^ 3 *
        Complex.exp (Complex.I * (κ₀ : ℂ) * (euclidNorm3 (u - s) : ℂ))) *
        ((u j - s j : ℝ) : ℂ) := by
  have hR_ne : (euclidNorm3 (u - s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (euclidNorm3_pos_of_ne_zero (sub_ne_zero.2 hus)).ne'
  let g₁ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (κ₀ : ℂ) * (t : ℂ)) * (t : ℂ)⁻¹
  let dg₁ : ℂ := ((Complex.I * (κ₀ : ℂ) * (euclidNorm3 (u - s) : ℂ) - 1) /
      (euclidNorm3 (u - s) : ℂ) ^ 2) *
    Complex.exp (Complex.I * (κ₀ : ℂ) * (euclidNorm3 (u - s) : ℂ))
  have hg₁ : HasDerivAt g₁ dg₁ (euclidNorm3 (u - s)) := by
    refine ((hasDerivAt_cexp_mul (Complex.I * (κ₀ : ℂ)) _).mul
      ((hasDerivAt_ofReal _).inv hR_ne)).congr_deriv ?_
    dsimp only [dg₁, Pi.inv_apply]; field_simp [hR_ne]; ring
  have hf := (hg₁.hasFDerivAt).comp u (hasFDerivAt_euclidDist s u hus)
  rw [show (g₁ ∘ fun w ↦ euclidNorm3 (w - s)) = fun w ↦ helmholtzPotential κ₀ w s from
    funext fun w ↦ by
      simp [helmholtzPotential, g₁, euclidNorm3, div_eq_mul_inv, Pi.sub_apply]] at hf
  rw [hf.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.real_smul]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]) (by simp)]
  simp only [Pi.single_eq_same]; dsimp only [dg₁]; push_cast; field_simp [hR_ne]

/-- Derivative consistency for eq. (3): for `κ₀ ≠ 0` and `r ≠ s`, `dyadicGreen κ₀ Z₀ r s` equals
the differential operator $\frac{\mathrm{j}\kappa_0 Z_0}{4\pi}(\mathbf{I} + \kappa_0^{-2}
\nabla_{\mathbf{r}} \nabla_{\mathbf{r}}^{\mathrm{H}})$ applied to `helmholtzPotential κ₀ · s`. -/
theorem dyadicGreen_eq_hessian (κ₀ Z₀ : ℝ) (hκ₀ : κ₀ ≠ 0) {r s : Fin 3 → ℝ} (hrs : r ≠ s) :
    dyadicGreen κ₀ Z₀ r s =
      (Complex.I * (κ₀ : ℂ) * (Z₀ : ℂ) / (4 * Real.pi)) •
        Matrix.of fun i j : Fin 3 ↦
          (if i = j then helmholtzPotential κ₀ r s else 0) +
            fderiv ℝ (fun r' ↦ fderiv ℝ (fun u ↦ helmholtzPotential κ₀ u s) r' (Pi.single j 1))
              r (Pi.single i 1) / (κ₀ : ℂ) ^ 2 := by
  have hR_ne : (euclidNorm3 (r - s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (euclidNorm3_pos_of_ne_zero (sub_ne_zero.2 hrs)).ne'
  have hκ_ne : (κ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ₀
  let g₂ : ℝ → ℂ := fun t ↦
    ((Complex.I * (κ₀ : ℂ) * (t : ℂ) - 1) / (t : ℂ) ^ 3) *
      Complex.exp (Complex.I * (κ₀ : ℂ) * (t : ℂ))
  let dg₂ : ℂ :=
    ((-(κ₀ : ℂ) ^ 2 * (euclidNorm3 (r - s) : ℂ) ^ 2 -
        3 * Complex.I * (κ₀ : ℂ) * (euclidNorm3 (r - s) : ℂ) + 3) /
        (euclidNorm3 (r - s) : ℂ) ^ 4) *
      Complex.exp (Complex.I * (κ₀ : ℂ) * (euclidNorm3 (r - s) : ℂ))
  have hg₂ : HasDerivAt g₂ dg₂ (euclidNorm3 (r - s)) := by
    have ht := hasDerivAt_ofReal (euclidNorm3 (r - s))
    have hnum : HasDerivAt (fun t : ℝ ↦ Complex.I * (κ₀ : ℂ) * (t : ℂ) - 1)
        (Complex.I * (κ₀ : ℂ)) (euclidNorm3 (r - s)) := by
      simpa using (ht.const_mul (Complex.I * (κ₀ : ℂ))).sub_const 1
    refine (((hnum.mul ((ht.pow 3).inv (pow_ne_zero 3 hR_ne))).mul
      (hasDerivAt_cexp_mul (Complex.I * (κ₀ : ℂ)) _)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [g₂, div_eq_mul_inv])).congr_deriv ?_
    dsimp only [dg₂]; simp only [Pi.pow_apply, Pi.inv_apply, Pi.mul_apply, Nat.reduceSub]
    field_simp [hR_ne]; ring_nf; simp only [Complex.I_sq]; ring
  ext i j
  have hloc : (fun r' ↦ fderiv ℝ (fun u ↦ helmholtzPotential κ₀ u s) r' (Pi.single j 1)) =ᶠ[𝓝 r]
      fun r' ↦ g₂ (euclidNorm3 (r' - s)) * ((r' j - s j : ℝ) : ℂ) :=
    Filter.Eventually.mono ((isOpen_ne : IsOpen {y | y ≠ s}).mem_nhds hrs)
      fun r' hr' ↦ fderiv_helmholtzPotential_eq κ₀ s r' hr' j
  have hA := (hg₂.hasFDerivAt).comp r (hasFDerivAt_euclidDist s r hrs)
  have hB : HasFDerivAt (fun r' : Fin 3 → ℝ ↦ ((r' j - s j : ℝ) : ℂ))
      (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)) r :=
    Complex.ofRealCLM.hasFDerivAt.comp r
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt.sub_const
        (s j))
  have hf2 : fderiv ℝ (fun r' ↦ fderiv ℝ (fun u ↦ helmholtzPotential κ₀ u s) r' (Pi.single j 1))
      r (Pi.single i 1) =
      ((r j - s j : ℝ) : ℂ) * (((r i - s i) / euclidNorm3 (r - s) : ℝ) : ℂ) * dg₂ +
        if i = j then g₂ (euclidNorm3 (r - s)) else 0 := by
    rw [((hA.mul hB).congr_of_eventuallyEq hloc).fderiv]
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul, Function.comp_apply]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki]) (by simp)]
    by_cases hij : i = j
    · subst hij; simp only [Pi.single_eq_same, Complex.ofReal_one, ↓reduceIte, mul_one]; ring
    · simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij), Complex.ofReal_zero,
        mul_zero, add_zero, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]; push_cast; ring
  simp only [dyadicGreen_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hf2]
  have hpot : helmholtzPotential κ₀ r s =
      Complex.exp (Complex.I * (κ₀ : ℂ) * (euclidNorm3 (r - s) : ℂ)) /
        (euclidNorm3 (r - s) : ℂ) := by
    simp [helmholtzPotential, euclidNorm3, Pi.sub_apply]
  rw [show Real.sqrt (∑ k : Fin 3, ((r - s) k) ^ 2) = euclidNorm3 (r - s) from rfl, hpot]
  dsimp only [dg₂, g₂]
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte, zero_add, Pi.sub_apply] <;>
    (push_cast; field_simp [hR_ne, hκ_ne]; ring)

/-- 1D scalar Green's function $G(r, s)$ from eq. (5) for parallel linear arrays separated by
distance $d$, wavelength $\lambda$, and intrinsic impedance $Z_0$. -/
def greenScalar (d lam Z₀ r s : ℝ) : ℂ :=
  let x : ℝ := r - s; let dist : ℝ := Real.sqrt (x ^ 2 + d ^ 2); let κ : ℝ := 2 * Real.pi / lam
  (Complex.I * (Z₀ : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * (dist : ℂ)) /
      (2 * (lam : ℂ) * (dist : ℂ))) *
    (Complex.I / ((κ : ℂ) * (dist : ℂ)) * (((d ^ 2 - 2 * x ^ 2 : ℝ) : ℂ) / (dist ^ 2 : ℝ)) +
      ((d ^ 2 : ℝ) : ℂ) / (dist ^ 2 : ℝ) -
      1 / ((κ : ℂ) ^ 2 * (dist ^ 2 : ℝ)) * (((d ^ 2 - 2 * x ^ 2 : ℝ) : ℂ) / (dist ^ 2 : ℝ)))

theorem greenScalar_def (d lam Z₀ r s : ℝ) :
    greenScalar d lam Z₀ r s =
      let x : ℝ := r - s; let dist : ℝ := Real.sqrt (x ^ 2 + d ^ 2)
      let κ : ℝ := 2 * Real.pi / lam
      (Complex.I * (Z₀ : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * (dist : ℂ)) /
          (2 * (lam : ℂ) * (dist : ℂ))) *
        (Complex.I / ((κ : ℂ) * (dist : ℂ)) * (((d ^ 2 - 2 * x ^ 2 : ℝ) : ℂ) / (dist ^ 2 : ℝ)) +
          ((d ^ 2 : ℝ) : ℂ) / (dist ^ 2 : ℝ) - 1 / ((κ : ℂ) ^ 2 * (dist ^ 2 : ℝ)) *
            (((d ^ 2 - 2 * x ^ 2 : ℝ) : ℂ) / (dist ^ 2 : ℝ))) := by rw [greenScalar]

/-- Translation invariance of `greenScalar`: `G(r, s)` depends only on `r - s`. -/
theorem greenScalar_eq_sub (d lam Z₀ r s : ℝ) :
    greenScalar d lam Z₀ r s = greenScalar d lam Z₀ (r - s) 0 := by simp [greenScalar_def]

/-- Symmetry of the scalar Green's function: `G(r, s) = G(s, r)`. -/
theorem greenScalar_symm (d lam Z₀ r s : ℝ) :
    greenScalar d lam Z₀ r s = greenScalar d lam Z₀ s r := by
  simp only [greenScalar_def, show (s - r) ^ 2 = (r - s) ^ 2 by ring]

/-- Reduction of the dyadic Green's matrix (eq. (3)) to the scalar Green's function (eq. (5)) for
source $(0, 0, s)$ and receiver $(d, 0, r)$. -/
theorem greenScalar_eq_dyadicGreen_22 (d lam Z₀ r s : ℝ) :
    greenScalar d lam Z₀ r s =
      (dyadicGreen (2 * Real.pi / lam) Z₀ ![d, 0, r] ![0, 0, s]) 2 2 := by
  have hdist : Real.sqrt (∑ k : Fin 3, ((![d, 0, r] - ![0, 0, s]) k) ^ 2) =
      Real.sqrt ((r - s) ^ 2 + d ^ 2) := by
    congr 1; simp [Fin.sum_univ_three, Pi.sub_apply]; ring
  rw [greenScalar_def, dyadicGreen_apply]; dsimp only
  rw [hdist, show (![d, 0, r] - ![0, 0, s]) (2 : Fin 3) = r - s by simp [Pi.sub_apply]]
  simp only [↓reduceIte]
  by_cases hR0 : Real.sqrt ((r - s) ^ 2 + d ^ 2) = 0; · simp [hR0]
  by_cases hlam : lam = 0; · simp [hlam]
  have hRsq : (Real.sqrt ((r - s) ^ 2 + d ^ 2) : ℂ) ^ 2 =
      ((r : ℂ) - (s : ℂ)) ^ 2 + (d : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (r - s) ^ 2 + d ^ 2)
  generalize Real.sqrt ((r - s) ^ 2 + d ^ 2) = R at hR0 hRsq ⊢
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR0
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast; field_simp [hR_ne, hlam_ne, hpi_ne]; ring_nf
  rw [show (R : ℂ) ^ 4 = ((R : ℂ) ^ 2) ^ 2 by ring,
    show (R : ℂ) ^ 3 = (R : ℂ) ^ 2 * (R : ℂ) by ring, hRsq]; ring

/-- One-variable profile `x ↦ greenScalar d lam Z₀ x 0`. -/
def greenProfile (d lam Z₀ x : ℝ) : ℂ := greenScalar d lam Z₀ x 0

theorem greenProfile_def (d lam Z₀ x : ℝ) :
    greenProfile d lam Z₀ x = greenScalar d lam Z₀ x 0 := by rw [greenProfile]

theorem greenScalar_eq_greenProfile (d lam Z₀ r s : ℝ) :
    greenScalar d lam Z₀ r s = greenProfile d lam Z₀ (r - s) := by
  rw [greenProfile_def]; exact greenScalar_eq_sub d lam Z₀ r s

private lemma sqrt_sq_add_pos {d : ℝ} (hd : d ≠ 0) (x : ℝ) :
    0 < Real.sqrt (x ^ 2 + d ^ 2) := Real.sqrt_pos.2 (by positivity)

private lemma sqrt_sq_add_ge {d : ℝ} (hd : 0 < d) (x : ℝ) :
    d ≤ Real.sqrt (x ^ 2 + d ^ 2) :=
  (Real.sqrt_sq hd.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg x]))

private def greenAux (d κ : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (κ : ℂ) * (Real.sqrt (x ^ 2 + d ^ 2) : ℂ)) *
    (Real.sqrt (x ^ 2 + d ^ 2) : ℂ)⁻¹ ^ k

private lemma greenProfile_eq_comb {d lam Z₀ : ℝ} (hd : d ≠ 0) (hlam : lam ≠ 0) (x : ℝ) :
    greenProfile d lam Z₀ x =
      (Complex.I * (Z₀ : ℂ) / (2 * (lam : ℂ))) *
        ((-2 * Complex.I / ((2 * Real.pi / lam : ℝ) : ℂ)) * greenAux d (2 * Real.pi / lam) 2 x +
          ((d : ℂ) ^ 2 + 2 / ((2 * Real.pi / lam : ℝ) : ℂ) ^ 2) *
            greenAux d (2 * Real.pi / lam) 3 x +
          (3 * Complex.I * (d : ℂ) ^ 2 / ((2 * Real.pi / lam : ℝ) : ℂ)) *
            greenAux d (2 * Real.pi / lam) 4 x +
          (-3 * (d : ℂ) ^ 2 / ((2 * Real.pi / lam : ℝ) : ℂ) ^ 2) *
            greenAux d (2 * Real.pi / lam) 5 x) := by
  have hR_ne : (Real.sqrt (x ^ 2 + d ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sqrt_sq_add_pos hd x).ne'
  have hκ_ne : ((2 * Real.pi / lam : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_ne_zero (by positivity) hlam)
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam
  have hRsq : (Real.sqrt (x ^ 2 + d ^ 2) : ℂ) ^ 2 = (x : ℂ) ^ 2 + (d : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + d ^ 2)
  rw [greenProfile_def, greenScalar_def]; simp only [sub_zero, greenAux]
  generalize Real.sqrt (x ^ 2 + d ^ 2) = R at hR_ne hRsq ⊢
  generalize (2 * Real.pi / lam : ℝ) = κ at hκ_ne ⊢; push_cast
  rw [show (d : ℂ) ^ 2 - 2 * (x : ℂ) ^ 2 = 3 * (d : ℂ) ^ 2 - 2 * (R : ℂ) ^ 2 by rw [hRsq]; ring]
  field_simp [hR_ne, hκ_ne, hlam_ne]; ring

private lemma contDiff_greenAux {d κ : ℝ} (hd : d ≠ 0) (k : ℕ) :
    ContDiff ℝ ⊤ (greenAux d κ k) := by
  have hR : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.sqrt (x ^ 2 + d ^ 2)) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun x ↦ by positivity
  have hRc : ContDiff ℝ ⊤ (fun x : ℝ ↦ (Real.sqrt (x ^ 2 + d ^ 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hR
  exact (contDiff_const.mul hRc).cexp.mul
    ((hRc.inv fun x ↦ Complex.ofReal_ne_zero.2 (sqrt_sq_add_pos hd x).ne').pow k)

/-- `greenProfile d lam Z₀` is real-analytic (`ContDiff ℝ ⊤`) whenever `d ≠ 0`. -/
theorem contDiff_greenProfile {d lam Z₀ : ℝ} (hd : d ≠ 0) :
    ContDiff ℝ ⊤ (greenProfile d lam Z₀) := by
  by_cases hlam : lam = 0
  · rw [show greenProfile d lam Z₀ = fun _ ↦ 0 from
      funext fun x ↦ by simp [greenProfile_def, greenScalar_def, hlam]]
    exact contDiff_const
  · rw [funext (greenProfile_eq_comb hd hlam)]
    exact contDiff_const.mul
      ((((contDiff_const.mul (contDiff_greenAux hd 2)).add
        (contDiff_const.mul (contDiff_greenAux hd 3))).add
        (contDiff_const.mul (contDiff_greenAux hd 4))).add
        (contDiff_const.mul (contDiff_greenAux hd 5)))

/-- `greenScalar d lam Z₀` is real-analytic (`ContDiff ℝ ⊤`) on `ℝ × ℝ` whenever `d ≠ 0`. -/
theorem contDiff_greenScalar {d lam Z₀ : ℝ} (hd : d ≠ 0) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ greenScalar d lam Z₀ p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ greenScalar d lam Z₀ p.1 p.2) =
      fun p ↦ greenProfile d lam Z₀ (p.1 - p.2) from
    funext fun p ↦ greenScalar_eq_greenProfile d lam Z₀ p.1 p.2]
  exact (contDiff_greenProfile hd).comp (contDiff_fst.sub contDiff_snd)

private lemma norm_greenScalar_prefactor {Z₀ lam R κ : ℝ}
    (hZ₀ : 0 ≤ Z₀) (hlam : 0 ≤ lam) (hR : 0 ≤ R) :
    ‖Complex.I * (Z₀ : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * (R : ℂ)) /
        (2 * (lam : ℂ) * (R : ℂ))‖ = Z₀ / (2 * lam * R) := by
  have hphase : ‖Complex.exp (Complex.I * (κ : ℂ) * (R : ℂ))‖ = 1 := by
    rw [show Complex.I * (κ : ℂ) * (R : ℂ) = ((κ * R : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hZ₀,
    hphase, mul_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg hlam,
    Complex.norm_of_nonneg hR]

/-- Explicit pointwise positive lower bound on `‖greenScalar d lam Z₀ r s‖` for `d, lam, Z₀ > 0`.
-/
theorem norm_greenScalar_ge {d lam Z₀ : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hZ₀ : 0 < Z₀)
    (r s : ℝ) :
    Z₀ * d ^ 2 / (4 * lam * (Real.sqrt ((r - s) ^ 2 + d ^ 2)) ^ 3) *
        min 1 (2 * Real.pi * d / lam) ≤ ‖greenScalar d lam Z₀ r s‖ := by
  rw [greenScalar_def]; dsimp only; generalize r - s = x
  have hR_pos : 0 < Real.sqrt (x ^ 2 + d ^ 2) := sqrt_sq_add_pos hd.ne' x
  have hR_ge : d ≤ Real.sqrt (x ^ 2 + d ^ 2) := sqrt_sq_add_ge hd x
  generalize Real.sqrt (x ^ 2 + d ^ 2) = R at hR_pos hR_ge ⊢
  set κ : ℝ := 2 * Real.pi / lam; have hκ_pos : 0 < κ := div_pos (by positivity) hlam
  have ht_ge : κ * d ≤ κ * R := mul_le_mul_of_nonneg_left hR_ge hκ_pos.le
  have ht_pos : 0 < κ * R := mul_pos hκ_pos hR_pos
  let α : ℝ := d ^ 2 / R ^ 2; let β : ℝ := (d ^ 2 - 2 * x ^ 2) / R ^ 2
  let a : ℝ := α - β / (κ * R) ^ 2; let b : ℝ := β / (κ * R)
  have hα_pos : 0 < α := div_pos (sq_pos_of_pos hd) (pow_pos hR_pos 2)
  rw [show (Complex.I * (Z₀ : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * (R : ℂ)) /
        (2 * (lam : ℂ) * (R : ℂ))) *
      (Complex.I / ((κ : ℂ) * (R : ℂ)) * (((d ^ 2 - 2 * x ^ 2 : ℝ) : ℂ) / (R ^ 2 : ℝ)) +
        ((d ^ 2 : ℝ) : ℂ) / (R ^ 2 : ℝ) -
        1 / ((κ : ℂ) ^ 2 * (R ^ 2 : ℝ)) * (((d ^ 2 - 2 * x ^ 2 : ℝ) : ℂ) / (R ^ 2 : ℝ))) =
    (Complex.I * (Z₀ : ℂ) * Complex.exp (Complex.I * (κ : ℂ) * (R : ℂ)) /
      (2 * (lam : ℂ) * (R : ℂ))) * ((a : ℂ) + (b : ℂ) * Complex.I) from by
    congr 1; dsimp only [a, b, α, β]; push_cast; ring]
  rw [norm_mul, norm_greenScalar_prefactor hZ₀.le hlam.le hR_pos.le]
  have h_ab : α / 2 * min 1 (κ * d) ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
    have hre : |a| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_re_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
    have him : |b| ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
    have hmin_le : α / 2 * min 1 (κ * d) ≤ α / 2 :=
      mul_le_of_le_one_right (half_pos hα_pos).le (min_le_left _ _)
    rcases le_or_gt β 0 with hβ | hβ
    · exact hmin_le.trans (by
        dsimp only [a]
        linarith [div_nonpos_of_nonpos_of_nonneg hβ (sq_nonneg (κ * R)), le_abs_self a])
    · rcases le_or_gt (β / (κ * R) ^ 2) (α / 2) with hhalf | hhalf
      · exact hmin_le.trans ((by dsimp only [a]; linarith : α / 2 ≤ a).trans
          ((le_abs_self a).trans hre))
      · have hb1 : (α / 2) * (κ * R) < b := by
          rw [show b = (κ * R) * (β / (κ * R) ^ 2) by dsimp only [b]; field_simp [ht_pos.ne'],
            mul_comm (α / 2)]
          exact mul_lt_mul_of_pos_left hhalf ht_pos
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (half_pos hα_pos).le).trans
          (((mul_le_mul_of_nonneg_left ht_ge (half_pos hα_pos).le).trans hb1.le).trans
            ((le_abs_self b).trans him))
  calc Z₀ * d ^ 2 / (4 * lam * R ^ 3) * min 1 (2 * Real.pi * d / lam)
      = (Z₀ / (2 * lam * R)) * (α / 2 * min 1 (κ * d)) := by
          dsimp only [α, κ]
          rw [show (2 * Real.pi / lam) * d = 2 * Real.pi * d / lam by ring]; ring
    _ ≤ (Z₀ / (2 * lam * R)) * ‖(a : ℂ) + (b : ℂ) * Complex.I‖ :=
        mul_le_mul_of_nonneg_left h_ab (by positivity)

/-- Uniform positive lower bound on `‖greenScalar d lam Z₀ r s‖` for `r, s ∈ [0, l]`. -/
theorem norm_greenScalar_ge_on_Icc {l d lam Z₀ : ℝ} (hl : 0 ≤ l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) {r s : ℝ} (hr : r ∈ Set.Icc 0 l) (hs : s ∈ Set.Icc 0 l) :
    Z₀ * d ^ 2 / (4 * lam * (Real.sqrt (l ^ 2 + d ^ 2)) ^ 3) *
        min 1 (2 * Real.pi * d / lam) ≤ ‖greenScalar d lam Z₀ r s‖ := by
  have habs : |r - s| ≤ l := abs_sub_le_iff.2 ⟨by linarith [hr.2, hs.1], by linarith [hr.1, hs.2]⟩
  have hsq : (r - s) ^ 2 ≤ l ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (r - s)]) habs
  have hR3 : (Real.sqrt ((r - s) ^ 2 + d ^ 2)) ^ 3 ≤ (Real.sqrt (l ^ 2 + d ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (sqrt_sq_add_pos hd.ne' _).le (Real.sqrt_le_sqrt (by linarith)) 3
  have hdiv : Z₀ * d ^ 2 / (4 * lam * (Real.sqrt (l ^ 2 + d ^ 2)) ^ 3) ≤
      Z₀ * d ^ 2 / (4 * lam * (Real.sqrt ((r - s) ^ 2 + d ^ 2)) ^ 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  exact (mul_le_mul_of_nonneg_right hdiv (le_min zero_le_one (by positivity))).trans
    (norm_greenScalar_ge hd hlam hZ₀ r s)

/-- Strict positivity of `‖greenScalar d lam Z₀ r s‖` for `d, lam, Z₀ > 0`. -/
theorem norm_greenScalar_pos {d lam Z₀ : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hZ₀ : 0 < Z₀)
    (r s : ℝ) : 0 < ‖greenScalar d lam Z₀ r s‖ := by
  have hmin : 0 < min 1 (2 * Real.pi * d / lam) := lt_min zero_lt_one (by positivity)
  have hR : 0 < Real.sqrt ((r - s) ^ 2 + d ^ 2) := sqrt_sq_add_pos hd.ne' (r - s)
  exact lt_of_lt_of_le (by positivity) (norm_greenScalar_ge hd hlam hZ₀ r s)

/-- Explicit uniform upper bound on `‖greenScalar d lam Z₀ r s‖` for all `r, s : ℝ`. -/
theorem norm_greenScalar_le {d lam Z₀ : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hZ₀ : 0 ≤ Z₀)
    (r s : ℝ) :
    ‖greenScalar d lam Z₀ r s‖ ≤
      (Z₀ / (2 * lam * d)) * (1 + lam / (Real.pi * d) + 2 * (lam / (2 * Real.pi * d)) ^ 2) := by
  rw [greenScalar_def]; dsimp only; generalize r - s = x
  have hR_pos : 0 < Real.sqrt (x ^ 2 + d ^ 2) := sqrt_sq_add_pos hd.ne' x
  have hR_ge : d ≤ Real.sqrt (x ^ 2 + d ^ 2) := sqrt_sq_add_ge hd x
  have hR_sq : Real.sqrt (x ^ 2 + d ^ 2) ^ 2 = x ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  generalize Real.sqrt (x ^ 2 + d ^ 2) = R at hR_pos hR_ge hR_sq ⊢
  set κ : ℝ := 2 * Real.pi / lam; have hκ_pos : 0 < κ := div_pos (by positivity) hlam
  have hκR_ge : κ * d ≤ κ * R := mul_le_mul_of_nonneg_left hR_ge hκ_pos.le
  have hr1 : ‖((d ^ 2 : ℝ) : ℂ) / ((R ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_le_one (pow_pos hR_pos 2), hR_sq]
    linarith [sq_nonneg x]
  have hr2 : ‖((d ^ 2 - 2 * x ^ 2 : ℝ) : ℂ) / ((R ^ 2 : ℝ) : ℂ)‖ ≤ 2 := by
    rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos hR_pos 2), div_le_iff₀ (pow_pos hR_pos 2), hR_sq, abs_le]
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg d]
  have ht1 : ‖Complex.I / ((κ : ℂ) * (R : ℂ)) *
      (((d ^ 2 - 2 * x ^ 2 : ℝ) : ℂ) / ((R ^ 2 : ℝ) : ℂ))‖ ≤ 2 / (κ * d) := by
    rw [norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_of_nonneg hκ_pos.le,
      Complex.norm_of_nonneg hR_pos.le]
    exact (mul_le_mul (one_div_le_one_div_of_le (by positivity) hκR_ge) hr2 (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have ht3 : ‖1 / ((κ : ℂ) ^ 2 * ((R ^ 2 : ℝ) : ℂ)) *
      (((d ^ 2 - 2 * x ^ 2 : ℝ) : ℂ) / ((R ^ 2 : ℝ) : ℂ))‖ ≤ 2 / (κ * d) ^ 2 := by
    rw [norm_mul, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_of_nonneg hκ_pos.le,
      Complex.norm_of_nonneg (sq_nonneg R), show κ ^ 2 * R ^ 2 = (κ * R) ^ 2 by ring]
    exact (mul_le_mul (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) hκR_ge 2)) hr2 (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  rw [norm_mul, norm_greenScalar_prefactor hZ₀ hlam.le hR_pos.le]
  have hbrack : ‖Complex.I / ((κ : ℂ) * (R : ℂ)) *
        (((d ^ 2 - 2 * x ^ 2 : ℝ) : ℂ) / (R ^ 2 : ℝ)) + ((d ^ 2 : ℝ) : ℂ) / (R ^ 2 : ℝ) -
        1 / ((κ : ℂ) ^ 2 * (R ^ 2 : ℝ)) * (((d ^ 2 - 2 * x ^ 2 : ℝ) : ℂ) / (R ^ 2 : ℝ))‖ ≤
      1 + 2 / (κ * d) + 2 / (κ * d) ^ 2 := by
    have ha := norm_add_le
      (Complex.I / ((κ : ℂ) * (R : ℂ)) * (((d ^ 2 - 2 * x ^ 2 : ℝ) : ℂ) / (R ^ 2 : ℝ)))
      (((d ^ 2 : ℝ) : ℂ) / (R ^ 2 : ℝ))
    push_cast at ht1 hr1 ht3 ha ⊢; exact (norm_sub_le _ _).trans (by linarith)
  rw [show 1 + lam / (Real.pi * d) + 2 * (lam / (2 * Real.pi * d)) ^ 2 =
      1 + 2 / (κ * d) + 2 / (κ * d) ^ 2 by
    dsimp only [κ]; field_simp [hlam.ne', hd.ne', Real.pi_ne_zero]]
  exact mul_le_mul (div_le_div_of_nonneg_left hZ₀ (by positivity) (by nlinarith))
    hbrack (norm_nonneg _) (by positivity)

/-- Uniform $L^\infty$ bound for arbitrary-order derivatives of `greenProfile` on `[-l, l]`. -/
theorem exists_bound_iteratedDeriv_greenProfile {l d lam Z₀ : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (-l) l,
      ‖iteratedDeriv k (greenProfile d lam Z₀) x‖ ≤ C := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨neg_nonpos.2 hl, hl⟩⟩
    ((contDiff_greenProfile hd).continuous_iteratedDeriv k (by simp)).norm.continuousOn
  exact ⟨‖iteratedDeriv k (greenProfile d lam Z₀) x₀‖, norm_nonneg _, fun x hx ↦ hx₀ hx⟩

/-- Uniform $L^\infty$ bound for arbitrary-order Fréchet derivatives of `greenScalar` on
`[0, l]^2`. -/
theorem exists_bound_iteratedFDeriv_greenScalar {l d lam Z₀ : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc 0 l, ∀ s ∈ Set.Icc 0 l,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ ↦ greenScalar d lam Z₀ p.1 p.2) (r, s)‖ ≤ C := by
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, hl⟩, ⟨le_rfl, hl⟩⟩
    ((contDiff_greenScalar hd).continuous_iteratedFDeriv (by simp)).norm.continuousOn
  exact ⟨‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ ↦ greenScalar d lam Z₀ q.1 q.2) p₀‖,
    norm_nonneg _, fun r hr s hs ↦ hp₀ ⟨hr, hs⟩⟩

end GreenFunctions

end Papers.arxiv_2301_08411
