module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqian Han, "Symplectic Representation
   and Turbulent Global Solutions of Incompressible Navier-Stokes Equations in $\R^3$",
   arXiv:2311.18308 (arXiv:2311.18308v1), https://arxiv.org/abs/2311.18308. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_18308.SymplecticRep

import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
import PaperLib.Analysis.PDE.VectorLaplacian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Radial Symplectic Representation and Beltrami Navier–Stokes Solutions

Formalization of the general $(1,2)$-symplectic Beltrami/Trkalian reduction and the radial
symplectic solution classes $\mathbb{X}_E$ and $\mathbb{X}_{NS}$ from Section 2 of Yongqian Han,
*Symplectic Representation and Turbulent Global Solutions of Incompressible Navier-Stokes
Equations in $\mathbb{R}^3$* (`arXiv:2311.18308v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_18308.symplecticBeltramiField`, `symplecticBeltramiPressure`,
  `symplecticBeltramiFlow`, `symplecticBeltramiFlowPressure`:
  velocity and Bernoulli pressure fields associated with the $(1,2)$-symplectic ansatz
  $\Phi = \lambda \Psi$, $-\Delta \Psi = \lambda^2 \Psi$.
* `Papers.arxiv_2311_18308.spatialCurl_symplecticBeltramiField`,
  `laplacian_symplecticBeltramiField`, `isSteadyEulerFlowOn_symplecticBeltramiField`,
  `isClassicalNavierStokesOn_symplecticBeltramiFlow`:
  Trkalian curl-eigenfield structure $\nabla \times u_0 = -\lambda u_0$, vector Helmholtz
  identity $-\Delta u_0 = \lambda^2 u_0$, steady incompressible Euler solutions, and decaying
  classical Navier–Stokes solutions on open domains $\Omega \subseteq \mathbb{R}^3$.
* `Papers.arxiv_2311_18308.puncturedVec3`, `laplacian_radial_puncturedVec3`,
  `radialHelmholtz3D_iff_secondDeriv_mul`:
  three-dimensional radial Laplacian formula and equivalence between $-\Delta \Psi(\|x\|) =
  \lambda^2 \Psi(\|x\|)$ on $\mathbb{R}^3 \setminus \{0\}$ and $-(r \Psi(r))'' = \lambda^2 r
  \Psi(r)$ on $(0, \infty)$.
* `Papers.arxiv_2311_18308.radialSinProfile`, `radialCosProfile`, `radialPsiProfile`,
  `not_continuousAt_radialCosProfile_zero`:
  radial Helmholtz profiles $\Psi_{\lambda \alpha \beta}(r) = \alpha r^{-1} \sin(\lambda r) +
  \beta r^{-1} \cos(\lambda r)$ and origin singularity witness when $\beta \neq 0$.
* `Papers.arxiv_2311_18308.radialEulerSubspace`, `radialNSSubspace`, `radialEulerClass`,
  `radialNSClass`, `isSteadyEulerFlowOn_of_mem_radialEulerClass`,
  `isClassicalNavierStokesOn_of_mem_radialNSClass`:
  linear solution spaces $X_{e\lambda}$, $X_{ns\lambda}$ and punctured-space solution classes
  $\mathbb{X}_E$, $\mathbb{X}_{NS}$.

## Source correspondence

* Section 2 of `main.tex` (lines 206–274):
  * Equations (2.1)–(2.5) (`Sol-RSR12-NS`, `RSR12-phL`, `RSR12-psL`, `Sol-RSR12-EE`,
    `STEE-RS`): `symplecticBeltramiField`, `symplecticBeltramiFlow`,
    `isSteadyEulerFlowOn_symplecticBeltramiField`,
    `isClassicalNavierStokesOn_symplecticBeltramiFlow`,
    `symplecticBeltramiFlow_satisfies_reduced_phi`,
    `symplecticBeltramiFlow_satisfies_reduced_psi`.
  * Equations (2.6)–(2.7) (`RSR12-psL1`, `Sol-RSR-ps`):
    `radialHelmholtz3D_iff_secondDeriv_mul`, `radialSinProfile`, `radialCosProfile`,
    `radialPsiProfile`, `laplacian_radialPsiProfile_norm`.
  * Equations (2.8)–(2.9) (`SC-RS-E`, `SC-RS-NS`):
    `radialEulerSubspace`, `radialNSSubspace`, `radialEulerClass`, `radialNSClass`,
    `isSteadyEulerFlowOn_of_mem_radialEulerClass`,
    `isClassicalNavierStokesOn_of_mem_radialNSClass`,
    `exists_mem_puncturedVec3_radialEulerSinGen_ne_zero`.

## Formalization Notes

* Section 2 states that $\Psi_{\lambda \alpha \beta}(r) = \alpha r^{-1} \sin(\lambda r) +
  \beta r^{-1} \cos(\lambda r)$ generates classical solutions in $\mathbb{R}^3$ for arbitrary
  $\alpha, \beta \in \mathbb{R}$. Whenever $\beta \neq 0$, the profile has an $r^{-1}$ pole at
  the origin (`not_continuousAt_radialPsiProfile_zero_of_ne_zero`,
  `not_continuousAt_radialCosProfile_zero`), so the full classes $\mathbb{X}_E$ and
  $\mathbb{X}_{NS}$ are classical solutions on the punctured domain
  $\mathbb{R}^3 \setminus \{0\}$ (`puncturedVec3`), whereas only the $\beta = 0$ subclass is
  globally smooth across the origin.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_18308

open EuclideanSpace Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib.Analysis.PDE
  Set TauCeti TauCeti.PDE TopologicalSpace
open IncompressibleNavierStokes (Vec3)
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### 1. Private Calculus and Symplectic Operator Helpers -/

private lemma vec3_ext_rs {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma partialDeriv_const_mul_rs (k : Fin 3) (c : ℝ) (f : Vec3 → ℝ) (x : Vec3) :
    partialDeriv k (fun y ↦ c * f y) x = c * partialDeriv k f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · simpa only [smul_eq_mul] using partialDeriv_const_smul k c hf
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hnf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := fun hcf ↦ hf (by
        rw [show f = fun y ↦ c⁻¹ * (c * f y) from funext fun _ ↦ (inv_mul_cancel_left₀ hc _).symm]
        exact hcf.const_mul c⁻¹)
      simp [partialDeriv_apply, fderiv_zero_of_not_differentiableAt hnf,
        fderiv_zero_of_not_differentiableAt hf]

private lemma symplecticDeriv_const_mul_rs (A : Vec3) (i : Fin 3) (c : ℝ) (f : Vec3 → ℝ)
    (x : Vec3) :
    symplecticDeriv A i (fun y ↦ c * f y) x = c * symplecticDeriv A i f x := by
  fin_cases i <;> simp [partialDeriv_const_mul_rs] <;> ring

private lemma symplecticDeriv_congr_nhds_rs (A : Vec3) (i : Fin 3) {f g : Vec3 → ℝ} {x : Vec3}
    (h : f =ᶠ[𝓝 x] g) : symplecticDeriv A i f x = symplecticDeriv A i g x := by
  fin_cases i <;> simp [partialDeriv_congr_nhds _ h]

private lemma symplecticOp1_const_mul_rs (A : Vec3) (c : ℝ) (φ : Vec3 → ℝ) (x : Vec3) :
    symplecticOp1 A (fun y ↦ c * φ y) x = c • symplecticOp1 A φ x := by
  ext i; simp [symplecticDeriv_const_mul_rs]

private lemma symplecticOp2_const_mul_rs (A : Vec3) (c : ℝ) (ψ : Vec3 → ℝ) (x : Vec3) :
    symplecticOp2 A (fun y ↦ c * ψ y) x = c • symplecticOp2 A ψ x := by
  have hp : ∀ k : Fin 3, partialDeriv k (fun y ↦ c * ψ y) = fun y ↦ c * partialDeriv k ψ y :=
    fun k ↦ funext fun y ↦ partialDeriv_const_mul_rs k c ψ y
  apply vec3_ext_rs <;>
    simp only [symplecticOp2_apply_zero, symplecticOp2_apply_one, symplecticOp2_apply_two,
      PiLp.smul_apply, smul_eq_mul, hp, symplecticDeriv_const_mul_rs] <;> ring

private lemma symplecticOp1_congr_nhds_rs (A : Vec3) {φ₁ φ₂ : Vec3 → ℝ} {x : Vec3}
    (h : φ₁ =ᶠ[𝓝 x] φ₂) : symplecticOp1 A φ₁ x = symplecticOp1 A φ₂ x := by
  ext i; rw [symplecticOp1_apply, symplecticOp1_apply, symplecticDeriv_congr_nhds_rs A i h]

private lemma symplecticOp2_congr_nhds_rs (A : Vec3) {ψ₁ ψ₂ : Vec3 → ℝ} {x : Vec3}
    (h : ψ₁ =ᶠ[𝓝 x] ψ₂) : symplecticOp2 A ψ₁ x = symplecticOp2 A ψ₂ x := by
  have hp : ∀ k : Fin 3, partialDeriv k ψ₁ =ᶠ[𝓝 x] partialDeriv k ψ₂ := fun k ↦
    h.eventually_nhds.mono fun _ hy ↦ partialDeriv_congr_nhds k hy
  apply vec3_ext_rs <;>
    simp only [symplecticOp2_apply_zero, symplecticOp2_apply_one, symplecticOp2_apply_two,
      symplecticDeriv_congr_nhds_rs A _ (hp _)]

private lemma contDiffAt_symplecticOp1_rs {n m : WithTop ℕ∞} (A : Vec3) {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ n φ x) (hm : m + 1 ≤ n) : ContDiffAt ℝ m (symplecticOp1 A φ) x := by
  rw [show symplecticOp1 A φ = fun y ↦ WithLp.toLp 2 ![
      A 1 * partialDeriv 2 φ y - A 2 * partialDeriv 1 φ y,
      A 2 * partialDeriv 0 φ y - A 0 * partialDeriv 2 φ y,
      A 0 * partialDeriv 1 φ y - A 1 * partialDeriv 0 φ y] from by ext y i; fin_cases i <;> rfl]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr fun i ↦ ?_)
  fin_cases i <;> exact (contDiffAt_const.mul (hφ.partialDeriv hm _)).sub
    (contDiffAt_const.mul (hφ.partialDeriv hm _))

private lemma contDiffAt_symplecticOp2_rs {n m : WithTop ℕ∞} (A : Vec3) {ψ : Vec3 → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ n ψ x) (hm : m + 2 ≤ n) : ContDiffAt ℝ m (symplecticOp2 A ψ) x := by
  have hm1 : (m + 1) + 1 ≤ n := add_assoc m 1 1 ▸ hm
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr fun i ↦ ?_)
  fin_cases i <;> exact ((contDiffAt_const.mul ((hψ.partialDeriv hm1 _).partialDeriv le_rfl _)).sub
    (contDiffAt_const.mul ((hψ.partialDeriv hm1 _).partialDeriv le_rfl _))).sub
    ((contDiffAt_const.mul ((hψ.partialDeriv hm1 _).partialDeriv le_rfl _)).sub
    (contDiffAt_const.mul ((hψ.partialDeriv hm1 _).partialDeriv le_rfl _)))

private lemma spatialGrad_congr_nhds_rs {f g : Vec3 → ℝ} {x : Vec3} (h : f =ᶠ[𝓝 x] g) :
    spatialGrad f x = spatialGrad g x := by
  ext i; simp only [spatialGrad_apply, partialDeriv_congr_nhds i h]

private lemma spatialCurl_congr_nhds_rs {u v : Vec3 → Vec3} {x : Vec3} (h : u =ᶠ[𝓝 x] v) :
    spatialCurl u x = spatialCurl v x := by
  have hc : ∀ k : Fin 3, (fun y ↦ u y k) =ᶠ[𝓝 x] fun y ↦ v y k := fun k ↦
    h.mono fun y hy ↦ congrArg (fun w : Vec3 ↦ w k) hy
  apply vec3_ext_rs <;>
    simp only [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      partialDeriv_congr_nhds _ (hc _)]

private lemma spatialCurl_const_smul_rs (c : ℝ) (u : Vec3 → Vec3) (x : Vec3) :
    spatialCurl (fun y ↦ c • u y) x = c • spatialCurl u x := by
  apply vec3_ext_rs <;>
    simp only [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      PiLp.smul_apply, smul_eq_mul, partialDeriv_const_mul_rs] <;> ring

private lemma vecCurl_eq_spatialCurl_rs (u : Vec3 → Vec3) (x : Vec3) :
    IncompressibleNavierStokes.vecCurl u x = spatialCurl u x := by
  apply vec3_ext_rs <;> rfl

private lemma crossProduct3D_eq_crossVec3_rs (u v : Vec3) :
    PaperLib.PDE.crossProduct3D u v = crossVec3 u v := by
  apply vec3_ext_rs <;> rfl

/-! ### 2. General $(1,2)$-Symplectic Beltrami / Trkalian Reduction -/

/-- Stationary $(1,2)$-symplectic Beltrami velocity field
$u_0(x) = \{A \times \nabla\}(\lambda \Psi)(x) + \{(A \times \nabla) \times \nabla\}\Psi(x)$
associated with a scalar potential $\Psi : \mathbb{R}^3 \to \mathbb{R}$. -/
def symplecticBeltramiField (A : Vec3) (lam : ℝ) (Psi : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  symplecticOp1 A (fun y ↦ lam * Psi y) x + symplecticOp2 A Psi x

theorem symplecticBeltramiField_def (A : Vec3) (lam : ℝ) (Psi : Vec3 → ℝ) :
    symplecticBeltramiField A lam Psi =
      fun x ↦ symplecticOp1 A (fun y ↦ lam * Psi y) x + symplecticOp2 A Psi x := by rfl

@[simp, grind =]
theorem symplecticBeltramiField_apply (A : Vec3) (lam : ℝ) (Psi : Vec3 → ℝ) (x : Vec3) :
    symplecticBeltramiField A lam Psi x =
      symplecticOp1 A (fun y ↦ lam * Psi y) x + symplecticOp2 A Psi x := by rfl

/-- Decomposition of `symplecticBeltramiField` with $\lambda$ factored outside `symplecticOp1`. -/
theorem symplecticBeltramiField_eq_smul_add (A : Vec3) (lam : ℝ) (Psi : Vec3 → ℝ) (x : Vec3) :
    symplecticBeltramiField A lam Psi x = lam • symplecticOp1 A Psi x + symplecticOp2 A Psi x := by
  rw [symplecticBeltramiField_apply, symplecticOp1_const_mul_rs]

@[simp, grind =]
theorem symplecticBeltramiField_zero_left (lam : ℝ) (Psi : Vec3 → ℝ) :
    symplecticBeltramiField 0 lam Psi = 0 := by
  ext x i; fin_cases i <;> simp

@[simp, grind =]
theorem symplecticBeltramiField_zero_right (A : Vec3) (lam : ℝ) :
    symplecticBeltramiField A lam 0 = 0 := by
  ext x i
  have hp : ∀ k : Fin 3, partialDeriv k (0 : Vec3 → ℝ) = 0 := fun k ↦ by
    ext y; simp [partialDeriv_apply]
  fin_cases i <;> simp [symplecticBeltramiField_apply, hp, partialDeriv_apply]

/-- Unconditional scalar homogeneity of `symplecticBeltramiField` in the potential $\Psi$. -/
theorem symplecticBeltramiField_const_mul (A : Vec3) (lam c : ℝ) (Psi : Vec3 → ℝ) (x : Vec3) :
    symplecticBeltramiField A lam (fun y ↦ c * Psi y) x =
      c • symplecticBeltramiField A lam Psi x := by
  rw [symplecticBeltramiField_eq_smul_add, symplecticBeltramiField_eq_smul_add,
    symplecticOp1_const_mul_rs, symplecticOp2_const_mul_rs, smul_add, smul_comm]

/-- Local germ congruence for `symplecticBeltramiField`. -/
theorem symplecticBeltramiField_congr_nhds (A : Vec3) (lam : ℝ) {Psi₁ Psi₂ : Vec3 → ℝ} {x : Vec3}
    (h : Psi₁ =ᶠ[𝓝 x] Psi₂) :
    symplecticBeltramiField A lam Psi₁ x = symplecticBeltramiField A lam Psi₂ x := by
  rw [symplecticBeltramiField_eq_smul_add, symplecticBeltramiField_eq_smul_add,
    symplecticOp1_congr_nhds_rs A h, symplecticOp2_congr_nhds_rs A h]

/-- Additivity of `symplecticBeltramiField` on $C^2$ potentials at a point $x$. -/
theorem symplecticBeltramiField_add_of_contDiffAt (A : Vec3) (lam : ℝ) {Psi₁ Psi₂ : Vec3 → ℝ}
    {x : Vec3} (h₁ : ContDiffAt ℝ 2 Psi₁ x) (h₂ : ContDiffAt ℝ 2 Psi₂ x) :
    symplecticBeltramiField A lam (fun y ↦ Psi₁ y + Psi₂ y) x =
      symplecticBeltramiField A lam Psi₁ x + symplecticBeltramiField A lam Psi₂ x := by
  have hd1 := h₁.differentiableAt (by norm_num)
  have hd2 := h₂.differentiableAt (by norm_num)
  have hop1 : ∀ y, DifferentiableAt ℝ Psi₁ y → DifferentiableAt ℝ Psi₂ y →
      symplecticOp1 A (fun z ↦ Psi₁ z + Psi₂ z) y =
        symplecticOp1 A Psi₁ y + symplecticOp1 A Psi₂ y := fun y hy1 hy2 ↦ by
    ext i; fin_cases i <;> simp [symplecticOp1_apply, partialDeriv_add _ hy1 hy2] <;> ring
  have hev : symplecticOp1 A (fun z ↦ Psi₁ z + Psi₂ z) =ᶠ[𝓝 x]
      fun y ↦ symplecticOp1 A Psi₁ y + symplecticOp1 A Psi₂ y :=
    ((h₁.eventually (by simp)).and (h₂.eventually (by simp))).mono fun y ⟨hy1, hy2⟩ ↦
      hop1 y (hy1.differentiableAt (by norm_num)) (hy2.differentiableAt (by norm_num))
  have hop2 : symplecticOp2 A (fun z ↦ Psi₁ z + Psi₂ z) x =
      symplecticOp2 A Psi₁ x + symplecticOp2 A Psi₂ x := by
    rw [symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A (h₁.add h₂),
      symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A h₁,
      symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A h₂,
      spatialCurl_congr_nhds_rs hev,
      spatialCurl_add
        ((contDiffAt_symplecticOp1_rs A h₁ (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        ((contDiffAt_symplecticOp1_rs A h₂ (m := 1) (by norm_num)).differentiableAt one_ne_zero),
      neg_add]
  rw [symplecticBeltramiField_eq_smul_add, symplecticBeltramiField_eq_smul_add,
    symplecticBeltramiField_eq_smul_add, hop1 x hd1 hd2, hop2, smul_add]
  abel

/-- Pointwise $C^m$ regularity of `symplecticBeltramiField` when $\Psi$ is $C^n$ and
$m + 2 \le n$. -/
theorem contDiffAt_symplecticBeltramiField {n m : WithTop ℕ∞} (A : Vec3) (lam : ℝ)
    {Psi : Vec3 → ℝ} {x : Vec3} (hPsi : ContDiffAt ℝ n Psi x) (hm : m + 2 ≤ n) :
    ContDiffAt ℝ m (symplecticBeltramiField A lam Psi) x := by
  have hm1 : m + 1 ≤ n := le_trans (by gcongr; norm_num) hm
  exact (contDiffAt_symplecticOp1_rs A (contDiffAt_const.mul hPsi) hm1).add
    (contDiffAt_symplecticOp2_rs A hPsi hm)

/-- Domain $C^m$ regularity of `symplecticBeltramiField` on an open set $\Omega$. -/
theorem contDiffOn_symplecticBeltramiField {n m : WithTop ℕ∞} {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (A : Vec3) (lam : ℝ) {Psi : Vec3 → ℝ} (hPsi : ContDiffOn ℝ n Psi Ω) (hm : m + 2 ≤ n) :
    ContDiffOn ℝ m (symplecticBeltramiField A lam Psi) Ω :=
  fun _ hx ↦ (contDiffAt_symplecticBeltramiField A lam (hPsi.contDiffAt (hΩ.mem_nhds hx))
    hm).contDiffWithinAt

/-- Global $C^m$ regularity of `symplecticBeltramiField` on $\mathbb{R}^3$. -/
theorem contDiff_symplecticBeltramiField {n m : WithTop ℕ∞} (A : Vec3) (lam : ℝ)
    {Psi : Vec3 → ℝ} (hPsi : ContDiff ℝ n Psi) (hm : m + 2 ≤ n) :
    ContDiff ℝ m (symplecticBeltramiField A lam Psi) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_symplecticBeltramiField A lam hPsi.contDiffAt hm

/-- Stationary Bernoulli pressure $P_0(x) = -\frac{1}{2} \|u_0(x)\|^2$ balancing self-convection of
a Beltrami velocity field $u_0$. -/
def symplecticBeltramiPressure (u₀ : Vec3 → Vec3) (x : Vec3) : ℝ :=
  -(1 / 2 : ℝ) * ‖u₀ x‖ ^ 2

theorem symplecticBeltramiPressure_def (u₀ : Vec3 → Vec3) :
    symplecticBeltramiPressure u₀ = fun x ↦ -(1 / 2 : ℝ) * ‖u₀ x‖ ^ 2 := by rfl

@[simp, grind =]
theorem symplecticBeltramiPressure_apply (u₀ : Vec3 → Vec3) (x : Vec3) :
    symplecticBeltramiPressure u₀ x = -(1 / 2 : ℝ) * ‖u₀ x‖ ^ 2 := by rfl

/-- Time-dependent viscous Beltrami Navier–Stokes velocity field
$u(t, x) = e^{-\nu \lambda^2 t} u_0(x)$ associated with `symplecticBeltramiField A lam Psi`. -/
def symplecticBeltramiFlow (ν lam : ℝ) (A : Vec3) (Psi : Vec3 → ℝ) : ℝ × Vec3 → Vec3 :=
  fun p ↦ Real.exp (-ν * lam ^ 2 * p.1) • symplecticBeltramiField A lam Psi p.2

theorem symplecticBeltramiFlow_def (ν lam : ℝ) (A : Vec3) (Psi : Vec3 → ℝ) :
    symplecticBeltramiFlow ν lam A Psi =
      fun p ↦ Real.exp (-ν * lam ^ 2 * p.1) • symplecticBeltramiField A lam Psi p.2 := by rfl

@[simp, grind =]
theorem symplecticBeltramiFlow_apply (ν lam : ℝ) (A : Vec3) (Psi : Vec3 → ℝ) (p : ℝ × Vec3) :
    symplecticBeltramiFlow ν lam A Psi p =
      Real.exp (-ν * lam ^ 2 * p.1) • symplecticBeltramiField A lam Psi p.2 := by rfl

/-- Space-time factored form $u(t, x) = e^{-\nu \lambda^2 t} u_0(x)$ of `symplecticBeltramiFlow`. -/
theorem symplecticBeltramiFlow_eq_exp_smul (ν lam : ℝ) (A : Vec3) (Psi : Vec3 → ℝ)
    (t : ℝ) (x : Vec3) :
    symplecticBeltramiFlow ν lam A Psi (t, x) =
      Real.exp (-ν * lam ^ 2 * t) • symplecticBeltramiField A lam Psi x := by rfl

/-- Equivalence between `symplecticBeltramiFlow` and the $(1,2)$-symplectic representation applied
directly to the decaying potentials
$(e^{-\nu \lambda^2 t} \lambda \Psi, e^{-\nu \lambda^2 t} \Psi)$. -/
theorem symplecticBeltramiFlow_eq_symplecticRep12 (ν lam : ℝ) (A : Vec3) (Psi : Vec3 → ℝ)
    (t : ℝ) (x : Vec3) :
    symplecticBeltramiFlow ν lam A Psi (t, x) =
      symplecticOp1 A (fun y ↦ Real.exp (-ν * lam ^ 2 * t) * (lam * Psi y)) x +
        symplecticOp2 A (fun y ↦ Real.exp (-ν * lam ^ 2 * t) * Psi y) x := by
  rw [symplecticBeltramiFlow_eq_exp_smul, symplecticBeltramiField_apply, smul_add,
    ← symplecticOp1_const_mul_rs, ← symplecticOp2_const_mul_rs]

/-- Time-dependent Bernoulli pressure $P(t, x) = -\frac{1}{2} \|u(t, x)\|^2$ for
`symplecticBeltramiFlow`. -/
def symplecticBeltramiFlowPressure (ν lam : ℝ) (A : Vec3) (Psi : Vec3 → ℝ) : ℝ × Vec3 → ℝ :=
  fun p ↦ -(1 / 2 : ℝ) * ‖symplecticBeltramiFlow ν lam A Psi p‖ ^ 2

theorem symplecticBeltramiFlowPressure_def (ν lam : ℝ) (A : Vec3) (Psi : Vec3 → ℝ) :
    symplecticBeltramiFlowPressure ν lam A Psi =
      fun p ↦ -(1 / 2 : ℝ) * ‖symplecticBeltramiFlow ν lam A Psi p‖ ^ 2 := by rfl

@[simp, grind =]
theorem symplecticBeltramiFlowPressure_apply (ν lam : ℝ) (A : Vec3) (Psi : Vec3 → ℝ)
    (p : ℝ × Vec3) :
    symplecticBeltramiFlowPressure ν lam A Psi p =
      -(1 / 2 : ℝ) * ‖symplecticBeltramiFlow ν lam A Psi p‖ ^ 2 := by rfl

/-- Exponential decay factorization $P(t, x) = e^{-2 \nu \lambda^2 t} P_0(x)$ of
`symplecticBeltramiFlowPressure`. -/
theorem symplecticBeltramiFlowPressure_eq_exp_mul (ν lam : ℝ) (A : Vec3) (Psi : Vec3 → ℝ)
    (t : ℝ) (x : Vec3) :
    symplecticBeltramiFlowPressure ν lam A Psi (t, x) =
      Real.exp (-2 * ν * lam ^ 2 * t) *
        symplecticBeltramiPressure (symplecticBeltramiField A lam Psi) x := by
  rw [symplecticBeltramiFlowPressure_apply, symplecticBeltramiFlow_eq_exp_smul,
    symplecticBeltramiPressure_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
  ring_nf

/-- Pointwise vanishing divergence of `symplecticBeltramiField` on an open set $\Omega$ where
$\Psi$ is $C^3$. -/
theorem spatialDiv_symplecticBeltramiField_eq_zero {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (A : Vec3) (lam : ℝ) {Psi : Vec3 → ℝ} (hPsi : ContDiffOn ℝ 3 Psi Ω) {x : Vec3} (hx : x ∈ Ω) :
    spatialDiv (symplecticBeltramiField A lam Psi) x = 0 := by
  have hPsi_at := hPsi.contDiffAt (hΩ.mem_nhds hx)
  exact spatialDiv_symplecticRep12 A (contDiffAt_const.mul (hPsi_at.of_le (by norm_num))) hPsi_at

/-- Classical divergence-freeness of `symplecticBeltramiField` on an open set $\Omega$ where $\Psi$
is $C^3$. -/
theorem isClassicalDivergenceFreeOn_symplecticBeltramiField {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (A : Vec3) (lam : ℝ) {Psi : Vec3 → ℝ} (hPsi : ContDiffOn ℝ 3 Psi Ω) :
    IsClassicalDivergenceFreeOn Ω (symplecticBeltramiField A lam Psi) := by
  have hu1 : ContDiffOn ℝ 1 (symplecticBeltramiField A lam Psi) Ω :=
    contDiffOn_symplecticBeltramiField hΩ A lam hPsi (by norm_num)
  refine ⟨hu1.differentiableOn one_ne_zero, fun x hx ↦ ?_⟩
  have hdiff := (hu1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  rw [pointwiseDiv_apply, ← spatialDiv_eq_trace_fderiv hdiff]
  exact spatialDiv_symplecticBeltramiField_eq_zero hΩ A lam hPsi hx

/-- **Beltrami / Trkalian curl identity:** if $-\Delta \Psi = \lambda^2 \Psi$ on an open set
$\Omega$, then $\nabla \times u_0 = -\lambda u_0$ on $\Omega$ for
$u_0 = \mathrm{symplecticBeltramiField}\, A\, \lambda\, \Psi$. -/
theorem spatialCurl_symplecticBeltramiField {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (A : Vec3) (lam : ℝ) {Psi : Vec3 → ℝ} (hPsi : ContDiffOn ℝ 3 Psi Ω)
    (hHelm : ∀ y ∈ Ω, -Δ Psi y = lam ^ 2 * Psi y) {x : Vec3} (hx : x ∈ Ω) :
    spatialCurl (symplecticBeltramiField A lam Psi) x =
      (-lam) • symplecticBeltramiField A lam Psi x := by
  have hPsi_at := hPsi.contDiffAt (hΩ.mem_nhds hx)
  have hlap_ev : Δ Psi =ᶠ[𝓝 x] fun y ↦ (-lam) * (lam * Psi y) :=
    Filter.Eventually.mono (hΩ.mem_nhds hx) fun y hy ↦ by
      have h := congrArg Neg.neg (hHelm y hy)
      rw [neg_neg] at h
      linarith
  have hlhs : spatialCurl (symplecticBeltramiField A lam Psi) x =
      -symplecticOp2 A (fun y ↦ lam * Psi y) x + symplecticOp1 A (Δ Psi) x := by
    rw [symplecticBeltramiField_def]
    exact spatialCurl_symplecticRep12 A
      (contDiffAt_const.mul (hPsi_at.of_le (by norm_num))) hPsi_at
  rw [hlhs, symplecticOp1_congr_nhds_rs A hlap_ev,
    symplecticOp1_const_mul_rs A (-lam) (fun y ↦ lam * Psi y) x,
    symplecticOp2_const_mul_rs A lam Psi x, ← neg_smul,
    symplecticBeltramiField_apply, smul_add, add_comm]

/-- **Vector Helmholtz identity:** if $\Psi$ is $C^4$ on an open set $\Omega$ and satisfies
$-\Delta \Psi = \lambda^2 \Psi$ on $\Omega$, then
$\Delta u_0 = -\lambda^2 u_0$ on $\Omega$ for
$u_0 = \mathrm{symplecticBeltramiField}\, A\, \lambda\, \Psi$. -/
theorem laplacian_symplecticBeltramiField {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (A : Vec3) (lam : ℝ) {Psi : Vec3 → ℝ} (hPsi : ContDiffOn ℝ 4 Psi Ω)
    (hHelm : ∀ y ∈ Ω, -Δ Psi y = lam ^ 2 * Psi y) {x : Vec3} (hx : x ∈ Ω) :
    Δ (symplecticBeltramiField A lam Psi) x =
      -(lam ^ 2) • symplecticBeltramiField A lam Psi x := by
  let u₀ := symplecticBeltramiField A lam Psi
  have hPsi3 : ContDiffOn ℝ 3 Psi Ω := hPsi.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u₀ x :=
    contDiffAt_symplecticBeltramiField A lam (hPsi.contDiffAt (hΩ.mem_nhds hx)) (by norm_num)
  have hdiv_ev : spatialDiv u₀ =ᶠ[𝓝 x] 0 :=
    Filter.Eventually.mono (hΩ.mem_nhds hx) fun y hy ↦
      spatialDiv_symplecticBeltramiField_eq_zero hΩ A lam hPsi3 hy
  have hcurl_ev : spatialCurl u₀ =ᶠ[𝓝 x] fun y ↦ (-lam) • u₀ y :=
    Filter.Eventually.mono (hΩ.mem_nhds hx) fun y hy ↦
      spatialCurl_symplecticBeltramiField hΩ A lam hPsi3 hHelm hy
  have hcc : spatialCurl (spatialCurl u₀) x = (lam ^ 2) • u₀ x := by
    rw [spatialCurl_congr_nhds_rs hcurl_ev, spatialCurl_const_smul_rs (-lam) u₀ x,
      spatialCurl_symplecticBeltramiField hΩ A lam hPsi3 hHelm hx, smul_smul]
    exact congrArg (· • u₀ x) (by ring)
  have hgrad0 : spatialGrad (spatialDiv u₀) x = 0 := by
    rw [spatialGrad_congr_nhds_rs hdiv_ev]
    ext i; simp [spatialGrad_apply]
  have hvec := laplacian_vec_eq_spatialGrad_spatialDiv_sub_spatialCurl_spatialCurl hu2
  rw [hgrad0, hcc, zero_sub, ← neg_smul] at hvec
  exact hvec

private lemma hasGradientAt_const_mul_norm_sq {u₀ : Vec3 → Vec3} {x : Vec3}
    (hu₀ : DifferentiableAt ℝ u₀ x) (c : ℝ) :
    ∇ (fun y ↦ c * ‖u₀ y‖ ^ 2) x = c • ∇ (fun y ↦ ‖u₀ y‖ ^ 2) x := by
  have hns : DifferentiableAt ℝ (fun y ↦ ‖u₀ y‖ ^ 2) x := by
    rw [show (fun y ↦ ‖u₀ y‖ ^ 2) = fun y ↦ ⟪u₀ y, u₀ y⟫_ℝ from
      funext fun y ↦ (real_inner_self_eq_norm_sq (u₀ y)).symm]
    exact hu₀.inner ℝ hu₀
  rw [gradient, gradient, (hns.hasFDerivAt.const_mul c).fderiv, map_smul]

/-- **Beltrami Lamb cancellation:** for
$u_0 = \mathrm{symplecticBeltramiField}\, A\, \lambda\, \Psi$ with $-\Delta \Psi = \lambda^2 \Psi$
on open $\Omega$, self-convection reduces to the Bernoulli pressure gradient
$(u_0 \cdot \nabla) u_0 = \nabla(\frac{1}{2}\|u_0\|^2) = -\nabla P_0$ on $\Omega$. -/
theorem directionalConvection_symplecticBeltramiField {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (A : Vec3) (lam : ℝ) {Psi : Vec3 → ℝ} (hPsi : ContDiffOn ℝ 3 Psi Ω)
    (hHelm : ∀ y ∈ Ω, -Δ Psi y = lam ^ 2 * Psi y) {x : Vec3} (hx : x ∈ Ω) :
    directionalConvection (symplecticBeltramiField A lam Psi)
        (symplecticBeltramiField A lam Psi) x =
      ∇ (fun y ↦ (1 / 2 : ℝ) * ‖symplecticBeltramiField A lam Psi y‖ ^ 2) x ∧
    directionalConvection (symplecticBeltramiField A lam Psi)
        (symplecticBeltramiField A lam Psi) x =
      -∇ (symplecticBeltramiPressure (symplecticBeltramiField A lam Psi)) x := by
  let u₀ := symplecticBeltramiField A lam Psi
  have hu_diff : DifferentiableAt ℝ u₀ x :=
    (contDiffAt_symplecticBeltramiField A lam (hPsi.contDiffAt (hΩ.mem_nhds hx))
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlamb : directionalConvection u₀ u₀ x = (1 / 2 : ℝ) • ∇ (fun y ↦ ‖u₀ y‖ ^ 2) x := by
    rw [← TauCeti.PDE.spatialConvection_eq_directionalConvection hu_diff,
      PaperLib.PDE.spatialConvection_self_eq_half_gradient_norm_sq_sub_cross_of_differentiableAt
        hu_diff,
      vecCurl_eq_spatialCurl_rs, crossProduct3D_eq_crossVec3_rs,
      spatialCurl_symplecticBeltramiField hΩ A lam hPsi hHelm hx,
      crossVec3_smul_right, crossVec3_self, smul_zero, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [hlamb, hasGradientAt_const_mul_norm_sq hu_diff (1 / 2 : ℝ)]
  · rw [hlamb, symplecticBeltramiPressure_def,
      hasGradientAt_const_mul_norm_sq hu_diff (-(1 / 2 : ℝ)), neg_smul, neg_neg]

/-- **Stationary Euler solution theorem for $(1,2)$-symplectic Beltrami fields:** if $\Psi$ is
$C^3$ on an open domain $\Omega \subseteq \mathbb{R}^3$ and satisfies $-\Delta \Psi = \lambda^2
\Psi$ on $\Omega$, then `(symplecticBeltramiField A lam Psi, symplecticBeltramiPressure ...)` is a
classical steady incompressible Euler flow on $\Omega$. -/
theorem isSteadyEulerFlowOn_symplecticBeltramiField {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (A : Vec3) (lam : ℝ) {Psi : Vec3 → ℝ} (hPsi : ContDiffOn ℝ 3 Psi Ω)
    (hHelm : ∀ y ∈ Ω, -Δ Psi y = lam ^ 2 * Psi y) :
    IsSteadyEulerFlowOn Ω (symplecticBeltramiField A lam Psi)
      (symplecticBeltramiPressure (symplecticBeltramiField A lam Psi)) := by
  let u₀ := symplecticBeltramiField A lam Psi
  have hu1 : ContDiffOn ℝ 1 u₀ Ω :=
    contDiffOn_symplecticBeltramiField hΩ A lam hPsi (by norm_num)
  have hu_diff : DifferentiableOn ℝ u₀ Ω := hu1.differentiableOn one_ne_zero
  have hP_diff : DifferentiableOn ℝ (symplecticBeltramiPressure u₀) Ω := by
    rw [symplecticBeltramiPressure_def,
      show (fun x ↦ -(1 / 2 : ℝ) * ‖u₀ x‖ ^ 2) = fun x ↦ -(1 / 2 : ℝ) * ⟪u₀ x, u₀ x⟫_ℝ from
        funext fun x ↦ by rw [real_inner_self_eq_norm_sq]]
    exact (hu_diff.inner ℝ hu_diff).const_mul _
  exact ⟨hu_diff, hP_diff, isClassicalDivergenceFreeOn_symplecticBeltramiField hΩ A lam hPsi,
    fun x hx ↦ (directionalConvection_symplecticBeltramiField hΩ A lam hPsi hHelm hx).2⟩

/-- Global steady Euler flow theorem on $\mathbb{R}^3$ for a $C^3$ Helmholtz potential $\Psi$. -/
theorem isSteadyEulerFlow_symplecticBeltramiField (A : Vec3) (lam : ℝ) {Psi : Vec3 → ℝ}
    (hPsi : ContDiff ℝ 3 Psi) (hHelm : ∀ x : Vec3, -Δ Psi x = lam ^ 2 * Psi x) :
    IsSteadyEulerFlow (symplecticBeltramiField A lam Psi)
      (symplecticBeltramiPressure (symplecticBeltramiField A lam Psi)) :=
  isSteadyEulerFlowOn_symplecticBeltramiField isOpen_univ A lam hPsi.contDiffOn
    fun x _ ↦ hHelm x

/-- **Viscous Navier–Stokes solution theorem for $(1,2)$-symplectic Beltrami flows:** if $\Psi$ is
$C^4$ on an open domain $\Omega \subseteq \mathbb{R}^3$ and satisfies $-\Delta \Psi = \lambda^2
\Psi$ on $\Omega$, then for every viscosity $\nu \in \mathbb{R}$,
`(symplecticBeltramiFlow ν lam A Psi, symplecticBeltramiFlowPressure ν lam A Psi)` solves the
unforced classical incompressible Navier–Stokes equations on $\mathbb{R} \times \Omega$. -/
theorem isClassicalNavierStokesOn_symplecticBeltramiFlow {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (ν lam : ℝ) (A : Vec3) {Psi : Vec3 → ℝ} (hPsi : ContDiffOn ℝ 4 Psi Ω)
    (hHelm : ∀ y ∈ Ω, -Δ Psi y = lam ^ 2 * Psi y) :
    IsClassicalNavierStokesOn ν 0 Set.univ Ω (symplecticBeltramiFlow ν lam A Psi)
      (symplecticBeltramiFlowPressure ν lam A Psi) := by
  let u₀ := symplecticBeltramiField A lam Psi
  let P₀ := symplecticBeltramiPressure u₀
  have hPsi3 : ContDiffOn ℝ 3 Psi Ω := hPsi.of_le (by norm_num)
  have hu₀2 : ContDiffOn ℝ 2 u₀ Ω :=
    contDiffOn_symplecticBeltramiField hΩ A lam hPsi (by norm_num)
  have heuler := isSteadyEulerFlowOn_symplecticBeltramiField hΩ A lam hPsi3 hHelm
  intro t _
  let c := Real.exp (-ν * lam ^ 2 * t)
  let c₂ := Real.exp (-2 * ν * lam ^ 2 * t)
  have hc₂ : c ^ 2 = c₂ := by
    dsimp only [c, c₂]; rw [← Real.exp_nat_mul]; ring_nf
  have hslice_u : (fun x ↦ symplecticBeltramiFlow ν lam A Psi (t, x)) = c • u₀ := rfl
  have hslice_P : (fun x ↦ symplecticBeltramiFlowPressure ν lam A Psi (t, x)) =
      fun x ↦ c₂ * P₀ x :=
    funext fun x ↦ symplecticBeltramiFlowPressure_eq_exp_mul ν lam A Psi t x
  refine ⟨hslice_u ▸ hu₀2.const_smul c, ?_,
    hslice_P ▸ heuler.differentiableOn_pressure.const_mul c₂, fun x hx ↦ ?_⟩
  · refine ⟨hslice_u ▸ (heuler.differentiableOn_vel.const_smul c), fun x hx ↦ ?_⟩
    have hux : DifferentiableAt ℝ u₀ x :=
      heuler.differentiableOn_vel.differentiableAt (hΩ.mem_nhds hx)
    rw [hslice_u, pointwiseDiv_apply, (hux.hasFDerivAt.const_smul c).fderiv,
      show ((c • fderiv ℝ u₀ x : Vec3 →L[ℝ] Vec3) : Vec3 →ₗ[ℝ] Vec3) =
        c • (fderiv ℝ u₀ x : Vec3 →ₗ[ℝ] Vec3) from rfl,
      map_smul, ← pointwiseDiv_apply,
      heuler.isClassicalDivergenceFreeOn.pointwiseDiv_eq_zero hx, smul_zero]
  · have htime : HasDerivAt (fun s ↦ symplecticBeltramiFlow ν lam A Psi (s, x))
        ((-ν * lam ^ 2 * c) • u₀ x) t := by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-ν * lam ^ 2 * s)) (-ν * lam ^ 2 * c) t :=
        (((hasDerivAt_id t).const_mul (-ν * lam ^ 2)).exp).congr_deriv (by dsimp only [c, id]; ring)
      exact hexp.smul_const (u₀ x)
    refine ⟨htime.differentiableAt, ?_⟩
    have hux : DifferentiableAt ℝ u₀ x :=
      heuler.differentiableOn_vel.differentiableAt (hΩ.mem_nhds hx)
    have hPx : DifferentiableAt ℝ P₀ x :=
      heuler.differentiableOn_pressure.differentiableAt (hΩ.mem_nhds hx)
    have hu₀2_at : ContDiffAt ℝ 2 u₀ x := hu₀2.contDiffAt (hΩ.mem_nhds hx)
    have hlap : Δ (c • u₀) x = c • Δ u₀ x :=
      hu₀2_at.laplacian_CLM_comp_left (l := ContinuousLinearMap.lsmul ℝ ℝ c)
    have hconv : directionalConvection (c • u₀) (c • u₀) x =
        c₂ • directionalConvection u₀ u₀ x := by
      rw [directionalConvection_apply, (hux.hasFDerivAt.const_smul c).fderiv,
        smul_apply, Pi.smul_apply, map_smul, ← directionalConvection_apply,
        smul_smul, ← sq, hc₂]
    have hgradP : ∇ (fun y ↦ c₂ * P₀ y) x = c₂ • ∇ P₀ x := by
      rw [gradient, gradient, (hPx.hasFDerivAt.const_mul c₂).fderiv, map_smul]
    have hmom₀ : directionalConvection u₀ u₀ x = -∇ P₀ x := heuler.momentum hx
    have hΔu₀ : Δ u₀ x = -(lam ^ 2) • u₀ x :=
      laplacian_symplecticBeltramiField hΩ A lam hPsi hHelm hx
    rw [htime.deriv, hslice_u, hslice_P, hlap, hΔu₀, hconv, hmom₀, hgradP, Pi.zero_apply,
      smul_neg, smul_smul, smul_smul]
    have hlin : (-ν * lam ^ 2 * c) • u₀ x - (ν * c * -lam ^ 2) • u₀ x = 0 := by
      rw [← sub_smul]
      convert zero_smul ℝ (u₀ x) using 2
      ring
    calc (-ν * lam ^ 2 * c) • u₀ x + -(c₂ • ∇ P₀ x) - (ν * c * -lam ^ 2) • u₀ x +
            c₂ • ∇ P₀ x
        = ((-ν * lam ^ 2 * c) • u₀ x - (ν * c * -lam ^ 2) • u₀ x) +
            (-(c₂ • ∇ P₀ x) + c₂ • ∇ P₀ x) := by abel
      _ = 0 := by rw [hlin, neg_add_cancel, add_zero]

private lemma contDiffOn_exp_mul_spatial {n : WithTop ℕ∞} {Ω : Set Vec3}
    (α : ℝ) {f : Vec3 → ℝ} (hf : ContDiffOn ℝ n f Ω) :
    ContDiffOn ℝ n (fun p : ℝ × Vec3 ↦ Real.exp (α * p.1) * f p.2) (Set.univ ×ˢ Ω) := by
  have hexp : ContDiffOn ℝ n (fun p : ℝ × Vec3 ↦ Real.exp (α * p.1)) (Set.univ ×ˢ Ω) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).of_le le_top).contDiffOn
  have hsp : ContDiffOn ℝ n (fun p : ℝ × Vec3 ↦ f p.2) (Set.univ ×ˢ Ω) :=
    hf.comp contDiff_snd.contDiffOn fun p hp ↦ hp.2
  exact hexp.mul hsp

/-- Compatibility with Section 1's reduced $\varphi$-equation: when $\Psi$ is $C^6$ on open
$\Omega$ and satisfies $-\Delta \Psi = \lambda^2 \Psi$, the potentials
$(\varphi(t, x), \psi(t, x)) =
(e^{-\nu \lambda^2 t} \lambda \Psi(x), e^{-\nu \lambda^2 t} \Psi(x))$
satisfy `symplecticRep12_navierStokes_phi` on $\mathbb{R} \times \Omega$. -/
theorem symplecticBeltramiFlow_satisfies_reduced_phi {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (ν lam : ℝ) (A : Vec3) {Psi : Vec3 → ℝ} (hPsi : ContDiffOn ℝ 6 Psi Ω)
    (hHelm : ∀ y ∈ Ω, -Δ Psi y = lam ^ 2 * Psi y) (t : ℝ) {x : Vec3} (hx : x ∈ Ω) :
    let φ : ℝ → Vec3 → ℝ := fun s y ↦ Real.exp (-ν * lam ^ 2 * s) * (lam * Psi y)
    let ψ : ℝ → Vec3 → ℝ := fun s y ↦ Real.exp (-ν * lam ^ 2 * s) * Psi y
    let φ₁ : Vec3 → ℝ := fun y ↦ deriv (fun s ↦ φ s y) t - ν * Δ (φ t) y
    (‖A‖ ^ 2 * Δ φ₁ x - directionalDerivTwice A φ₁ x) +
      ∑ i : Fin 3, symplecticDeriv A i
        (fun y ↦ directionalConvection
          (fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z)
          (fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z) y i) x = 0 := by
  let φ : ℝ → Vec3 → ℝ := fun s y ↦ Real.exp (-ν * lam ^ 2 * s) * (lam * Psi y)
  let ψ : ℝ → Vec3 → ℝ := fun s y ↦ Real.exp (-ν * lam ^ 2 * s) * Psi y
  have hφ4 : ContDiffOn ℝ 4 (Function.uncurry φ) (Set.univ ×ˢ Ω) :=
    contDiffOn_exp_mul_spatial (-ν * lam ^ 2)
      ((contDiffOn_const (c := lam)).mul (hPsi.of_le (by norm_num)))
  have hψ5 : ContDiffOn ℝ 5 (Function.uncurry ψ) (Set.univ ×ˢ Ω) :=
    contDiffOn_exp_mul_spatial (-ν * lam ^ 2) (hPsi.of_le (by norm_num))
  have hns : IsClassicalNavierStokesOn ν 0 Set.univ Ω
      (fun (s, y) ↦ symplecticOp1 A (φ s) y + symplecticOp2 A (ψ s) y)
      (symplecticBeltramiFlowPressure ν lam A Psi) := by
    have heq : (fun (s, y) ↦ symplecticOp1 A (φ s) y + symplecticOp2 A (ψ s) y) =
        symplecticBeltramiFlow ν lam A Psi :=
      funext fun ⟨s, y⟩ ↦ (symplecticBeltramiFlow_eq_symplecticRep12 ν lam A Psi s y).symm
    rw [heq]
    exact isClassicalNavierStokesOn_symplecticBeltramiFlow hΩ ν lam A
      (hPsi.of_le (by norm_num)) hHelm
  exact symplecticRep12_navierStokes_phi isOpen_univ hΩ A φ ψ
    (symplecticBeltramiFlowPressure ν lam A Psi) hφ4 hψ5 hns (Set.mem_univ t) hx

/-- Compatibility with Section 1's reduced $\psi$-equation: when $\Psi$ is $C^6$ on open
$\Omega$ and satisfies $-\Delta \Psi = \lambda^2 \Psi$, the potentials
$(\varphi(t, x), \psi(t, x)) =
(e^{-\nu \lambda^2 t} \lambda \Psi(x), e^{-\nu \lambda^2 t} \Psi(x))$
satisfy `symplecticRep12_navierStokes_psi` on $\mathbb{R} \times \Omega$. -/
theorem symplecticBeltramiFlow_satisfies_reduced_psi {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (ν lam : ℝ) (A : Vec3) {Psi : Vec3 → ℝ} (hPsi : ContDiffOn ℝ 6 Psi Ω)
    (hHelm : ∀ y ∈ Ω, -Δ Psi y = lam ^ 2 * Psi y) (t : ℝ) {x : Vec3} (hx : x ∈ Ω) :
    let φ : ℝ → Vec3 → ℝ := fun s y ↦ Real.exp (-ν * lam ^ 2 * s) * (lam * Psi y)
    let ψ : ℝ → Vec3 → ℝ := fun s y ↦ Real.exp (-ν * lam ^ 2 * s) * Psi y
    let u : ℝ → Vec3 → Vec3 := fun s y ↦ symplecticOp1 A (φ s) y + symplecticOp2 A (ψ s) y
    let vort : ℝ → Vec3 → Vec3 := fun s y ↦ spatialCurl (u s) y
    let ψ₁ : Vec3 → ℝ := fun y ↦ deriv (fun s ↦ ψ s y) t - ν * Δ (ψ t) y
    (‖A‖ ^ 2 * Δ (Δ ψ₁) x - directionalDerivTwice A (Δ ψ₁) x) +
      ∑ i : Fin 3, symplecticDeriv A i
        (fun y ↦ (directionalConvection (u t) (vort t) y -
          directionalConvection (vort t) (u t) y) i) x = 0 := by
  let φ : ℝ → Vec3 → ℝ := fun s y ↦ Real.exp (-ν * lam ^ 2 * s) * (lam * Psi y)
  let ψ : ℝ → Vec3 → ℝ := fun s y ↦ Real.exp (-ν * lam ^ 2 * s) * Psi y
  have hφ5 : ContDiffOn ℝ 5 (Function.uncurry φ) (Set.univ ×ˢ Ω) :=
    contDiffOn_exp_mul_spatial (-ν * lam ^ 2)
      ((contDiffOn_const (c := lam)).mul (hPsi.of_le (by norm_num)))
  have hψ6 : ContDiffOn ℝ 6 (Function.uncurry ψ) (Set.univ ×ˢ Ω) :=
    contDiffOn_exp_mul_spatial (-ν * lam ^ 2) hPsi
  have hns : IsClassicalNavierStokesOn ν 0 Set.univ Ω
      (fun (s, y) ↦ symplecticOp1 A (φ s) y + symplecticOp2 A (ψ s) y)
      (symplecticBeltramiFlowPressure ν lam A Psi) := by
    have heq : (fun (s, y) ↦ symplecticOp1 A (φ s) y + symplecticOp2 A (ψ s) y) =
        symplecticBeltramiFlow ν lam A Psi :=
      funext fun ⟨s, y⟩ ↦ (symplecticBeltramiFlow_eq_symplecticRep12 ν lam A Psi s y).symm
    rw [heq]
    exact isClassicalNavierStokesOn_symplecticBeltramiFlow hΩ ν lam A
      (hPsi.of_le (by norm_num)) hHelm
  exact symplecticRep12_navierStokes_psi isOpen_univ hΩ A φ ψ
    (symplecticBeltramiFlowPressure ν lam A Psi) hφ5 hψ6 hns (Set.mem_univ t) hx

/-! ### 3. 3D Radial Laplacian Equivalence and Punctured-Space Profiles -/

/-- Punctured three-dimensional Euclidean space $\mathbb{R}^3 \setminus \{0\}$. -/
def puncturedVec3 : Set Vec3 := {0}ᶜ

theorem puncturedVec3_def : puncturedVec3 = ({0}ᶜ : Set Vec3) := by rfl

@[simp, grind =]
theorem mem_puncturedVec3_iff (x : Vec3) : x ∈ puncturedVec3 ↔ x ≠ 0 := by
  simp [puncturedVec3]

/-- `puncturedVec3` is an open subset of $\mathbb{R}^3$. -/
theorem isOpen_puncturedVec3 : IsOpen puncturedVec3 := isOpen_compl_singleton

private lemma norm_single_zero_of_pos {r : ℝ} (hr : 0 < r) :
    ‖(EuclideanSpace.single (0 : Fin 3) r : Vec3)‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) : DifferentiableAt ℝ (deriv f) r :=
  (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const 1)).congr_of_eventuallyEq (EventuallyEq.of_eq rfl)

private lemma contDiffAt_norm_vec3 {n : WithTop ℕ∞} {x : Vec3} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun y : Vec3 ↦ ‖y‖) x := by
  have heq : (fun y : Vec3 ↦ ‖y‖) = fun y ↦ Real.sqrt (‖y‖ ^ 2) :=
    funext fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm
  rw [heq]
  exact (Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x
    (contDiff_norm_sq ℝ).contDiffAt

private lemma gradient_norm_vec3 {x : Vec3} (hx : x ≠ 0) :
    ∇ (fun y : Vec3 ↦ ‖y‖) x = ‖x‖⁻¹ • x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hdiff : DifferentiableAt ℝ (fun y : Vec3 ↦ ‖y‖) x :=
    (contDiffAt_norm_vec3 (n := 1) hx).differentiableAt one_ne_zero
  have hsq : HasFDerivAt (fun y : Vec3 ↦ ‖y‖ ^ 2) ((2 * ‖x‖) • fderiv ℝ (fun y : Vec3 ↦ ‖y‖) x)
      x := by
    simpa [pow_two, two_mul, add_smul] using hdiff.hasFDerivAt.fun_mul hdiff.hasFDerivAt
  have hsq2 : HasFDerivAt (fun y : Vec3 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have hi := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    rw [show (fun y : Vec3 ↦ ⟪id y, id y⟫_ℝ) = fun y ↦ ‖y‖ ^ 2 from
      funext fun y ↦ real_inner_self_eq_norm_sq y] at hi
    refine hi.congr_fderiv ?_
    ext v; simp [real_inner_comm]; ring
  have hfderiv : (2 * ‖x‖) • fderiv ℝ (fun y : Vec3 ↦ ‖y‖) x = (2 : ℝ) • innerSL ℝ x :=
    hsq.unique hsq2
  have hdual_x : (InnerProductSpace.toDual ℝ Vec3).symm (innerSL ℝ x) = x := by
    apply (InnerProductSpace.toDual ℝ Vec3).injective
    ext v; simp
  have hgrad : (2 * ‖x‖) • ∇ (fun y : Vec3 ↦ ‖y‖) x = (2 : ℝ) • x := by
    have hmap := congrArg (InnerProductSpace.toDual ℝ Vec3).symm hfderiv
    rw [map_smul, map_smul, hdual_x] at hmap
    exact hmap
  calc ∇ (fun y : Vec3 ↦ ‖y‖) x
      = (2 * ‖x‖)⁻¹ • ((2 * ‖x‖) • ∇ (fun y : Vec3 ↦ ‖y‖) x) := by
          rw [inv_smul_smul₀ (by positivity)]
    _ = ‖x‖⁻¹ • x := by
          rw [hgrad, smul_smul]
          exact congrArg (· • x) (by field_simp)

private lemma laplacian_norm_vec3 {x : Vec3} (hx : x ≠ 0) :
    Δ (fun y : Vec3 ↦ ‖y‖) x = 2 / ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hq : ContDiffAt ℝ 2 (fun y : Vec3 ↦ ‖y‖) x := contDiffAt_norm_vec3 hx
  have hF : ContDiff ℝ 2 (fun r : ℝ ↦ r ^ 2) := (contDiff_id.pow 2).of_le le_top
  have hcomp := hF.contDiffAt.laplacian_comp hq
  have hd1 : deriv (fun r : ℝ ↦ r ^ 2) = fun r ↦ 2 * r := by
    ext r; simp
  have hd2 : deriv (deriv (fun r : ℝ ↦ r ^ 2)) ‖x‖ = 2 := by
    rw [hd1]; simp
  have hng : ‖∇ (fun y : Vec3 ↦ ‖y‖) x‖ ^ 2 = 1 := by
    rw [gradient_norm_vec3 hx, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hpos.ne', one_pow]
  have hlhs : Δ ((fun r : ℝ ↦ r ^ 2) ∘ fun y : Vec3 ↦ ‖y‖) x = 6 := by
    change Δ (fun y : Vec3 ↦ ‖y‖ ^ 2) x = 6
    rw [TauCeti.laplacian_norm_sq x, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  rw [hlhs, hd2, hd1, hng, mul_one] at hcomp
  rw [eq_div_iff hpos.ne']
  linarith

/-- **Three-dimensional radial Laplacian formula on $\mathbb{R}^3 \setminus \{0\}$:** for any
scalar profile $\Psi : \mathbb{R} \to \mathbb{R}$ that is $C^2$ on $(0, \infty)$ and any
$x \in \mathbb{R}^3 \setminus \{0\}$,
$\Delta (y \mapsto \Psi(\|y\|))(x) = \Psi''(\|x\|) + \frac{2}{\|x\|} \Psi'(\|x\|)$. -/
theorem laplacian_radial_puncturedVec3 {Psi : ℝ → ℝ} (hPsi : ContDiffOn ℝ 2 Psi (Set.Ioi 0))
    {x : Vec3} (hx : x ∈ puncturedVec3) :
    Δ (fun y : Vec3 ↦ Psi ‖y‖) x =
      deriv (deriv Psi) ‖x‖ + (2 / ‖x‖) * deriv Psi ‖x‖ := by
  have hx0 : x ≠ 0 := mem_puncturedVec3_iff x |>.mp hx
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hPsi_at : ContDiffAt ℝ 2 Psi ‖x‖ := hPsi.contDiffAt (isOpen_Ioi.mem_nhds hpos)
  have hq : ContDiffAt ℝ 2 (fun y : Vec3 ↦ ‖y‖) x := contDiffAt_norm_vec3 hx0
  have hcomp := hPsi_at.laplacian_comp hq
  have hng : ‖∇ (fun y : Vec3 ↦ ‖y‖) x‖ ^ 2 = 1 := by
    rw [gradient_norm_vec3 hx0, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hpos.ne', one_pow]
  change Δ (Psi ∘ fun y : Vec3 ↦ ‖y‖) x = _
  rw [hcomp, hng, laplacian_norm_vec3 hx0]
  ring

/-- Radial second-derivative identity
$(r \Psi(r))'' = r \big(\Psi''(r) + \frac{2}{r} \Psi'(r)\big)$
for a $C^2$ profile $\Psi$ on $(0, \infty)$. -/
theorem deriv_deriv_mul_id_of_pos {Psi : ℝ → ℝ} (hPsi : ContDiffOn ℝ 2 Psi (Set.Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun s ↦ s * Psi s)) r =
      r * (deriv (deriv Psi) r + (2 / r) * deriv Psi r) := by
  have hev : ∀ᶠ s in 𝓝 r, ContDiffAt ℝ 2 Psi s :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hr) fun s hs ↦
      hPsi.contDiffAt (isOpen_Ioi.mem_nhds hs)
  have hd1_ev : deriv (fun s ↦ s * Psi s) =ᶠ[𝓝 r] fun s ↦ Psi s + s * deriv Psi s :=
    hev.mono fun s hs ↦ by
      have hd : HasDerivAt (fun t ↦ t * Psi t) (1 * Psi s + s * deriv Psi s) s :=
        (hasDerivAt_id s).mul (hs.differentiableAt (by norm_num)).hasDerivAt
      rw [hd.deriv, one_mul]
  have hPsi_at : ContDiffAt ℝ 2 Psi r := hPsi.contDiffAt (isOpen_Ioi.mem_nhds hr)
  have hd_Psi : DifferentiableAt ℝ Psi r := hPsi_at.differentiableAt (by norm_num)
  have hd_dPsi : DifferentiableAt ℝ (deriv Psi) r :=
    differentiableAt_deriv_of_contDiffAt_two hPsi_at
  have hd2 : HasDerivAt (fun s ↦ Psi s + s * deriv Psi s)
      (deriv Psi r + (1 * deriv Psi r + r * deriv (deriv Psi) r)) r :=
    hd_Psi.hasDerivAt.add ((hasDerivAt_id r).mul hd_dPsi.hasDerivAt)
  rw [hd1_ev.deriv_eq, hd2.deriv]
  field_simp [hr.ne']
  ring

/-- **Equivalence between the 3D radial Helmholtz PDE and the 1D harmonic-oscillator ODE:**
for $\Psi \in C^2((0, \infty))$, $-\Delta(\Psi(\|x\|)) = \lambda^2 \Psi(\|x\|)$ on
$\mathbb{R}^3 \setminus \{0\}$ holds if and only if $-(r \Psi(r))'' = \lambda^2 (r \Psi(r))$ for
all $r > 0$. -/
theorem radialHelmholtz3D_iff_secondDeriv_mul {Psi : ℝ → ℝ}
    (hPsi : ContDiffOn ℝ 2 Psi (Set.Ioi 0)) (lam : ℝ) :
    (∀ x ∈ puncturedVec3, -Δ (fun y : Vec3 ↦ Psi ‖y‖) x = lam ^ 2 * Psi ‖x‖) ↔
      ∀ r > 0, -deriv (deriv (fun s ↦ s * Psi s)) r = lam ^ 2 * (r * Psi r) := by
  refine ⟨fun h3D r hr ↦ ?_, fun h1D x hx ↦ ?_⟩
  · let x : Vec3 := EuclideanSpace.single 0 r
    have hx_norm : ‖x‖ = r := norm_single_zero_of_pos hr
    have hx_mem : x ∈ puncturedVec3 := by
      rw [mem_puncturedVec3_iff, ← norm_ne_zero_iff, hx_norm]; exact hr.ne'
    have h := h3D x hx_mem
    rw [laplacian_radial_puncturedVec3 hPsi hx_mem, hx_norm] at h
    rw [deriv_deriv_mul_id_of_pos hPsi hr]
    nlinarith
  · have hx0 : x ≠ 0 := (mem_puncturedVec3_iff x).mp hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h := h1D ‖x‖ hr
    rw [deriv_deriv_mul_id_of_pos hPsi hr] at h
    have hcancel : ‖x‖ * (-Δ (fun y : Vec3 ↦ Psi ‖y‖) x - lam ^ 2 * Psi ‖x‖) = 0 := by
      rw [laplacian_radial_puncturedVec3 hPsi hx]
      linarith
    rcases mul_eq_zero.mp hcancel with h0 | hsub
    · exact (hr.ne' h0).elim
    · exact sub_eq_zero.mp hsub

/-- Regular radial Helmholtz sine profile $r \mapsto r^{-1} \sin(\lambda r)$. -/
def radialSinProfile (lam r : ℝ) : ℝ := r⁻¹ * Real.sin (lam * r)

theorem radialSinProfile_def (lam : ℝ) :
    radialSinProfile lam = fun r ↦ r⁻¹ * Real.sin (lam * r) := by rfl

@[simp, grind =]
theorem radialSinProfile_apply (lam r : ℝ) :
    radialSinProfile lam r = r⁻¹ * Real.sin (lam * r) := by rfl

/-- Singular radial Helmholtz cosine profile $r \mapsto r^{-1} \cos(\lambda r)$. -/
def radialCosProfile (lam r : ℝ) : ℝ := r⁻¹ * Real.cos (lam * r)

theorem radialCosProfile_def (lam : ℝ) :
    radialCosProfile lam = fun r ↦ r⁻¹ * Real.cos (lam * r) := by rfl

@[simp, grind =]
theorem radialCosProfile_apply (lam r : ℝ) :
    radialCosProfile lam r = r⁻¹ * Real.cos (lam * r) := by rfl

/-- General two-parameter radial Helmholtz profile
$\Psi_{\lambda \alpha \beta}(r) = \alpha r^{-1} \sin(\lambda r) + \beta r^{-1} \cos(\lambda r)$. -/
def radialPsiProfile (lam α β r : ℝ) : ℝ :=
  α * radialSinProfile lam r + β * radialCosProfile lam r

theorem radialPsiProfile_def (lam α β : ℝ) :
    radialPsiProfile lam α β =
      fun r ↦ α * radialSinProfile lam r + β * radialCosProfile lam r := by rfl

@[simp, grind =]
theorem radialPsiProfile_apply (lam α β r : ℝ) :
    radialPsiProfile lam α β r =
      α * radialSinProfile lam r + β * radialCosProfile lam r := by rfl

/-- For $r \neq 0$,
$r \Psi_{\lambda \alpha \beta}(r) = \alpha \sin(\lambda r) + \beta \cos(\lambda r)$. -/
theorem mul_radialPsiProfile_of_ne_zero (lam α β : ℝ) {r : ℝ} (hr : r ≠ 0) :
    r * radialPsiProfile lam α β r = α * Real.sin (lam * r) + β * Real.cos (lam * r) := by
  simp only [radialPsiProfile_apply, radialSinProfile_apply, radialCosProfile_apply]
  field_simp [hr]

/-- Smoothness of `radialSinProfile lam` on $(0, \infty)$. -/
theorem contDiffOn_radialSinProfile (lam : ℝ) :
    ContDiffOn ℝ ∞ (radialSinProfile lam) (Set.Ioi 0) :=
  (contDiffOn_id.inv fun _ hr ↦ ne_of_gt hr).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn

/-- Smoothness of `radialCosProfile lam` on $(0, \infty)$. -/
theorem contDiffOn_radialCosProfile (lam : ℝ) :
    ContDiffOn ℝ ∞ (radialCosProfile lam) (Set.Ioi 0) :=
  (contDiffOn_id.inv fun _ hr ↦ ne_of_gt hr).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn

/-- Smoothness of `radialPsiProfile lam α β` on $(0, \infty)$. -/
theorem contDiffOn_radialPsiProfile (lam α β : ℝ) :
    ContDiffOn ℝ ∞ (radialPsiProfile lam α β) (Set.Ioi 0) :=
  (contDiffOn_const.mul (contDiffOn_radialSinProfile lam)).add
    (contDiffOn_const.mul (contDiffOn_radialCosProfile lam))

/-- The radial profile $\Psi_{\lambda \alpha \beta}$ solves $-(r \Psi(r))'' = \lambda^2 r \Psi(r)$
on $(0, \infty)$. -/
theorem secondDeriv_mul_radialPsiProfile (lam α β : ℝ) {r : ℝ} (hr : 0 < r) :
    -deriv (deriv (fun s ↦ s * radialPsiProfile lam α β s)) r =
      lam ^ 2 * (r * radialPsiProfile lam α β r) := by
  let g : ℝ → ℝ := fun s ↦ α * Real.sin (lam * s) + β * Real.cos (lam * s)
  have hev : (fun s ↦ s * radialPsiProfile lam α β s) =ᶠ[𝓝 r] g :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hr) fun s hs ↦
      mul_radialPsiProfile_of_ne_zero lam α β (ne_of_gt hs)
  have hlin_d : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ lam * t) lam s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul lam
  have hg1 : deriv g = fun s ↦ α * lam * Real.cos (lam * s) - β * lam * Real.sin (lam * s) := by
    ext s
    have hd1 : HasDerivAt (fun t ↦ α * Real.sin (lam * t)) (α * (Real.cos (lam * s) * lam)) s :=
      ((hlin_d s).sin).const_mul α
    have hd2 : HasDerivAt (fun t ↦ β * Real.cos (lam * t)) (β * (-Real.sin (lam * s) * lam)) s :=
      ((hlin_d s).cos).const_mul β
    rw [(hd1.fun_add hd2).deriv]; ring
  have hg2 : deriv (deriv g) r = -lam ^ 2 * g r := by
    rw [hg1]
    have hd1 : HasDerivAt (fun t ↦ α * lam * Real.cos (lam * t))
        (α * lam * (-Real.sin (lam * r) * lam)) r :=
      ((hlin_d r).cos).const_mul (α * lam)
    have hd2 : HasDerivAt (fun t ↦ β * lam * Real.sin (lam * t))
        (β * lam * (Real.cos (lam * r) * lam)) r :=
      ((hlin_d r).sin).const_mul (β * lam)
    rw [(hd1.fun_sub hd2).deriv]
    dsimp only [g]; ring
  rw [hev.deriv.deriv_eq, hg2, mul_radialPsiProfile_of_ne_zero lam α β hr.ne']
  dsimp only [g]; ring

/-- Smoothness of $x \mapsto \Psi_{\lambda \alpha \beta}(\|x\|)$ on `puncturedVec3`. -/
theorem contDiffOn_radialPsiProfile_norm (lam α β : ℝ) :
    ContDiffOn ℝ ∞ (fun x : Vec3 ↦ radialPsiProfile lam α β ‖x‖) puncturedVec3 := fun x hx ↦
  ((contDiffOn_radialPsiProfile lam α β).contDiffAt
    (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr ((mem_puncturedVec3_iff x).mp hx)))).comp x
    (contDiffAt_norm_vec3 ((mem_puncturedVec3_iff x).mp hx)) |>.contDiffWithinAt

/-- Smoothness of $x \mapsto \mathrm{radialSinProfile}\,\lambda\,\|x\|$ on `puncturedVec3`. -/
theorem contDiffOn_radialSinProfile_norm (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun x : Vec3 ↦ radialSinProfile lam ‖x‖) puncturedVec3 := by
  simpa [radialPsiProfile_def] using contDiffOn_radialPsiProfile_norm lam 1 0

/-- Smoothness of $x \mapsto \mathrm{radialCosProfile}\,\lambda\,\|x\|$ on `puncturedVec3`. -/
theorem contDiffOn_radialCosProfile_norm (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun x : Vec3 ↦ radialCosProfile lam ‖x‖) puncturedVec3 := by
  simpa [radialPsiProfile_def] using contDiffOn_radialPsiProfile_norm lam 0 1

/-- **Punctured-space Helmholtz PDE for $\Psi_{\lambda \alpha \beta}$:**
$-\Delta(y \mapsto \Psi_{\lambda \alpha \beta}(\|y\|))(x) = \lambda^2
\Psi_{\lambda \alpha \beta}(\|x\|)$ for every $x \in \mathbb{R}^3 \setminus \{0\}$. -/
theorem laplacian_radialPsiProfile_norm (lam α β : ℝ) {x : Vec3} (hx : x ∈ puncturedVec3) :
    -Δ (fun y : Vec3 ↦ radialPsiProfile lam α β ‖y‖) x =
      lam ^ 2 * radialPsiProfile lam α β ‖x‖ :=
  ((radialHelmholtz3D_iff_secondDeriv_mul
    ((contDiffOn_radialPsiProfile lam α β).of_le (by simp)) lam).mpr
    fun _ hr ↦ secondDeriv_mul_radialPsiProfile lam α β hr) x hx

/-- Punctured-space Helmholtz PDE for `radialSinProfile`. -/
theorem laplacian_radialSinProfile_norm (lam : ℝ) {x : Vec3} (hx : x ∈ puncturedVec3) :
    -Δ (fun y : Vec3 ↦ radialSinProfile lam ‖y‖) x = lam ^ 2 * radialSinProfile lam ‖x‖ := by
  simpa [radialPsiProfile_def] using laplacian_radialPsiProfile_norm lam 1 0 hx

/-- Punctured-space Helmholtz PDE for `radialCosProfile`. -/
theorem laplacian_radialCosProfile_norm (lam : ℝ) {x : Vec3} (hx : x ∈ puncturedVec3) :
    -Δ (fun y : Vec3 ↦ radialCosProfile lam ‖y‖) x = lam ^ 2 * radialCosProfile lam ‖x‖ := by
  simpa [radialPsiProfile_def] using laplacian_radialPsiProfile_norm lam 0 1 hx

/-- **Origin singularity witness for $\beta \neq 0$:** for any $\lambda, \alpha \in \mathbb{R}$ and
$\beta \neq 0$, the radial profile $x \mapsto \Psi_{\lambda \alpha \beta}(\|x\|)$ fails to be
continuous at $0 \in \mathbb{R}^3$. -/
theorem not_continuousAt_radialPsiProfile_zero_of_ne_zero (lam α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    ¬ ContinuousAt (fun x : Vec3 ↦ radialPsiProfile lam α β ‖x‖) 0 := by
  intro hcont
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let seq : ℕ → Vec3 := fun n ↦ EuclideanSpace.single 0 (r n)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by positivity
  have hr_tend : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq_tend : Tendsto seq atTop (𝓝 0) := by
    have hsmul : seq = fun n ↦ r n • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext n i; simp [seq]
    rw [hsmul]
    simpa using hr_tend.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hlim0 : Tendsto (fun n ↦ r n * radialPsiProfile lam α β ‖seq n‖) atTop (𝓝 0) := by
    simpa using hr_tend.mul (hcont.tendsto.comp hseq_tend)
  have hlimβ : Tendsto (fun n ↦ r n * radialPsiProfile lam α β ‖seq n‖) atTop (𝓝 β) := by
    have heq : (fun n ↦ r n * radialPsiProfile lam α β ‖seq n‖) =
        fun n ↦ α * Real.sin (lam * r n) + β * Real.cos (lam * r n) := by
      ext n
      have hnorm : ‖seq n‖ = r n := norm_single_zero_of_pos (hr_pos n)
      rw [hnorm, mul_radialPsiProfile_of_ne_zero lam α β (hr_pos n).ne']
    rw [heq]
    have hmul0 : Tendsto (fun n ↦ lam * r n) atTop (𝓝 0) := by
      simpa using hr_tend.const_mul lam
    have hsin : Tendsto (fun n ↦ α * Real.sin (lam * r n)) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sin.tendsto 0).comp hmul0).const_mul α
    have hcos : Tendsto (fun n ↦ β * Real.cos (lam * r n)) atTop (𝓝 β) := by
      simpa using ((Real.continuous_cos.tendsto 0).comp hmul0).const_mul β
    simpa using hsin.add hcos
  exact hβ (tendsto_nhds_unique hlimβ hlim0)

/-- **Origin singularity of the cosine radial mode:** $x \mapsto \|x\|^{-1} \cos(\lambda \|x\|)$ is
discontinuous at $0 \in \mathbb{R}^3$ for every $\lambda \in \mathbb{R}$. -/
theorem not_continuousAt_radialCosProfile_zero (lam : ℝ) :
    ¬ ContinuousAt (fun x : Vec3 ↦ radialCosProfile lam ‖x‖) 0 := by
  simpa [radialPsiProfile_def] using
    not_continuousAt_radialPsiProfile_zero_of_ne_zero lam 0 one_ne_zero

/-! ### 4. Punctured-Space Radial Solution Subspaces and Solution Classes -/

/-- Stationary radial sine-mode velocity generator on $\mathbb{R}^3 \setminus \{0\}$. -/
def radialEulerSinGen (A : Vec3) (lam : ℝ) : Vec3 → Vec3 :=
  symplecticBeltramiField A lam (fun x ↦ radialSinProfile lam ‖x‖)

theorem radialEulerSinGen_def (A : Vec3) (lam : ℝ) :
    radialEulerSinGen A lam =
      symplecticBeltramiField A lam (fun x ↦ radialSinProfile lam ‖x‖) := by rfl

@[simp, grind =]
theorem radialEulerSinGen_apply (A : Vec3) (lam : ℝ) (x : Vec3) :
    radialEulerSinGen A lam x =
      symplecticBeltramiField A lam (fun y ↦ radialSinProfile lam ‖y‖) x := by rfl

/-- Stationary radial cosine-mode velocity generator on $\mathbb{R}^3 \setminus \{0\}$. -/
def radialEulerCosGen (A : Vec3) (lam : ℝ) : Vec3 → Vec3 :=
  symplecticBeltramiField A lam (fun x ↦ radialCosProfile lam ‖x‖)

theorem radialEulerCosGen_def (A : Vec3) (lam : ℝ) :
    radialEulerCosGen A lam =
      symplecticBeltramiField A lam (fun x ↦ radialCosProfile lam ‖x‖) := by rfl

@[simp, grind =]
theorem radialEulerCosGen_apply (A : Vec3) (lam : ℝ) (x : Vec3) :
    radialEulerCosGen A lam x =
      symplecticBeltramiField A lam (fun y ↦ radialCosProfile lam ‖y‖) x := by rfl

/-- Time-dependent radial sine-mode Navier–Stokes velocity generator. -/
def radialNSSinGen (ν : ℝ) (A : Vec3) (lam : ℝ) : ℝ × Vec3 → Vec3 :=
  symplecticBeltramiFlow ν lam A (fun x ↦ radialSinProfile lam ‖x‖)

theorem radialNSSinGen_def (ν : ℝ) (A : Vec3) (lam : ℝ) :
    radialNSSinGen ν A lam =
      symplecticBeltramiFlow ν lam A (fun x ↦ radialSinProfile lam ‖x‖) := by rfl

@[simp, grind =]
theorem radialNSSinGen_apply (ν : ℝ) (A : Vec3) (lam : ℝ) (p : ℝ × Vec3) :
    radialNSSinGen ν A lam p =
      Real.exp (-ν * lam ^ 2 * p.1) • radialEulerSinGen A lam p.2 := by rfl

/-- Time-dependent radial cosine-mode Navier–Stokes velocity generator. -/
def radialNSCosGen (ν : ℝ) (A : Vec3) (lam : ℝ) : ℝ × Vec3 → Vec3 :=
  symplecticBeltramiFlow ν lam A (fun x ↦ radialCosProfile lam ‖x‖)

theorem radialNSCosGen_def (ν : ℝ) (A : Vec3) (lam : ℝ) :
    radialNSCosGen ν A lam =
      symplecticBeltramiFlow ν lam A (fun x ↦ radialCosProfile lam ‖x‖) := by rfl

@[simp, grind =]
theorem radialNSCosGen_apply (ν : ℝ) (A : Vec3) (lam : ℝ) (p : ℝ × Vec3) :
    radialNSCosGen ν A lam p =
      Real.exp (-ν * lam ^ 2 * p.1) • radialEulerCosGen A lam p.2 := by rfl

/-- Linear subspace $X_{e\lambda}$ spanned by the radial sine and cosine steady Euler modes. -/
def radialEulerSubspace (A : Vec3) (lam : ℝ) : Submodule ℝ (Vec3 → Vec3) :=
  Submodule.span ℝ {radialEulerSinGen A lam, radialEulerCosGen A lam}

theorem radialEulerSubspace_def (A : Vec3) (lam : ℝ) :
    radialEulerSubspace A lam =
      Submodule.span ℝ {radialEulerSinGen A lam, radialEulerCosGen A lam} := by rfl

@[simp, grind =]
theorem mem_radialEulerSubspace_iff (A : Vec3) (lam : ℝ) (u : Vec3 → Vec3) :
    u ∈ radialEulerSubspace A lam ↔
      ∃ α β : ℝ, u = α • radialEulerSinGen A lam + β • radialEulerCosGen A lam := by
  rw [radialEulerSubspace_def, Submodule.mem_span_pair]
  exact ⟨fun ⟨α, β, h⟩ ↦ ⟨α, β, h.symm⟩, fun ⟨α, β, h⟩ ↦ ⟨α, β, h.symm⟩⟩

/-- Linear subspace $X_{ns\lambda}$ spanned by the radial sine and cosine Navier–Stokes modes. -/
def radialNSSubspace (ν : ℝ) (A : Vec3) (lam : ℝ) : Submodule ℝ (ℝ × Vec3 → Vec3) :=
  Submodule.span ℝ {radialNSSinGen ν A lam, radialNSCosGen ν A lam}

theorem radialNSSubspace_def (ν : ℝ) (A : Vec3) (lam : ℝ) :
    radialNSSubspace ν A lam =
      Submodule.span ℝ {radialNSSinGen ν A lam, radialNSCosGen ν A lam} := by rfl

@[simp, grind =]
theorem mem_radialNSSubspace_iff (ν : ℝ) (A : Vec3) (lam : ℝ) (u : ℝ × Vec3 → Vec3) :
    u ∈ radialNSSubspace ν A lam ↔
      ∃ α β : ℝ, u = α • radialNSSinGen ν A lam + β • radialNSCosGen ν A lam := by
  rw [radialNSSubspace_def, Submodule.mem_span_pair]
  exact ⟨fun ⟨α, β, h⟩ ↦ ⟨α, β, h.symm⟩, fun ⟨α, β, h⟩ ↦ ⟨α, β, h.symm⟩⟩

/-- Radial steady Euler solution class
$\mathbb{X}_E = \bigcup_{\lambda \in \mathbb{R}} X_{e\lambda}$. -/
def radialEulerClass (A : Vec3) : Set (Vec3 → Vec3) :=
  ⋃ lam : ℝ, (radialEulerSubspace A lam : Set (Vec3 → Vec3))

theorem radialEulerClass_def (A : Vec3) :
    radialEulerClass A = ⋃ lam : ℝ, (radialEulerSubspace A lam : Set (Vec3 → Vec3)) := by rfl

@[simp, grind =]
theorem mem_radialEulerClass_iff (A : Vec3) (u : Vec3 → Vec3) :
    u ∈ radialEulerClass A ↔ ∃ lam : ℝ, u ∈ radialEulerSubspace A lam := by
  simp [radialEulerClass_def]

/-- Radial Navier–Stokes solution class
$\mathbb{X}_{NS} = \bigcup_{\lambda \in \mathbb{R}} X_{ns\lambda}$. -/
def radialNSClass (ν : ℝ) (A : Vec3) : Set (ℝ × Vec3 → Vec3) :=
  ⋃ lam : ℝ, (radialNSSubspace ν A lam : Set (ℝ × Vec3 → Vec3))

theorem radialNSClass_def (ν : ℝ) (A : Vec3) :
    radialNSClass ν A = ⋃ lam : ℝ, (radialNSSubspace ν A lam : Set (ℝ × Vec3 → Vec3)) := by rfl

@[simp, grind =]
theorem mem_radialNSClass_iff (ν : ℝ) (A : Vec3) (u : ℝ × Vec3 → Vec3) :
    u ∈ radialNSClass ν A ↔ ∃ lam : ℝ, u ∈ radialNSSubspace ν A lam := by
  simp [radialNSClass_def]

/-- On `puncturedVec3`, any linear combination $\alpha u_{\sin} + \beta u_{\cos}$ coincides with
`symplecticBeltramiField A lam (x ↦ radialPsiProfile lam α β ‖x‖)`. -/
theorem radialEulerCombo_eq_on_puncturedVec3 (A : Vec3) (lam α β : ℝ) {x : Vec3}
    (hx : x ∈ puncturedVec3) :
    (α • radialEulerSinGen A lam + β • radialEulerCosGen A lam) x =
      symplecticBeltramiField A lam (fun y ↦ radialPsiProfile lam α β ‖y‖) x := by
  have h1 : ContDiffAt ℝ 2 (fun y : Vec3 ↦ α * radialSinProfile lam ‖y‖) x :=
    contDiffAt_const.mul
      (((contDiffOn_radialSinProfile_norm lam).of_le (by simp)).contDiffAt
        (isOpen_puncturedVec3.mem_nhds hx))
  have h2 : ContDiffAt ℝ 2 (fun y : Vec3 ↦ β * radialCosProfile lam ‖y‖) x :=
    contDiffAt_const.mul
      (((contDiffOn_radialCosProfile_norm lam).of_le (by simp)).contDiffAt
        (isOpen_puncturedVec3.mem_nhds hx))
  change α • radialEulerSinGen A lam x + β • radialEulerCosGen A lam x = _
  rw [radialEulerSinGen_apply, radialEulerCosGen_apply,
    ← symplecticBeltramiField_const_mul, ← symplecticBeltramiField_const_mul,
    ← symplecticBeltramiField_add_of_contDiffAt A lam h1 h2]
  rfl

/-- Every velocity field $u \in X_{e\lambda}$ solves the steady incompressible Euler equations on
$\mathbb{R}^3 \setminus \{0\}$ with Bernoulli pressure $P = -\frac{1}{2}\|u\|^2$. -/
theorem isSteadyEulerFlowOn_of_mem_radialEulerSubspace (A : Vec3) (lam : ℝ)
    {u : Vec3 → Vec3} (hu : u ∈ radialEulerSubspace A lam) :
    IsSteadyEulerFlowOn puncturedVec3 u (symplecticBeltramiPressure u) := by
  obtain ⟨α, β, rfl⟩ := (mem_radialEulerSubspace_iff A lam u).mp hu
  let Psi : Vec3 → ℝ := fun y ↦ radialPsiProfile lam α β ‖y‖
  have hbase := isSteadyEulerFlowOn_symplecticBeltramiField isOpen_puncturedVec3 A lam
    ((contDiffOn_radialPsiProfile_norm lam α β).of_le (by simp))
    (fun _ hy ↦ laplacian_radialPsiProfile_norm lam α β hy)
  have heq_u : EqOn (symplecticBeltramiField A lam Psi)
      (α • radialEulerSinGen A lam + β • radialEulerCosGen A lam) puncturedVec3 :=
    fun _ hx ↦ (radialEulerCombo_eq_on_puncturedVec3 A lam α β hx).symm
  have heq_P : EqOn (symplecticBeltramiPressure (symplecticBeltramiField A lam Psi))
      (symplecticBeltramiPressure (α • radialEulerSinGen A lam + β • radialEulerCosGen A lam))
      puncturedVec3 := fun x hx ↦ by
    simp only [symplecticBeltramiPressure_apply, heq_u hx]
  exact hbase.congr_of_eqOn isOpen_puncturedVec3 heq_u heq_P

/-- **Punctured-space steady Euler theorem for $\mathbb{X}_E$:** every $u \in \mathbb{X}_E$ admits
a classical pressure $P$ solving the steady incompressible Euler equations on
$\mathbb{R}^3 \setminus \{0\}$. -/
theorem isSteadyEulerFlowOn_of_mem_radialEulerClass (A : Vec3) {u : Vec3 → Vec3}
    (hu : u ∈ radialEulerClass A) :
    ∃ P : Vec3 → ℝ, IsSteadyEulerFlowOn puncturedVec3 u P := by
  obtain ⟨lam, hlam⟩ := (mem_radialEulerClass_iff A u).mp hu
  exact ⟨symplecticBeltramiPressure u, isSteadyEulerFlowOn_of_mem_radialEulerSubspace A lam hlam⟩

/-- Every velocity field $u \in X_{ns\lambda}$ solves the classical unforced Navier–Stokes
equations on $\mathbb{R} \times (\mathbb{R}^3 \setminus \{0\})$. -/
theorem isClassicalNavierStokesOn_of_mem_radialNSSubspace (ν : ℝ) (A : Vec3) (lam : ℝ)
    {u : ℝ × Vec3 → Vec3} (hu : u ∈ radialNSSubspace ν A lam) :
    IsClassicalNavierStokesOn ν 0 Set.univ puncturedVec3 u
      (fun p ↦ -(1 / 2 : ℝ) * ‖u p‖ ^ 2) := by
  obtain ⟨α, β, rfl⟩ := (mem_radialNSSubspace_iff ν A lam u).mp hu
  let w := α • radialNSSinGen ν A lam + β • radialNSCosGen ν A lam
  let Psi : Vec3 → ℝ := fun y ↦ radialPsiProfile lam α β ‖y‖
  have hbase := isClassicalNavierStokesOn_symplecticBeltramiFlow isOpen_puncturedVec3 ν lam A
    ((contDiffOn_radialPsiProfile_norm lam α β).of_le (by simp))
    (fun _ hy ↦ laplacian_radialPsiProfile_norm lam α β hy)
  have hw_eq : ∀ (s : ℝ) {x : Vec3}, x ∈ puncturedVec3 →
      symplecticBeltramiFlow ν lam A Psi (s, x) = w (s, x) := fun s {x} hx ↦ by
    change symplecticBeltramiFlow ν lam A Psi (s, x) =
      α • radialNSSinGen ν A lam (s, x) + β • radialNSCosGen ν A lam (s, x)
    rw [symplecticBeltramiFlow_eq_exp_smul, radialNSSinGen_apply, radialNSCosGen_apply,
      ← radialEulerCombo_eq_on_puncturedVec3 A lam α β hx, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_add, smul_comm _ α, smul_comm _ β]
  intro t ht
  obtain ⟨hc2, hdiv, hP, hmom⟩ := hbase t ht
  have heq_t : EqOn (fun x ↦ symplecticBeltramiFlow ν lam A Psi (t, x))
      (fun x ↦ w (t, x)) puncturedVec3 := fun _ hx ↦ hw_eq t hx
  have hev_t : ∀ x ∈ puncturedVec3,
      (fun y ↦ w (t, y)) =ᶠ[𝓝 x] fun y ↦ symplecticBeltramiFlow ν lam A Psi (t, y) :=
    fun x hx ↦ Filter.Eventually.mono (isOpen_puncturedVec3.mem_nhds hx) fun _ hy ↦
      (hw_eq t hy).symm
  have heq_Pt : EqOn (fun x ↦ symplecticBeltramiFlowPressure ν lam A Psi (t, x))
      (fun x ↦ -(1 / 2 : ℝ) * ‖w (t, x)‖ ^ 2) puncturedVec3 := fun _ hx ↦ by
    simp only [symplecticBeltramiFlowPressure_apply, hw_eq t hx]
  have hc2' : ContDiffOn ℝ 2 (fun x ↦ w (t, x)) puncturedVec3 := hc2.congr heq_t.symm
  have hdu' : DifferentiableOn ℝ (fun x ↦ w (t, x)) puncturedVec3 :=
    hc2'.differentiableOn (by norm_num)
  refine ⟨hc2', ⟨hdu', fun x hx ↦ ?_⟩, hP.congr heq_Pt.symm, fun x hx ↦ ?_⟩
  · rw [pointwiseDiv_apply, (hev_t x hx).fderiv_eq]
    exact hdiv.pointwiseDiv_eq_zero hx
  · have htime_eq : (fun s ↦ w (s, x)) =
        fun s ↦ symplecticBeltramiFlow ν lam A Psi (s, x) :=
      funext fun s ↦ (hw_eq s hx).symm
    have hev_Pt : (fun y ↦ -(1 / 2 : ℝ) * ‖w (t, y)‖ ^ 2) =ᶠ[𝓝 x]
        fun y ↦ symplecticBeltramiFlowPressure ν lam A Psi (t, y) :=
      Filter.Eventually.mono (isOpen_puncturedVec3.mem_nhds hx) fun _ hy ↦ (heq_Pt hy).symm
    obtain ⟨htd, hmeq⟩ := hmom x hx
    refine ⟨htime_eq ▸ htd, ?_⟩
    have hconv_eq : directionalConvection (fun y ↦ w (t, y)) (fun y ↦ w (t, y)) x =
        directionalConvection (fun y ↦ symplecticBeltramiFlow ν lam A Psi (t, y))
          (fun y ↦ symplecticBeltramiFlow ν lam A Psi (t, y)) x := by
      rw [directionalConvection_apply, directionalConvection_apply,
        (hev_t x hx).fderiv_eq, ← hw_eq t hx]
    have hlap_eq : Δ (fun y ↦ w (t, y)) x =
        Δ (fun y ↦ symplecticBeltramiFlow ν lam A Psi (t, y)) x :=
      (laplacian_congr_nhds (hev_t x hx)).eq_of_nhds
    have hgrad_eq : ∇ (fun y ↦ -(1 / 2 : ℝ) * ‖w (t, y)‖ ^ 2) x =
        ∇ (fun y ↦ symplecticBeltramiFlowPressure ν lam A Psi (t, y)) x := by
      rw [gradient, gradient, hev_Pt.fderiv_eq]
    change deriv (fun s ↦ w (s, x)) t +
        directionalConvection (fun y ↦ w (t, y)) (fun y ↦ w (t, y)) x -
        ν • Δ (fun y ↦ w (t, y)) x +
        ∇ (fun y ↦ -(1 / 2 : ℝ) * ‖w (t, y)‖ ^ 2) x = (0 : ℝ × Vec3 → Vec3) (t, x)
    rw [htime_eq, hconv_eq, hlap_eq, hgrad_eq, hmeq]

/-- **Punctured-space Navier–Stokes theorem for $\mathbb{X}_{NS}$:** every $u \in \mathbb{X}_{NS}$
admits a classical pressure $P$ solving the unforced incompressible Navier–Stokes equations on
$\mathbb{R} \times (\mathbb{R}^3 \setminus \{0\})$. -/
theorem isClassicalNavierStokesOn_of_mem_radialNSClass (ν : ℝ) (A : Vec3)
    {u : ℝ × Vec3 → Vec3} (hu : u ∈ radialNSClass ν A) :
    ∃ P : ℝ × Vec3 → ℝ, IsClassicalNavierStokesOn ν 0 Set.univ puncturedVec3 u P := by
  obtain ⟨lam, hlam⟩ := (mem_radialNSClass_iff ν A u).mp hu
  exact ⟨fun p ↦ -(1 / 2 : ℝ) * ‖u p‖ ^ 2,
    isClassicalNavierStokesOn_of_mem_radialNSSubspace ν A lam hlam⟩

/-- Axial projection identity for radial Beltrami fields along the symmetry vector $A \neq 0$:
at $x = r \|A\|^{-1} A$ ($r > 0$),
$\langle A, \mathrm{symplecticBeltramiField}\, A\, \lambda\, (\Psi \circ \|\cdot\|)(x)\rangle =
-\frac{2}{r} \Psi'(r) \|A\|^2$. -/
theorem inner_symplecticBeltramiField_radial_along_axis {A : Vec3} (hA : A ≠ 0) (lam : ℝ)
    {Psi : ℝ → ℝ} (hPsi : ContDiffOn ℝ 2 Psi (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) :
    let e : Vec3 := ‖A‖⁻¹ • A
    ⟪A, symplecticBeltramiField A lam (fun y ↦ Psi ‖y‖) (r • e)⟫_ℝ =
      -(2 / r) * deriv Psi r * ‖A‖ ^ 2 := by
  intro e
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hAnorm.ne']
  have hAe : A = ‖A‖ • e := by
    dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hAnorm.ne', one_smul]
  have hre_norm : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, he_norm, mul_one]
  have hre_mem : r • e ∈ puncturedVec3 := by
    rw [mem_puncturedVec3_iff, ← norm_ne_zero_iff, hre_norm]; exact hr.ne'
  let f : Vec3 → ℝ := fun y ↦ Psi ‖y‖
  have hf_cd : ContDiffOn ℝ 2 f puncturedVec3 := fun y hy ↦
    (hPsi.contDiffAt (isOpen_Ioi.mem_nhds
      (norm_pos_iff.mpr ((mem_puncturedVec3_iff y).mp hy)))).comp y
      (contDiffAt_norm_vec3 ((mem_puncturedVec3_iff y).mp hy)) |>.contDiffWithinAt
  have hf_at : ContDiffAt ℝ 2 f (r • e) :=
    hf_cd.contDiffAt (isOpen_puncturedVec3.mem_nhds hre_mem)
  have hgrad_f : ∀ y ∈ puncturedVec3, ⟪A, spatialGrad f y⟫_ℝ =
      deriv Psi ‖y‖ * ‖y‖⁻¹ * ⟪A, y⟫_ℝ := fun y hy ↦ by
    have hy0 : y ≠ 0 := (mem_puncturedVec3_iff y).mp hy
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hdPsi : DifferentiableAt ℝ Psi ‖y‖ :=
      (hPsi.contDiffAt (isOpen_Ioi.mem_nhds hy_pos)).differentiableAt (by norm_num)
    have hfn : HasFDerivAt f (deriv Psi ‖y‖ • fderiv ℝ (fun z : Vec3 ↦ ‖z‖) y) y :=
      hdPsi.hasDerivAt.comp_hasFDerivAt y
        ((contDiffAt_norm_vec3 (n := 1) hy0).differentiableAt one_ne_zero).hasFDerivAt
    have hgr : ∇ f y = (deriv Psi ‖y‖ * ‖y‖⁻¹) • y := by
      rw [gradient, hfn.fderiv, map_smul, ← gradient, gradient_norm_vec3 hy0, smul_smul]
    rw [spatialGrad_eq_gradient, hgr, inner_smul_right]
  have hdir2 : directionalDerivTwice A f (r • e) = ‖A‖ ^ 2 * deriv (deriv Psi) r := by
    let g : Vec3 → ℝ := fun y ↦ ⟪A, spatialGrad f y⟫_ℝ
    have hg_at : DifferentiableAt ℝ g (r • e) := by
      have hsub : ContDiffAt ℝ 1 (spatialGrad f) (r • e) := by
        rw [show spatialGrad f = fun y ↦ WithLp.toLp 2 fun i ↦ partialDeriv i f y from rfl]
        exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.contDiffAt.comp
          (r • e) (contDiffAt_pi.mpr fun i ↦ hf_at.partialDeriv (by norm_num) i)
      exact (differentiableAt_const A).inner ℝ (hsub.differentiableAt one_ne_zero)
    have hpath : HasDerivAt (fun τ : ℝ ↦ r • e + τ • A) A (0 : ℝ) :=
      ((hasDerivAt_const (0 : ℝ) (r • e)).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const A)).congr_deriv (by simp)
    have hline : HasDerivAt (fun τ : ℝ ↦ g (r • e + τ • A))
        (directionalDerivTwice A f (r • e)) (0 : ℝ) := by
      have hg_re : HasFDerivAt g (fderiv ℝ g (r • e)) ((fun τ : ℝ ↦ r • e + τ • A) (0 : ℝ)) := by
        simpa using hg_at.hasFDerivAt
      have hd := hg_re.comp_hasDerivAt (0 : ℝ) hpath
      rw [← inner_gradient_left, ← spatialGrad_eq_gradient, real_inner_comm,
        ← directionalDerivTwice_def] at hd
      exact hd
    have hev_τ : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), 0 < r + τ * ‖A‖ := by
      have hc : ContinuousAt (fun τ : ℝ ↦ r + τ * ‖A‖) (0 : ℝ) := by fun_prop
      exact hc.eventually (isOpen_Ioi.mem_nhds (by simpa using hr))
    have hray : (fun τ : ℝ ↦ g (r • e + τ • A)) =ᶠ[𝓝 (0 : ℝ)]
        fun τ : ℝ ↦ ‖A‖ * deriv Psi (r + τ * ‖A‖) :=
      hev_τ.mono fun τ hτ ↦ by
        have hvec : r • e + τ • A = (r + τ * ‖A‖) • e := by
          rw [add_smul, mul_smul, ← hAe]
        have hnorm_τ : ‖(r + τ * ‖A‖) • e‖ = r + τ * ‖A‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ, he_norm, mul_one]
        have hmem_τ : (r + τ * ‖A‖) • e ∈ puncturedVec3 := by
          rw [mem_puncturedVec3_iff, ← norm_ne_zero_iff, hnorm_τ]; exact hτ.ne'
        have hinn_Ae : ⟪A, e⟫_ℝ = ‖A‖ := by
          dsimp only [e]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hAnorm.ne']
        dsimp only [g]
        rw [hvec, hgrad_f _ hmem_τ, hnorm_τ, inner_smul_right, hinn_Ae]
        field_simp [hτ.ne']
    have hd_dPsi : DifferentiableAt ℝ (deriv Psi) r :=
      differentiableAt_deriv_of_contDiffAt_two (hPsi.contDiffAt (isOpen_Ioi.mem_nhds hr))
    have harg : HasDerivAt (fun τ : ℝ ↦ r + τ * ‖A‖) ‖A‖ (0 : ℝ) :=
      ((hasDerivAt_const (0 : ℝ) r).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const ‖A‖)).congr_deriv (by simp)
    have hd_r : HasDerivAt (deriv Psi) (deriv (deriv Psi) r)
        ((fun τ : ℝ ↦ r + τ * ‖A‖) (0 : ℝ)) := by
      dsimp only; simpa using hd_dPsi.hasDerivAt
    have hline2 : HasDerivAt (fun τ : ℝ ↦ ‖A‖ * deriv Psi (r + τ * ‖A‖))
        (‖A‖ * (deriv (deriv Psi) r * ‖A‖)) (0 : ℝ) :=
      (HasDerivAt.comp (h₂ := deriv Psi) (h := fun τ : ℝ ↦ r + τ * ‖A‖)
        (0 : ℝ) hd_r harg).const_mul ‖A‖
    have heq := (hline.congr_of_eventuallyEq hray.symm).unique hline2
    linarith
  rw [symplecticBeltramiField_apply, inner_add_right, symplecticOp1_def, inner_left_crossVec3,
    zero_add, symplecticOp2_eq_spatialGrad_sub_laplacian A hf_at, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq, ← directionalDerivTwice_def, hdir2,
    laplacian_radial_puncturedVec3 hPsi hre_mem, hre_norm]
  ring

/-- **Non-triviality of `radialEulerSinGen`:** for every $A \neq 0$ and $\lambda \neq 0$, the
radial sine-mode steady Euler generator is nonvanishing on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem exists_mem_puncturedVec3_radialEulerSinGen_ne_zero {A : Vec3} (hA : A ≠ 0) {lam : ℝ}
    (hlam : lam ≠ 0) :
    ∃ x ∈ puncturedVec3, radialEulerSinGen A lam x ≠ 0 := by
  let r : ℝ := Real.pi / |lam|
  have hr : 0 < r := div_pos Real.pi_pos (abs_pos.mpr hlam)
  let e : Vec3 := ‖A‖⁻¹ • A
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hAnorm.ne']
  have hx_mem : r • e ∈ puncturedVec3 := by
    rw [mem_puncturedVec3_iff, ← norm_ne_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, he_norm, mul_one]
    exact hr.ne'
  refine ⟨r • e, hx_mem, fun hzero ↦ ?_⟩
  have hinn := inner_symplecticBeltramiField_radial_along_axis hA lam
    ((contDiffOn_radialSinProfile lam).of_le (by simp)) hr
  change ⟪A, symplecticBeltramiField A lam (fun y ↦ radialSinProfile lam ‖y‖) (r • e)⟫_ℝ = _
    at hinn
  rw [← radialEulerSinGen_apply, hzero, inner_zero_right] at hinn
  have hd_sin : deriv (radialSinProfile lam) r = -lam / r := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam r := by
      simpa using (hasDerivAt_id r).const_mul lam
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin (lam * s)) (Real.cos (lam * r) * lam) r :=
      hlin.sin
    have hmul : deriv (radialSinProfile lam) r =
        -(r ^ 2)⁻¹ * Real.sin (lam * r) + r⁻¹ * (Real.cos (lam * r) * lam) := by
      rw [radialSinProfile_def]
      exact (hd1.mul hd2).deriv
    have hsin0 : Real.sin (lam * r) = 0 := by
      dsimp only [r]
      rcases lt_or_gt_of_ne hlam with hneg | hpos
      · rw [abs_of_neg hneg, show lam * (Real.pi / -lam) = -Real.pi by field_simp [hlam]]
        simp
      · rw [abs_of_pos hpos, mul_div_cancel₀ _ hlam, Real.sin_pi]
    have hcos : Real.cos (lam * r) = -1 := by
      dsimp only [r]
      rcases lt_or_gt_of_ne hlam with hneg | hpos
      · rw [abs_of_neg hneg, show lam * (Real.pi / -lam) = -Real.pi by field_simp [hlam]]
        simp
      · rw [abs_of_pos hpos, mul_div_cancel₀ _ hlam, Real.cos_pi]
    rw [hmul, hsin0, hcos]
    field_simp [hr.ne']
    ring
  rw [hd_sin] at hinn
  have hpos_sq : 0 < r ^ 2 := pow_pos hr 2
  have hA2 : 0 < ‖A‖ ^ 2 := pow_pos hAnorm 2
  have hne : -(2 / r) * (-lam / r) * ‖A‖ ^ 2 ≠ 0 := by
    rw [show -(2 / r) * (-lam / r) * ‖A‖ ^ 2 = (2 * lam * ‖A‖ ^ 2) / r ^ 2 by ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hlam) hA2.ne') hpos_sq.ne'
  exact hne hinn.symm

end Papers.arxiv_2311_18308

end

