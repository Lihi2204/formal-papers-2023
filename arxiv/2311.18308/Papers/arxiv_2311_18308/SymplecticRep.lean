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

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.ConvectiveCurl
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.SteadyEuler
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
import PaperLib.Analysis.PDE.LinearizedConvection
import PaperLib.Analysis.PDE.VectorLaplacian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Symplectic Representation of 3D Incompressible Navier–Stokes and Euler Flows

Formalization of Section 1 of Yongqian Han, *Symplectic Representation and Turbulent Global
Solutions of Incompressible Navier-Stokes Equations in $\mathbb{R}^3$* (`arXiv:2311.18308v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_18308.isSteadyEulerFlowOn_iff_isClassicalNavierStokesOn_zero`:
  stationary incompressible Euler / zero-viscosity Navier–Stokes equivalence on
  $\Omega \subseteq \mathbb{R}^3$.
* `Papers.arxiv_2311_18308.fourierDivFreeSymbol`, `fourierIntegral_spatialDiv_eq`,
  `symplecticSymm1`, `symplecticSymm2`, `symplecticSymmN`:
  Fourier-space divergence-free symbol and $n$th-order incompressible symplectic symmetries.
* `Papers.arxiv_2311_18308.inner_movingFrame_eq_zero`, `not_movingFrame_basis_at_pole`,
  `movingFrame_linearIndependent_of_cross_ne_zero`, `movingFrame_expansion_of_cross_ne_zero`:
  orthogonality, pole degeneracy counterexample, and sharp off-pole basis expansion for
  $\{A \times \xi, (A \times \xi) \times \xi\}$ on $T_\xi \mathbb{S}^2$.
* `Papers.arxiv_2311_18308.symplecticDeriv`, `symplecticOp1`, `symplecticOp2`,
  `directionalDerivTwice`, `spatialDiv_symplecticRep12`, `spatialCurl_symplecticRep12`,
  `symplecticOp1_inner_symplecticRep12`, `symplecticOp1_inner_curl_symplecticRep12`,
  `symplecticRep12_navierStokes_phi`, `symplecticRep12_navierStokes_psi`:
  physical-space $(1,2)$-symplectic operators, vector-calculus identities, and reduced PDEs.

## Source correspondence

* Section 1 (`main.tex`, `arXiv:2311.18308v1`):
  * Equations (1.1)–(1.2): `isSteadyEulerFlowOn_iff_isClassicalNavierStokesOn_zero`.
  * Equation (1.3) and $n$th-order symmetries: `fourierDivFreeSymbol`,
    `fourierIntegral_spatialDiv_eq`, `symplecticSymm1`, `symplecticSymm2`, `symplecticSymmN`,
    `inner_symplecticSymm1_eq_zero`, `inner_symplecticSymm2_eq_zero`,
    `inner_symplecticSymmN_eq_zero`, `symplecticSymmN_zero_eq_symplecticSymm1`,
    `symplecticSymmN_one_eq_symplecticSymm2`.
  * Moving frame on $T_\xi \mathbb{S}^2$: `inner_movingFrame_eq_zero`,
    `not_movingFrame_basis_at_pole`, `norm_movingFrame_second_of_cross_ne_zero`,
    `movingFrame_linearIndependent_of_cross_ne_zero`, `movingFrame_expansion_of_cross_ne_zero`.
  * Equations (1.4)–(1.10): `symplecticDeriv`, `symplecticOp1`, `symplecticOp2`,
    `directionalDerivTwice`, `symplecticOp2_eq_neg_spatialCurl_symplecticOp1`,
    `symplecticOp2_eq_spatialGrad_sub_laplacian`, `spatialDiv_symplecticRep12`,
    `spatialCurl_symplecticRep12`, `symplecticOp1_inner_symplecticOp1`,
    `symplecticOp1_inner_symplecticRep12`, `symplecticOp1_inner_curl_symplecticRep12`,
    `spatialCurl_navierStokes`, `symplecticRep12_navierStokes_phi`,
    `symplecticRep12_navierStokes_psi`.

## Formalization Notes

* Section 1 claims that for any $A \in \mathbb{R}^3 \setminus \{0\}$ and any
  $\xi \in \mathbb{R}^3 \setminus \{0\}$, the vectors $A \times \xi$ and $(A \times \xi) \times \xi$
  form a basis of $T_\xi \mathbb{S}^2$. At the poles $\xi = \pm \|A\|^{-1} A$, both vectors
  vanish (`not_movingFrame_basis_at_pole`). Adding the non-collinearity condition
  $A \times \xi \neq 0$ yields linear independence and the explicit orthogonal expansion
  (`movingFrame_linearIndependent_of_cross_ne_zero`, `movingFrame_expansion_of_cross_ne_zero`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_18308

open EuclideanSpace Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib.Analysis.PDE
  Set TauCeti TauCeti.PDE TopologicalSpace
open IncompressibleNavierStokes (Vec3)
open scoped ContDiff Convolution FourierTransform Gradient Matrix RealInnerProductSpace Topology

private lemma vec3_ext {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma diffAt_coord {x : Vec3} {u : Vec3 → Vec3} (hu : DifferentiableAt ℝ u x)
    (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ u y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu

private lemma contDiffAt_laplacian {n m : WithTop ℕ∞} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Vec3 → F} {x : Vec3} (hf : ContDiffAt ℝ n f x) (hm : m + 2 ≤ n) :
    ContDiffAt ℝ m (Δ f) x := by
  have hm1 : (m + 1) + 1 ≤ n := add_assoc m 1 1 ▸ hm
  have h2 : (2 : WithTop ℕ∞) ≤ n := le_trans (by simp) hm
  exact (ContDiffAt.sum fun j _ ↦ (hf.partialDeriv hm1 j).partialDeriv le_rfl
    j).congr_of_eventuallyEq (((hf.of_le h2).eventually (by simp)).mono fun _ hy ↦
      laplacian_eq_sum_partialDeriv_of_contDiffAt hy)

/-! ### 1. Navier–Stokes and Static Euler Bridges -/

section EulerNavierStokesBridge

/-- Any time-independent solution of the zero-viscosity unforced classical Navier–Stokes
equations on `Set.univ ×ˢ Ω` is a classical steady incompressible Euler flow on `Ω`. -/
theorem IsClassicalNavierStokesOn.isSteadyEulerFlowOn {Ω : Set Vec3} {u : Vec3 → Vec3}
    {P : Vec3 → ℝ}
    (hns : IsClassicalNavierStokesOn 0 0 Set.univ Ω (fun (_, x) ↦ u x) (fun (_, x) ↦ P x)) :
    IsSteadyEulerFlowOn Ω u P := by
  obtain ⟨hu2, hdiv, hP, hmom⟩ := hns 0 (Set.mem_univ 0)
  refine ⟨hu2.differentiableOn (by norm_num), hP, hdiv, fun x hx ↦ ?_⟩
  obtain ⟨_, heq⟩ := hmom x hx
  rw [deriv_const, zero_add, zero_smul, sub_zero, Pi.zero_apply] at heq
  exact eq_neg_of_add_eq_zero_left heq

/-- For a $C^2$ velocity field $u$ and pressure $P$ on $\Omega \subseteq \mathbb{R}^3$, $(u, P)$
is a classical steady incompressible Euler flow on $\Omega$ if and only if $(t, x) \mapsto (u(x),
P(x))$ solves the zero-viscosity unforced classical Navier–Stokes equations on $\mathbb{R} \times
\Omega$. -/
theorem isSteadyEulerFlowOn_iff_isClassicalNavierStokesOn_zero
    {Ω : Set Vec3} {u : Vec3 → Vec3} {P : Vec3 → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    IsSteadyEulerFlowOn Ω u P ↔
      IsClassicalNavierStokesOn 0 0 Set.univ Ω (fun (_, x) ↦ u x) (fun (_, x) ↦ P x) := by
  refine ⟨fun heuler _ _ ↦ ⟨hu, heuler.isClassicalDivergenceFreeOn,
    heuler.differentiableOn_pressure, fun x hx ↦ ⟨differentiableAt_const (u x), ?_⟩⟩,
    fun hns ↦ IsClassicalNavierStokesOn.isSteadyEulerFlowOn hns⟩
  rw [deriv_const, zero_add, zero_smul, sub_zero, heuler.momentum hx, neg_add_cancel, Pi.zero_apply]

end EulerNavierStokesBridge

/-! ### 2. Fourier-Space Divergence-Free Condition and Symplectic Symmetries -/

section FourierAndSymmetries

/-- The Fourier-space divergence symbol $\sum_{j=0}^2 \xi_j \hat{u}_j(\xi)$ for frequency
$\xi \in \mathbb{R}^3$ and complex Fourier amplitude $\hat{u}(\xi) \in \mathbb{C}^3$. -/
def fourierDivFreeSymbol (ξ : Vec3) (uHat : EuclideanSpace ℂ (Fin 3)) : ℂ :=
  ∑ j : Fin 3, (ξ j : ℂ) * uHat j

theorem fourierDivFreeSymbol_def (ξ : Vec3) (uHat : EuclideanSpace ℂ (Fin 3)) :
    fourierDivFreeSymbol ξ uHat = ∑ j : Fin 3, (ξ j : ℂ) * uHat j := rfl

@[simp, grind =]
theorem fourierDivFreeSymbol_apply (ξ : Vec3) (uHat : EuclideanSpace ℂ (Fin 3)) :
    fourierDivFreeSymbol ξ uHat = ∑ j : Fin 3, (ξ j : ℂ) * uHat j := rfl

/-- The Fourier divergence symbol equals the complex inner product of the real frequency vector
embedded into $\mathbb{C}^3$ with $\hat{u}$. -/
theorem fourierDivFreeSymbol_eq_inner (ξ : Vec3) (uHat : EuclideanSpace ℂ (Fin 3)) :
    fourierDivFreeSymbol ξ uHat = ⟪(WithLp.toLp 2 fun j : Fin 3 ↦ (ξ j : ℂ)), uHat⟫_ℂ := by
  rw [fourierDivFreeSymbol_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- Vanishing of the Fourier divergence symbol is equivalent to complex orthogonality to $\xi$. -/
theorem fourierDivFreeSymbol_eq_zero_iff_inner (ξ : Vec3) (uHat : EuclideanSpace ℂ (Fin 3)) :
    fourierDivFreeSymbol ξ uHat = 0 ↔
      ⟪(WithLp.toLp 2 fun j : Fin 3 ↦ (ξ j : ℂ)), uHat⟫_ℂ = 0 :=
  fourierDivFreeSymbol_eq_inner ξ uHat ▸ Iff.rfl

/-- For a real vector $v \in \mathbb{R}^3$ embedded into $\mathbb{C}^3$, the Fourier divergence
symbol is the complexified real inner product $\langle \xi, v \rangle_{\mathbb{R}}$. -/
theorem fourierDivFreeSymbol_ofReal (ξ v : Vec3) :
    fourierDivFreeSymbol ξ (WithLp.toLp 2 fun j : Fin 3 ↦ (v j : ℂ)) = (⟪ξ, v⟫_ℝ : ℂ) := by
  rw [fourierDivFreeSymbol_apply, PiLp.inner_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- A real vector $v \in \mathbb{R}^3$ has vanishing Fourier divergence symbol at $\xi$ if and
only if $v$ is orthogonal to $\xi$ (that is, $v \in T_\xi \mathbb{S}^2$ when
$\xi \in \mathbb{S}^2$). -/
theorem fourierDivFreeSymbol_ofReal_eq_zero_iff (ξ v : Vec3) :
    fourierDivFreeSymbol ξ (WithLp.toLp 2 fun j : Fin 3 ↦ (v j : ℂ)) = 0 ↔ ⟪ξ, v⟫_ℝ = 0 :=
  fourierDivFreeSymbol_ofReal ξ v ▸ Complex.ofReal_eq_zero

/-- For an integrable $C^1$ vector field $u : \mathbb{R}^3 \to \mathbb{R}^3$ with integrable
Fréchet derivative, the Fourier transform of $\mathrm{div}\, u$ at $\xi$ equals
$2 \pi i \sum_{j=0}^2 \xi_j \hat{u}_j(\xi)$. -/
theorem fourierIntegral_spatialDiv_eq {u : Vec3 → Vec3} (hu : ContDiff ℝ 1 u)
    (hint : Integrable u) (hint' : Integrable (fderiv ℝ u)) (ξ : Vec3) :
    𝓕 (fun x ↦ (spatialDiv u x : ℂ)) ξ =
      (2 * Real.pi * Complex.I) *
        fourierDivFreeSymbol ξ (𝓕 (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (u x j : ℂ)) ξ) := by
  let uℂ : Vec3 → EuclideanSpace ℂ (Fin 3) := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (u x j : ℂ)
  let uj : Fin 3 → Vec3 → ℂ := fun j x ↦ (u x j : ℂ)
  have huj_int : ∀ j : Fin 3, Integrable (uj j) := fun j ↦
    hint.norm.mono' ((Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hu.continuous)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simpa [uj] using PiLp.norm_apply_le (u x) j)
  have huj_cd : ∀ j : Fin 3, ContDiff ℝ 1 (uj j) := fun j ↦
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu)
  have huj_fderiv : ∀ j : Fin 3, fderiv ℝ (uj j) =
      fun x ↦ Complex.ofRealCLM.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ u x)) :=
    fun j ↦ funext fun x ↦ (Complex.ofRealCLM.hasFDerivAt.comp x
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
        (hu.differentiable one_ne_zero x).hasFDerivAt)).fderiv
  have huj_fderiv_int : ∀ j : Fin 3, Integrable (fderiv ℝ (uj j)) := fun j ↦
    hint'.norm.mono' ((huj_cd j).continuous_fderiv one_ne_zero |>.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [huj_fderiv j]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (by positivity)
          (Complex.ofRealCLM.opNorm_le_bound zero_le_one fun _ ↦ by simp)).trans
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
            ((EuclideanSpace.proj (𝕜 := ℝ) j).opNorm_le_bound zero_le_one fun v ↦
              (one_mul ‖v‖).symm ▸ PiLp.norm_apply_le v j)))))
  have hpart_eq : ∀ j : Fin 3, (fun x ↦ Complex.ofReal (partialDeriv j (fun y ↦ u y j) x)) =
      fun x ↦ fderiv ℝ (uj j) x (EuclideanSpace.single j 1) := fun j ↦ funext fun x ↦ by
    rw [huj_fderiv j, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      partialDeriv_proj j j (hu.differentiable one_ne_zero x)]; rfl
  have hint_f : ∀ j : Fin 3, Integrable (fun x ↦
      𝐞 (-⟪x, ξ⟫_ℝ) • Complex.ofReal (partialDeriv j (fun y ↦ u y j) x)) := fun j ↦
    (Real.fourierIntegral_convergent_iff ξ).2 (hpart_eq j ▸
      (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℝ))).integrable_comp
        (huj_fderiv_int j))
  have h01 : Integrable (fun v : Vec3 ↦
      𝐞 (-⟪v, ξ⟫_ℝ) • Complex.ofReal (partialDeriv 0 (fun y ↦ u y 0) v) +
        𝐞 (-⟪v, ξ⟫_ℝ) • Complex.ofReal (partialDeriv 1 (fun y ↦ u y 1) v)) :=
    (hint_f 0).add (hint_f 1)
  rw [show (fun x ↦ (spatialDiv u x : ℂ)) =
      fun x ↦ ∑ j : Fin 3, Complex.ofReal (partialDeriv j (fun y ↦ u y j) x) from
      funext fun x ↦ by simp only [spatialDiv_apply, Complex.ofReal_sum],
    Real.fourier_eq]
  simp_rw [Finset.smul_sum, Fin.sum_univ_three]
  rw [integral_add h01 (hint_f 2), integral_add (hint_f 0) (hint_f 1)]
  simp only [fourierDivFreeSymbol_apply, Fin.sum_univ_three, mul_add]
  have hterm : ∀ j : Fin 3, (∫ x : Vec3, 𝐞 (-⟪x, ξ⟫_ℝ) •
      Complex.ofReal (partialDeriv j (fun y ↦ u y j) x)) =
      (2 * Real.pi * Complex.I) * ((ξ j : ℂ) * 𝓕 uℂ ξ j) := fun j ↦ by
    rw [← Real.fourier_eq, hpart_eq j,
      TauCeti.fourier_fderiv_apply (huj_int j) ((huj_cd j).differentiable one_ne_zero)
        (huj_fderiv_int j) (EuclideanSpace.single j 1) ξ]
    have hproj : 𝓕 uℂ ξ j = 𝓕 (uj j) ξ := by
      let pr : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℂ :=
        (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ
      have hcomm := pr.integral_comp_comm ((Real.fourierIntegral_convergent_iff ξ).2
        ((integrable_piLp_iff (q := 2) (f := uℂ)).mpr huj_int))
      rw [Real.fourier_eq, Real.fourier_eq]
      change pr (∫ v, 𝐞 (-⟪v, ξ⟫_ℝ) • uℂ v) = ∫ v, 𝐞 (-⟪v, ξ⟫_ℝ) • uj j v
      rw [← hcomm]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [pr, uℂ, uj])
    rw [show ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ξ j from
      by rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial], hproj, smul_eq_mul]; ring
  rw [hterm 0, hterm 1, hterm 2]

/-- First-order incompressible symplectic symmetry $A \times \xi \in T_\xi \mathbb{S}^2$. -/
def symplecticSymm1 (A ξ : Vec3) : Vec3 := crossVec3 A ξ

theorem symplecticSymm1_def (A ξ : Vec3) : symplecticSymm1 A ξ = crossVec3 A ξ := rfl

@[simp, grind =]
theorem symplecticSymm1_apply (A ξ : Vec3) : symplecticSymm1 A ξ = crossVec3 A ξ := rfl

/-- Second-order incompressible symplectic symmetry $\xi \times (M \xi) \in T_\xi \mathbb{S}^2$
for a $3 \times 3$ matrix $M$. -/
def symplecticSymm2 (M : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Vec3) : Vec3 :=
  crossVec3 ξ (WithLp.toLp 2 (M *ᵥ WithLp.ofLp ξ))

theorem symplecticSymm2_def (M : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Vec3) :
    symplecticSymm2 M ξ = crossVec3 ξ (WithLp.toLp 2 (M *ᵥ WithLp.ofLp ξ)) := rfl

@[simp, grind =]
theorem symplecticSymm2_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Vec3) :
    symplecticSymm2 M ξ = crossVec3 ξ (WithLp.toLp 2 (M *ᵥ WithLp.ofLp ξ)) := rfl

/-- General $n$th-order incompressible symplectic symmetry
$\xi \times T(\xi, \dots, \xi) \in T_\xi \mathbb{S}^2$ generated by an $(n+1)$-tensor $T$. -/
def symplecticSymmN {n : ℕ} (T : (Fin (n + 1) → Fin 3) → ℝ) (ξ : Vec3) : Vec3 :=
  crossVec3 ξ (WithLp.toLp 2 fun i₁ ↦
    ∑ σ : Fin n → Fin 3, T (Fin.cons i₁ σ) * ∏ k : Fin n, ξ (σ k))

theorem symplecticSymmN_def {n : ℕ} (T : (Fin (n + 1) → Fin 3) → ℝ) (ξ : Vec3) :
    symplecticSymmN T ξ = crossVec3 ξ (WithLp.toLp 2 fun i₁ ↦
      ∑ σ : Fin n → Fin 3, T (Fin.cons i₁ σ) * ∏ k : Fin n, ξ (σ k)) := rfl

/-- Every 1st-order symplectic symmetry $A \times \xi$ is orthogonal to $\xi$. -/
theorem inner_symplecticSymm1_eq_zero (A ξ : Vec3) : ⟪ξ, symplecticSymm1 A ξ⟫_ℝ = 0 :=
  inner_right_crossVec3 A ξ

/-- Every 2nd-order symplectic symmetry $\xi \times (M \xi)$ is orthogonal to $\xi$. -/
theorem inner_symplecticSymm2_eq_zero (M : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Vec3) :
    ⟪ξ, symplecticSymm2 M ξ⟫_ℝ = 0 :=
  inner_left_crossVec3 ξ _

/-- Every $n$th-order symplectic symmetry $\xi \times T(\xi, \dots, \xi)$ is orthogonal to $\xi$. -/
theorem inner_symplecticSymmN_eq_zero {n : ℕ} (T : (Fin (n + 1) → Fin 3) → ℝ) (ξ : Vec3) :
    ⟪ξ, symplecticSymmN T ξ⟫_ℝ = 0 :=
  inner_left_crossVec3 ξ _

/-- The 1st-order symplectic symmetry `symplecticSymm1 A ξ` is the $n = 0$ case of
`symplecticSymmN` with tensor $T(i_1) = -A_{i_1}$. -/
theorem symplecticSymmN_zero_eq_symplecticSymm1 (A ξ : Vec3) :
    symplecticSymmN (n := 0) (fun idx ↦ -A (idx 0)) ξ = symplecticSymm1 A ξ := by
  rw [symplecticSymmN_def,
    show (WithLp.toLp 2 fun i₁ : Fin 3 ↦
      ∑ σ : Fin 0 → Fin 3, (-A (Fin.cons (α := fun _ ↦ Fin 3) i₁ σ 0)) *
        ∏ k : Fin 0, ξ (σ k)) = -A from by ext i₁; simp,
    crossVec3_neg_right, ← crossVec3_comm, symplecticSymm1_def]

/-- The 2nd-order symplectic symmetry `symplecticSymm2 M ξ` is the $n = 1$ case of
`symplecticSymmN` with tensor $T(i_1, i_2) = M_{i_1, i_2}$. -/
theorem symplecticSymmN_one_eq_symplecticSymm2 (M : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Vec3) :
    symplecticSymmN (n := 1) (fun idx ↦ M (idx 0) (idx 1)) ξ = symplecticSymm2 M ξ := by
  rw [symplecticSymmN_def,
    show (WithLp.toLp 2 fun i₁ : Fin 3 ↦
      ∑ σ : Fin 1 → Fin 3, M (Fin.cons (α := fun _ ↦ Fin 3) i₁ σ 0)
        (Fin.cons (α := fun _ ↦ Fin 3) i₁ σ 1) * ∏ k : Fin 1, ξ (σ k)) =
      WithLp.toLp 2 (M *ᵥ WithLp.ofLp ξ) from by
      ext i₁; simp only [Matrix.mulVec, dotProduct, Fin.cons_zero]
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun σ ↦ by
        simp only [Equiv.funUnique_apply, Fin.prod_univ_one]; rfl,
    symplecticSymm2_def]

end FourierAndSymmetries

/-! ### 3. Moving Frame on $T_\xi \mathbb{S}^2$ (Pole Counterexample and Sharp Repair) -/

section MovingFrame

/-- Unconditional orthogonality of the moving frame vectors $A \times \xi$ and
$(A \times \xi) \times \xi$ for all $A, \xi \in \mathbb{R}^3$. -/
theorem inner_movingFrame_eq_zero (A ξ : Vec3) :
    ⟪crossVec3 A ξ, crossVec3 (crossVec3 A ξ) ξ⟫_ℝ = 0 :=
  inner_left_crossVec3 (crossVec3 A ξ) ξ

/-- **Pole counterexample to the moving-frame basis claim**: for every nonzero $A \in \mathbb{R}^3$,
the unit vector $\xi = \|A\|^{-1} A \in \mathbb{S}^2$ satisfies $A \times \xi = 0$ and
$(A \times \xi) \times \xi = 0$, so $\{A \times \xi, (A \times \xi) \times \xi\}$ is linearly
dependent and fails to span $T_\xi \mathbb{S}^2 = \{v \in \mathbb{R}^3 \mid \langle \xi, v
\rangle_{\mathbb{R}} = 0\}$. -/
theorem not_movingFrame_basis_at_pole (A : Vec3) (hA : A ≠ 0) :
    let ξ : Vec3 := ‖A‖⁻¹ • A
    ξ ∈ Metric.sphere (0 : Vec3) 1 ∧
    ξ ≠ 0 ∧
    crossVec3 A ξ = 0 ∧
    crossVec3 (crossVec3 A ξ) ξ = 0 ∧
    ¬ LinearIndependent ℝ ![crossVec3 A ξ, crossVec3 (crossVec3 A ξ) ξ] ∧
    ∃ v : Vec3, v ≠ 0 ∧ ⟪ξ, v⟫_ℝ = 0 ∧
      v ∉ Submodule.span ℝ {crossVec3 A ξ, crossVec3 (crossVec3 A ξ) ξ} := by
  intro ξ
  have hnormξ : ‖ξ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA)]
  have hξ_ne : ξ ≠ 0 := fun h ↦ by simp [h] at hnormξ
  have hcross1 : crossVec3 A ξ = 0 := by rw [crossVec3_smul_right, crossVec3_self, smul_zero]
  have hcross2 : crossVec3 (crossVec3 A ξ) ξ = 0 := by rw [hcross1, crossVec3_zero_left]
  have hspan_bot : Submodule.span ℝ {crossVec3 A ξ, crossVec3 (crossVec3 A ξ) ξ} = ⊥ := by
    nth_rw 1 [hcross1]; rw [hcross2, Set.pair_eq_singleton, Submodule.span_singleton_eq_bot]
  have hv_exists : ∃ v : Vec3, v ≠ 0 ∧ ⟪ξ, v⟫_ℝ = 0 := by
    by_cases h0 : crossVec3 (EuclideanSpace.single 0 1) ξ = 0
    · refine ⟨crossVec3 (EuclideanSpace.single 1 1) ξ, fun h1 ↦ hξ_ne ?_,
        inner_right_crossVec3 _ ξ⟩
      exact vec3_ext (by simpa using congrArg (fun w : Vec3 ↦ w 2) h1)
        (by simpa using congrArg (fun w : Vec3 ↦ w 2) h0)
        (by simpa using congrArg (fun w : Vec3 ↦ w 1) h0)
    · exact ⟨crossVec3 (EuclideanSpace.single 0 1) ξ, h0, inner_right_crossVec3 _ ξ⟩
  obtain ⟨v, hv_ne, hv_orth⟩ := hv_exists
  refine ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hnormξ, hξ_ne, hcross1, hcross2,
    fun hli ↦ (hli.ne_zero 0) (by simpa using hcross1), v, hv_ne, hv_orth, ?_⟩
  rw [hspan_bot, Submodule.mem_bot]; exact hv_ne

/-- When $A \times \xi \neq 0$ and $\xi \neq 0$, the second moving-frame vector
$(A \times \xi) \times \xi$ has norm $\|A \times \xi\| \|\xi\| \neq 0$. -/
theorem norm_movingFrame_second_of_cross_ne_zero {A ξ : Vec3}
    (hcross : crossVec3 A ξ ≠ 0) (hξ : ξ ≠ 0) :
    ‖crossVec3 (crossVec3 A ξ) ξ‖ = ‖crossVec3 A ξ‖ * ‖ξ‖ ∧
      crossVec3 (crossVec3 A ξ) ξ ≠ 0 := by
  have hlag := norm_crossVec3_sq_add_inner_sq (crossVec3 A ξ) ξ
  rw [show ⟪crossVec3 A ξ, ξ⟫_ℝ = 0 from real_inner_comm (crossVec3 A ξ) ξ ▸
    inner_right_crossVec3 A ξ, zero_pow two_ne_zero, add_zero] at hlag
  have hnorm_eq : ‖crossVec3 (crossVec3 A ξ) ξ‖ = ‖crossVec3 A ξ‖ * ‖ξ‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), hlag, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact ⟨hnorm_eq, by
    rw [← norm_ne_zero_iff, hnorm_eq]
    exact mul_ne_zero (norm_ne_zero_iff.mpr hcross) (norm_ne_zero_iff.mpr hξ)⟩

/-- When $A \times \xi \neq 0$ and $\xi \neq 0$, $\{A \times \xi, (A \times \xi) \times \xi\}$ is
linearly independent over $\mathbb{R}$. -/
theorem movingFrame_linearIndependent_of_cross_ne_zero {A ξ : Vec3}
    (hcross : crossVec3 A ξ ≠ 0) (hξ : ξ ≠ 0) :
    LinearIndependent ℝ ![crossVec3 A ξ, crossVec3 (crossVec3 A ξ) ξ] := by
  obtain ⟨_, hne2⟩ := norm_movingFrame_second_of_cross_ne_zero hcross hξ
  refine linearIndependent_of_ne_zero_of_inner_eq_zero
    (fun i ↦ by fin_cases i <;> simp [hcross, hne2]) (fun i j hij ↦ ?_)
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact inner_movingFrame_eq_zero A ξ
  · rw [real_inner_comm]; exact inner_movingFrame_eq_zero A ξ
  · exact absurd rfl hij

/-- **Sharp moving-frame expansion on $T_\xi \mathbb{S}^2$**: whenever $A \times \xi \neq 0$ and
$\xi \neq 0$, every vector $\hat{u} \in \mathbb{R}^3$ orthogonal to $\xi$ expands explicitly in
the orthogonal moving frame $\{A \times \xi, (A \times \xi) \times \xi\}$. -/
theorem movingFrame_expansion_of_cross_ne_zero {A ξ uHat : Vec3}
    (hcross : crossVec3 A ξ ≠ 0) (hξ : ξ ≠ 0) (hu : ⟪ξ, uHat⟫_ℝ = 0) :
    uHat =
      (⟪uHat, crossVec3 A ξ⟫_ℝ / ‖crossVec3 A ξ‖ ^ 2) • crossVec3 A ξ +
      (⟪uHat, crossVec3 (crossVec3 A ξ) ξ⟫_ℝ / ‖crossVec3 (crossVec3 A ξ) ξ‖ ^ 2) •
        crossVec3 (crossVec3 A ξ) ξ := by
  set e₁ := crossVec3 A ξ
  set e₂ := crossVec3 e₁ ξ
  have he2 : e₂ ≠ 0 := (norm_movingFrame_second_of_cross_ne_zero hcross hξ).2
  have he12 : ⟪e₁, e₂⟫_ℝ = 0 := inner_movingFrame_eq_zero A ξ
  have hξ1 : ⟪ξ, e₁⟫_ℝ = 0 := inner_right_crossVec3 A ξ
  have hξ2 : ⟪ξ, e₂⟫_ℝ = 0 := inner_right_crossVec3 e₁ ξ
  let f : Fin 3 → Vec3 := ![‖ξ‖⁻¹ • ξ, ‖e₁‖⁻¹ • e₁, ‖e₂‖⁻¹ • e₂]
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, norm_smul, inv_mul_cancel₀, hξ, hcross, he2, inner_smul_left, inner_smul_right,
        hξ1, hξ2, he12, real_inner_comm]
  let v₀ := basisOfLinearIndependentOfCardEqFinrank hf_orth.linearIndependent (by simp)
  let b : OrthonormalBasis (Fin 3) ℝ Vec3 := v₀.toOrthonormalBasis (by simpa [v₀] using hf_orth)
  have hrepr := (b.sum_repr' uHat).symm
  have h0 : ⟪‖ξ‖⁻¹ • ξ, uHat⟫_ℝ • (‖ξ‖⁻¹ • ξ) = 0 := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, hu, mul_zero, zero_smul]
  have h12 : ∀ v : Vec3, ⟪‖v‖⁻¹ • v, uHat⟫_ℝ • (‖v‖⁻¹ • v) = (⟪uHat, v⟫_ℝ / ‖v‖ ^ 2) • v :=
    fun v ↦ by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, smul_smul, real_inner_comm]
      congr 1; ring
  rw [Fin.sum_univ_three,
    show b 0 = ‖ξ‖⁻¹ • ξ from by simp [b, v₀]; rfl,
    show b 1 = ‖e₁‖⁻¹ • e₁ from by simp [b, v₀]; rfl,
    show b 2 = ‖e₂‖⁻¹ • e₂ from by simp [b, v₀]; rfl,
    h0, h12 e₁, h12 e₂, zero_add] at hrepr
  exact hrepr

end MovingFrame

/-! ### 4. Physical-Space $(1,2)$-Symplectic Operators and Reduced PDEs -/

section SymplecticOperators

/-- Coordinate differential operator $(A \times \nabla)_i f(x)$ for $A \in \mathbb{R}^3$ and
$f : \mathbb{R}^3 \to \mathbb{R}$. -/
def symplecticDeriv (A : Vec3) (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ := match i with
  | 0 => A 1 * partialDeriv 2 f x - A 2 * partialDeriv 1 f x
  | 1 => A 2 * partialDeriv 0 f x - A 0 * partialDeriv 2 f x
  | 2 => A 0 * partialDeriv 1 f x - A 1 * partialDeriv 0 f x

@[simp, grind =]
theorem symplecticDeriv_zero (A : Vec3) (f : Vec3 → ℝ) (x : Vec3) :
    symplecticDeriv A 0 f x = A 1 * partialDeriv 2 f x - A 2 * partialDeriv 1 f x := rfl

@[simp, grind =]
theorem symplecticDeriv_one (A : Vec3) (f : Vec3 → ℝ) (x : Vec3) :
    symplecticDeriv A 1 f x = A 2 * partialDeriv 0 f x - A 0 * partialDeriv 2 f x := rfl

@[simp, grind =]
theorem symplecticDeriv_two (A : Vec3) (f : Vec3 → ℝ) (x : Vec3) :
    symplecticDeriv A 2 f x = A 0 * partialDeriv 1 f x - A 1 * partialDeriv 0 f x := rfl

/-- First-order physical-space symplectic operator $\{A \times \nabla\} \varphi(x) = A \times
\nabla \varphi(x)$. -/
def symplecticOp1 (A : Vec3) (φ : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  crossVec3 A (spatialGrad φ x)

theorem symplecticOp1_def (A : Vec3) (φ : Vec3 → ℝ) (x : Vec3) :
    symplecticOp1 A φ x = crossVec3 A (spatialGrad φ x) := rfl

@[simp, grind =]
theorem symplecticOp1_apply (A : Vec3) (φ : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    symplecticOp1 A φ x i = symplecticDeriv A i φ x := by
  fin_cases i <;> rfl

/-- Second-order physical-space symplectic operator $\{(A \times \nabla) \times \nabla\} \psi(x)$
defined directly via `symplecticDeriv` and `partialDeriv`. -/
def symplecticOp2 (A : Vec3) (ψ : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![
    symplecticDeriv A 1 (partialDeriv 2 ψ) x - symplecticDeriv A 2 (partialDeriv 1 ψ) x,
    symplecticDeriv A 2 (partialDeriv 0 ψ) x - symplecticDeriv A 0 (partialDeriv 2 ψ) x,
    symplecticDeriv A 0 (partialDeriv 1 ψ) x - symplecticDeriv A 1 (partialDeriv 0 ψ) x]

@[simp, grind =]
theorem symplecticOp2_apply_zero (A : Vec3) (ψ : Vec3 → ℝ) (x : Vec3) :
    symplecticOp2 A ψ x 0 =
      symplecticDeriv A 1 (partialDeriv 2 ψ) x - symplecticDeriv A 2 (partialDeriv 1 ψ) x := rfl

@[simp, grind =]
theorem symplecticOp2_apply_one (A : Vec3) (ψ : Vec3 → ℝ) (x : Vec3) :
    symplecticOp2 A ψ x 1 =
      symplecticDeriv A 2 (partialDeriv 0 ψ) x - symplecticDeriv A 0 (partialDeriv 2 ψ) x := rfl

@[simp, grind =]
theorem symplecticOp2_apply_two (A : Vec3) (ψ : Vec3 → ℝ) (x : Vec3) :
    symplecticOp2 A ψ x 2 =
      symplecticDeriv A 0 (partialDeriv 1 ψ) x - symplecticDeriv A 1 (partialDeriv 0 ψ) x := rfl

/-- Second-order directional derivative $(A \cdot \nabla)^2 f(x) = \langle A, \nabla \langle A,
\nabla f \rangle(x) \rangle_{\mathbb{R}}$. -/
def directionalDerivTwice (A : Vec3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ⟪A, spatialGrad (fun y ↦ ⟪A, spatialGrad f y⟫_ℝ) x⟫_ℝ

theorem directionalDerivTwice_def (A : Vec3) (f : Vec3 → ℝ) (x : Vec3) :
    directionalDerivTwice A f x =
      ⟪A, spatialGrad (fun y ↦ ⟪A, spatialGrad f y⟫_ℝ) x⟫_ℝ := rfl

private lemma partialDeriv_const_mul_uncond (k : Fin 3) (c : ℝ) (f : Vec3 → ℝ) (x : Vec3) :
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

private lemma inner_A_spatialGrad_eq_sum (A : Vec3) (f : Vec3 → ℝ) (y : Vec3) :
    ⟪A, spatialGrad f y⟫_ℝ = ∑ j : Fin 3, A j * partialDeriv j f y := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- Coordinate expansion $(A \cdot \nabla)^2 f(x) = \sum_{i,j=0}^2 A_i A_j \partial_i \partial_j
f(x)$ for a $C^2$ scalar function $f$. -/
@[simp, grind =]
theorem directionalDerivTwice_eq_sum (A : Vec3) {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) :
    directionalDerivTwice A f x =
      ∑ i : Fin 3, ∑ j : Fin 3, A i * A j * partialDeriv i (partialDeriv j f) x := by
  rw [directionalDerivTwice_def, inner_A_spatialGrad_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ ⟪A, spatialGrad f y⟫_ℝ) = fun y ↦ ∑ j : Fin 3, A j * partialDeriv j f y from
      funext (inner_A_spatialGrad_eq_sum A f),
    partialDeriv_sum Finset.univ i fun j _ ↦
      ((hf.partialDeriv (m := 1) (by norm_num) j).differentiableAt one_ne_zero).const_mul (A j),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [partialDeriv_const_mul_uncond]; ring

private lemma symplecticDeriv_congr_nhds (A : Vec3) (i : Fin 3) {f g : Vec3 → ℝ} {x : Vec3}
    (h : f =ᶠ[𝓝 x] g) : symplecticDeriv A i f x = symplecticDeriv A i g x := by
  fin_cases i <;> simp [symplecticDeriv, partialDeriv_congr_nhds _ h]

private lemma symplecticDeriv_const_mul (A : Vec3) (i : Fin 3) (c : ℝ) (f : Vec3 → ℝ) (x : Vec3) :
    symplecticDeriv A i (fun y ↦ c * f y) x = c * symplecticDeriv A i f x := by
  fin_cases i <;> simp [symplecticDeriv, partialDeriv_const_mul_uncond] <;> ring

private lemma symplecticOp1_const_mul (A : Vec3) (c : ℝ) (φ : Vec3 → ℝ) (x : Vec3) :
    symplecticOp1 A (fun y ↦ c * φ y) x = c • symplecticOp1 A φ x := by
  ext i; simp [symplecticDeriv_const_mul]

private lemma symplecticOp2_const_mul (A : Vec3) (c : ℝ) (ψ : Vec3 → ℝ) (x : Vec3) :
    symplecticOp2 A (fun y ↦ c * ψ y) x = c • symplecticOp2 A ψ x := by
  apply vec3_ext <;>
    simp only [symplecticOp2_apply_zero, symplecticOp2_apply_one, symplecticOp2_apply_two,
      PiLp.smul_apply, smul_eq_mul,
      show ∀ k : Fin 3, partialDeriv k (fun y ↦ c * ψ y) = fun y ↦ c * partialDeriv k ψ y from
        fun k ↦ funext fun y ↦ partialDeriv_const_mul_uncond k c ψ y,
      symplecticDeriv_const_mul] <;> ring

private lemma partialDeriv_symplecticOp1 (A : Vec3) {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x) (i j : Fin 3) :
    partialDeriv i (fun y ↦ symplecticOp1 A φ y j) x = match j with
      | 0 => A 1 * partialDeriv i (partialDeriv 2 φ) x -
          A 2 * partialDeriv i (partialDeriv 1 φ) x
      | 1 => A 2 * partialDeriv i (partialDeriv 0 φ) x -
          A 0 * partialDeriv i (partialDeriv 2 φ) x
      | 2 => A 0 * partialDeriv i (partialDeriv 1 φ) x -
          A 1 * partialDeriv i (partialDeriv 0 φ) x := by
  fin_cases j <;> simp [symplecticOp1_apply, partialDeriv_sub, partialDeriv_const_mul_uncond,
    fun k ↦ (hφ.partialDeriv (m := 1) (by norm_num) k).differentiableAt one_ne_zero]

/-- The second-order symplectic operator equals the negative curl of the first-order symplectic
operator: `{(A × ∇) × ∇} ψ = -∇ × ({A × ∇} ψ)` for any $C^2$ scalar field $\psi$. -/
theorem symplecticOp2_eq_neg_spatialCurl_symplecticOp1 (A : Vec3) {ψ : Vec3 → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    symplecticOp2 A ψ x = -spatialCurl (symplecticOp1 A ψ) x := by
  apply vec3_ext <;>
    simp only [symplecticOp2_apply_zero, symplecticOp2_apply_one, symplecticOp2_apply_two,
      symplecticDeriv_zero, symplecticDeriv_one, symplecticDeriv_two, PiLp.neg_apply,
      spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      partialDeriv_symplecticOp1 A hψ]
  · rw [partialDeriv_comm hψ 0 1, partialDeriv_comm hψ 0 2]; ring
  · rw [partialDeriv_comm hψ 1 2, partialDeriv_comm hψ 1 0]; ring
  · rw [partialDeriv_comm hψ 2 0, partialDeriv_comm hψ 2 1]; ring

/-- Vector-calculus expansion of the second-order symplectic operator:
`{(A × ∇) × ∇} ψ(x) = ∇⟨A, ∇ψ⟩(x) - (Δ ψ)(x) A` for any $C^2$ scalar field $\psi$. -/
theorem symplecticOp2_eq_spatialGrad_sub_laplacian (A : Vec3) {ψ : Vec3 → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    symplecticOp2 A ψ x = spatialGrad (fun y ↦ ⟪A, spatialGrad ψ y⟫_ℝ) x - (Δ ψ x) • A := by
  have hd : ∀ k : Fin 3, DifferentiableAt ℝ (partialDeriv k ψ) x := fun k ↦
    (hψ.partialDeriv (m := 1) (by norm_num) k).differentiableAt one_ne_zero
  have hgrad : ∀ i : Fin 3, spatialGrad (fun y ↦ ⟪A, spatialGrad ψ y⟫_ℝ) x i =
      ∑ j : Fin 3, A j * partialDeriv i (partialDeriv j ψ) x := fun i ↦ by
    rw [spatialGrad_apply,
      show (fun y ↦ ⟪A, spatialGrad ψ y⟫_ℝ) = fun y ↦ ∑ j : Fin 3, A j * partialDeriv j ψ y from
        funext (inner_A_spatialGrad_eq_sum A ψ),
      partialDeriv_sum Finset.univ i fun j _ ↦ (hd j).const_mul (A j)]
    exact Finset.sum_congr rfl fun j _ ↦ partialDeriv_const_mul_uncond i (A j) (partialDeriv j ψ) x
  apply vec3_ext <;>
    simp only [symplecticOp2_apply_zero, symplecticOp2_apply_one, symplecticOp2_apply_two,
      symplecticDeriv_zero, symplecticDeriv_one, symplecticDeriv_two, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, hgrad, laplacian_eq_sum_partialDeriv_of_contDiffAt hψ,
      Fin.sum_univ_three]
  · rw [partialDeriv_comm hψ 0 1, partialDeriv_comm hψ 0 2]; ring
  · rw [partialDeriv_comm hψ 1 2, partialDeriv_comm hψ 1 0]; ring
  · rw [partialDeriv_comm hψ 2 0, partialDeriv_comm hψ 2 1]; ring

private lemma contDiffAt_symplecticOp1 {n m : WithTop ℕ∞} (A : Vec3) {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ n φ x) (hm : m + 1 ≤ n) : ContDiffAt ℝ m (symplecticOp1 A φ) x := by
  rw [show symplecticOp1 A φ = fun y ↦ WithLp.toLp 2 ![
      A 1 * partialDeriv 2 φ y - A 2 * partialDeriv 1 φ y,
      A 2 * partialDeriv 0 φ y - A 0 * partialDeriv 2 φ y,
      A 0 * partialDeriv 1 φ y - A 1 * partialDeriv 0 φ y] from by ext y i; fin_cases i <;> rfl]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr fun i ↦ ?_)
  fin_cases i <;> exact (contDiffAt_const.mul (hφ.partialDeriv hm _)).sub
    (contDiffAt_const.mul (hφ.partialDeriv hm _))

private lemma contDiffAt_symplecticOp2 {n m : WithTop ℕ∞} (A : Vec3) {ψ : Vec3 → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ n ψ x) (hm : m + 2 ≤ n) : ContDiffAt ℝ m (symplecticOp2 A ψ) x := by
  have hm1 : (m + 1) + 1 ≤ n := by calc (m + 1) + 1 = m + (1 + 1) := add_assoc m 1 1
    _ = m + 2 := rfl
    _ ≤ n := hm
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr fun i ↦ ?_)
  fin_cases i <;> exact ((contDiffAt_const.mul ((hψ.partialDeriv hm1 _).partialDeriv le_rfl _)).sub
    (contDiffAt_const.mul ((hψ.partialDeriv hm1 _).partialDeriv le_rfl _))).sub
    ((contDiffAt_const.mul ((hψ.partialDeriv hm1 _).partialDeriv le_rfl _)).sub
    (contDiffAt_const.mul ((hψ.partialDeriv hm1 _).partialDeriv le_rfl _)))

private lemma spatialDiv_symplecticOp1 (A : Vec3) {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x) : spatialDiv (symplecticOp1 A φ) x = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_three, partialDeriv_symplecticOp1 A hφ 0 0,
    partialDeriv_symplecticOp1 A hφ 1 1, partialDeriv_symplecticOp1 A hφ 2 2,
    partialDeriv_comm hφ 0 1, partialDeriv_comm hφ 0 2, partialDeriv_comm hφ 1 2]; ring

private lemma spatialDiv_symplecticOp2 (A : Vec3) {ψ : Vec3 → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 3 ψ x) : spatialDiv (symplecticOp2 A ψ) x = 0 := by
  have heq : symplecticOp2 A ψ =ᶠ[𝓝 x] fun y ↦ -spatialCurl (symplecticOp1 A ψ) y :=
    (hψ.eventually (by simp)).mono fun y hy ↦
      symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A (hy.of_le (by norm_num))
  rw [spatialDiv_congr_nhds heq, spatialDiv_neg,
    spatialDiv_spatialCurl (contDiffAt_symplecticOp1 A hψ (m := 2) (by norm_num)), neg_zero]

/-- Divergence-freeness of the $(1,2)$-symplectic representation:
$\mathrm{div}\big(\{A \times \nabla\}\varphi + \{(A \times \nabla) \times \nabla\}\psi\big)(x)
= 0$ for any $C^2$ scalar field $\varphi$ and $C^3$ scalar field $\psi$ at $x$. -/
theorem spatialDiv_symplecticRep12 (A : Vec3) {φ ψ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 3 ψ x) :
    spatialDiv (fun y ↦ symplecticOp1 A φ y + symplecticOp2 A ψ y) x = 0 := by
  rw [spatialDiv_add
      ((contDiffAt_symplecticOp1 A hφ (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((contDiffAt_symplecticOp2 A hψ (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    spatialDiv_symplecticOp1 A hφ, spatialDiv_symplecticOp2 A hψ, add_zero]

private lemma spatialCurl_add_at {u v : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialCurl (fun y ↦ u y + v y) x = spatialCurl u x + spatialCurl v x := by
  have hp : ∀ i k : Fin 3, partialDeriv i (fun y ↦ u y k + v y k) x =
      partialDeriv i (fun y ↦ u y k) x + partialDeriv i (fun y ↦ v y k) x := fun i k ↦
    partialDeriv_add i (diffAt_coord hu k) (diffAt_coord hv k)
  ext m; fin_cases m <;>
    simp [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two, hp] <;> ring

private lemma spatialCurl_neg_at (u : Vec3 → Vec3) (x : Vec3) :
    spatialCurl (fun y ↦ -u y) x = -spatialCurl u x := by
  apply vec3_ext <;>
    simp only [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      PiLp.neg_apply, partialDeriv_neg] <;> ring

private lemma spatialCurl_const_smul_at (c : ℝ) (u : Vec3 → Vec3) (x : Vec3) :
    spatialCurl (fun y ↦ c • u y) x = c • spatialCurl u x := by
  apply vec3_ext <;>
    simp only [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      PiLp.smul_apply, smul_eq_mul, partialDeriv_const_mul_uncond] <;> ring

private lemma spatialCurl_congr_nhds {u v : Vec3 → Vec3} {x : Vec3} (h : u =ᶠ[𝓝 x] v) :
    spatialCurl u x = spatialCurl v x := by
  have hc : ∀ k : Fin 3, (fun y ↦ u y k) =ᶠ[𝓝 x] fun y ↦ v y k := fun k ↦
    h.mono fun y hy ↦ congrArg (fun w : Vec3 ↦ w k) hy
  apply vec3_ext <;>
    simp only [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      partialDeriv_congr_nhds _ (hc _)]

private lemma laplacian_symplecticOp1 (A : Vec3) {ψ : Vec3 → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 3 ψ x) :
    Δ (symplecticOp1 A ψ) x = symplecticOp1 A (Δ ψ) x := by
  let L : Vec3 →L[ℝ] Vec3 :=
    { toFun := crossVec3 A, map_add' := crossVec3_add_right A
      map_smul' := fun c v ↦ crossVec3_smul_right c A v
      cont := by
        rw [show crossVec3 A = fun v : Vec3 ↦ WithLp.toLp 2 ![
            A 1 * v 2 - A 2 * v 1, A 2 * v 0 - A 0 * v 2, A 0 * v 1 - A 1 * v 0] from
          by ext v i; fin_cases i <;> rfl]
        fun_prop }
  rw [show symplecticOp1 A ψ = L ∘ spatialGrad ψ from rfl,
    (contDiffAt_spatialGrad hψ (m := 2) (by norm_num)).laplacian_CLM_comp_left (l := L)]
  change L (Δ (spatialGrad ψ) x) = L (spatialGrad (Δ ψ) x)
  rw [spatialGrad_laplacian hψ]

private lemma spatialCurl_symplecticOp2 (A : Vec3) {ψ : Vec3 → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 3 ψ x) :
    spatialCurl (symplecticOp2 A ψ) x = symplecticOp1 A (Δ ψ) x := by
  have heq : symplecticOp2 A ψ =ᶠ[𝓝 x] fun y ↦ -spatialCurl (symplecticOp1 A ψ) y :=
    (hψ.eventually (by simp)).mono fun y hy ↦
      symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A (hy.of_le (by norm_num))
  have hdiv0 : spatialDiv (symplecticOp1 A ψ) =ᶠ[𝓝 x] 0 :=
    (hψ.eventually (by simp)).mono fun y hy ↦ spatialDiv_symplecticOp1 A (hy.of_le (by norm_num))
  rw [spatialCurl_congr_nhds heq, spatialCurl_neg_at,
    spatialCurl_spatialCurl (contDiffAt_symplecticOp1 A hψ (m := 2) (by norm_num)),
    spatialGrad_congr_nhds hdiv0, show spatialGrad (0 : Vec3 → ℝ) x = 0 from
      by ext i; simp [spatialGrad_apply],
    zero_sub, neg_neg, laplacian_symplecticOp1 A hψ]

/-- Vorticity identity for the $(1,2)$-symplectic representation:
$\nabla \times \big(\{A \times \nabla\}\varphi + \{(A \times \nabla) \times \nabla\}\psi\big)(x)
= -\{(A \times \nabla) \times \nabla\}\varphi(x) + \{A \times \nabla\}(\Delta \psi)(x)$
for any $C^2$ scalar field $\varphi$ and $C^3$ scalar field $\psi$ at $x$. -/
theorem spatialCurl_symplecticRep12 (A : Vec3) {φ ψ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 3 ψ x) :
    spatialCurl (fun y ↦ symplecticOp1 A φ y + symplecticOp2 A ψ y) x =
      -symplecticOp2 A φ x + symplecticOp1 A (Δ ψ) x := by
  rw [spatialCurl_add_at
      ((contDiffAt_symplecticOp1 A hφ (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((contDiffAt_symplecticOp2 A hψ (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    ← neg_neg (spatialCurl (symplecticOp1 A φ) x),
    ← symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A hφ, spatialCurl_symplecticOp2 A hψ]

private theorem sum_symplecticDeriv_eq_inner_spatialCurl (A : Vec3) {w : Vec3 → Vec3} {x : Vec3}
    (hw : DifferentiableAt ℝ w x) :
    ∑ i : Fin 3, symplecticDeriv A i (fun y ↦ w y i) x = ⟪A, spatialCurl w x⟫_ℝ := by
  have _ := diffAt_coord hw 0
  rw [Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [symplecticDeriv_zero, symplecticDeriv_one, symplecticDeriv_two, RCLike.inner_apply,
    conj_trivial, spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two]; ring

/-- First-order symplectic inner product identity:
$\sum_{i=0}^2 (A \times \nabla)_i (A \times \nabla)_i \varphi(x) =
\|A\|^2 \Delta \varphi(x) - (A \cdot \nabla)^2 \varphi(x)$. -/
theorem symplecticOp1_inner_symplecticOp1 (A : Vec3) {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x) :
    ∑ i : Fin 3, symplecticDeriv A i (fun y ↦ symplecticDeriv A i φ y) x =
      ‖A‖ ^ 2 * Δ φ x - directionalDerivTwice A φ x := by
  simp_rw [show ∀ i : Fin 3, (fun y ↦ symplecticDeriv A i φ y) = fun y ↦ symplecticOp1 A φ y i
    from fun i ↦ funext fun y ↦ (symplecticOp1_apply A φ y i).symm]
  rw [sum_symplecticDeriv_eq_inner_spatialCurl A
      ((contDiffAt_symplecticOp1 A hφ (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    ← neg_neg (spatialCurl (symplecticOp1 A φ) x),
    ← symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A hφ,
    symplecticOp2_eq_spatialGrad_sub_laplacian A hφ, neg_sub, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, directionalDerivTwice_def, mul_comm]

/-- Scalar projection identity for the $(1,2)$-symplectic representation:
$(A \times \nabla) \cdot \big(\{A \times \nabla\}\varphi + \{(A \times \nabla) \times
\nabla\}\psi\big)(x) = \big(\|A\|^2 \Delta - (A \cdot \nabla)^2\big)\varphi(x)$. -/
theorem symplecticOp1_inner_symplecticRep12 (A : Vec3) {φ ψ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 3 ψ x) :
    ∑ i : Fin 3, symplecticDeriv A i (fun y ↦ (symplecticOp1 A φ y + symplecticOp2 A ψ y) i) x =
      ‖A‖ ^ 2 * Δ φ x - directionalDerivTwice A φ x := by
  have hd : DifferentiableAt ℝ (fun y ↦ symplecticOp1 A φ y + symplecticOp2 A ψ y) x :=
    (contDiffAt_symplecticOp1 A hφ (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.add
      ((contDiffAt_symplecticOp2 A hψ (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  rw [sum_symplecticDeriv_eq_inner_spatialCurl A hd, spatialCurl_symplecticRep12 A hφ hψ,
    inner_add_right, inner_neg_right, symplecticOp2_eq_spatialGrad_sub_laplacian A hφ,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, directionalDerivTwice_def,
    symplecticOp1_def, inner_left_crossVec3, add_zero]; ring

/-- Vorticity scalar projection identity for the $(1,2)$-symplectic representation:
$(A \times \nabla) \cdot \big(\nabla \times \big(\{A \times \nabla\}\varphi +
\{(A \times \nabla) \times \nabla\}\psi\big)\big)(x) =
\big(\|A\|^2 \Delta - (A \cdot \nabla)^2\big)(\Delta \psi)(x)$. -/
theorem symplecticOp1_inner_curl_symplecticRep12 (A : Vec3) {φ ψ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 3 φ x) (hψ : ContDiffAt ℝ 4 ψ x) :
    ∑ i : Fin 3, symplecticDeriv A i
        (fun y ↦ spatialCurl (fun z ↦ symplecticOp1 A φ z + symplecticOp2 A ψ z) y i) x =
      ‖A‖ ^ 2 * Δ (Δ ψ) x - directionalDerivTwice A (Δ ψ) x := by
  have hcurl_eq : spatialCurl (fun z ↦ symplecticOp1 A φ z + symplecticOp2 A ψ z) =ᶠ[𝓝 x]
      fun y ↦ -symplecticOp2 A φ y + symplecticOp1 A (Δ ψ) y :=
    ((hφ.eventually (by simp)).and (hψ.eventually (by simp))).mono fun y ⟨hφy, hψy⟩ ↦
      spatialCurl_symplecticRep12 A (hφy.of_le (by norm_num)) (hψy.of_le (by norm_num))
  have hneg_diff : DifferentiableAt ℝ (fun y ↦ -symplecticOp2 A φ y) x :=
    (contDiffAt_symplecticOp2 A hφ (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.neg
  have hlapψ_2 := contDiffAt_laplacian hψ (m := 2) (by norm_num)
  have hop1_diff := (contDiffAt_symplecticOp1 A hlapψ_2 (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  rw [sum_symplecticDeriv_eq_inner_spatialCurl A
      ((hneg_diff.add hop1_diff).congr_of_eventuallyEq hcurl_eq),
    spatialCurl_congr_nhds hcurl_eq, spatialCurl_add_at hneg_diff hop1_diff, spatialCurl_neg_at,
    spatialCurl_symplecticOp2 A hφ, ← neg_neg (spatialCurl (symplecticOp1 A (Δ ψ)) x),
    ← symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A hlapψ_2,
    inner_add_right, inner_neg_right, inner_neg_right, symplecticOp1_def, inner_left_crossVec3,
    neg_zero, zero_add, symplecticOp2_eq_spatialGrad_sub_laplacian A hlapψ_2,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, directionalDerivTwice_def]; ring

/-! ### 4b. Space-Time Commutation and Reduced $(1,2)$-Symplectic Navier–Stokes Equations -/

private lemma timeDeriv_eq_fderiv_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × Vec3 → F} {t : ℝ} {x : Vec3} (hg : DifferentiableAt ℝ g (t, x)) :
    deriv (fun s ↦ g (s, x)) t = fderiv ℝ g (t, x) (1, 0) :=
  (hg.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv

private lemma partialDeriv_eq_fderiv_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × Vec3 → F} {t : ℝ} {x : Vec3} (hg : DifferentiableAt ℝ g (t, x)) (i : Fin 3) :
    partialDeriv i (fun y ↦ g (t, y)) x = fderiv ℝ g (t, x) (0, EuclideanSpace.single i 1) := by
  have hcomp := (hg.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  change (fderiv ℝ (g ∘ fun y : Vec3 ↦ (t, y)) x) (EuclideanSpace.single i 1) = _
  rw [hcomp]; rfl

private lemma contDiffAt_timeDeriv_prod {n m : WithTop ℕ∞} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ × Vec3 → F} {t : ℝ} {x : Vec3}
    (hg : ContDiffAt ℝ n g (t, x)) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun p : ℝ × Vec3 ↦ deriv (fun s ↦ g (s, p.2)) p.1) (t, x) := by
  have h1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by simp) hm
  have hEq : (fun p : ℝ × Vec3 ↦ deriv (fun s ↦ g (s, p.2)) p.1) =ᶠ[𝓝 (t, x)]
      fun p ↦ fderiv ℝ g p (1, 0) :=
    ((hg.of_le h1).eventually (by simp)).mono fun p hp ↦
      timeDeriv_eq_fderiv_prod (hp.differentiableAt (by norm_num))
  exact ((hg.fderiv_right hm).clm_apply contDiffAt_const).congr_of_eventuallyEq hEq

private lemma contDiffAt_partialDeriv_prod {n m : WithTop ℕ∞} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ × Vec3 → F} {t : ℝ} {x : Vec3}
    (hg : ContDiffAt ℝ n g (t, x)) (hm : m + 1 ≤ n) (i : Fin 3) :
    ContDiffAt ℝ m (fun p : ℝ × Vec3 ↦ partialDeriv i (fun y ↦ g (p.1, y)) p.2) (t, x) := by
  have h1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by simp) hm
  have hEq : (fun p : ℝ × Vec3 ↦ partialDeriv i (fun y ↦ g (p.1, y)) p.2) =ᶠ[𝓝 (t, x)]
      fun p ↦ fderiv ℝ g p (0, EuclideanSpace.single i 1) :=
    ((hg.of_le h1).eventually (by simp)).mono fun p hp ↦
      partialDeriv_eq_fderiv_prod (hp.differentiableAt (by norm_num)) i
  exact ((hg.fderiv_right hm).clm_apply contDiffAt_const).congr_of_eventuallyEq hEq

private lemma contDiffAt_slice_of_prod {n : WithTop ℕ∞} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ × Vec3 → F} {t : ℝ} {x : Vec3} (hg : ContDiffAt ℝ n g (t, x)) :
    ContDiffAt ℝ n (fun y ↦ g (t, y)) x :=
  hg.comp x (contDiffAt_const.prodMk contDiffAt_id)

private lemma deriv_partialDeriv_comm_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × Vec3 → F} {t : ℝ} {x : Vec3} (hg : ContDiffAt ℝ 2 g (t, x)) (i : Fin 3) :
    deriv (fun s ↦ partialDeriv i (fun y ↦ g (s, y)) x) t =
      partialDeriv i (fun y ↦ deriv (fun s ↦ g (s, y)) t) x := by
  have hg' := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ p : ℝ × Vec3 in 𝓝 (t, x), DifferentiableAt ℝ g p :=
    (hg.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have ht_ev : (fun s ↦ partialDeriv i (fun y ↦ g (s, y)) x) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ g (s, x) (0, EuclideanSpace.single i 1) :=
    ((continuousAt_id.prodMk continuousAt_const).eventually hev).mono fun s hs ↦
      partialDeriv_eq_fderiv_prod hs i
  have hx_ev : (fun y ↦ deriv (fun s ↦ g (s, y)) t) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ g (t, y) (1, 0) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hev).mono fun y hy ↦
      timeDeriv_eq_fderiv_prod hy
  have h1 := ((ContinuousLinearMap.apply ℝ F (0, EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp
    (t, x) hg'.hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hd_t : HasDerivAt (fun s ↦ fderiv ℝ g (s, x) (0, EuclideanSpace.single i 1))
      (fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) (0, EuclideanSpace.single i 1)) t :=
    h1.congr_of_eventuallyEq (EventuallyEq.of_eq rfl)
  have h2 := ((ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : Vec3))).hasFDerivAt.comp
    (t, x) hg'.hasFDerivAt).comp x (hasFDerivAt_prodMk_right t x)
  have hd_x : fderiv ℝ (fun y ↦ fderiv ℝ g (t, y) (1, 0)) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ g) (t, x) (0, EuclideanSpace.single i 1) (1, 0) :=
    DFunLike.congr_fun (h2.congr_of_eventuallyEq (EventuallyEq.of_eq rfl)).fderiv
      (EuclideanSpace.single i 1)
  rw [ht_ev.deriv_eq, hd_t.deriv, partialDeriv_apply, hx_ev.fderiv_eq, hd_x]
  exact hg.isSymmSndFDerivAt (by simp) (1, 0) (0, EuclideanSpace.single i 1)

private lemma hasDerivAt_partialDeriv_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × Vec3 → F} {t : ℝ} {x : Vec3} (hg : ContDiffAt ℝ 2 g (t, x)) (i : Fin 3) :
    HasDerivAt (fun s ↦ partialDeriv i (fun y ↦ g (s, y)) x)
      (partialDeriv i (fun y ↦ deriv (fun s ↦ g (s, y)) t) x) t := by
  have hdiff : DifferentiableAt ℝ (fun s ↦ partialDeriv i (fun y ↦ g (s, y)) x) t :=
    ((contDiffAt_partialDeriv_prod hg (m := 1) (by norm_num) i).comp t
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  simpa only [← deriv_partialDeriv_comm_prod hg i] using hdiff.hasDerivAt

private lemma deriv_laplacian_comm_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × Vec3 → F} {t : ℝ} {x : Vec3} (hg : ContDiffAt ℝ 3 g (t, x)) :
    deriv (fun s ↦ Δ (fun y ↦ g (s, y)) x) t = Δ (fun y ↦ deriv (fun s ↦ g (s, y)) t) x := by
  have hev : ∀ᶠ p : ℝ × Vec3 in 𝓝 (t, x), ContDiffAt ℝ 3 g p := hg.eventually (by simp)
  have ht_ev : (fun s ↦ Δ (fun y ↦ g (s, y)) x) =ᶠ[𝓝 t]
      fun s ↦ ∑ j : Fin 3, partialDeriv j (partialDeriv j (fun y ↦ g (s, y))) x :=
    ((continuousAt_id.prodMk continuousAt_const).eventually hev).mono fun s hs ↦
      laplacian_eq_sum_partialDeriv_of_contDiffAt
        ((contDiffAt_slice_of_prod hs).of_le (by norm_num))
  have hdt_2 := contDiffAt_slice_of_prod (contDiffAt_timeDeriv_prod hg (m := 2) (by norm_num))
  rw [ht_ev.deriv_eq, laplacian_eq_sum_partialDeriv_of_contDiffAt hdt_2]
  refine (HasDerivAt.fun_sum fun j _ ↦ ?_).deriv
  let g₁ : ℝ × Vec3 → F := fun p ↦ partialDeriv j (fun y ↦ g (p.1, y)) p.2
  have hcomm2 : (fun y ↦ deriv (fun s ↦ g₁ (s, y)) t) =ᶠ[𝓝 x]
      partialDeriv j (fun y ↦ deriv (fun s ↦ g (s, y)) t) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hev).mono fun y hy ↦
      deriv_partialDeriv_comm_prod (hy.of_le (by norm_num)) j
  have hd := hasDerivAt_partialDeriv_slice (contDiffAt_partialDeriv_prod hg (m := 2)
    (by norm_num) j) j
  rw [partialDeriv_congr_nhds j hcomm2] at hd; exact hd

private lemma deriv_vec3_of_coord {v : ℝ → Vec3} {w : Vec3} {t : ℝ}
    (hcomp : ∀ m : Fin 3, HasDerivAt (fun s ↦ v s m) (w m) t) : deriv v t = w := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
    (hcomp m).smul_const (EuclideanSpace.single m (1 : ℝ))
  have hlhs : (fun s ↦ ∑ m : Fin 3, v s m • EuclideanSpace.single m (1 : ℝ)) = v := by
    ext s i; simp [Pi.single_apply]
  have hrhs : (∑ m : Fin 3, w m • EuclideanSpace.single m (1 : ℝ)) = w := by
    ext i; simp [Pi.single_apply]
  rw [hlhs, hrhs] at hsum; exact hsum.deriv

private lemma deriv_spatialCurl_comm_prod {u : ℝ × Vec3 → Vec3} {t : ℝ} {x : Vec3}
    (hu : ContDiffAt ℝ 2 u (t, x)) :
    deriv (fun s ↦ spatialCurl (fun y ↦ u (s, y)) x) t =
      spatialCurl (fun y ↦ deriv (fun s ↦ u (s, y)) t) x := by
  have hev : ∀ᶠ p : ℝ × Vec3 in 𝓝 (t, x), ContDiffAt ℝ 2 u p := hu.eventually (by simp)
  have hterm : ∀ k i : Fin 3,
      HasDerivAt (fun s ↦ partialDeriv i (fun y ↦ u (s, y) k) x)
        (partialDeriv i (fun y ↦ deriv (fun s ↦ u (s, y)) t k) x) t := fun k i ↦ by
    have hproj_dt : (fun y ↦ deriv (fun s ↦ u (s, y) k) t) =ᶠ[𝓝 x]
        fun y ↦ deriv (fun s ↦ u (s, y)) t k :=
      ((continuousAt_const.prodMk continuousAt_id).eventually hev).mono fun y hy ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
          (((hy.of_le (by norm_num)).comp t
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero).hasDerivAt).deriv
    have hd : HasDerivAt (fun s ↦ partialDeriv i (fun y ↦ u (s, y) k) x)
        (partialDeriv i (fun y ↦ deriv (fun s ↦ u (s, y) k) t) x) t :=
      hasDerivAt_partialDeriv_slice
        ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp (t, x) hu) i
    rw [partialDeriv_congr_nhds i hproj_dt] at hd; exact hd
  refine deriv_vec3_of_coord fun m ↦ ?_
  fin_cases m
  · simpa [spatialCurl_apply_zero] using (hterm 2 1).fun_sub (hterm 1 2)
  · simpa [spatialCurl_apply_one] using (hterm 0 2).fun_sub (hterm 2 0)
  · simpa [spatialCurl_apply_two] using (hterm 1 0).fun_sub (hterm 0 1)

private lemma contDiffAt_symplecticOp1_prod {n m : WithTop ℕ∞} (A : Vec3) {φ : ℝ × Vec3 → ℝ}
    {t : ℝ} {x : Vec3} (hφ : ContDiffAt ℝ n φ (t, x)) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun p : ℝ × Vec3 ↦ symplecticOp1 A (fun y ↦ φ (p.1, y)) p.2) (t, x) := by
  have hfn : (fun p : ℝ × Vec3 ↦ symplecticOp1 A (fun y ↦ φ (p.1, y)) p.2) =
      fun p : ℝ × Vec3 ↦ WithLp.toLp 2 ![
        A 1 * partialDeriv 2 (fun y ↦ φ (p.1, y)) p.2 -
          A 2 * partialDeriv 1 (fun y ↦ φ (p.1, y)) p.2,
        A 2 * partialDeriv 0 (fun y ↦ φ (p.1, y)) p.2 -
          A 0 * partialDeriv 2 (fun y ↦ φ (p.1, y)) p.2,
        A 0 * partialDeriv 1 (fun y ↦ φ (p.1, y)) p.2 -
          A 1 * partialDeriv 0 (fun y ↦ φ (p.1, y)) p.2] := by
    ext p i; fin_cases i <;> rfl
  rw [hfn]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.contDiffAt.comp (t, x)
    (contDiffAt_pi.mpr fun i ↦ ?_)
  fin_cases i <;> exact (contDiffAt_const.mul (contDiffAt_partialDeriv_prod hφ hm _)).sub
    (contDiffAt_const.mul (contDiffAt_partialDeriv_prod hφ hm _))

private lemma contDiffAt_symplecticOp2_prod {n m : WithTop ℕ∞} (A : Vec3) {ψ : ℝ × Vec3 → ℝ}
    {t : ℝ} {x : Vec3} (hψ : ContDiffAt ℝ n ψ (t, x)) (hm : m + 2 ≤ n) :
    ContDiffAt ℝ m (fun p : ℝ × Vec3 ↦ symplecticOp2 A (fun y ↦ ψ (p.1, y)) p.2) (t, x) := by
  have hm1 : (m + 1) + 1 ≤ n := by calc (m + 1) + 1 = m + (1 + 1) := add_assoc m 1 1
    _ = m + 2 := rfl
    _ ≤ n := hm
  have hp2 : ∀ j k : Fin 3, ContDiffAt ℝ m
      (fun p : ℝ × Vec3 ↦ partialDeriv j (partialDeriv k (fun y ↦ ψ (p.1, y))) p.2) (t, x) :=
    fun j k ↦ contDiffAt_partialDeriv_prod (contDiffAt_partialDeriv_prod hψ hm1 k) le_rfl j
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.contDiffAt.comp (t, x)
    (contDiffAt_pi.mpr fun i ↦ ?_)
  fin_cases i <;> exact ((contDiffAt_const.mul (hp2 _ _)).sub
    (contDiffAt_const.mul (hp2 _ _))).sub
    ((contDiffAt_const.mul (hp2 _ _)).sub (contDiffAt_const.mul (hp2 _ _)))

private lemma deriv_symplecticOp1_comm_prod (A : Vec3) {φ : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, x)) :
    deriv (fun s ↦ symplecticOp1 A (φ s) x) t =
      symplecticOp1 A (fun y ↦ deriv (fun s ↦ φ s y) t) x := by
  have hterm := fun i : Fin 3 ↦ hasDerivAt_partialDeriv_slice hφ i
  refine deriv_vec3_of_coord fun m ↦ ?_
  fin_cases m
  · simpa [symplecticOp1_apply, symplecticDeriv_zero] using
      ((hterm 2).const_mul (A 1)).fun_sub ((hterm 1).const_mul (A 2))
  · simpa [symplecticOp1_apply, symplecticDeriv_one] using
      ((hterm 0).const_mul (A 2)).fun_sub ((hterm 2).const_mul (A 0))
  · simpa [symplecticOp1_apply, symplecticDeriv_two] using
      ((hterm 1).const_mul (A 0)).fun_sub ((hterm 0).const_mul (A 1))

private lemma deriv_symplecticOp2_comm_prod (A : Vec3) {ψ : ℝ → Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 3 (Function.uncurry ψ) (t, x)) :
    deriv (fun s ↦ symplecticOp2 A (ψ s) x) t =
      symplecticOp2 A (fun y ↦ deriv (fun s ↦ ψ s y) t) x := by
  have hev : ∀ᶠ p : ℝ × Vec3 in 𝓝 (t, x), ContDiffAt ℝ 3 (Function.uncurry ψ) p :=
    hψ.eventually (by simp)
  have ht_ev : (fun s ↦ symplecticOp2 A (ψ s) x) =ᶠ[𝓝 t]
      fun s ↦ -spatialCurl (symplecticOp1 A (ψ s)) x :=
    ((continuousAt_id.prodMk continuousAt_const).eventually hev).mono fun s hs ↦
      symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A
        ((contDiffAt_slice_of_prod hs).of_le (by norm_num))
  have hdt_2 : ContDiffAt ℝ 2 (fun y ↦ deriv (fun s ↦ ψ s y) t) x :=
    contDiffAt_slice_of_prod (contDiffAt_timeDeriv_prod hψ (m := 2) (by norm_num))
  have hop1 := contDiffAt_symplecticOp1_prod A hψ (m := 2) (by norm_num)
  have hcomm : (fun y ↦ deriv (fun s ↦ symplecticOp1 A (ψ s) y) t) =ᶠ[𝓝 x]
      symplecticOp1 A (fun y ↦ deriv (fun s ↦ ψ s y) t) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hev).mono fun y hy ↦
      deriv_symplecticOp1_comm_prod A (hy.of_le (by norm_num))
  have hcurl_dt : deriv (fun s ↦ spatialCurl (symplecticOp1 A (ψ s)) x) t =
      spatialCurl (symplecticOp1 A (fun y ↦ deriv (fun s ↦ ψ s y) t)) x :=
    (deriv_spatialCurl_comm_prod hop1).trans (spatialCurl_congr_nhds hcomm)
  rw [ht_ev.deriv_eq, deriv.fun_neg, hcurl_dt,
    symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A hdt_2]

private lemma spatialCurl_laplacian_at {v : Vec3 → Vec3} {x : Vec3} (hv : ContDiffAt ℝ 3 v x) :
    spatialCurl (Δ v) x = Δ (spatialCurl v) x := by
  have hvc : ∀ k : Fin 3, ContDiffAt ℝ 3 (fun y ↦ v y k) x := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hv
  have hΔv : ∀ k : Fin 3, (fun y ↦ Δ v y k) =ᶠ[𝓝 x] Δ (fun y ↦ v y k) := fun k ↦
    (hv.eventually (by simp)).mono fun y hy ↦ laplacian_vec_apply (hy.of_le (by norm_num)) k
  have hcurl2 : ContDiffAt ℝ 2 (spatialCurl v) x := by
    rw [show spatialCurl v = fun y ↦ WithLp.toLp 2 ![
        partialDeriv 1 (fun z ↦ v z 2) y - partialDeriv 2 (fun z ↦ v z 1) y,
        partialDeriv 2 (fun z ↦ v z 0) y - partialDeriv 0 (fun z ↦ v z 2) y,
        partialDeriv 0 (fun z ↦ v z 1) y - partialDeriv 1 (fun z ↦ v z 0) y] from
      by ext y m; fin_cases m <;> rfl]
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.contDiffAt.comp x
      (contDiffAt_pi.mpr fun m ↦ ?_)
    fin_cases m <;> exact ((hvc _).partialDeriv le_rfl _).sub ((hvc _).partialDeriv le_rfl _)
  have hp : ∀ i k : Fin 3, partialDeriv i (fun y ↦ Δ v y k) x =
      Δ (partialDeriv i (fun y ↦ v y k)) x := fun i k ↦ by
    rw [partialDeriv_congr_nhds i (hΔv k),
      partialDeriv_laplacian_eq_laplacian_partialDeriv (hvc k) i]
  apply vec3_ext
  · rw [spatialCurl_apply_zero, laplacian_vec_apply hcurl2 0, hp 1 2, hp 2 1]
    exact (((hvc 2).partialDeriv le_rfl 1).laplacian_sub ((hvc 1).partialDeriv le_rfl 2)).symm
  · rw [spatialCurl_apply_one, laplacian_vec_apply hcurl2 1, hp 2 0, hp 0 2]
    exact (((hvc 0).partialDeriv le_rfl 2).laplacian_sub ((hvc 2).partialDeriv le_rfl 0)).symm
  · rw [spatialCurl_apply_two, laplacian_vec_apply hcurl2 2, hp 0 1, hp 1 0]
    exact (((hvc 1).partialDeriv le_rfl 0).laplacian_sub ((hvc 0).partialDeriv le_rfl 1)).symm

private lemma matrixRowCross_gradMatrix_self {u : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) :
    matrixRowCross (gradMatrix u x)ᵀ (gradMatrix u x) =
      -directionalConvection (spatialCurl u) u x + spatialDiv u x • spatialCurl u x := by
  have hg : ∀ i j : Fin 3, gradMatrix u x i j = partialDeriv j (fun y ↦ u y i) x := fun _ _ ↦ rfl
  apply vec3_ext <;>
    simp only [matrixRowCross_apply_zero, matrixRowCross_apply_one, matrixRowCross_apply_two,
      PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      directionalConvection_apply_coord hu, dotProduct, spatialDiv_apply, Fin.sum_univ_three,
      Matrix.transpose_apply, hg, spatialCurl_apply_zero, spatialCurl_apply_one,
      spatialCurl_apply_two] <;> ring

private lemma contDiffAt_two_of_fderiv_eq {f : Vec3 → ℝ} {g : Vec3 → Vec3} {Ω : Set Vec3}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℝ f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hfg : ∀ y ∈ Ω, fderiv ℝ f y = InnerProductSpace.toDual ℝ Vec3 (g y))
    {x : Vec3} (hx : x ∈ Ω) : ContDiffAt ℝ 2 f x :=
  ((contDiffOn_succ_iff_fderiv_of_isOpen hΩ).mpr ⟨hf, by simp,
    ((InnerProductSpace.toDual ℝ Vec3).contDiff.comp_contDiffOn hg).congr hfg⟩).contDiffAt
    (hΩ.mem_nhds hx)

private lemma pressure_contDiffAt_two_of_navierStokes {ν : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    (hI : IsOpen I) (hΩ : IsOpen Ω) {u : ℝ × Vec3 → Vec3} {P : ℝ × Vec3 → ℝ}
    (hu : ContDiffOn ℝ 3 u (I ×ˢ Ω))
    (hns : IsClassicalNavierStokesOn ν 0 I Ω u P) {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    ContDiffAt ℝ 2 (fun y ↦ P (t, y)) x := by
  let g : Vec3 → Vec3 := fun y ↦ -(deriv (fun s ↦ u (s, y)) t +
    directionalConvection (fun z ↦ u (t, z)) (fun z ↦ u (t, z)) y -
    ν • Δ (fun z ↦ u (t, z)) y)
  have hg_cd : ContDiffOn ℝ 1 g Ω := fun y hy ↦ by
    have huy := hu.contDiffAt ((hI.prod hΩ).mem_nhds (Set.mk_mem_prod ht hy))
    have hdt := contDiffAt_slice_of_prod (contDiffAt_timeDeriv_prod huy (m := 1) (by norm_num))
    have hus := contDiffAt_slice_of_prod huy
    have hconv : ContDiffAt ℝ 1
        (directionalConvection (fun z ↦ u (t, z)) (fun z ↦ u (t, z))) y := by
      rw [show directionalConvection (fun z ↦ u (t, z)) (fun z ↦ u (t, z)) =
          fun z ↦ fderiv ℝ (fun w ↦ u (t, w)) z (u (t, z)) from
        funext fun z ↦ directionalConvection_apply _ _ z]
      exact (hus.fderiv_right (m := 1) (by norm_num)).clm_apply (hus.of_le (by norm_num))
    exact ((hdt.add hconv).sub ((contDiffAt_const (c := ν)).smul
      (contDiffAt_laplacian hus (m := 1) (by norm_num)))).neg.contDiffWithinAt
  refine contDiffAt_two_of_fderiv_eq hΩ (hns t ht).2.2.1 hg_cd (fun y hy ↦ ?_) hx
  have hgP : (InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ (fun z ↦ P (t, z)) y) = g y :=
    eq_neg_of_add_eq_zero_right (((hns t ht).2.2.2 y hy).2)
  exact ((InnerProductSpace.toDual ℝ Vec3).apply_symm_apply
    (fderiv ℝ (fun z ↦ P (t, z)) y)).symm.trans (congrArg (InnerProductSpace.toDual ℝ Vec3) hgP)

private lemma spatialCurl_zero_at (x : Vec3) : spatialCurl (0 : Vec3 → Vec3) x = 0 := by
  apply vec3_ext <;> simp

/-- **Vorticity equation for classical Navier–Stokes flows**: if $(u, P)$ solves the unforced
classical incompressible Navier–Stokes equations on open $I \times \Omega$ and $u$ is $C^3$ on
$I \times \Omega$, then $\mathrm{curl}\, u(t, \cdot)(x)$ satisfies
$\partial_t (\nabla \times u) - \nu \Delta (\nabla \times u) +
(u \cdot \nabla)(\nabla \times u) - ((\nabla \times u) \cdot \nabla) u = 0$. -/
theorem spatialCurl_navierStokes {ν : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    (hI : IsOpen I) (hΩ : IsOpen Ω) {u : ℝ × Vec3 → Vec3} {P : ℝ × Vec3 → ℝ}
    (hu : ContDiffOn ℝ 3 u (I ×ˢ Ω)) (hns : IsClassicalNavierStokesOn ν 0 I Ω u P)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    let vort : ℝ → Vec3 → Vec3 := fun s y ↦ spatialCurl (fun z ↦ u (s, z)) y
    deriv (fun s ↦ vort s x) t - ν • Δ (vort t) x +
      directionalConvection (fun y ↦ u (t, y)) (vort t) x -
      directionalConvection (vort t) (fun y ↦ u (t, y)) x = 0 := by
  intro vort
  have hu_at := hu.contDiffAt ((hI.prod hΩ).mem_nhds (Set.mk_mem_prod ht hx))
  have hP_at := pressure_contDiffAt_two_of_navierStokes hI hΩ hu hns ht hx
  have hgp_eq : (fun z ↦ ∇ (fun w ↦ P (t, w)) z) = spatialGrad (fun z ↦ P (t, z)) :=
    funext fun z ↦ (spatialGrad_eq_gradient _ z).symm
  have hmom_ev : (fun y ↦ deriv (fun s ↦ u (s, y)) t +
      directionalConvection (fun z ↦ u (t, z)) (fun z ↦ u (t, z)) y -
      ν • Δ (fun z ↦ u (t, z)) y + spatialGrad (fun z ↦ P (t, z)) y) =ᶠ[𝓝 x] 0 :=
    Filter.Eventually.mono (hΩ.mem_nhds hx) fun y hy ↦ by
      have hm := ((hns t ht).2.2.2 y hy).2; simpa [hgp_eq] using hm
  have hcurl0 : spatialCurl (fun y ↦ deriv (fun s ↦ u (s, y)) t +
      directionalConvection (fun z ↦ u (t, z)) (fun z ↦ u (t, z)) y -
      ν • Δ (fun z ↦ u (t, z)) y + spatialGrad (fun z ↦ P (t, z)) y) x = 0 := by
    rw [spatialCurl_congr_nhds hmom_ev, spatialCurl_zero_at]
  have hux_3 := contDiffAt_slice_of_prod hu_at
  have hdt_1 : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ u (s, y)) t) x :=
    (contDiffAt_slice_of_prod (contDiffAt_timeDeriv_prod hu_at (m := 1)
      (by norm_num))).differentiableAt one_ne_zero
  have hconv_1 : DifferentiableAt ℝ
      (fun y ↦ directionalConvection (fun z ↦ u (t, z)) (fun z ↦ u (t, z)) y) x :=
    differentiableAt_directionalConvection
      (hux_3.differentiableAt (by norm_num)) (hux_3.of_le (by norm_num))
  have hlap_neg : DifferentiableAt ℝ (fun y ↦ -(ν • Δ (fun z ↦ u (t, z)) y)) x :=
    ((contDiffAt_laplacian hux_3 (m := 1) (by norm_num)).differentiableAt
      one_ne_zero |>.const_smul ν).neg
  have hgp_1 : DifferentiableAt ℝ (fun y ↦ spatialGrad (fun z ↦ P (t, z)) y) x :=
    (contDiffAt_spatialGrad hP_at (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [show (fun y ↦ deriv (fun s ↦ u (s, y)) t +
        directionalConvection (fun z ↦ u (t, z)) (fun z ↦ u (t, z)) y -
        ν • Δ (fun z ↦ u (t, z)) y + spatialGrad (fun z ↦ P (t, z)) y) =
      fun y ↦ (deriv (fun s ↦ u (s, y)) t +
        directionalConvection (fun z ↦ u (t, z)) (fun z ↦ u (t, z)) y +
        -(ν • Δ (fun z ↦ u (t, z)) y)) + spatialGrad (fun z ↦ P (t, z)) y from
      funext fun _ ↦ by abel,
    spatialCurl_add_at ((hdt_1.fun_add hconv_1).fun_add hlap_neg) hgp_1,
    spatialCurl_add_at (hdt_1.fun_add hconv_1) hlap_neg,
    spatialCurl_add_at hdt_1 hconv_1, spatialCurl_neg_at, spatialCurl_const_smul_at ν,
    spatialCurl_spatialGrad hP_at, add_zero] at hcurl0
  have hconv_curl : spatialCurl (directionalConvection (fun z ↦ u (t, z)) (fun z ↦ u (t, z))) x =
      directionalConvection (fun z ↦ u (t, z)) (vort t) x -
        directionalConvection (vort t) (fun z ↦ u (t, z)) x := by
    rw [spatialCurl_directionalConvection (hux_3.differentiableAt (by norm_num))
      (hux_3.of_le (by norm_num)),
      matrixRowCross_gradMatrix_self (hux_3.differentiableAt (by norm_num)),
      (hns t ht).2.1.spatialDiv_eq_zero hΩ hx, zero_smul, add_zero]; abel
  rw [← deriv_spatialCurl_comm_prod (hu_at.of_le (by norm_num)),
    spatialCurl_laplacian_at hux_3, hconv_curl] at hcurl0
  rw [← hcurl0]; abel

private lemma symplecticOp1_add_at (A : Vec3) {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    symplecticOp1 A (fun y ↦ f y + g y) x = symplecticOp1 A f x + symplecticOp1 A g x := by
  ext i; fin_cases i <;> simp [symplecticOp1_apply, partialDeriv_add _ hf hg] <;> ring

private lemma symplecticOp2_add_at (A : Vec3) {f g : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    symplecticOp2 A (fun y ↦ f y + g y) x = symplecticOp2 A f x + symplecticOp2 A g x := by
  have hev : symplecticOp1 A (fun y ↦ f y + g y) =ᶠ[𝓝 x]
      fun y ↦ symplecticOp1 A f y + symplecticOp1 A g y :=
    ((hf.eventually (by simp)).and (hg.eventually (by simp))).mono fun y ⟨hfy, hgy⟩ ↦
      symplecticOp1_add_at A (hfy.differentiableAt (by norm_num))
        (hgy.differentiableAt (by norm_num))
  rw [symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A (hf.add hg),
    symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A hf,
    symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A hg,
    spatialCurl_congr_nhds hev,
    spatialCurl_add_at
      ((contDiffAt_symplecticOp1 A hf (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((contDiffAt_symplecticOp1 A hg (m := 1) (by norm_num)).differentiableAt one_ne_zero),
    neg_add]

private lemma laplacian_symplecticOp2 (A : Vec3) {ψ : Vec3 → ℝ} {x : Vec3}
    (hψ : ContDiffAt ℝ 4 ψ x) :
    Δ (symplecticOp2 A ψ) x = symplecticOp2 A (Δ ψ) x := by
  have heq : symplecticOp2 A ψ =ᶠ[𝓝 x] fun y ↦ -spatialCurl (symplecticOp1 A ψ) y :=
    (hψ.eventually (by simp)).mono fun y hy ↦
      symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A (hy.of_le (by norm_num))
  have hlap_neg : Δ (fun y ↦ -spatialCurl (symplecticOp1 A ψ) y) x =
      -Δ (spatialCurl (symplecticOp1 A ψ)) x := by
    rw [← Pi.neg_def, congrFun laplacian_neg x, Pi.neg_apply]
  rw [(laplacian_congr_nhds heq).eq_of_nhds, hlap_neg,
    ← spatialCurl_laplacian_at (contDiffAt_symplecticOp1 A hψ (m := 3) (by norm_num)),
    spatialCurl_congr_nhds ((hψ.eventually (by simp)).mono fun y hy ↦
      laplacian_symplecticOp1 A (hy.of_le (by norm_num))),
    ← symplecticOp2_eq_neg_spatialCurl_symplecticOp1 A
      (contDiffAt_laplacian hψ (m := 2) (by norm_num))]

private lemma symplecticRep12_linear_proj {ν : ℝ} (A : Vec3) (φ ψ : ℝ → Vec3 → ℝ)
    {w : ℝ × Vec3 → Vec3} {t : ℝ} {x : Vec3}
    (hφ_at : ContDiffAt ℝ 4 (Function.uncurry φ) (t, x))
    (hψ_at : ContDiffAt ℝ 5 (Function.uncurry ψ) (t, x))
    (hw_eq : w =ᶠ[𝓝 (t, x)] fun p : ℝ × Vec3 ↦
      symplecticOp1 A (φ p.1) p.2 + symplecticOp2 A (ψ p.1) p.2) :
    ∑ i : Fin 3, symplecticDeriv A i
      (fun y ↦ (deriv (fun s ↦ w (s, y)) t - ν • Δ (fun z ↦ w (t, z)) y) i) x =
      ‖A‖ ^ 2 * Δ (fun y ↦ deriv (fun s ↦ φ s y) t - ν * Δ (φ t) y) x -
        directionalDerivTwice A (fun y ↦ deriv (fun s ↦ φ s y) t - ν * Δ (φ t) y) x := by
  let φ₁ : Vec3 → ℝ := fun y ↦ deriv (fun s ↦ φ s y) t - ν * Δ (φ t) y
  let ψ₁ : Vec3 → ℝ := fun y ↦ deriv (fun s ↦ ψ s y) t - ν * Δ (ψ t) y
  have hev_all : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 4 (Function.uncurry φ) (t, y) ∧
      ContDiffAt ℝ 5 (Function.uncurry ψ) (t, y) ∧
      (∀ᶠ p : ℝ × Vec3 in 𝓝 (t, y),
        w p = symplecticOp1 A (φ p.1) p.2 + symplecticOp2 A (ψ p.1) p.2) :=
    (continuousAt_const.prodMk continuousAt_id).eventually
      ((hφ_at.eventually (by simp)).and ((hψ_at.eventually (by simp)).and hw_eq.eventually_nhds))
  have hdt_w : (fun y ↦ deriv (fun s ↦ w (s, y)) t) =ᶠ[𝓝 x]
      fun y ↦ symplecticOp1 A (fun z ↦ deriv (fun s ↦ φ s z) t) y +
        symplecticOp2 A (fun z ↦ deriv (fun s ↦ ψ s z) t) y :=
    hev_all.mono fun y ⟨hφy, hψy, hwy⟩ ↦ by
      dsimp only
      have hwt : (fun s ↦ w (s, y)) =ᶠ[𝓝 t]
          fun s ↦ symplecticOp1 A (φ s) y + symplecticOp2 A (ψ s) y :=
        (continuousAt_id.prodMk continuousAt_const).eventually hwy
      have hd1 : DifferentiableAt ℝ (fun s ↦ symplecticOp1 A (φ s) y) t :=
        ((contDiffAt_symplecticOp1_prod A hφy (m := 1) (by norm_num)).comp t
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun s ↦ symplecticOp2 A (ψ s) y) t :=
        ((contDiffAt_symplecticOp2_prod A hψy (m := 1) (by norm_num)).comp t
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
      rw [hwt.deriv_eq, deriv_fun_add hd1 hd2,
        deriv_symplecticOp1_comm_prod A (hφy.of_le (by norm_num)),
        deriv_symplecticOp2_comm_prod A (hψy.of_le (by norm_num))]
  have hlap_w : Δ (fun z ↦ w (t, z)) =ᶠ[𝓝 x]
      fun y ↦ symplecticOp1 A (Δ (φ t)) y + symplecticOp2 A (Δ (ψ t)) y :=
    hev_all.mono fun y ⟨hφy, hψy, hwy⟩ ↦ by
      dsimp only
      have hφt : ContDiffAt ℝ 4 (φ t) y := contDiffAt_slice_of_prod hφy
      have hψt : ContDiffAt ℝ 5 (ψ t) y := contDiffAt_slice_of_prod hψy
      have hwz : (fun z ↦ w (t, z)) =ᶠ[𝓝 y]
          fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z :=
        (continuousAt_const.prodMk continuousAt_id).eventually hwy
      have hadd : Δ (fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z) y =
          Δ (symplecticOp1 A (φ t)) y + Δ (symplecticOp2 A (ψ t)) y :=
        (contDiffAt_symplecticOp1 A hφt (m := 2) (by norm_num)).laplacian_add
          (contDiffAt_symplecticOp2 A hψt (m := 2) (by norm_num))
      rw [(laplacian_congr_nhds hwz).eq_of_nhds, hadd,
        laplacian_symplecticOp1 A (hφt.of_le (by norm_num)),
        laplacian_symplecticOp2 A (hψt.of_le (by norm_num))]
  have hlin_eq : (fun y ↦ deriv (fun s ↦ w (s, y)) t - ν • Δ (fun z ↦ w (t, z)) y) =ᶠ[𝓝 x]
      fun y ↦ symplecticOp1 A φ₁ y + symplecticOp2 A ψ₁ y := by
    filter_upwards [hdt_w, hlap_w, hev_all] with y hy1 hy2 ⟨hφy, hψy, _⟩
    have hdφ : DifferentiableAt ℝ (fun z ↦ deriv (fun s ↦ φ s z) t) y :=
      (contDiffAt_slice_of_prod (contDiffAt_timeDeriv_prod hφy (m := 1)
        (by norm_num))).differentiableAt one_ne_zero
    have hΔφ : DifferentiableAt ℝ (fun z ↦ (-ν) * Δ (φ t) z) y :=
      ((contDiffAt_laplacian (contDiffAt_slice_of_prod hφy) (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).const_mul (-ν)
    have hdψ : ContDiffAt ℝ 2 (fun z ↦ deriv (fun s ↦ ψ s z) t) y :=
      contDiffAt_slice_of_prod (contDiffAt_timeDeriv_prod hψy (m := 2) (by norm_num))
    have hΔψ : ContDiffAt ℝ 2 (fun z ↦ (-ν) * Δ (ψ t) z) y :=
      (contDiffAt_const (c := -ν)).mul
        (contDiffAt_laplacian (contDiffAt_slice_of_prod hψy) (m := 2) (by norm_num))
    rw [hy1, hy2,
      show φ₁ = fun z ↦ deriv (fun s ↦ φ s z) t + (-ν) * Δ (φ t) z from funext fun _ ↦ by ring,
      show ψ₁ = fun z ↦ deriv (fun s ↦ ψ s z) t + (-ν) * Δ (ψ t) z from funext fun _ ↦ by ring,
      symplecticOp1_add_at A hdφ hΔφ, symplecticOp2_add_at A hdψ hΔψ,
      symplecticOp1_const_mul, symplecticOp2_const_mul]
    apply vec3_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_add, smul_eq_mul] <;> ring
  have hφ1_2 := (contDiffAt_slice_of_prod (contDiffAt_timeDeriv_prod hφ_at (m := 2)
    (by norm_num))).sub ((contDiffAt_const (c := ν)).mul (contDiffAt_laplacian
    (contDiffAt_slice_of_prod hφ_at) (m := 2) (by norm_num)))
  have hψ1_3 := (contDiffAt_slice_of_prod (contDiffAt_timeDeriv_prod hψ_at (m := 3)
    (by norm_num))).sub ((contDiffAt_const (c := ν)).mul (contDiffAt_laplacian
    (contDiffAt_slice_of_prod hψ_at) (m := 3) (by norm_num)))
  refine (Finset.sum_congr rfl fun i _ ↦ symplecticDeriv_congr_nhds A i
    (hlin_eq.mono fun y hy ↦ congrArg (fun v : Vec3 ↦ v i) hy)).trans
    (symplecticOp1_inner_symplecticRep12 A hφ1_2 hψ1_3)

private lemma symplecticRep12_div_curl_zero (A : Vec3) {lin conv grad : Vec3 → Vec3} {x : Vec3}
    {lhs : ℝ} (hproj : ∑ i : Fin 3, symplecticDeriv A i (fun y ↦ lin y i) x = lhs)
    (hlin : DifferentiableAt ℝ lin x) (hconv : DifferentiableAt ℝ conv x)
    (hgrad : DifferentiableAt ℝ grad x) (hsum : (fun y ↦ lin y + conv y + grad y) =ᶠ[𝓝 x] 0)
    (hcurl_grad : spatialCurl grad x = 0) :
    lhs + ∑ i : Fin 3, symplecticDeriv A i (fun y ↦ conv y i) x = 0 := by
  have hcurl0 : spatialCurl (fun y ↦ lin y + conv y + grad y) x = 0 := by
    rw [spatialCurl_congr_nhds hsum, spatialCurl_zero_at]
  rw [spatialCurl_add_at (hlin.fun_add hconv) hgrad, spatialCurl_add_at hlin hconv,
    hcurl_grad, add_zero] at hcurl0
  rw [← hproj, sum_symplecticDeriv_eq_inner_spatialCurl A hlin,
    sum_symplecticDeriv_eq_inner_spatialCurl A hconv, ← inner_add_right, hcurl0,
    inner_zero_right]

private lemma contDiffOn_symplecticRep12_prod {I : Set ℝ} {Ω : Set Vec3}
    (hI : IsOpen I) (hΩ : IsOpen Ω) (A : Vec3) {φ ψ : ℝ → Vec3 → ℝ}
    (hφ : ContDiffOn ℝ 4 (Function.uncurry φ) (I ×ˢ Ω))
    (hψ : ContDiffOn ℝ 5 (Function.uncurry ψ) (I ×ˢ Ω)) :
    ContDiffOn ℝ 3 (fun (t, x) ↦ symplecticOp1 A (φ t) x + symplecticOp2 A (ψ t) x)
      (I ×ˢ Ω) := fun p hp ↦
  ((contDiffAt_symplecticOp1_prod A (hφ.contDiffAt ((hI.prod hΩ).mem_nhds hp)) (m := 3)
    (by norm_num)).add (contDiffAt_symplecticOp2_prod A
    (hψ.contDiffAt ((hI.prod hΩ).mem_nhds hp)) (m := 3) (by norm_num))).contDiffWithinAt

private theorem symplecticRep12_navierStokes_phi_aux {ν : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    (hI : IsOpen I) (hΩ : IsOpen Ω) (A : Vec3) (φ ψ : ℝ → Vec3 → ℝ) (P : ℝ × Vec3 → ℝ)
    (hφ : ContDiffOn ℝ 4 (Function.uncurry φ) (I ×ˢ Ω))
    (hψ : ContDiffOn ℝ 5 (Function.uncurry ψ) (I ×ˢ Ω))
    (hns : IsClassicalNavierStokesOn ν 0 I Ω
      (fun (t, x) ↦ symplecticOp1 A (φ t) x + symplecticOp2 A (ψ t) x) P)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    let φ₁ : Vec3 → ℝ := fun y ↦ deriv (fun s ↦ φ s y) t - ν * Δ (φ t) y
    (‖A‖ ^ 2 * Δ φ₁ x - directionalDerivTwice A φ₁ x) +
      ∑ i : Fin 3, symplecticDeriv A i
        (fun y ↦ directionalConvection (fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z)
          (fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z) y i) x = 0 := by
  let uProd : ℝ × Vec3 → Vec3 := fun (t, x) ↦ symplecticOp1 A (φ t) x + symplecticOp2 A (ψ t) x
  have hp : (t, x) ∈ I ×ˢ Ω := Set.mk_mem_prod ht hx
  have hu_cd := contDiffOn_symplecticRep12_prod hI hΩ A hφ hψ
  have hu_at := hu_cd.contDiffAt ((hI.prod hΩ).mem_nhds hp)
  have hux_3 := contDiffAt_slice_of_prod hu_at
  have hP_at := pressure_contDiffAt_two_of_navierStokes hI hΩ hu_cd hns ht hx
  have hproj1 := symplecticRep12_linear_proj (ν := ν) A φ ψ (w := uProd)
    (hφ.contDiffAt ((hI.prod hΩ).mem_nhds hp)) (hψ.contDiffAt ((hI.prod hΩ).mem_nhds hp))
    (EventuallyEq.of_eq rfl)
  have hlin_1 := ((contDiffAt_slice_of_prod (contDiffAt_timeDeriv_prod hu_at (m := 1)
    (by norm_num))).sub ((contDiffAt_const (c := ν)).smul
      (contDiffAt_laplacian hux_3 (m := 1) (by norm_num)))).differentiableAt one_ne_zero
  have hconv_1 := differentiableAt_directionalConvection
    (hux_3.differentiableAt (by norm_num)) (hux_3.of_le (by norm_num))
  have hgp_1 := (contDiffAt_spatialGrad hP_at (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hmom_eq : (fun y ↦ (deriv (fun s ↦ uProd (s, y)) t - ν • Δ (fun z ↦ uProd (t, z)) y) +
      directionalConvection (fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z)
        (fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z) y +
      spatialGrad (fun z ↦ P (t, z)) y) =ᶠ[𝓝 x] 0 :=
    Filter.Eventually.mono (hΩ.mem_nhds hx) fun y hy ↦ by
      have hm := ((hns t ht).2.2.2 y hy).2
      simp only [spatialGrad_eq_gradient, Pi.zero_apply] at hm ⊢
      have hsub : (deriv (fun s ↦ uProd (s, y)) t - ν • Δ (fun z ↦ uProd (t, z)) y) +
          directionalConvection (fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z)
            (fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z) y +
          ∇ (fun z ↦ P (t, z)) y =
          deriv (fun s ↦ uProd (s, y)) t +
            directionalConvection (fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z)
              (fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z) y -
            ν • Δ (fun z ↦ uProd (t, z)) y + ∇ (fun z ↦ P (t, z)) y := by abel
      exact hsub.trans hm
  exact symplecticRep12_div_curl_zero A hproj1 hlin_1 hconv_1 hgp_1 hmom_eq
    (spatialCurl_spatialGrad hP_at)

/-- **Reduced $\varphi$-equation for $(1,2)$-symplectic Navier–Stokes flows**:
if $u(t, x) = \{A \times \nabla\}\varphi(t, x) + \{(A \times \nabla) \times \nabla\}\psi(t, x)$
and $(u, P)$ solves the unforced Navier–Stokes equations on open $I \times \Omega$, then
$\big(\|A\|^2 \Delta - (A \cdot \nabla)^2\big)(\partial_t \varphi - \nu \Delta \varphi)(t, x) +
(A \times \nabla) \cdot \big((u \cdot \nabla) u\big)(t, x) = 0$. -/
theorem symplecticRep12_navierStokes_phi {ν : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    (hI : IsOpen I) (hΩ : IsOpen Ω) (A : Vec3) (φ ψ : ℝ → Vec3 → ℝ) (P : ℝ × Vec3 → ℝ)
    (hφ : ContDiffOn ℝ 4 (Function.uncurry φ) (I ×ˢ Ω))
    (hψ : ContDiffOn ℝ 5 (Function.uncurry ψ) (I ×ˢ Ω))
    (hns : IsClassicalNavierStokesOn ν 0 I Ω
      (fun (t, x) ↦ symplecticOp1 A (φ t) x + symplecticOp2 A (ψ t) x) P)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    let φ₁ : Vec3 → ℝ := fun y ↦ deriv (fun s ↦ φ s y) t - ν * Δ (φ t) y
    (‖A‖ ^ 2 * Δ φ₁ x - directionalDerivTwice A φ₁ x) +
      ∑ i : Fin 3, symplecticDeriv A i
        (fun y ↦ directionalConvection (fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z)
          (fun z ↦ symplecticOp1 A (φ t) z + symplecticOp2 A (ψ t) z) y i) x = 0 :=
  symplecticRep12_navierStokes_phi_aux hI hΩ A φ ψ P hφ hψ hns ht hx

private theorem symplecticRep12_navierStokes_psi_aux {ν : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    (hI : IsOpen I) (hΩ : IsOpen Ω) (A : Vec3) (φ ψ : ℝ → Vec3 → ℝ) (P : ℝ × Vec3 → ℝ)
    (hφ : ContDiffOn ℝ 5 (Function.uncurry φ) (I ×ˢ Ω))
    (hψ : ContDiffOn ℝ 6 (Function.uncurry ψ) (I ×ˢ Ω))
    (hns : IsClassicalNavierStokesOn ν 0 I Ω
      (fun (t, x) ↦ symplecticOp1 A (φ t) x + symplecticOp2 A (ψ t) x) P)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    let u : ℝ → Vec3 → Vec3 := fun s y ↦ symplecticOp1 A (φ s) y + symplecticOp2 A (ψ s) y
    let vort : ℝ → Vec3 → Vec3 := fun s y ↦ spatialCurl (u s) y
    let ψ₁ : Vec3 → ℝ := fun y ↦ deriv (fun s ↦ ψ s y) t - ν * Δ (ψ t) y
    (‖A‖ ^ 2 * Δ (Δ ψ₁) x - directionalDerivTwice A (Δ ψ₁) x) +
      ∑ i : Fin 3, symplecticDeriv A i
        (fun y ↦ (directionalConvection (u t) (vort t) y -
          directionalConvection (vort t) (u t) y) i) x = 0 := by
  intro u vort ψ₁
  have hp : (t, x) ∈ I ×ˢ Ω := Set.mk_mem_prod ht hx
  have hu_cd := contDiffOn_symplecticRep12_prod hI hΩ A (hφ.of_le (by norm_num))
    (hψ.of_le (by norm_num))
  have hφ_at := hφ.contDiffAt ((hI.prod hΩ).mem_nhds hp)
  have hψ_at := hψ.contDiffAt ((hI.prod hΩ).mem_nhds hp)
  let φ' : ℝ → Vec3 → ℝ := fun s y ↦ Δ (ψ s) y
  let ψ' : ℝ → Vec3 → ℝ := fun s y ↦ -φ s y
  have hω_eq : (fun p : ℝ × Vec3 ↦ vort p.1 p.2) =ᶠ[𝓝 (t, x)]
      fun p : ℝ × Vec3 ↦ symplecticOp1 A (φ' p.1) p.2 + symplecticOp2 A (ψ' p.1) p.2 :=
    ((hφ_at.eventually (by simp)).and (hψ_at.eventually (by simp))).mono fun p ⟨hφp, hψp⟩ ↦ by
      have h1 : spatialCurl (u p.1) p.2 =
          -symplecticOp2 A (φ p.1) p.2 + symplecticOp1 A (Δ (ψ p.1)) p.2 :=
        spatialCurl_symplecticRep12 A ((contDiffAt_slice_of_prod hφp).of_le (by norm_num))
          ((contDiffAt_slice_of_prod hψp).of_le (by norm_num))
      have hneg : symplecticOp2 A (fun z ↦ -φ p.1 z) p.2 = -symplecticOp2 A (φ p.1) p.2 := by
        rw [show (fun z ↦ -φ p.1 z) = fun z ↦ (-1 : ℝ) * φ p.1 z from funext fun _ ↦ by ring,
          symplecticOp2_const_mul, neg_one_smul]
      dsimp only [vort, φ', ψ']; rw [h1, hneg, add_comm]
  have hφ'_at : ContDiffAt ℝ 4 (Function.uncurry φ') (t, x) := by
    have hfn : Function.uncurry φ' =ᶠ[𝓝 (t, x)]
        fun p : ℝ × Vec3 ↦ ∑ j : Fin 3, partialDeriv j (partialDeriv j (fun y ↦ ψ p.1 y)) p.2 :=
      (hψ_at.eventually (by simp)).mono fun p hp ↦ laplacian_eq_sum_partialDeriv_of_contDiffAt
        ((contDiffAt_slice_of_prod hp).of_le (by norm_num))
    exact (ContDiffAt.sum fun j _ ↦
      contDiffAt_partialDeriv_prod (contDiffAt_partialDeriv_prod hψ_at (m := 5) (by norm_num) j)
        le_rfl j).congr_of_eventuallyEq hfn
  have hproj_ω := symplecticRep12_linear_proj (ν := ν) A φ' ψ' hφ'_at hφ_at.neg hω_eq
  have hφ'1_eq : (fun y ↦ deriv (fun s ↦ φ' s y) t - ν * Δ (φ' t) y) =ᶠ[𝓝 x] Δ ψ₁ :=
    ((continuousAt_const.prodMk continuousAt_id).eventually (hψ_at.eventually (by simp))).mono
      fun y hψy ↦ by
        have hψy' : ContDiffAt ℝ 6 (Function.uncurry ψ) (t, y) := hψy
        have hψt := contDiffAt_slice_of_prod hψy'
        have hdt : ContDiffAt ℝ 2 (fun z ↦ deriv (fun s ↦ ψ s z) t) y :=
          contDiffAt_slice_of_prod (contDiffAt_timeDeriv_prod hψy' (m := 2) (by norm_num))
        have hΔ2 : ContDiffAt ℝ 2 (Δ (ψ t)) y := contDiffAt_laplacian hψt (m := 2) (by norm_num)
        have hlap : ContDiffAt ℝ 2 (fun z ↦ (-ν) * Δ (ψ t) z) y :=
          (contDiffAt_const (c := -ν)).mul hΔ2
        have hlap_smul : Δ (fun z ↦ (-ν) * Δ (ψ t) z) y = (-ν) * Δ (Δ (ψ t)) y := by
          rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hlap,
            laplacian_eq_sum_partialDeriv_of_contDiffAt hΔ2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [partialDeriv_congr_nhds j (EventuallyEq.of_eq (funext fun z ↦
              partialDeriv_const_mul_uncond j (-ν) _ z)), partialDeriv_const_mul_uncond]
        have hcomm_dt : deriv (fun s ↦ Δ (ψ s) y) t = Δ (fun z ↦ deriv (fun s ↦ ψ s z) t) y :=
          deriv_laplacian_comm_prod (g := fun p : ℝ × Vec3 ↦ ψ p.1 p.2)
            (hψy'.of_le (by norm_num))
        have hadd : Δ (fun z ↦ deriv (fun s ↦ ψ s z) t + (-ν) * Δ (ψ t) z) y =
            Δ (fun z ↦ deriv (fun s ↦ ψ s z) t) y + Δ (fun z ↦ (-ν) * Δ (ψ t) z) y :=
          hdt.laplacian_add hlap
        change deriv (fun s ↦ Δ (ψ s) y) t - ν * Δ (Δ (ψ t)) y = Δ ψ₁ y
        rw [hcomm_dt,
          show ψ₁ = fun z ↦ deriv (fun s ↦ ψ s z) t + (-ν) * Δ (ψ t) z from funext fun _ ↦ by ring,
          hadd, hlap_smul]; ring
  rw [(laplacian_congr_nhds hφ'1_eq).eq_of_nhds,
    show directionalDerivTwice A (fun y ↦ deriv (fun s ↦ φ' s y) t - ν * Δ (φ' t) y) x =
        directionalDerivTwice A (Δ ψ₁) x from by
      simp only [directionalDerivTwice_def]
      rw [spatialGrad_congr_nhds ((hφ'1_eq.eventuallyEq_nhds).mono fun y hy ↦
        congrArg (⟪A, ·⟫_ℝ) (spatialGrad_congr_nhds hy))]] at hproj_ω
  have hω_at : ContDiffAt ℝ 3 (fun p : ℝ × Vec3 ↦ vort p.1 p.2) (t, x) :=
    ((contDiffAt_symplecticOp1_prod A hφ'_at (m := 3) (by norm_num)).add
      (contDiffAt_symplecticOp2_prod A hφ_at.neg (m := 3) (by norm_num))).congr_of_eventuallyEq
      hω_eq
  have hlin_ω := ((contDiffAt_slice_of_prod (contDiffAt_timeDeriv_prod hω_at (m := 1)
    (by norm_num))).sub ((contDiffAt_const (c := ν)).smul
      (contDiffAt_laplacian (contDiffAt_slice_of_prod hω_at) (m := 1)
        (by norm_num)))).differentiableAt one_ne_zero
  have hut := contDiffAt_slice_of_prod (hu_cd.contDiffAt ((hI.prod hΩ).mem_nhds hp))
  have hωt := contDiffAt_slice_of_prod hω_at
  have hconv_ω := (differentiableAt_directionalConvection
    (hut.differentiableAt (by norm_num)) (hωt.of_le (by norm_num))).sub
    (differentiableAt_directionalConvection (hωt.differentiableAt (by norm_num))
      (hut.of_le (by norm_num)))
  have hvort_ev : (fun y ↦ (deriv (fun s ↦ vort s y) t - ν • Δ (vort t) y) +
      (directionalConvection (u t) (vort t) y - directionalConvection (vort t) (u t) y) +
      (0 : Vec3)) =ᶠ[𝓝 x] 0 :=
    Filter.Eventually.mono (hΩ.mem_nhds hx) fun y hy ↦ by
      have hv := spatialCurl_navierStokes hI hΩ hu_cd hns ht hy
      simp only [Pi.zero_apply] at hv ⊢
      exact (show (deriv (fun s ↦ vort s y) t - ν • Δ (vort t) y) +
        (directionalConvection (u t) (vort t) y - directionalConvection (vort t) (u t) y) + 0 =
        deriv (fun s ↦ vort s y) t - ν • Δ (vort t) y +
          directionalConvection (u t) (vort t) y -
          directionalConvection (vort t) (u t) y from by abel).trans hv
  exact symplecticRep12_div_curl_zero A hproj_ω hlin_ω hconv_ω (differentiableAt_const 0) hvort_ev
    (spatialCurl_zero_at x)

/-- **Reduced $\psi$-equation for $(1,2)$-symplectic Navier–Stokes flows**:
if $u(t, x) = \{A \times \nabla\}\varphi(t, x) + \{(A \times \nabla) \times \nabla\}\psi(t, x)$
with vorticity $\mathrm{curl}\, u(t, \cdot)$, and $(u, P)$ solves the unforced Navier–Stokes
equations on open $I \times \Omega$, then
$\big(\|A\|^2 \Delta - (A \cdot \nabla)^2\big)\Delta(\partial_t \psi - \nu \Delta \psi)(t, x) +
(A \times \nabla) \cdot \big((u \cdot \nabla)(\nabla \times u) -
((\nabla \times u) \cdot \nabla) u\big)(t, x) = 0$. -/
theorem symplecticRep12_navierStokes_psi {ν : ℝ} {I : Set ℝ} {Ω : Set Vec3}
    (hI : IsOpen I) (hΩ : IsOpen Ω) (A : Vec3) (φ ψ : ℝ → Vec3 → ℝ) (P : ℝ × Vec3 → ℝ)
    (hφ : ContDiffOn ℝ 5 (Function.uncurry φ) (I ×ˢ Ω))
    (hψ : ContDiffOn ℝ 6 (Function.uncurry ψ) (I ×ˢ Ω))
    (hns : IsClassicalNavierStokesOn ν 0 I Ω
      (fun (t, x) ↦ symplecticOp1 A (φ t) x + symplecticOp2 A (ψ t) x) P)
    {t : ℝ} (ht : t ∈ I) {x : Vec3} (hx : x ∈ Ω) :
    let u : ℝ → Vec3 → Vec3 := fun s y ↦ symplecticOp1 A (φ s) y + symplecticOp2 A (ψ s) y
    let vort : ℝ → Vec3 → Vec3 := fun s y ↦ spatialCurl (u s) y
    let ψ₁ : Vec3 → ℝ := fun y ↦ deriv (fun s ↦ ψ s y) t - ν * Δ (ψ t) y
    (‖A‖ ^ 2 * Δ (Δ ψ₁) x - directionalDerivTwice A (Δ ψ₁) x) +
      ∑ i : Fin 3, symplecticDeriv A i
        (fun y ↦ (directionalConvection (u t) (vort t) y -
          directionalConvection (vort t) (u t) y) i) x = 0 :=
  symplecticRep12_navierStokes_psi_aux hI hΩ A φ ψ P hφ hψ hns ht hx

end SymplecticOperators

end Papers.arxiv_2311_18308

end

