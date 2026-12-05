module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Giorgi, Federico Zullo, "Nonlinear
   and nonlocal models of heat conduction in continuum thermodynamics", arXiv:2312.09892 (v1),
   https://arxiv.org/abs/2312.09892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2312_09892.BalanceLaws

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basis
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Basic Local Constitutive Models of Heat Conduction and Viscoelasticity

Formalization of Section 3.1 of Claudio Giorgi and Federico Zullo's *Nonlinear and nonlocal models
of heat conduction in continuum thermodynamics* (`arXiv:2312.09892v1`), together with reusable
matrix/vector Fréchet gradient API for quadratic and power-norm free-energy potentials, verified
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_09892.gradMat3`, `Papers.arxiv_2312_09892.IsSymmFourthOrder`,
  `Papers.arxiv_2312_09892.IsPosSemidefFourthOrder`: Fréchet tensor gradient on `Mat3` with
  respect to the Frobenius inner product and major-symmetric / positive-semidefinite fourth-order
  tensors.
* `Papers.arxiv_2312_09892.basic_local_clausius_duhem_substitution`,
  `Papers.arxiv_2312_09892.basic_local_coleman_noll_iff`,
  `Papers.arxiv_2312_09892.basic_local_psi_independent`: Section 3.1 chain-rule substitution and
  Coleman--Noll characterization on $\Xi_{\mathrm{R}} = (\theta, \mathbf{E}, \nabla_{\mathrm{R}}
  \theta, \dot{\mathbf{E}})$.
* `Papers.arxiv_2312_09892.basic_local_hyperelastic_iff`,
  `Papers.arxiv_2312_09892.basic_local_decoupled_split`,
  `Papers.arxiv_2312_09892.kelvin_voigt_thermodynamic_consistency`,
  `Papers.arxiv_2312_09892.fourier_law_thermodynamic_consistency`,
  `Papers.arxiv_2312_09892.nonlinear_viscoelastic_representation`,
  `Papers.arxiv_2312_09892.nonlinear_thermal_representation`: hyperelastic specialization,
  mechanical/thermal split (`\eqref{eq:TqR}`), Kelvin--Voigt viscoelasticity
  (`\eqref{eq:sigma_F0}`), Fourier heat conduction (`\eqref{eq:sigma_F}`), and
  Representation-Lemma constitutive laws.
* `Papers.arxiv_2312_09892.gradScalar3_quadratic_symm`,
  `Papers.arxiv_2312_09892.gradScalar3_comp_norm_pow`: gradients of symmetric quadratic forms and
  isotropic power-norm potentials on `Vec3`.

## Source correspondence

* `main.tex` (`arXiv:2312.09892v1`):
  * Section 3.1 (`main.tex:540-599`): `\eqref{eq:TqR}`, `\eqref{eq:sigma_F0}`, `\eqref{eq:sigma_F}`.
-/

public section

namespace Papers.arxiv_2312_09892

open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Tensor Gradient, Fourth-Order Tensors, and Shared Calculus Helpers -/

/-- Tensor gradient $(\partial_{\mathbf{A}} f(\mathbf{A}))_{ij} =
\mathrm{D}f(\mathbf{A})[\mathbf{e}_i \otimes \mathbf{e}_j]$ representing the Fréchet derivative of
a scalar function $f : \mathrm{Mat3} \to \mathbb{R}$ with respect to the Frobenius inner product. -/
noncomputable def gradMat3 (f : Mat3 → ℝ) (A : Mat3) : Mat3 :=
  Matrix.of fun i j ↦ fderiv ℝ f A (Matrix.single i j 1)

lemma gradMat3_def (f : Mat3 → ℝ) (A : Mat3) :
    gradMat3 f A = Matrix.of fun i j ↦ fderiv ℝ f A (Matrix.single i j 1) := by rfl

@[simp, grind =]
lemma gradMat3_apply (f : Mat3 → ℝ) (A : Mat3) (i j : Fin 3) :
    gradMat3 f A i j = fderiv ℝ f A (Matrix.single i j 1) := by rfl

/-- Riesz representation of the Fréchet derivative on `Mat3` via `gradMat3` and `frobeniusInner`. -/
lemma frobeniusInner_gradMat3_left (f : Mat3 → ℝ) (A B : Mat3) :
    frobeniusInner (gradMat3 f A) B = fderiv ℝ f A B := by
  have hB : B = ∑ i : Fin 3, ∑ j : Fin 3, B i j • Matrix.single i j (1 : ℝ) := by
    ext k l; fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_three]
  conv_rhs => rw [hB]
  rw [map_sum, frobeniusInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, gradMat3_apply, mul_comm]

/-- Vanishing of `gradMat3 f A` is equivalent to vanishing of `fderiv ℝ f A`. -/
lemma gradMat3_eq_zero_iff_fderiv_eq_zero (f : Mat3 → ℝ) (A : Mat3) :
    gradMat3 f A = 0 ↔ fderiv ℝ f A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext i j; simp [h]⟩
  ext B; rw [← frobeniusInner_gradMat3_left, h, frobeniusInner_zero_left, zero_apply]

/-- Vanishing of `gradScalar3 f x` is equivalent to vanishing of `fderiv ℝ f x`. -/
lemma gradScalar3_eq_zero_iff_fderiv_eq_zero (f : Vec3 → ℝ) (x : Vec3) :
    gradScalar3 f x = 0 ↔ fderiv ℝ f x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext v; rw [← inner_gradScalar3_left, h, inner_zero_left, zero_apply]
  · ext j; rw [gradScalar3_apply, partialScalar3_def, h, zero_apply, PiLp.zero_apply]

/-- Major symmetry $\mathsf{C}\mathbf{A} \cdot \mathbf{B} = \mathbf{A} \cdot \mathsf{C}\mathbf{B}$
of a fourth-order tensor $\mathsf{C}$ on `Mat3` with respect to the Frobenius inner product. -/
def IsSymmFourthOrder (C : Mat3 →ₗ[ℝ] Mat3) : Prop :=
  ∀ A B : Mat3, frobeniusInner (C A) B = frobeniusInner A (C B)

lemma isSymmFourthOrder_def (C : Mat3 →ₗ[ℝ] Mat3) :
    IsSymmFourthOrder C = ∀ A B : Mat3, frobeniusInner (C A) B = frobeniusInner A (C B) := by rfl

@[simp, grind =]
lemma isSymmFourthOrder_iff {C : Mat3 →ₗ[ℝ] Mat3} :
    IsSymmFourthOrder C ↔ ∀ A B : Mat3, frobeniusInner (C A) B = frobeniusInner A (C B) :=
  Iff.rfl

/-- Positive semidefiniteness $\mathbf{A} \cdot \mathsf{K}\mathbf{A} \ge 0$ of a fourth-order
tensor $\mathsf{K}$ on `Mat3` with respect to the Frobenius inner product. -/
def IsPosSemidefFourthOrder (K : Mat3 →ₗ[ℝ] Mat3) : Prop :=
  ∀ A : Mat3, 0 ≤ frobeniusInner A (K A)

lemma isPosSemidefFourthOrder_def (K : Mat3 →ₗ[ℝ] Mat3) :
    IsPosSemidefFourthOrder K = ∀ A : Mat3, 0 ≤ frobeniusInner A (K A) := by rfl

@[simp, grind =]
lemma isPosSemidefFourthOrder_iff {K : Mat3 →ₗ[ℝ] Mat3} :
    IsPosSemidefFourthOrder K ↔ ∀ A : Mat3, 0 ≤ frobeniusInner A (K A) :=
  Iff.rfl

/-- Product-space chain rule decomposing $\frac{d}{dt} F(a(t), b(t))$ into the partial
Fréchet derivative along the first factor and the remaining partial time derivative. -/
lemma deriv_comp_prod2 {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : E₁ → E₂ → ℝ} {a : ℝ → E₁} {b : ℝ → E₂} {t : ℝ}
    (hF : DifferentiableAt ℝ (fun p : E₁ × E₂ ↦ F p.1 p.2) (a t, b t))
    (ha : DifferentiableAt ℝ a t) (hb : DifferentiableAt ℝ b t) :
    DifferentiableAt ℝ (fun x₂ ↦ F (a t) x₂) (b t) ∧
      deriv (fun s ↦ F (a s) (b s)) t =
        fderiv ℝ (fun x₁ ↦ F x₁ (b t)) (a t) (deriv a t) +
          deriv (fun s ↦ F (a t) (b s)) t := by
  let G : E₁ × E₂ → ℝ := fun p ↦ F p.1 p.2
  have h1 : HasFDerivAt (G ∘ fun x₁ : E₁ ↦ (x₁, b t))
      ((fderiv ℝ G (a t, b t)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) (a t) :=
    HasFDerivAt.comp (a t) hF.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) (a t) (b t))
  have h2 : HasFDerivAt (G ∘ fun x₂ : E₂ ↦ (a t, x₂))
      ((fderiv ℝ G (a t, b t)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) (b t) :=
    HasFDerivAt.comp (b t) hF.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) (a t) (b t))
  have hcomp : HasDerivAt (G ∘ fun s ↦ (a s, b s))
      (fderiv ℝ G (a t, b t) (deriv a t, deriv b t)) t :=
    HasFDerivAt.comp_hasDerivAt t hF.hasFDerivAt (ha.hasDerivAt.prodMk hb.hasDerivAt)
  have hb_comp : HasDerivAt ((G ∘ fun x₂ : E₂ ↦ (a t, x₂)) ∘ b)
      (((fderiv ℝ G (a t, b t)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) (deriv b t)) t :=
    HasFDerivAt.comp_hasDerivAt t h2 hb.hasDerivAt
  refine ⟨h2.differentiableAt, ?_⟩
  change deriv (G ∘ fun s ↦ (a s, b s)) t =
    fderiv ℝ (G ∘ fun x₁ : E₁ ↦ (x₁, b t)) (a t) (deriv a t) +
      deriv ((G ∘ fun x₂ : E₂ ↦ (a t, x₂)) ∘ b) t
  rw [hcomp.deriv, h1.fderiv, hb_comp.deriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    ← map_add]
  have hpair : (deriv a t, deriv b t) = (deriv a t, (0 : E₂)) + ((0 : E₁), deriv b t) := by
    ext <;> simp
  rw [hpair]

/-- Evaluation of the Fréchet derivative of a scalar function $f : \mathbb{R} \to \mathbb{R}$ as
`deriv f x * v`. -/
lemma fderiv_real_scalar_apply (f : ℝ → ℝ) (x v : ℝ) :
    fderiv ℝ f x v = deriv f x * v := by
  have hv : v = v • (1 : ℝ) := by simp
  conv_lhs => rw [hv]
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← deriv, mul_comm]

/-- Time derivative of the spatial gradient $\nabla_{\mathrm{R}} \theta$ at a $C^2$ point equals
$\nabla_{\mathrm{R}} \dot{\theta}$. -/
lemma deriv_gradScalar3_comm {θ : Vec3 → ℝ → ℝ} {X : Vec3} {t : ℝ}
    (hθ : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ θ p.1 p.2) (X, t)) :
    HasDerivAt (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X)
      (gradScalar3 (fun Y ↦ deriv (fun s ↦ θ Y s) t) X) t := by
  let g : ℝ → Fin 3 → ℝ := fun s K ↦ partialScalar3 K (fun Y ↦ θ Y s) X
  let g' : Fin 3 → ℝ := fun K ↦ partialScalar3 K (fun Y ↦ deriv (fun s ↦ θ Y s) t) X
  have hcoord : ∀ K : Fin 3, HasDerivAt (fun s ↦ g s K) (g' K) t := by
    intro K
    let G : Vec3 × ℝ → ℝ := fun p ↦ θ p.1 p.2
    let eK : Vec3 × ℝ := (EuclideanSpace.single K 1, 0)
    have hopen : ∀ᶠ p in nhds (X, t), DifferentiableAt ℝ G p :=
      (hθ.eventually (by simp)).mp
        (Filter.Eventually.of_forall fun p hp ↦ hp.differentiableAt (by simp))
    have ht : ∀ᶠ s in nhds t, DifferentiableAt ℝ G (X, s) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hopen
    have hev : (fun s ↦ g s K) =ᶠ[nhds t] fun s ↦ fderiv ℝ G (X, s) eK := by
      filter_upwards [ht] with s hs
      have h1 : HasFDerivAt (G ∘ fun Y : Vec3 ↦ (Y, s))
          ((fderiv ℝ G (X, s)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)) X :=
        HasFDerivAt.comp X hs.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) X s)
      dsimp only [g]; rw [partialScalar3_def]
      change fderiv ℝ (G ∘ fun Y : Vec3 ↦ (Y, s)) X (EuclideanSpace.single K 1) = _
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have hd : HasDerivAt (fun s ↦ fderiv ℝ G (X, s) eK)
        (fderiv ℝ (fderiv ℝ G) (X, t) (0, 1) eK) t :=
      (hθ.hasFDerivAt_fderiv_apply le_rfl eK).comp_hasDerivAt t
        ((hasDerivAt_const t X).prodMk (hasDerivAt_id t))
    have hd' : HasDerivAt (fun s ↦ g s K) (deriv (fun s ↦ g s K) t) t :=
      (hd.congr_of_eventuallyEq hev).differentiableAt.hasDerivAt
    rwa [← partialScalar3_deriv_comm hθ K] at hd'
  let ev := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap
  convert ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hcoord) using 1
  · ext s K; simp [ev, g]
  · ext K; simp [ev, g']

/-- Linear Coleman--Noll elimination lemma: an affine relation linear in $(\dot{\theta},
\ddot{\mathbf{E}}, \nabla_{\mathrm{R}} \dot{\theta})$ holds universally if and only if every
rate coefficient vanishes and the residual equation holds. -/
lemma linear_rates_zero_iff
    {ρR c_θ const_lhs rhs : ℝ} {u_g : Vec3} {M_E : Mat3} (hρR : 0 < ρR) :
    (∀ (θ_dot : ℝ) (Eddot : Mat3) (g_dot : Vec3),
      ρR * c_θ * θ_dot + const_lhs + ρR * ⟪u_g, g_dot⟫_ℝ +
        ρR * frobeniusInner M_E Eddot = rhs) ↔
      u_g = 0 ∧ M_E = 0 ∧ c_θ = 0 ∧ const_lhs = rhs := by
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  constructor
  · intro hall
    have h0 : const_lhs = rhs := by
      have h := hall 0 0 0
      simpa using h
    have hhom : ∀ (θ_dot : ℝ) (Eddot : Mat3) (g_dot : Vec3),
        ρR * c_θ * θ_dot + ρR * ⟪u_g, g_dot⟫_ℝ + ρR * frobeniusInner M_E Eddot = 0 := by
      intro θ_dot Eddot g_dot
      linarith [hall θ_dot Eddot g_dot, h0]
    have hc : c_θ = 0 := by
      have h1 := hhom 1 0 0
      simp only [inner_zero_right, mul_zero, add_zero, frobeniusInner_zero_right, mul_one] at h1
      exact (mul_eq_zero.mp h1).resolve_left hρne
    have hug : u_g = 0 := by
      have h2 := hhom 0 0 u_g
      simp only [mul_zero, zero_add, frobeniusInner_zero_right, add_zero] at h2
      exact inner_self_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hρne)
    have hME : M_E = 0 := by
      have h3 := hhom 0 M_E 0
      simp only [mul_zero, inner_zero_right, add_zero, zero_add] at h3
      exact frobeniusInner_self_eq_zero_iff.mp ((mul_eq_zero.mp h3).resolve_left hρne)
    exact ⟨hug, hME, hc, h0⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩ θ_dot Eddot g_dot
    simp

/-! ### Section 3.1: Basic Local Models (`main.tex:540-599`) -/

/-- Chain-rule substitution of a differentiable free energy $\psi(\theta, \mathbf{E},
\nabla_{\mathrm{R}} \theta, \dot{\mathbf{E}})$ along a smooth thermomechanical process into the
local material Clausius--Duhem equation. -/
theorem basic_local_clausius_duhem_substitution
    {ψ : ℝ → Mat3 → Vec3 → Mat3 → ℝ}
    {θ : Vec3 → ℝ → ℝ} {E Edot : ℝ → Mat3}
    {ρR η σ : ℝ} {TRR : Mat3} {qR : Vec3} {X : Vec3} {t : ℝ}
    (hθ_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ θ p.1 p.2) (X, t))
    (hE_deriv : HasDerivAt E (Edot t) t)
    (hEdot_diff : DifferentiableAt ℝ Edot t)
    (hψ_diff : DifferentiableAt ℝ
      (fun p : ℝ × Mat3 × Vec3 × Mat3 ↦ ψ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (θ X t, E t, gradScalar3 (fun Y ↦ θ Y t) X, Edot t))
    (hCD : -ρR * (deriv (fun s ↦ ψ (θ X s) (E s) (gradScalar3 (fun Y ↦ θ Y s) X) (Edot s)) t +
        η * deriv (fun s ↦ θ X s) t) +
      frobeniusInner TRR (Edot t) -
      (θ X t)⁻¹ * ⟪qR, gradScalar3 (fun Y ↦ θ Y t) X⟫_ℝ = ρR * θ X t * σ) :
    let θ₀ := θ X t
    let E₀ := E t
    let g₀ := gradScalar3 (fun Y ↦ θ Y t) X
    let Edot₀ := Edot t
    let θ_dot := deriv (fun s ↦ θ X s) t
    let g_dot := gradScalar3 (fun Y ↦ deriv (fun s ↦ θ Y s) t) X
    let Eddot := deriv Edot t
    ρR * (deriv (fun τ ↦ ψ τ E₀ g₀ Edot₀) θ₀ + η) * θ_dot +
      frobeniusInner (ρR • gradMat3 (fun E' ↦ ψ θ₀ E' g₀ Edot₀) E₀ - TRR) Edot₀ +
      ρR * ⟪gradScalar3 (fun g' ↦ ψ θ₀ E₀ g' Edot₀) g₀, g_dot⟫_ℝ +
      ρR * frobeniusInner (gradMat3 (fun Edot' ↦ ψ θ₀ E₀ g₀ Edot') Edot₀) Eddot +
      θ₀⁻¹ * ⟪qR, g₀⟫_ℝ = -ρR * θ₀ * σ := by
  intro θ₀ E₀ g₀ Edot₀ θ_dot g_dot Eddot
  have hθ_t : DifferentiableAt ℝ (fun s ↦ θ X s) t :=
    ((hθ_C2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t X).prodMk (hasDerivAt_id t))).differentiableAt
  have hg_deriv : HasDerivAt (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) g_dot t :=
    deriv_gradScalar3_comm hθ_C2
  have hg_diff : DifferentiableAt ℝ (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) t :=
    hg_deriv.differentiableAt
  have hE_diff : DifferentiableAt ℝ E t := hE_deriv.differentiableAt
  rcases deriv_comp_prod2 (F := fun τ (p : Mat3 × Vec3 × Mat3) ↦ ψ τ p.1 p.2.1 p.2.2)
    hψ_diff hθ_t (hE_diff.prodMk (hg_diff.prodMk hEdot_diff)) with ⟨hr1, hd1⟩
  rcases deriv_comp_prod2 (F := fun E' (p : Vec3 × Mat3) ↦ ψ θ₀ E' p.1 p.2)
    hr1 hE_diff (hg_diff.prodMk hEdot_diff) with ⟨hr2, hd2⟩
  rcases deriv_comp_prod2 (F := fun g' Ed' ↦ ψ θ₀ E₀ g' Ed')
    hr2 hg_diff hEdot_diff with ⟨hr3, hd3⟩
  have hd4 : deriv (fun s ↦ ψ θ₀ E₀ g₀ (Edot s)) t =
      fderiv ℝ (fun Ed' ↦ ψ θ₀ E₀ g₀ Ed') Edot₀ Eddot :=
    (HasFDerivAt.comp_hasDerivAt t hr3.hasFDerivAt hEdot_diff.hasDerivAt).deriv
  have hd_total :
      deriv (fun s ↦ ψ (θ X s) (E s) (gradScalar3 (fun Y ↦ θ Y s) X) (Edot s)) t =
        deriv (fun τ ↦ ψ τ E₀ g₀ Edot₀) θ₀ * θ_dot +
          frobeniusInner (gradMat3 (fun E' ↦ ψ θ₀ E' g₀ Edot₀) E₀) Edot₀ +
          ⟪gradScalar3 (fun g' ↦ ψ θ₀ E₀ g' Edot₀) g₀, g_dot⟫_ℝ +
          frobeniusInner (gradMat3 (fun Edot' ↦ ψ θ₀ E₀ g₀ Edot') Edot₀) Eddot := by
    dsimp only [θ₀, E₀, g₀, Edot₀, θ_dot, Eddot] at hd1 hd2 hd3 hd4 ⊢
    rw [hd1, hd2, hd3, hd4, fderiv_real_scalar_apply, hE_deriv.deriv, hg_deriv.deriv]
    simp only [frobeniusInner_gradMat3_left, inner_gradScalar3_left, add_assoc]
    rfl
  rw [hd_total] at hCD
  rw [frobeniusInner_sub_left, frobeniusInner_smul_left]
  dsimp only [θ₀, θ_dot] at hCD ⊢
  linarith [hCD]

/-- Coleman--Noll characterization for basic local models on
$\Xi_{\mathrm{R}} = (\theta, \mathbf{E}, \nabla_{\mathrm{R}} \theta, \dot{\mathbf{E}})$:
linearity and arbitrariness of $(\dot{\theta}, \ddot{\mathbf{E}}, \nabla_{\mathrm{R}} \dot{\theta})$
hold if and only if $\partial_{\nabla_{\mathrm{R}}\theta} \psi = \mathbf{0}$,
$\partial_{\dot{\mathbf{E}}} \psi = \mathbf{0}$, $\eta = -\partial_\theta \psi$, and the reduced
dissipation equation holds. -/
theorem basic_local_coleman_noll_iff
    {ψ : ℝ → Mat3 → Vec3 → Mat3 → ℝ}
    {ρR θ η σ : ℝ} {E Edot TRR : Mat3} {g qR : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hσ : 0 ≤ σ) :
    (∀ (θ_dot : ℝ) (Eddot : Mat3) (g_dot : Vec3),
      ρR * (deriv (fun τ ↦ ψ τ E g Edot) θ + η) * θ_dot +
        frobeniusInner (ρR • gradMat3 (fun E' ↦ ψ θ E' g Edot) E - TRR) Edot +
        ρR * ⟪gradScalar3 (fun g' ↦ ψ θ E g' Edot) g, g_dot⟫_ℝ +
        ρR * frobeniusInner (gradMat3 (fun Edot' ↦ ψ θ E g Edot') Edot) Eddot +
        θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σ) ↔
      gradScalar3 (fun g' ↦ ψ θ E g' Edot) g = 0 ∧
        gradMat3 (fun Edot' ↦ ψ θ E g Edot') Edot = 0 ∧
        η = -deriv (fun τ ↦ ψ τ E g Edot) θ ∧
        frobeniusInner (ρR • gradMat3 (fun E' ↦ ψ θ E' g Edot) E - TRR) Edot +
          θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σ ∧
        -ρR * θ * σ ≤ 0 := by
  have hneg : -ρR * θ * σ ≤ 0 := by
    have hpos : 0 ≤ ρR * θ * σ := mul_nonneg (mul_nonneg (le_of_lt hρR) (le_of_lt hθ)) hσ
    linarith
  have hlin := linear_rates_zero_iff (ρR := ρR)
    (c_θ := deriv (fun τ ↦ ψ τ E g Edot) θ + η)
    (const_lhs := frobeniusInner (ρR • gradMat3 (fun E' ↦ ψ θ E' g Edot) E - TRR) Edot +
      θ⁻¹ * ⟪qR, g⟫_ℝ)
    (rhs := -ρR * θ * σ)
    (u_g := gradScalar3 (fun g' ↦ ψ θ E g' Edot) g)
    (M_E := gradMat3 (fun Edot' ↦ ψ θ E g Edot') Edot) hρR
  constructor
  · intro hall
    have hall' : ∀ (θ_dot : ℝ) (Eddot : Mat3) (g_dot : Vec3),
        ρR * (deriv (fun τ ↦ ψ τ E g Edot) θ + η) * θ_dot +
          (frobeniusInner (ρR • gradMat3 (fun E' ↦ ψ θ E' g Edot) E - TRR) Edot +
            θ⁻¹ * ⟪qR, g⟫_ℝ) +
          ρR * ⟪gradScalar3 (fun g' ↦ ψ θ E g' Edot) g, g_dot⟫_ℝ +
          ρR * frobeniusInner (gradMat3 (fun Edot' ↦ ψ θ E g Edot') Edot) Eddot =
        -ρR * θ * σ := by
      intro θ_dot Eddot g_dot
      linarith [hall θ_dot Eddot g_dot]
    rcases hlin.mp hall' with ⟨hg0, hE0, hc0, hred⟩
    exact ⟨hg0, hE0, by linarith, hred, hneg⟩
  · rintro ⟨hg0, hE0, hη, hred, _⟩ θ_dot Eddot g_dot
    have hc0 : deriv (fun τ ↦ ψ τ E g Edot) θ + η = 0 := by linarith
    have h := hlin.mpr ⟨hg0, hE0, hc0, hred⟩ θ_dot Eddot g_dot
    linarith

/-- Global state reduction $\psi = \psi(\theta, \mathbf{E})$: when $\partial_{\nabla_{\mathrm{R}}
\theta} \psi = \mathbf{0}$ and $\partial_{\dot{\mathbf{E}}} \psi = \mathbf{0}$ hold everywhere,
$\psi$ is independent of $(\nabla_{\mathrm{R}} \theta, \dot{\mathbf{E}})$. -/
theorem basic_local_psi_independent
    {ψ : ℝ → Mat3 → Vec3 → Mat3 → ℝ} {θ : ℝ} {E : Mat3}
    (hg_diff : ∀ Edot : Mat3, Differentiable ℝ (fun g ↦ ψ θ E g Edot))
    (hEdot_diff : ∀ g : Vec3, Differentiable ℝ (fun Edot ↦ ψ θ E g Edot))
    (hg_zero : ∀ (g : Vec3) (Edot : Mat3), gradScalar3 (fun g' ↦ ψ θ E g' Edot) g = 0)
    (hEdot_zero : ∀ (g : Vec3) (Edot : Mat3), gradMat3 (fun Edot' ↦ ψ θ E g Edot') Edot = 0)
    (g₁ g₂ : Vec3) (Edot₁ Edot₂ : Mat3) :
    ψ θ E g₁ Edot₁ = ψ θ E g₂ Edot₂ := by
  have h1 : ψ θ E g₁ Edot₁ = ψ θ E g₂ Edot₁ :=
    is_const_of_fderiv_eq_zero (hg_diff Edot₁)
      (fun g ↦ (gradScalar3_eq_zero_iff_fderiv_eq_zero _ g).mp (hg_zero g Edot₁)) g₁ g₂
  have h2 : ψ θ E g₂ Edot₁ = ψ θ E g₂ Edot₂ :=
    is_const_of_fderiv_eq_zero (hEdot_diff g₂)
      (fun Edot ↦ (gradMat3_eq_zero_iff_fderiv_eq_zero _ Edot).mp (hEdot_zero g₂ Edot))
      Edot₁ Edot₂
  exact h1.trans h2

/-- Heat-conducting hyperelastic specialization: when $\mathbf{T}_{\mathrm{RR}}$,
$\mathbf{q}_{\mathrm{R}}$, and $\sigma \ge 0$ are independent of $\dot{\mathbf{E}}$, the reduced
dissipation equation holds for all $\dot{\mathbf{E}}$ if and only if
$\mathbf{T}_{\mathrm{RR}} = \rho_{\mathrm{R}} \partial_{\mathbf{E}} \psi$ and
$\mathbf{q}_{\mathrm{R}} \cdot \nabla_{\mathrm{R}} \theta = -\rho_{\mathrm{R}} \theta^2 \sigma
\le 0$. -/
theorem basic_local_hyperelastic_iff
    {ψ : ℝ → Mat3 → ℝ} {ρR θ σ : ℝ} {E TRR : Mat3} {g qR : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hσ : 0 ≤ σ) :
    (∀ Edot : Mat3,
      frobeniusInner (ρR • gradMat3 (ψ θ) E - TRR) Edot + θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σ) ↔
      TRR = ρR • gradMat3 (ψ θ) E ∧
        ⟪qR, g⟫_ℝ = -ρR * θ ^ 2 * σ ∧
        ⟪qR, g⟫_ℝ ≤ 0 := by
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  constructor
  · intro hall
    have h0 := hall 0
    rw [frobeniusInner_zero_right, zero_add] at h0
    have hqg : ⟪qR, g⟫_ℝ = -ρR * θ ^ 2 * σ := by
      have hm : θ * (θ⁻¹ * ⟪qR, g⟫_ℝ) = θ * (-ρR * θ * σ) := congrArg (fun z ↦ θ * z) h0
      field_simp [hθ0] at hm
      linarith
    have hdiff : frobeniusInner (ρR • gradMat3 (ψ θ) E - TRR)
        (ρR • gradMat3 (ψ θ) E - TRR) = 0 := by
      linarith [hall (ρR • gradMat3 (ψ θ) E - TRR), h0]
    have hTRR : TRR = ρR • gradMat3 (ψ θ) E :=
      (sub_eq_zero.mp (frobeniusInner_self_eq_zero_iff.mp hdiff)).symm
    have hle : ⟪qR, g⟫_ℝ ≤ 0 := by
      rw [hqg]
      have hpos : 0 ≤ ρR * θ ^ 2 * σ :=
        mul_nonneg (mul_nonneg (le_of_lt hρR) (sq_nonneg θ)) hσ
      linarith
    exact ⟨hTRR, hqg, hle⟩
  · rintro ⟨rfl, hqg, _⟩ Edot
    rw [sub_self, frobeniusInner_zero_left, zero_add, hqg]
    field_simp [hθ0]

/-- Decoupled mechanical and thermal dissipation split for basic local models when
$\mathbf{T}_{\mathrm{RR}}$ is independent of $\nabla_{\mathrm{R}} \theta$ and
$\mathbf{q}_{\mathrm{R}}$ is independent of $\dot{\mathbf{E}}$. -/
theorem basic_local_decoupled_split
    {ψ : ℝ → Mat3 → ℝ}
    {TRR : ℝ → Mat3 → Mat3 → Mat3}
    {qR : ℝ → Mat3 → Vec3 → Vec3}
    {σ : ℝ → Mat3 → Vec3 → Mat3 → ℝ}
    {ρR θ : ℝ} {E : Mat3}
    (hρR : 0 < ρR) (hθ : 0 < θ)
    (hσ_nonneg : ∀ g Edot, 0 ≤ σ θ E g Edot)
    (hred : ∀ (g : Vec3) (Edot : Mat3),
      frobeniusInner (ρR • gradMat3 (ψ θ) E - TRR θ E Edot) Edot +
        θ⁻¹ * ⟪qR θ E g, g⟫_ℝ = -ρR * θ * σ θ E g Edot) :
    let σET := fun Edot ↦ σ θ E 0 Edot
    let σq := fun g ↦ σ θ E g 0
    (∀ Edot, 0 ≤ σET Edot ∧
      frobeniusInner (TRR θ E Edot - ρR • gradMat3 (ψ θ) E) Edot = ρR * θ * σET Edot ∧
      0 ≤ frobeniusInner (TRR θ E Edot - ρR • gradMat3 (ψ θ) E) Edot) ∧
    (∀ g, 0 ≤ σq g ∧
      ⟪qR θ E g, g⟫_ℝ = -ρR * θ ^ 2 * σq g ∧
      ⟪qR θ E g, g⟫_ℝ ≤ 0) ∧
    (∀ g Edot, σ θ E g Edot = σET Edot + σq g) := by
  intro σET σq
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  have hρθ : ρR * θ ≠ 0 := mul_ne_zero (ne_of_gt hρR) hθ0
  have hmech : ∀ Edot,
      frobeniusInner (TRR θ E Edot - ρR • gradMat3 (ψ θ) E) Edot = ρR * θ * σET Edot := by
    intro Edot
    have h0 := hred 0 Edot
    simp only [inner_zero_right, mul_zero, add_zero] at h0
    have hflip : frobeniusInner (TRR θ E Edot - ρR • gradMat3 (ψ θ) E) Edot =
        -frobeniusInner (ρR • gradMat3 (ψ θ) E - TRR θ E Edot) Edot := by
      rw [frobeniusInner_sub_left, frobeniusInner_sub_left]
      ring
    rw [hflip]
    dsimp only [σET]
    linarith
  have htherm_div : ∀ g, θ⁻¹ * ⟪qR θ E g, g⟫_ℝ = -ρR * θ * σq g := by
    intro g
    have h0 := hred g 0
    simpa [σq] using h0
  have htherm : ∀ g, ⟪qR θ E g, g⟫_ℝ = -ρR * θ ^ 2 * σq g := by
    intro g
    have hm : θ * (θ⁻¹ * ⟪qR θ E g, g⟫_ℝ) = θ * (-ρR * θ * σq g) :=
      congrArg (fun z ↦ θ * z) (htherm_div g)
    field_simp [hθ0] at hm
    linarith
  refine ⟨fun Edot ↦ ?_, fun g ↦ ?_, fun g Edot ↦ ?_⟩
  · have hnn := hσ_nonneg 0 Edot
    refine ⟨hnn, hmech Edot, ?_⟩
    rw [hmech Edot]
    exact mul_nonneg (mul_nonneg (le_of_lt hρR) (le_of_lt hθ)) hnn
  · have hnn := hσ_nonneg g 0
    refine ⟨hnn, htherm g, ?_⟩
    rw [htherm g]
    have hp : 0 ≤ ρR * θ ^ 2 * σq g :=
      mul_nonneg (mul_nonneg (le_of_lt hρR) (sq_nonneg θ)) hnn
    linarith
  · have hsum := hred g Edot
    have hm := hmech Edot
    have ht := htherm_div g
    have hflip : frobeniusInner (ρR • gradMat3 (ψ θ) E - TRR θ E Edot) Edot =
        -frobeniusInner (TRR θ E Edot - ρR • gradMat3 (ψ θ) E) Edot := by
      rw [frobeniusInner_sub_left, frobeniusInner_sub_left]
      ring
    rw [hflip, hm, ht] at hsum
    have hmul : ρR * θ * σ θ E g Edot = ρR * θ * (σET Edot + σq g) := by linarith
    exact mul_left_cancel₀ hρθ hmul

private def matEntryLM (i j : Fin 3) : Mat3 →ₗ[ℝ] ℝ where
  toFun B := B i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma matEntryLM_apply (i j : Fin 3) (B : Mat3) : matEntryLM i j B = B i j := rfl

/-- Tensor gradient of a symmetric fourth-order quadratic form
$\frac{1}{2} \mathbf{E} \cdot \mathsf{C}\mathbf{E}$ equals $\mathsf{C}\mathbf{E}$. -/
lemma gradMat3_quadratic_fourthOrder {C : Mat3 →ₗ[ℝ] Mat3} (hC : IsSymmFourthOrder C)
    (E : Mat3) :
    gradMat3 (fun A ↦ (2 : ℝ)⁻¹ * frobeniusInner A (C A)) E = C E := by
  have heval : ∀ i j : Fin 3,
      HasFDerivAt (fun B : Mat3 ↦ B i j)
        (LinearMap.toContinuousLinearMap (matEntryLM i j)) E := fun i j ↦
    (LinearMap.toContinuousLinearMap (matEntryLM i j)).hasFDerivAt
  have hCeval : ∀ i j : Fin 3,
      HasFDerivAt (fun B : Mat3 ↦ C B i j)
        (LinearMap.toContinuousLinearMap ((matEntryLM i j).comp C)) E := fun i j ↦
    (LinearMap.toContinuousLinearMap ((matEntryLM i j).comp C)).hasFDerivAt
  have hinner : HasFDerivAt (fun B : Mat3 ↦ frobeniusInner B (C B))
      (∑ i : Fin 3, ∑ j : Fin 3,
        (E i j • LinearMap.toContinuousLinearMap ((matEntryLM i j).comp C) +
          C E i j • LinearMap.toContinuousLinearMap (matEntryLM i j))) E := by
    have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun i B ↦ ∑ j : Fin 3, B i j * C B i j) fun i _ ↦
      HasFDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
        (A := fun j B ↦ B i j * C B i j) fun j _ ↦
        (heval i j).mul (hCeval i j)
    have hfn : (∑ i ∈ (Finset.univ : Finset (Fin 3)),
        ∑ j ∈ (Finset.univ : Finset (Fin 3)), fun B : Mat3 ↦ B i j * C B i j) =
        fun B : Mat3 ↦ frobeniusInner B (C B) := by
      ext B; simp [frobeniusInner_eq_sum]
    simpa only [Finset.sum_fn] using (hfn ▸ hsum)
  have hquad : HasFDerivAt (fun A : Mat3 ↦ (2 : ℝ)⁻¹ * frobeniusInner A (C A))
      ((2 : ℝ)⁻¹ • ∑ i : Fin 3, ∑ j : Fin 3,
        (E i j • LinearMap.toContinuousLinearMap ((matEntryLM i j).comp C) +
          C E i j • LinearMap.toContinuousLinearMap (matEntryLM i j))) E :=
    hinner.const_mul (2 : ℝ)⁻¹
  ext k l
  rw [gradMat3_apply]
  refine (congrArg (fun L : Mat3 →L[ℝ] ℝ ↦ L (Matrix.single k l 1)) hquad.fderiv).trans ?_
  simp only [smul_apply, sum_apply, add_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.comp_apply, matEntryLM_apply, smul_eq_mul]
  have hsym := hC E (Matrix.single k l 1)
  rw [frobeniusInner_eq_sum, frobeniusInner_eq_sum] at hsym
  have hsingle : ∑ i : Fin 3, ∑ j : Fin 3, C E i j * Matrix.single k l (1 : ℝ) i j = C E k l := by
    fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_three]
  simp only [Finset.sum_add_distrib, ← hsym, hsingle]
  ring

/-- Kelvin--Voigt viscoelastic thermodynamic consistency: for symmetric fourth-order elasticity
$\mathsf{C}$ and viscosity $\mathsf{K}$, $\rho_{\mathrm{R}} \psi = \frac{1}{2} \mathbf{E} \cdot
\mathsf{C}\mathbf{E}$ and $\mathbf{T}_{\mathrm{RR}} = \mathsf{C}\mathbf{E} + \mathsf{K}
\dot{\mathbf{E}}$ satisfy the mechanical dissipation relation with
$\rho_{\mathrm{R}} \theta \sigma^{\mathrm{ET}} = \dot{\mathbf{E}} \cdot \mathsf{K}\dot{\mathbf{E}}$,
which is nonnegative for all $\dot{\mathbf{E}}$ if and only if $\mathsf{K}$ is positive
semidefinite. -/
theorem kelvin_voigt_thermodynamic_consistency
    {C K : Mat3 →ₗ[ℝ] Mat3} {ρR θ : ℝ}
    (hC : IsSymmFourthOrder C) (hρR : 0 < ρR) (hθ : 0 < θ) :
    let ψ := fun E : Mat3 ↦ (2 * ρR)⁻¹ * frobeniusInner E (C E)
    let TRR := fun E Edot : Mat3 ↦ C E + K Edot
    let σET := fun Edot : Mat3 ↦ (ρR * θ)⁻¹ * frobeniusInner Edot (K Edot)
    (∀ E, ρR * ψ E = (2 : ℝ)⁻¹ * frobeniusInner E (C E) ∧
      ρR • gradMat3 ψ E = C E) ∧
    (∀ E Edot,
      frobeniusInner (TRR E Edot - ρR • gradMat3 ψ E) Edot = ρR * θ * σET Edot ∧
      ρR * θ * σET Edot = frobeniusInner Edot (K Edot)) ∧
    ((∀ Edot, 0 ≤ σET Edot) ↔ IsPosSemidefFourthOrder K) := by
  intro ψ TRR σET
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  have hρθ_pos : 0 < ρR * θ := mul_pos hρR hθ
  have hρθ_ne : ρR * θ ≠ 0 := ne_of_gt hρθ_pos
  have hgrad : ∀ E, ρR • gradMat3 ψ E = C E := by
    intro E
    let qf : Mat3 → ℝ := fun A ↦ (2 : ℝ)⁻¹ * frobeniusInner A (C A)
    have hqf_diff : DifferentiableAt ℝ qf E := by
      have hf : qf = fun A ↦ (2 : ℝ)⁻¹ * ∑ k : Fin 3, ∑ l : Fin 3, A k l * C A k l := by
        ext A; dsimp only [qf]; rw [frobeniusInner_eq_sum]
      rw [hf]
      exact (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
        (LinearMap.toContinuousLinearMap (matEntryLM k l)).differentiableAt.mul
          (LinearMap.toContinuousLinearMap ((matEntryLM k l).comp C)).differentiableAt).const_mul _
    have hψ_fd : HasFDerivAt ψ (ρR⁻¹ • fderiv ℝ qf E) E := by
      have hfn : ψ = fun A ↦ ρR⁻¹ * qf A := by ext A; dsimp only [ψ, qf]; ring
      rw [hfn]; exact hqf_diff.hasFDerivAt.const_mul ρR⁻¹
    have hgrad_eq : gradMat3 ψ E = ρR⁻¹ • gradMat3 qf E := by
      ext i j
      rw [gradMat3_apply, Matrix.smul_apply, smul_eq_mul, gradMat3_apply]
      exact congrArg (fun L : Mat3 →L[ℝ] ℝ ↦ L (Matrix.single i j 1)) hψ_fd.fderiv
    rw [hgrad_eq, gradMat3_quadratic_fourthOrder hC E, smul_smul, mul_inv_cancel₀ hρne, one_smul]
  refine ⟨fun E ↦ ⟨by dsimp only [ψ]; field_simp [hρne], hgrad E⟩, fun E Edot ↦ ?_, ?_⟩
  · have hsub : TRR E Edot - ρR • gradMat3 ψ E = K Edot := by
      dsimp only [TRR]; rw [hgrad E, add_sub_cancel_left]
    have hσ : ρR * θ * σET Edot = frobeniusInner Edot (K Edot) := by
      dsimp only [σET]; field_simp [hρθ_ne]
    rw [hsub, hσ, frobeniusInner_comm]; exact ⟨rfl, rfl⟩
  · rw [isPosSemidefFourthOrder_iff]
    refine ⟨fun h A ↦ ?_, fun h A ↦ mul_nonneg (inv_nonneg.mpr (le_of_lt hρθ_pos)) (h A)⟩
    have hA := mul_nonneg (le_of_lt hρθ_pos) (h A)
    dsimp only [σET] at hA
    rwa [← mul_assoc, mul_inv_cancel₀ hρθ_ne, one_mul] at hA

/-- Logarithmic gradient identity $\nabla_{\mathrm{R}} (\ln \theta) = \theta^{-1}
\nabla_{\mathrm{R}} \theta$ for positive differentiable temperature fields. -/
lemma gradScalar3_log {θ : Vec3 → ℝ} {X : Vec3}
    (hθ_diff : DifferentiableAt ℝ θ X) (hθ_pos : 0 < θ X) :
    gradScalar3 (fun Y ↦ Real.log (θ Y)) X = (θ X)⁻¹ • gradScalar3 θ X := by
  have hθ0 : θ X ≠ 0 := ne_of_gt hθ_pos
  ext K
  rw [gradScalar3_apply, PiLp.smul_apply, smul_eq_mul, gradScalar3_apply,
    partialScalar3_def, partialScalar3_def]
  have hcomp : HasFDerivAt (Real.log ∘ θ)
      ((ContinuousLinearMap.toSpanSingleton ℝ (θ X)⁻¹).comp (fderiv ℝ θ X)) X :=
    HasFDerivAt.comp X (Real.hasDerivAt_log hθ0).hasFDerivAt hθ_diff.hasFDerivAt
  change fderiv ℝ (Real.log ∘ θ) X (EuclideanSpace.single K 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mul_comm]

/-- Fourier heat conduction thermodynamic consistency: for $\mathbf{q}_{\mathrm{R}} =
-\boldsymbol{\kappa} \nabla_{\mathrm{R}} \theta$ and
$\rho_{\mathrm{R}} \sigma^q = \nabla_{\mathrm{R}}(\ln \theta) \cdot \boldsymbol{\kappa}
\nabla_{\mathrm{R}}(\ln \theta)$, the thermal dissipation identity
$\mathbf{q}_{\mathrm{R}} \cdot \nabla_{\mathrm{R}} \theta = -\rho_{\mathrm{R}} \theta^2 \sigma^q$
holds identically, and for symmetric $\boldsymbol{\kappa}$, $\sigma^q \ge 0$ holds for all
temperature gradients if and only if $\boldsymbol{\kappa}$ is positive semidefinite. -/
theorem fourier_law_thermodynamic_consistency
    {κ : Mat3} {ρR : ℝ} (hρR : 0 < ρR) :
    (∀ (θ : Vec3 → ℝ) (X : Vec3), DifferentiableAt ℝ θ X → 0 < θ X →
      let qR := -matAct κ (gradScalar3 θ X)
      let gradLogθ := gradScalar3 (fun Y ↦ Real.log (θ Y)) X
      let σq := ρR⁻¹ * ⟪gradLogθ, matAct κ gradLogθ⟫_ℝ
      ρR * σq = ⟪gradLogθ, matAct κ gradLogθ⟫_ℝ ∧
        ⟪qR, gradScalar3 θ X⟫_ℝ = -ρR * θ X ^ 2 * σq) ∧
    (κ.IsSymm →
      ((∀ u : Vec3, 0 ≤ ρR⁻¹ * ⟪u, matAct κ u⟫_ℝ) ↔ κ.PosSemidef)) := by
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  refine ⟨fun θ X hθ_diff hθ_pos ↦ ?_, fun hsymm ↦ ?_⟩
  · intro qR gradLogθ σq
    have hθ0 : θ X ≠ 0 := ne_of_gt hθ_pos
    refine ⟨by dsimp only [σq]; field_simp [hρne], ?_⟩
    have hlog : gradLogθ = (θ X)⁻¹ • gradScalar3 θ X := gradScalar3_log hθ_diff hθ_pos
    dsimp only [qR, σq]
    rw [hlog, matAct_smul_right, real_inner_smul_left, real_inner_smul_right, inner_neg_left,
      real_inner_comm (matAct κ (gradScalar3 θ X)) (gradScalar3 θ X)]
    field_simp [hρne, hθ0]
  · rw [posSemidef_iff_inner_matAct]
    refine ⟨fun h ↦ ⟨hsymm, fun u ↦ ?_⟩,
      fun ⟨_, h⟩ u ↦ mul_nonneg (inv_nonneg.mpr (le_of_lt hρR)) (h u)⟩
    have hu := mul_nonneg (le_of_lt hρR) (h u)
    rwa [← mul_assoc, mul_inv_cancel₀ hρne, one_mul] at hu

/-- Nonlinear mechanical constitutive equation via the Representation Lemma: for any invertible
symmetric fourth-order tensor $\mathsf{M}$ and nonzero strain rate $\dot{\mathbf{E}} \neq 0$,
choosing $\mathbf{G} = \mathbf{0}$ yields
$\mathbf{T}_{\mathrm{RR}} = \rho_{\mathrm{R}} \partial_{\mathbf{E}} \psi +
\rho_{\mathrm{R}} \theta \sigma^{\mathrm{ET}} |\mathsf{M}\dot{\mathbf{E}}|^{-2} \mathsf{M}^2
\dot{\mathbf{E}}$, which satisfies the mechanical dissipation relation and recovers Kelvin--Voigt
viscoelasticity when $\mathsf{K} = \mathsf{M}^2$. -/
theorem nonlinear_viscoelastic_representation
    {M : Mat3 ≃ₗ[ℝ] Mat3} (hM : IsSymmFourthOrder M.toLinearMap)
    {Edot dψ : Mat3} {ρR θ σET : ℝ} (hEdot : Edot ≠ 0) :
    let MEdot := M Edot
    let N := (frobeniusNorm MEdot)⁻¹ • MEdot
    let g := (frobeniusNorm MEdot)⁻¹ * (ρR * θ * σET)
    let TRR := ρR • dψ + ((ρR * θ * σET) / frobeniusNorm MEdot ^ 2) • M (M Edot)
    MEdot ≠ 0 ∧
      (∀ T : Mat3,
        frobeniusInner (T - ρR • dψ) Edot = ρR * θ * σET ↔
          frobeniusInner (M.symm (T - ρR • dψ)) N = g) ∧
      M.symm (TRR - ρR • dψ) = g • N + (0 - frobeniusInner N 0 • N) ∧
      frobeniusInner (TRR - ρR • dψ) Edot = ρR * θ * σET ∧
      (ρR * θ * σET = frobeniusInner Edot (M (M Edot)) →
        TRR = ρR • dψ + M (M Edot)) := by
  intro MEdot N g TRR
  have hMEdot : MEdot ≠ 0 := fun h0 ↦ hEdot (M.injective (h0.trans M.map_zero.symm))
  have hnorm_ne : frobeniusNorm MEdot ≠ 0 := ne_of_gt (frobeniusNorm_pos_of_ne_zero hMEdot)
  have hadj : ∀ X : Mat3, frobeniusInner (M.symm X) MEdot = frobeniusInner X Edot := fun X ↦ by
    have h := hM (M.symm X) Edot
    change frobeniusInner (M (M.symm X)) Edot = frobeniusInner (M.symm X) MEdot at h
    rw [M.apply_symm_apply] at h; exact h.symm
  have hequiv : ∀ T : Mat3,
      frobeniusInner (T - ρR • dψ) Edot = ρR * θ * σET ↔
        frobeniusInner (M.symm (T - ρR • dψ)) N = g := fun T ↦ by
    dsimp only [N, g]; rw [frobeniusInner_smul_right, hadj]
    exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ (inv_ne_zero hnorm_ne) h⟩
  have hZ : M.symm (TRR - ρR • dψ) = g • N + (0 - frobeniusInner N 0 • N) := by
    dsimp only [TRR, g, N]
    rw [add_sub_cancel_left, LinearEquiv.map_smul, M.symm_apply_apply, frobeniusInner_zero_right,
      zero_smul, sub_zero, add_zero, smul_smul]
    change (ρR * θ * σET / frobeniusNorm MEdot ^ 2) • MEdot = _
    congr 1; field_simp [hnorm_ne]
  have hZN : frobeniusInner (M.symm (TRR - ρR • dψ)) N = g := by
    have hrep := (representation_lemma_mat3 (A := MEdot) (Z := M.symm (TRR - ρR • dψ))
      (g := g) hMEdot).2.1 0
    dsimp only [N] at hZ hrep ⊢; rwa [hZ]
  refine ⟨hMEdot, hequiv, hZ, (hequiv TRR).mpr hZN, fun hKV ↦ ?_⟩
  dsimp only [TRR]
  have hsq : frobeniusInner Edot (M (M Edot)) = frobeniusNorm MEdot ^ 2 := by
    have hs := hM Edot MEdot
    change frobeniusInner MEdot MEdot = frobeniusInner Edot (M MEdot) at hs
    rw [← hs, frobeniusNorm_sq]
  rw [hKV, hsq, div_self (pow_ne_zero 2 hnorm_ne), one_smul]

/-- Strict positive definiteness of $\mathbf{A}^2$ for any symmetric non-singular tensor
$\mathbf{A} \in \mathrm{Sym}^*$, together with the nonlinear Representation-Lemma heat-flux law
$\mathbf{q}_{\mathrm{R}} = -\rho_{\mathrm{R}} \theta^2 \sigma^q |\mathbf{A} \nabla_{\mathrm{R}}
\theta|^{-2} \mathbf{A}^2 \nabla_{\mathrm{R}} \theta$ and recovery of Fourier's law when
$\boldsymbol{\kappa} = \mathbf{A}^2$. -/
theorem nonlinear_thermal_representation
    {A : Mat3} (hA : IsSymmNonSingular A)
    {gradθ : Vec3} {ρR θ σq : ℝ} (hgrad : gradθ ≠ 0) :
    let Agrad := matAct A gradθ
    let N := ‖Agrad‖⁻¹ • Agrad
    let g := -(‖Agrad‖⁻¹ * (ρR * θ ^ 2 * σq))
    let qR := -((ρR * θ ^ 2 * σq / ‖Agrad‖ ^ 2) • matAct (A ^ 2) gradθ)
    (A ^ 2).PosDef ∧
      Agrad ≠ 0 ∧
      (∀ q : Vec3, ⟪q, gradθ⟫_ℝ = -ρR * θ ^ 2 * σq ↔ ⟪matAct A⁻¹ q, N⟫_ℝ = g) ∧
      matAct A⁻¹ qR = g • N + matAct (1 - vecOuter N N) 0 ∧
      ⟪qR, gradθ⟫_ℝ = -ρR * θ ^ 2 * σq ∧
      (0 < θ → ρR * σq = ⟪θ⁻¹ • gradθ, matAct (A ^ 2) (θ⁻¹ • gradθ)⟫_ℝ →
        qR = -matAct (A ^ 2) gradθ) := by
  intro Agrad N g qR
  have hA2_symm : (A ^ 2).IsSymm := by
    rw [pow_two A, Matrix.IsSymm, Matrix.transpose_mul, hA.isSymm.eq]
  have hA_inj : ∀ u : Vec3, u ≠ 0 → matAct A u ≠ 0 := fun u hu h0 ↦ by
    have := congrArg (matAct A⁻¹) h0
    rw [← matAct_mul, hA.inv_mul_cancel, matAct_one, matAct_zero_right] at this
    exact hu this
  have hA2_posDef : (A ^ 2).PosDef := posDef_iff_inner_matAct.mpr ⟨hA2_symm, fun u hu ↦ by
    rw [pow_two A, matAct_mul, ← inner_matAct_symm hA.isSymm, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hA_inj u hu))⟩
  have hAgrad : Agrad ≠ 0 := hA_inj gradθ hgrad
  have hnorm_ne : ‖Agrad‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hAgrad)
  have hadj : ∀ q : Vec3, ⟪matAct A⁻¹ q, Agrad⟫_ℝ = ⟪q, gradθ⟫_ℝ := fun q ↦ by
    dsimp only [Agrad]
    rw [inner_matAct_symm hA.inv.isSymm, ← matAct_mul, hA.inv_mul_cancel, matAct_one]
  have hequiv : ∀ q : Vec3, ⟪q, gradθ⟫_ℝ = -ρR * θ ^ 2 * σq ↔ ⟪matAct A⁻¹ q, N⟫_ℝ = g := fun q ↦ by
    dsimp only [N, g]; rw [real_inner_smul_right, hadj]
    exact ⟨fun h ↦ by rw [h]; ring, fun h ↦
      mul_left_cancel₀ (inv_ne_zero hnorm_ne) (by linarith)⟩
  have hZ : matAct A⁻¹ qR = g • N + matAct (1 - vecOuter N N) 0 := by
    dsimp only [qR, g, N, Agrad]
    rw [matAct_zero_right, add_zero, matAct_neg_right, matAct_smul_right, pow_two A,
      ← matAct_mul, ← mul_assoc, hA.inv_mul_cancel, one_mul, smul_smul, ← neg_smul]
    congr 1; field_simp [hnorm_ne]
  have hrep := (representation_lemma_vec3 (A := Agrad) (Z := matAct A⁻¹ qR) (g := g) hAgrad).2.1 0
  have hZN : ⟪matAct A⁻¹ qR, N⟫_ℝ = g := by dsimp only [N] at hZ ⊢; rwa [hZ]
  refine ⟨hA2_posDef, hAgrad, hequiv, hZ, (hequiv qR).mpr hZN, fun hθ hF ↦ ?_⟩
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  have hquad : ρR * θ ^ 2 * σq = ‖Agrad‖ ^ 2 := by
    have hinner : ⟪θ⁻¹ • gradθ, matAct (A ^ 2) (θ⁻¹ • gradθ)⟫_ℝ =
        θ⁻¹ * (θ⁻¹ * ‖Agrad‖ ^ 2) := by
      rw [matAct_smul_right, real_inner_smul_left, real_inner_smul_right, pow_two A, matAct_mul,
        ← inner_matAct_symm hA.isSymm]
      change θ⁻¹ * (θ⁻¹ * ⟪Agrad, Agrad⟫_ℝ) = _
      rw [real_inner_self_eq_norm_sq]
    rw [hinner] at hF
    have hm : θ ^ 2 * (ρR * σq) = θ ^ 2 * (θ⁻¹ * (θ⁻¹ * ‖Agrad‖ ^ 2)) :=
      congrArg (fun z ↦ θ ^ 2 * z) hF
    field_simp [hθ0] at hm; linarith
  dsimp only [qR]
  rw [hquad, div_self (pow_ne_zero 2 hnorm_ne), one_smul]

/-! ### Reusable Vector Gradient Lemmas for Quadratic and Power-Law Potentials -/

/-- Extensional equality in `Vec3` from inner-product equality against all test vectors. -/
lemma eq_of_forall_real_inner_eq {u w : Vec3} (h : ∀ v : Vec3, ⟪u, v⟫_ℝ = ⟪w, v⟫_ℝ) :
    u = w := by
  have h0 : ⟪u - w, u - w⟫_ℝ = 0 := by rw [inner_sub_left, h (u - w), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Gradient of an affine-plus-quadratic form $c_0 + c_1 \langle \mathbf{q}, \mathbf{M}\mathbf{q}
\rangle$ on `Vec3` for a symmetric matrix $\mathbf{M}$. -/
lemma gradScalar3_quadratic_symm {M : Mat3} (hM : M.IsSymm) (c₀ c₁ : ℝ) (q : Vec3) :
    gradScalar3 (fun x : Vec3 ↦ c₀ + c₁ * ⟪x, matAct M x⟫_ℝ) q = (2 * c₁) • matAct M q := by
  let L : Vec3 →L[ℝ] Vec3 := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  have hL_eq : (fun x : Vec3 ↦ c₀ + c₁ * ⟪x, matAct M x⟫_ℝ) =
      fun x : Vec3 ↦ c₀ + c₁ * ⟪x, L x⟫_ℝ := by
    ext x; simp [L, matAct_def]
  have hid : HasFDerivAt (fun x : Vec3 ↦ x) (ContinuousLinearMap.id ℝ Vec3) q := hasFDerivAt_id q
  have hL : HasFDerivAt (fun x : Vec3 ↦ L x) L q := L.hasFDerivAt
  have hquad : HasFDerivAt (fun x : Vec3 ↦ ⟪x, L x⟫_ℝ)
      (fderivInnerCLM ℝ (q, L q) ∘SL (ContinuousLinearMap.id ℝ Vec3).prod L) q :=
    hid.inner ℝ hL
  have hfull := (hquad.const_mul c₁).const_add c₀
  refine eq_of_forall_real_inner_eq fun v ↦ ?_
  rw [hL_eq, inner_gradScalar3_left, hfull.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_eq_mul, L,
    LinearMap.coe_toContinuousLinearMap', ← matAct_def]
  rw [← inner_matAct_symm hM q v, real_inner_smul_left, real_inner_comm (matAct M q) v]
  ring

/-- Gradient of an isotropic power-norm potential $c_0 + c_1 g(\|\mathbf{q}\|^n)$ ($n \ge 2$) at
any nonzero flux vector $\mathbf{q} \neq \mathbf{0}$. -/
lemma gradScalar3_comp_norm_pow {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ} {q : Vec3}
    (hq : q ≠ 0) (c₀ c₁ : ℝ) (hg : DifferentiableAt ℝ g (‖q‖ ^ n)) :
    gradScalar3 (fun x : Vec3 ↦ c₀ + c₁ * g (‖x‖ ^ n)) q =
      (c₁ * (n : ℝ) * deriv g (‖q‖ ^ n) * ‖q‖ ^ (n - 2)) • q := by
  have hnorm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hnorm_ne : ‖q‖ ≠ 0 := ne_of_gt hnorm_pos
  have hsq_ne : ⟪q, q⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 hnorm_ne
  have hid : HasFDerivAt (fun x : Vec3 ↦ x) (ContinuousLinearMap.id ℝ Vec3) q := hasFDerivAt_id q
  have hsq : HasFDerivAt (fun x : Vec3 ↦ ⟪x, x⟫_ℝ)
      (fderivInnerCLM ℝ (q, q) ∘SL
        (ContinuousLinearMap.id ℝ Vec3).prod (ContinuousLinearMap.id ℝ Vec3)) q :=
    hid.inner ℝ hid
  have hnorm_fd : HasFDerivAt (fun x : Vec3 ↦ ‖x‖)
      ((1 / (2 * Real.sqrt ⟪q, q⟫_ℝ)) •
        (fderivInnerCLM ℝ (q, q) ∘SL
          (ContinuousLinearMap.id ℝ Vec3).prod (ContinuousLinearMap.id ℝ Vec3))) q := by
    have hcomp : HasFDerivAt (fun x : Vec3 ↦ Real.sqrt ⟪x, x⟫_ℝ)
        ((1 / (2 * Real.sqrt ⟪q, q⟫_ℝ)) •
          (fderivInnerCLM ℝ (q, q) ∘SL
            (ContinuousLinearMap.id ℝ Vec3).prod (ContinuousLinearMap.id ℝ Vec3))) q :=
      (Real.hasDerivAt_sqrt hsq_ne).comp_hasFDerivAt (f := fun x : Vec3 ↦ ⟪x, x⟫_ℝ) q hsq
    have hfn : (fun x : Vec3 ↦ Real.sqrt ⟪x, x⟫_ℝ) = fun x : Vec3 ↦ ‖x‖ := by
      ext x; exact (norm_eq_sqrt_real_inner x).symm
    exact hfn ▸ hcomp
  have hpow : HasFDerivAt (fun x : Vec3 ↦ ‖x‖ ^ n)
      (((n : ℝ) * ‖q‖ ^ (n - 1)) •
        ((1 / (2 * Real.sqrt ⟪q, q⟫_ℝ)) •
          (fderivInnerCLM ℝ (q, q) ∘SL
            (ContinuousLinearMap.id ℝ Vec3).prod (ContinuousLinearMap.id ℝ Vec3)))) q := by
    convert hnorm_fd.pow n using 1
    simp [nsmul_eq_mul]
  have hg_comp : HasFDerivAt (fun x : Vec3 ↦ g (‖x‖ ^ n))
      ((deriv g (‖q‖ ^ n)) •
        (((n : ℝ) * ‖q‖ ^ (n - 1)) •
          ((1 / (2 * Real.sqrt ⟪q, q⟫_ℝ)) •
            (fderivInnerCLM ℝ (q, q) ∘SL
              (ContinuousLinearMap.id ℝ Vec3).prod (ContinuousLinearMap.id ℝ Vec3))))) q :=
    hg.hasDerivAt.comp_hasFDerivAt q hpow
  have hfull : HasFDerivAt (fun x : Vec3 ↦ c₀ + c₁ * g (‖x‖ ^ n))
      (c₁ • ((deriv g (‖q‖ ^ n)) •
        (((n : ℝ) * ‖q‖ ^ (n - 1)) •
          ((1 / (2 * Real.sqrt ⟪q, q⟫_ℝ)) •
            (fderivInnerCLM ℝ (q, q) ∘SL
              (ContinuousLinearMap.id ℝ Vec3).prod (ContinuousLinearMap.id ℝ Vec3)))))) q :=
    (hg_comp.const_mul c₁).const_add c₀
  have hpow_cancel : ‖q‖ ^ (n - 1) * ‖q‖⁻¹ = ‖q‖ ^ (n - 2) := by
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [hn1, pow_succ, mul_assoc, mul_inv_cancel₀ hnorm_ne, mul_one]
  refine eq_of_forall_real_inner_eq fun v ↦ ?_
  rw [inner_gradScalar3_left, hfull.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_eq_mul,
    ← norm_eq_sqrt_real_inner q, real_inner_smul_left]
  have hsimp : 1 / (2 * ‖q‖) * (⟪v, q⟫_ℝ + ⟪v, q⟫_ℝ) = ‖q‖⁻¹ * ⟪v, q⟫_ℝ := by
    field_simp [hnorm_ne]; ring
  rw [real_inner_comm v q, hsimp]
  calc c₁ * (deriv g (‖q‖ ^ n) * ((n : ℝ) * ‖q‖ ^ (n - 1) * (‖q‖⁻¹ * ⟪v, q⟫_ℝ)))
      = c₁ * (n : ℝ) * deriv g (‖q‖ ^ n) * (‖q‖ ^ (n - 1) * ‖q‖⁻¹) * ⟪v, q⟫_ℝ := by ring
    _ = c₁ * (n : ℝ) * deriv g (‖q‖ ^ n) * ‖q‖ ^ (n - 2) * ⟪v, q⟫_ℝ := by rw [hpow_cancel]

/-- **Non-degenerate witness** for `IsSymmFourthOrder` and `IsPosSemidefFourthOrder` in
`kelvin_voigt_thermodynamic_consistency` using nontrivial fourth-order tensors
$\mathsf{C} = 2\,\mathrm{id}$ and $\mathsf{K} = 3\,\mathrm{id}$. -/
theorem nonvacuity_kelvin_voigt_fourth_order :
    let C : Mat3 →ₗ[ℝ] Mat3 := (2 : ℝ) • LinearMap.id
    let K : Mat3 →ₗ[ℝ] Mat3 := (3 : ℝ) • LinearMap.id
    C ≠ 0 ∧ K ≠ 0 ∧ IsSymmFourthOrder C ∧ IsSymmFourthOrder K ∧
      IsPosSemidefFourthOrder K := by
  intro C K
  have hCne : C ≠ 0 := by
    intro h0
    have h1 := congrArg (fun L : Mat3 →ₗ[ℝ] Mat3 ↦ L 1 0 0) h0
    simp [C] at h1
  have hKne : K ≠ 0 := by
    intro h0
    have h1 := congrArg (fun L : Mat3 →ₗ[ℝ] Mat3 ↦ L 1 0 0) h0
    simp [K] at h1
  have hCsymm : IsSymmFourthOrder C := fun A B ↦ by
    simp only [C, LinearMap.smul_apply, LinearMap.id_apply, frobeniusInner_smul_left,
      frobeniusInner_smul_right]
  have hKsymm : IsSymmFourthOrder K := fun A B ↦ by
    simp only [K, LinearMap.smul_apply, LinearMap.id_apply, frobeniusInner_smul_left,
      frobeniusInner_smul_right]
  have hKpsd : IsPosSemidefFourthOrder K :=
      (isPosSemidefFourthOrder_iff (K := K)).mpr fun A ↦ by
    simp only [K, LinearMap.smul_apply, LinearMap.id_apply, frobeniusInner_smul_right]
    exact mul_nonneg (by norm_num) (frobeniusInner_self_nonneg A)
  exact ⟨hCne, hKne, hCsymm, hKsymm, hKpsd⟩

end Papers.arxiv_2312_09892
