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

public import Papers.arxiv_2312_09892.BasicLocalModels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Weakly Nonlocal Theories of Heat Conduction and Guyer--Krumhansl Conductors

Formalization of Section 6 ("Weakly nonlocal theories of heat conduction", `main.tex:1464-1640`)
of Claudio Giorgi and Federico Zullo's *Nonlinear and nonlocal models of heat conduction in
continuum thermodynamics* (`arXiv:2312.09892v1`), verified under standard Lean axioms.

## Main declarations

* `nonlocal_material_clausius_duhem`, `nonlocal_material_weak_second_law`: reduced nonlocal
  material Clausius--Duhem identity (`\eqref{eq:CD_nl}`) and weak Second Law (`main.tex:1464-1479`).
* `nonlocal_basic_clausius_duhem_substitution`, `nonlocal_basic_coleman_noll_iff`,
  `nonlocal_basic_psi_independent`, `div_guyerk_extra_flux`, `nonlocal_fourier_consistency`:
  Section 6.1 basic nonlocal Coleman--Noll reduction (`\eqref{eq:ine_nl}`), divergence of the
  Guyer--Krumhansl extra entropy flux, and nonlocal Fourier consistency (`\eqref{eq:nlFourier}`).
* `nonlocal_rate_clausius_duhem_substitution`, `nonlocal_rate_coleman_noll_iff`,
  `nonlocal_rate_psi_independent`, `nonlocal_rate_representation_iff`, `guyerKrumhanslFreeEnergy`,
  `guyerKrumhanslEntropySupply`, `guyerKrumhanslExtraFlux`,
  `guyer_krumhansl_representation_derivation`, `guyer_krumhansl_thermodynamic_consistency`,
  `guyer_krumhansl_weak_second_law`, `guyer_krumhansl_sufficient_bc`: Section 6.2 rate-type
  reduction (`\eqref{eq:ine0_nl}`), Representation-Lemma formula (`\eqref{Hypo_mat_GK}`),
  Proposition 6.1 (`\label{GKcond}`), and sufficient boundary conditions (`\eqref{suff_bc_GK}`).
* `div_cubic_flux_identity`, `nonlinearGKExtraFlux`, `nonlinear_gk_representation_derivation`,
  `nonlinear_gk_thermodynamic_consistency`, `nonlinear_gk_weak_second_law`,
  `extendedIrrevFluxTensor`, `divMat3_extendedIrrevFluxTensor`,
  `grad_q_nonlinearGKExtraFluxPoint`, `remark_6_1_curlfree_and_linear_identities`,
  `counterexample_remark_6_1_div_non_curlfree`, `counterexample_remark_6_1_deriv_qR`: Section 6.2.2
  nonlinear Guyer--Krumhansl conductors, Proposition 6.2 (`\eqref{eq:bc_GK_nl}`), and Remark 6.1.

## Source correspondence (`main.tex`, `arXiv:2312.09892v1`)

* Section 6 (`1464-1479`), 6.1 (`1481-1520`), 6.2 & 6.2.1 (`1521-1595`), 6.2.2 (`1597-1640`).
* `\eqref{eq:CD_nl}` (`1471`) writes $+\theta\nabla_{\mathrm{R}}\cdot\mathbf{k}_{\mathrm{R}}
  = \rho_{\mathrm{R}}\theta\zeta$, which matches $\rho_{\mathrm{R}}\sigma = \rho_{\mathrm{R}}\zeta -
  \nabla_{\mathrm{R}}\cdot\mathbf{k}_{\mathrm{R}}$ from Section 2 (despite the prose at `1467`),
  whereas `\eqref{eq:ine_nl}` (`1498`) and `\eqref{eq:ine0_nl}` (`1534`) match the opposite sign
  convention $\rho_{\mathrm{R}}\sigma = \rho_{\mathrm{R}}\zeta +
  \nabla_{\mathrm{R}}\cdot\mathbf{k}_{\mathrm{R}}$ (and `1534` omits $\theta$ before
  $\nabla_{\mathrm{R}}\cdot\mathbf{k}_{\mathrm{R}}$, restored in `\eqref{Hypo_mat_GK}` at `1549`).
* `main.tex:1572, 1575`: the Representation-Lemma step at `1572` has $-\mathbf{q}_{\mathrm{R}}$, so
  $\tau\mathbf{G} = \varkappa(\theta)(\nabla_{\mathrm{R}}(\theta^{-1}) -
  \varkappa(\theta)^{-1}\mathbf{q}_{\mathrm{R}} +
  \ell^2[\nabla_{\mathrm{R}}^2\mathbf{q}_{\mathrm{R}}
  + 2\nabla_{\mathrm{R}}(\nabla_{\mathrm{R}}\cdot\mathbf{q}_{\mathrm{R}})])$.
* Remark 6.1 (`1633, 1638`): in 3D, $\nabla_{\mathrm{R}}\cdot\mathbf{Q}_{\mathrm{R}}$ has the
  extra term $\nu(\nabla_{\mathrm{R}}\mathbf{q}_{\mathrm{R}})\mathbf{q}_{\mathrm{R}}$ when
  $\nabla_{\mathrm{R}}\times\mathbf{q}_{\mathrm{R}} \neq \mathbf{0}$, and
  $-\varkappa_0\partial_{\mathbf{q}_{\mathrm{R}}}\mathbf{k}_{\mathrm{R}} = \varkappa_0(\ell^2[
  (\nabla_{\mathrm{R}}\mathbf{q}_{\mathrm{R}})^T +
  2(\nabla_{\mathrm{R}}\cdot\mathbf{q}_{\mathrm{R}})
  \mathbf{1}] + \nu[|\mathbf{q}_{\mathrm{R}}|^2\mathbf{1} + 2\mathbf{q}_{\mathrm{R}}\otimes
  \mathbf{q}_{\mathrm{R}}])$ (agreeing with $\mathbf{Q}_{\mathrm{R}}$ in 1D / curl-free / linear
  cases). Both exact identities and genuine 3D counterexamples are proved below.
-/

public section

namespace Papers.arxiv_2312_09892

open MeasureTheory
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Private Calculus Helpers for Vector and Tensor Fields -/

lemma inner_self_vec3_eq_sum (u : Vec3) :
    ⟪u, u⟫_ℝ = ∑ i : Fin 3, u i * u i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]

lemma vec_coord_diff {q : Vec3 → Vec3} {X : Vec3} (hq : DifferentiableAt ℝ q X)
    (i : Fin 3) : DifferentiableAt ℝ (fun Y ↦ q Y i) X :=
  (differentiableAt_coord3 i (q X)).comp X hq

lemma vec_partial_diff {q : Vec3 → Vec3} {X : Vec3} (hq : ContDiffAt ℝ 2 q X)
    (i k : Fin 3) : DifferentiableAt ℝ (partialScalar3 k (fun Y ↦ q Y i)) X := by
  have hcoord : ContDiffAt ℝ 2 (fun Y ↦ q Y i) X :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp X hq
  rw [funext (partialScalar3_def k (fun Y ↦ q Y i))]
  exact (hcoord.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single k 1)).differentiableAt

lemma differentiableAt_inner_self_vec3 {q : Vec3 → Vec3} {X : Vec3}
    (hq : DifferentiableAt ℝ q X) : DifferentiableAt ℝ (fun Y ↦ ⟪q Y, q Y⟫_ℝ) X := by
  rw [funext fun Y ↦ inner_self_vec3_eq_sum (q Y)]
  exact DifferentiableAt.fun_sum fun i _ ↦ (vec_coord_diff hq i).mul (vec_coord_diff hq i)

lemma partialScalar3_inner_self_vec3 {q : Vec3 → Vec3} {X : Vec3}
    (hq : DifferentiableAt ℝ q X) (j : Fin 3) :
    partialScalar3 j (fun Y ↦ ⟪q Y, q Y⟫_ℝ) X = 2 * vecConvectiveGrad3 q X j := by
  have hqi := vec_coord_diff hq
  rw [funext fun Y ↦ inner_self_vec3_eq_sum (q Y),
    partialScalar3_sum Finset.univ (f := fun i Y ↦ q Y i * q Y i) j
      (fun i _ ↦ (hqi i).mul (hqi i)), vecConvectiveGrad3_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialScalar3_mul j (hqi i) (hqi i)]; ring

lemma differentiableAt_divVec3 {q : Vec3 → Vec3} {X : Vec3}
    (hq : ContDiffAt ℝ 2 q X) : DifferentiableAt ℝ (divVec3 q) X := by
  have hfn : divVec3 q = fun Y ↦ ∑ k ∈ (Finset.univ : Finset (Fin 3)),
      partialScalar3 k (fun Z ↦ q Z k) Y := by ext Y; simp [divVec3_apply]
  rw [hfn]; exact DifferentiableAt.fun_sum fun k _ ↦ vec_partial_diff hq k k

lemma differentiableAt_vecConvectiveGrad3 {q : Vec3 → Vec3} {X : Vec3}
    (hq : ContDiffAt ℝ 2 q X) (j : Fin 3) :
    DifferentiableAt ℝ (fun Y ↦ vecConvectiveGrad3 q Y j) X := by
  have hqi := vec_coord_diff (hq.differentiableAt (by simp))
  have hfn : (fun Y ↦ vecConvectiveGrad3 q Y j) =
      fun Y ↦ ∑ i ∈ (Finset.univ : Finset (Fin 3)),
        q Y i * partialScalar3 j (fun Z ↦ q Z i) Y := by ext Y; simp [vecConvectiveGrad3_apply]
  rw [hfn]; exact DifferentiableAt.fun_sum fun i _ ↦ (hqi i).mul (vec_partial_diff hq i j)

lemma time_deriv_of_c2_spacetime {θ : Vec3 → ℝ → ℝ} {X : Vec3} {t : ℝ}
    (hθ : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ θ p.1 p.2) (X, t)) :
    DifferentiableAt ℝ (fun s ↦ θ X s) t :=
  ((hθ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t X).prodMk (hasDerivAt_id t))).differentiableAt

lemma mat3_eq_sum_single (M : Mat3) :
    M = ∑ i : Fin 3, ∑ K : Fin 3, M i K • Matrix.single i K (1 : ℝ) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]

lemma deriv_vecGrad3_comm {q : Vec3 → ℝ → Vec3} {X : Vec3} {t : ℝ}
    (hq : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ q p.1 p.2) (X, t)) :
    HasDerivAt (fun s ↦ vecGrad3 (fun Y ↦ q Y s) X)
      (vecGrad3 (fun Y ↦ deriv (fun s ↦ q Y s) t) X) t := by
  let Q : Vec3 × ℝ → Vec3 := fun p ↦ q p.1 p.2
  have hopen_q : ∀ᶠ p in nhds (X, t), DifferentiableAt ℝ Q p :=
    (hq.eventually (by simp)).mp
      (Filter.Eventually.of_forall fun p hp ↦ hp.differentiableAt (by simp))
  have hX_q : ∀ᶠ Y in nhds X, DifferentiableAt ℝ Q (Y, t) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hopen_q
  have hcomp_c2 : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ q p.1 p.2 i) (X, t) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (X, t) hq
  have hentry : ∀ i K : Fin 3,
      HasDerivAt (fun s ↦ vecGrad3 (fun Y ↦ q Y s) X i K)
        (vecGrad3 (fun Y ↦ deriv (fun s ↦ q Y s) t) X i K) t := by
    intro i K
    let G : Vec3 × ℝ → ℝ := fun p ↦ q p.1 p.2 i
    let eK : Vec3 × ℝ := (EuclideanSpace.single K 1, 0)
    have hopen : ∀ᶠ p in nhds (X, t), DifferentiableAt ℝ G p :=
      ((hcomp_c2 i).eventually (by simp)).mp
        (Filter.Eventually.of_forall fun p hp ↦ hp.differentiableAt (by simp))
    have ht : ∀ᶠ s in nhds t, DifferentiableAt ℝ G (X, s) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hopen
    have hev : (fun s ↦ vecGrad3 (fun Y ↦ q Y s) X i K) =ᶠ[nhds t]
        fun s ↦ fderiv ℝ G (X, s) eK := by
      filter_upwards [ht] with s hs
      have h1 : HasFDerivAt (G ∘ fun Y : Vec3 ↦ (Y, s))
          ((fderiv ℝ G (X, s)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)) X :=
        HasFDerivAt.comp X hs.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) X s)
      rw [vecGrad3_apply, partialScalar3_def]
      change fderiv ℝ (G ∘ fun Y : Vec3 ↦ (Y, s)) X (EuclideanSpace.single K 1) = _
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have hd : HasDerivAt (fun s ↦ fderiv ℝ G (X, s) eK)
        (fderiv ℝ (fderiv ℝ G) (X, t) (0, 1) eK) t :=
      ((hcomp_c2 i).hasFDerivAt_fderiv_apply le_rfl eK).comp_hasDerivAt t
        ((hasDerivAt_const t X).prodMk (hasDerivAt_id t))
    have hd' : HasDerivAt (fun s ↦ vecGrad3 (fun Y ↦ q Y s) X i K)
        (deriv (fun s ↦ vecGrad3 (fun Y ↦ q Y s) X i K) t) t :=
      (hd.congr_of_eventuallyEq hev).differentiableAt.hasDerivAt
    have hcomm := @partialScalar3_deriv_comm (fun Y s ↦ q Y s i) X t (hcomp_c2 i) K
    have hev_coord : (fun Y ↦ deriv (fun s ↦ q Y s) t i) =ᶠ[nhds X]
        fun Y ↦ deriv (fun s ↦ q Y s i) t := by
      filter_upwards [hX_q] with Y hYQ
      have hYd : DifferentiableAt ℝ (fun s ↦ q Y s) t :=
        (hYQ.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t Y).prodMk (hasDerivAt_id t))).differentiableAt
      exact ((hasFDerivAt_coord3 i (q Y t)).comp_hasDerivAt t hYd.hasDerivAt).deriv.symm
    have htarget : partialScalar3 K (fun y ↦ (deriv (fun s ↦ q y s) t).ofLp i) X =
        deriv (fun s ↦ vecGrad3 (fun Y ↦ q Y s) X i K) t := by
      rw [partialScalar3_def, hev_coord.fderiv_eq,
        ← partialScalar3_def K (fun Y ↦ deriv (fun s ↦ (q Y s).ofLp i) t), hcomm]
      congr 1; ext s; exact (vecGrad3_apply _ X i K).symm
    rw [vecGrad3_apply, htarget]; exact hd'
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
    (A := fun i s ↦ ∑ K ∈ (Finset.univ : Finset (Fin 3)),
      vecGrad3 (fun Y ↦ q Y s) X i K • Matrix.single i K (1 : ℝ))
    fun i _ ↦ HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun K s ↦ vecGrad3 (fun Y ↦ q Y s) X i K • Matrix.single i K (1 : ℝ))
      fun K _ ↦ (hentry i K).smul_const (Matrix.single i K (1 : ℝ))
  have hfn1 : (∑ i ∈ (Finset.univ : Finset (Fin 3)),
      fun s ↦ ∑ K ∈ (Finset.univ : Finset (Fin 3)),
        vecGrad3 (fun Y ↦ q Y s) X i K • Matrix.single i K (1 : ℝ)) =
      fun s ↦ vecGrad3 (fun Y ↦ q Y s) X := by
    ext s a b; fin_cases a <;> fin_cases b <;> simp [Finset.sum_apply,
      Fin.sum_univ_three]
  rw [hfn1, ← mat3_eq_sum_single] at hsum; exact hsum

lemma linear_four_rates_zero_iff
    {ρR c_θ const_lhs rhs : ℝ} {u₁ u₂ : Vec3} {M₁ : Mat3} (hρR : 0 < ρR) :
    (∀ (θ_dot : ℝ) (v₁ v₂ : Vec3) (M_dot : Mat3),
      ρR * c_θ * θ_dot + ρR * ⟪u₁, v₁⟫_ℝ + ρR * ⟪u₂, v₂⟫_ℝ +
        ρR * frobeniusInner M₁ M_dot + const_lhs = rhs) ↔
      u₁ = 0 ∧ u₂ = 0 ∧ M₁ = 0 ∧ c_θ = 0 ∧ const_lhs = rhs := by
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  constructor
  · intro hall
    have h0 : const_lhs = rhs := by have h := hall 0 0 0 0; simpa using h
    have hhom : ∀ θ_dot v₁ v₂ M_dot,
        ρR * c_θ * θ_dot + ρR * ⟪u₁, v₁⟫_ℝ + ρR * ⟪u₂, v₂⟫_ℝ +
          ρR * frobeniusInner M₁ M_dot = 0 := by
      intro θ_dot v₁ v₂ M_dot; linarith [hall θ_dot v₁ v₂ M_dot, h0]
    have hc : c_θ = 0 := by
      have h1 := hhom 1 0 0 0
      simp only [inner_zero_right, mul_zero, add_zero, frobeniusInner_zero_right, mul_one] at h1
      exact (mul_eq_zero.mp h1).resolve_left hρne
    have hu1 : u₁ = 0 := by
      have h2 := hhom 0 u₁ 0 0
      simp only [mul_zero, zero_add, inner_zero_right, frobeniusInner_zero_right, add_zero] at h2
      exact inner_self_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hρne)
    have hu2 : u₂ = 0 := by
      have h3 := hhom 0 0 u₂ 0
      simp only [mul_zero, zero_add, inner_zero_right, frobeniusInner_zero_right, add_zero] at h3
      exact inner_self_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hρne)
    have hM : M₁ = 0 := by
      have h4 := hhom 0 0 0 M₁
      simp only [mul_zero, zero_add, inner_zero_right, add_zero] at h4
      exact frobeniusInner_self_eq_zero_iff.mp ((mul_eq_zero.mp h4).resolve_left hρne)
    exact ⟨hu1, hu2, hM, hc, h0⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩ θ_dot v₁ v₂ M_dot; simp

/-! ### Section 6 Opening: Nonlocal Material Clausius--Duhem Identity (`main.tex:1464-1479`) -/

/-- **Nonlocal material Clausius--Duhem identity** (`main.tex:1467-1471`, `\eqref{eq:CD_nl}`). -/
theorem nonlocal_material_clausius_duhem
    {ρR η θ ζ ψ_dot θ_dot : ℝ} {qR gradθ : Vec3} {divkR : ℝ}
    (hρR : 0 ≤ ρR) (hθ : 0 < θ) (hζ : 0 ≤ ζ)
    (hbasic :
      -ρR * (ψ_dot + η * θ_dot) + (0 : ℝ) - θ⁻¹ * ⟪qR, gradθ⟫_ℝ + θ * divkR =
        ρR * θ * ζ) :
    (-ρR * (ψ_dot + η * θ_dot) - θ⁻¹ * ⟪qR, gradθ⟫_ℝ + θ * divkR = ρR * θ * ζ ∧
      0 ≤ ρR * θ * ζ) ∧
    (ρR * (ψ_dot + η * θ_dot) + θ⁻¹ * ⟪qR, gradθ⟫_ℝ + θ * (-divkR) = -ρR * θ * ζ ∧
      -ρR * θ * ζ ≤ 0) := by
  have hnonneg : 0 ≤ ρR * θ * ζ := mul_nonneg (mul_nonneg hρR (le_of_lt hθ)) hζ
  have hcd : -ρR * (ψ_dot + η * θ_dot) - θ⁻¹ * ⟪qR, gradθ⟫_ℝ + θ * divkR = ρR * θ * ζ := by
    linarith
  refine ⟨⟨hcd, hnonneg⟩, ⟨by linarith, by linarith⟩⟩

/-- Global weak Second Law consequence of `\eqref{eq:CD_nl}` on any 3D Gauss--Green domain
`MeasureTheory.IsGaussGreenBoundaryDomain Ω D` (`main.tex:1475-1479`). -/
theorem nonlocal_material_weak_second_law
    {Ω : Set Vec3} {D : MeasureTheory.GaussGreenBundle 3}
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (hΩ_meas : MeasurableSet Ω)
    {ρR σ ζ : Vec3 → ℝ} {kR : Vec3 → Vec3}
    (hkR : ContDiff ℝ 1 kR)
    (hρζ_int : IntegrableOn (fun x ↦ ρR x * ζ x) Ω volume)
    (hdecomp : ∀ x ∈ Ω, ρR x * σ x = ρR x * ζ x + divVec3 kR x)
    (hbc : ∀ x ∈ D.boundarySet, ⟪kR x, D.outwardNormal x⟫_ℝ = 0)
    (hρR : ∀ x ∈ Ω, 0 ≤ ρR x)
    (hζ : ∀ x ∈ Ω, 0 ≤ ζ x) :
    (∫ x in Ω, divVec3 kR x ∂volume) = 0 ∧
      (∫ x in Ω, ρR x * σ x ∂volume) = (∫ x in Ω, ρR x * ζ x ∂volume) ∧
      0 ≤ ∫ x in Ω, ρR x * σ x ∂volume := by
  have hneg_kR : ContDiff ℝ 1 (fun x ↦ -kR x) := hkR.neg
  have hdiv_neg : ∀ x, divVec3 (fun y ↦ -kR y) x = -divVec3 kR x := by
    intro x
    simp only [divVec3_apply, partialScalar3_def]
    have hfd : ∀ j : Fin 3,
        fderiv ℝ (fun y ↦ (-kR y) j) x (EuclideanSpace.single j 1) =
          -fderiv ℝ (fun y ↦ kR y j) x (EuclideanSpace.single j 1) := by
      intro j
      have hd : DifferentiableAt ℝ (fun y ↦ kR y j) x :=
        (hasFDerivAt_coord3 j (kR x)).differentiableAt.comp x
          ((hkR.contDiffAt (x := x)).differentiableAt (by simp))
      have hfn : (fun y ↦ (-kR y) j) = -(fun y ↦ kR y j) := by ext y; simp
      rw [hfn, hd.hasFDerivAt.neg.fderiv, neg_apply]
    simp_rw [hfd, Finset.sum_neg_distrib]
  have hdecomp' : ∀ x ∈ Ω, ρR x * σ x = ρR x * ζ x - divVec3 (fun y ↦ -kR y) x := by
    intro x hx; rw [hdiv_neg, sub_neg_eq_add]; exact hdecomp x hx
  have hbc' : ∀ x ∈ D.boundarySet, ⟪-kR x, D.outwardNormal x⟫_ℝ = 0 := by
    intro x hx; rw [inner_neg_left, hbc x hx, neg_zero]
  rcases nonlocal_strong_implies_weak_second_law hD hΩ_meas hneg_kR hρζ_int hdecomp' hbc' hρR hζ
    with ⟨hdiv0, hint_eq, hnonneg⟩
  have hdiv_kR0 : (∫ x in Ω, divVec3 kR x ∂volume) = 0 := by
    have hneg_int : (∫ x in Ω, -divVec3 kR x ∂volume) = 0 := by
      convert hdiv0 using 2; ext x; exact (hdiv_neg x).symm
    rw [MeasureTheory.integral_neg, neg_eq_zero] at hneg_int; exact hneg_int
  exact ⟨hdiv_kR0, hint_eq, hint_eq ▸ hnonneg⟩

/-! ### Section 6.2 & 6.1: Rate-Type and Basic Nonlocal Coleman--Noll Reductions -/

/-- Chain-rule expansion of $\psi(\theta, \mathbf{q}_{\mathrm{R}}, \nabla_{\mathrm{R}}\theta,
\dot{\mathbf{q}}_{\mathrm{R}}, \nabla_{\mathrm{R}}\mathbf{q}_{\mathrm{R}})$
(`main.tex:1523-1529`). -/
theorem nonlocal_rate_clausius_duhem_substitution
    {ψ : ℝ → Vec3 → Vec3 → Vec3 → Mat3 → ℝ}
    {θ : Vec3 → ℝ → ℝ} {qR : Vec3 → ℝ → Vec3}
    {ρR η ζ divkR : ℝ} {X : Vec3} {t : ℝ}
    (hθ_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ θ p.1 p.2) (X, t))
    (hqR_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ qR p.1 p.2) (X, t))
    (hqR_ddot_diff : DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ qR X u) s) t)
    (hψ_diff : DifferentiableAt ℝ
      (fun p : ℝ × Vec3 × Vec3 × Vec3 × Mat3 ↦ ψ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (θ X t, qR X t, gradScalar3 (fun Y ↦ θ Y t) X,
        deriv (fun s ↦ qR X s) t, vecGrad3 (fun Y ↦ qR Y t) X))
    (hCD : ρR * (deriv (fun s ↦
        ψ (θ X s) (qR X s) (gradScalar3 (fun Y ↦ θ Y s) X)
          (deriv (fun u ↦ qR X u) s) (vecGrad3 (fun Y ↦ qR Y s) X)) t +
        η * deriv (fun s ↦ θ X s) t) +
      (θ X t)⁻¹ * ⟪qR X t, gradScalar3 (fun Y ↦ θ Y t) X⟫_ℝ +
      θ X t * divkR = -ρR * θ X t * ζ) :
    let θ₀ := θ X t
    let qR₀ := qR X t
    let g₀ := gradScalar3 (fun Y ↦ θ Y t) X
    let qR_dot := deriv (fun s ↦ qR X s) t
    let Gq₀ := vecGrad3 (fun Y ↦ qR Y t) X
    let θ_dot := deriv (fun s ↦ θ X s) t
    let g_dot := gradScalar3 (fun Y ↦ deriv (fun s ↦ θ Y s) t) X
    let qR_ddot := deriv (fun s ↦ deriv (fun u ↦ qR X u) s) t
    let Gq_dot := vecGrad3 (fun Y ↦ deriv (fun s ↦ qR Y s) t) X
    ρR * (deriv (fun τ ↦ ψ τ qR₀ g₀ qR_dot Gq₀) θ₀ + η) * θ_dot +
      ρR * ⟪gradScalar3 (fun q' ↦ ψ θ₀ q' g₀ qR_dot Gq₀) qR₀, qR_dot⟫_ℝ +
      ρR * ⟪gradScalar3 (fun g' ↦ ψ θ₀ qR₀ g' qR_dot Gq₀) g₀, g_dot⟫_ℝ +
      ρR * ⟪gradScalar3 (fun qd' ↦ ψ θ₀ qR₀ g₀ qd' Gq₀) qR_dot, qR_ddot⟫_ℝ +
      ρR * frobeniusInner (gradMat3 (fun G' ↦ ψ θ₀ qR₀ g₀ qR_dot G') Gq₀) Gq_dot +
      θ₀⁻¹ * ⟪qR₀, g₀⟫_ℝ + θ₀ * divkR = -ρR * θ₀ * ζ := by
  intro θ₀ qR₀ g₀ qR_dot Gq₀ θ_dot g_dot qR_ddot Gq_dot
  have hθ_t : DifferentiableAt ℝ (fun s ↦ θ X s) t := time_deriv_of_c2_spacetime hθ_C2
  have hqR_t : DifferentiableAt ℝ (fun s ↦ qR X s) t :=
    ((hqR_C2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t X).prodMk (hasDerivAt_id t))).differentiableAt
  have hg_deriv : HasDerivAt (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) g_dot t :=
    deriv_gradScalar3_comm hθ_C2
  have hGq_deriv : HasDerivAt (fun s ↦ vecGrad3 (fun Y ↦ qR Y s) X) Gq_dot t :=
    deriv_vecGrad3_comm hqR_C2
  let d34 := hqR_ddot_diff.prodMk hGq_deriv.differentiableAt
  let d234 := hg_deriv.differentiableAt.prodMk d34
  let d1234 := hqR_t.prodMk d234
  rcases deriv_comp_prod2 (F := fun τ (p : Vec3 × Vec3 × Vec3 × Mat3) ↦
    ψ τ p.1 p.2.1 p.2.2.1 p.2.2.2) hψ_diff hθ_t d1234 with ⟨hr1, hd1⟩
  rcases deriv_comp_prod2 (F := fun q' (p : Vec3 × Vec3 × Mat3) ↦
    ψ θ₀ q' p.1 p.2.1 p.2.2) hr1 hqR_t d234 with ⟨hr2, hd2⟩
  rcases deriv_comp_prod2 (F := fun g' (p : Vec3 × Mat3) ↦
    ψ θ₀ qR₀ g' p.1 p.2) hr2 hg_deriv.differentiableAt d34 with ⟨hr3, hd3⟩
  rcases deriv_comp_prod2 (F := fun qd' G' ↦
    ψ θ₀ qR₀ g₀ qd' G') hr3 hqR_ddot_diff hGq_deriv.differentiableAt with ⟨hr4, hd4⟩
  have hd5 : deriv (fun s ↦ ψ θ₀ qR₀ g₀ qR_dot (vecGrad3 (fun Y ↦ qR Y s) X)) t =
      fderiv ℝ (fun G' ↦ ψ θ₀ qR₀ g₀ qR_dot G') Gq₀ Gq_dot :=
    (HasFDerivAt.comp_hasDerivAt t hr4.hasFDerivAt hGq_deriv).deriv
  have hd_total :
      deriv (fun s ↦
        ψ (θ X s) (qR X s) (gradScalar3 (fun Y ↦ θ Y s) X)
          (deriv (fun u ↦ qR X u) s) (vecGrad3 (fun Y ↦ qR Y s) X)) t =
        deriv (fun τ ↦ ψ τ qR₀ g₀ qR_dot Gq₀) θ₀ * θ_dot +
          ⟪gradScalar3 (fun q' ↦ ψ θ₀ q' g₀ qR_dot Gq₀) qR₀, qR_dot⟫_ℝ +
          ⟪gradScalar3 (fun g' ↦ ψ θ₀ qR₀ g' qR_dot Gq₀) g₀, g_dot⟫_ℝ +
          ⟪gradScalar3 (fun qd' ↦ ψ θ₀ qR₀ g₀ qd' Gq₀) qR_dot, qR_ddot⟫_ℝ +
          frobeniusInner (gradMat3 (fun G' ↦ ψ θ₀ qR₀ g₀ qR_dot G') Gq₀) Gq_dot := by
    dsimp only [θ₀, qR₀, g₀, qR_dot, Gq₀, θ_dot, qR_ddot] at hd1 hd2 hd3 hd4 hd5 ⊢
    rw [hd1, hd2, hd3, hd4, hd5, fderiv_real_scalar_apply, hg_deriv.deriv]
    simp only [frobeniusInner_gradMat3_left, inner_gradScalar3_left, add_assoc]
  rw [hd_total] at hCD; dsimp only [θ₀, qR₀, g₀, qR_dot, θ_dot] at hCD ⊢; linarith [hCD]

/-- **Coleman--Noll characterization for rate-type nonlocal models** (`main.tex:1523-1534`,
`\eqref{eq:ine0_nl}`): on $\Sigma_{\mathrm{R}} = (\theta, \mathbf{q}_{\mathrm{R}},
\nabla_{\mathrm{R}}\theta, \dot{\mathbf{q}}_{\mathrm{R}},
\nabla_{\mathrm{R}}\mathbf{q}_{\mathrm{R}})$, arbitrariness of rates yields
$\psi = \psi(\theta, \mathbf{q}_{\mathrm{R}})$, $\eta = -\partial_\theta\psi$, and
`\eqref{eq:ine0_nl}`. -/
theorem nonlocal_rate_coleman_noll_iff
    {ψ : ℝ → Vec3 → Vec3 → Vec3 → Mat3 → ℝ}
    {ρR θ η ζ divkR : ℝ} {qR g qR_dot : Vec3} {Gq : Mat3}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hζ : 0 ≤ ζ) :
    (∀ (θ_dot : ℝ) (g_dot qR_ddot : Vec3) (Gq_dot : Mat3),
      ρR * (deriv (fun τ ↦ ψ τ qR g qR_dot Gq) θ + η) * θ_dot +
        ρR * ⟪gradScalar3 (fun q' ↦ ψ θ q' g qR_dot Gq) qR, qR_dot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun g' ↦ ψ θ qR g' qR_dot Gq) g, g_dot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun qd' ↦ ψ θ qR g qd' Gq) qR_dot, qR_ddot⟫_ℝ +
        ρR * frobeniusInner (gradMat3 (fun G' ↦ ψ θ qR g qR_dot G') Gq) Gq_dot +
        θ⁻¹ * ⟪qR, g⟫_ℝ + θ * divkR = -ρR * θ * ζ) ↔
      gradScalar3 (fun g' ↦ ψ θ qR g' qR_dot Gq) g = 0 ∧
        gradScalar3 (fun qd' ↦ ψ θ qR g qd' Gq) qR_dot = 0 ∧
        gradMat3 (fun G' ↦ ψ θ qR g qR_dot G') Gq = 0 ∧
        η = -deriv (fun τ ↦ ψ τ qR g qR_dot Gq) θ ∧
        ρR * ⟪gradScalar3 (fun q' ↦ ψ θ q' g qR_dot Gq) qR, qR_dot⟫_ℝ +
          θ⁻¹ * ⟪qR, g⟫_ℝ + θ * divkR = -ρR * θ * ζ ∧
        -ρR * θ * ζ ≤ 0 := by
  have hneg : -ρR * θ * ζ ≤ 0 := by
    have hp : 0 ≤ ρR * θ * ζ := mul_nonneg (mul_nonneg (le_of_lt hρR) (le_of_lt hθ)) hζ; linarith
  let const_lhs := ρR * ⟪gradScalar3 (fun q' ↦ ψ θ q' g qR_dot Gq) qR, qR_dot⟫_ℝ +
    θ⁻¹ * ⟪qR, g⟫_ℝ + θ * divkR
  have hlin := linear_four_rates_zero_iff (ρR := ρR)
    (c_θ := deriv (fun τ ↦ ψ τ qR g qR_dot Gq) θ + η)
    (const_lhs := const_lhs) (rhs := -ρR * θ * ζ)
    (u₁ := gradScalar3 (fun g' ↦ ψ θ qR g' qR_dot Gq) g)
    (u₂ := gradScalar3 (fun qd' ↦ ψ θ qR g qd' Gq) qR_dot)
    (M₁ := gradMat3 (fun G' ↦ ψ θ qR g qR_dot G') Gq) hρR
  constructor
  · intro hall
    have hall' : ∀ θ_dot g_dot qR_ddot Gq_dot,
        ρR * (deriv (fun τ ↦ ψ τ qR g qR_dot Gq) θ + η) * θ_dot +
          ρR * ⟪gradScalar3 (fun g' ↦ ψ θ qR g' qR_dot Gq) g, g_dot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun qd' ↦ ψ θ qR g qd' Gq) qR_dot, qR_ddot⟫_ℝ +
          ρR * frobeniusInner (gradMat3 (fun G' ↦ ψ θ qR g qR_dot G') Gq) Gq_dot +
          const_lhs = -ρR * θ * ζ := by
      intro θ_dot g_dot qR_ddot Gq_dot; dsimp only [const_lhs]
      linarith [hall θ_dot g_dot qR_ddot Gq_dot]
    rcases hlin.mp hall' with ⟨hg, hqd, hG, hc, hred⟩
    exact ⟨hg, hqd, hG, by linarith, hred, hneg⟩
  · rintro ⟨hg, hqd, hG, hη, hred, _⟩ θ_dot g_dot qR_ddot Gq_dot
    have hc : deriv (fun τ ↦ ψ τ qR g qR_dot Gq) θ + η = 0 := by linarith
    have h := hlin.mpr ⟨hg, hqd, hG, hc, hred⟩ θ_dot g_dot qR_ddot Gq_dot
    dsimp only [const_lhs] at h; linarith

/-- State-variable reduction $\psi = \psi(\theta, \mathbf{q}_{\mathrm{R}})$ (`main.tex:1531`). -/
theorem nonlocal_rate_psi_independent
    {ψ : ℝ → Vec3 → Vec3 → Vec3 → Mat3 → ℝ} {θ : ℝ} {qR : Vec3}
    (hg_diff : ∀ qR_dot Gq, Differentiable ℝ (fun g ↦ ψ θ qR g qR_dot Gq))
    (hqd_diff : ∀ g Gq, Differentiable ℝ (fun qR_dot ↦ ψ θ qR g qR_dot Gq))
    (hG_diff : ∀ g qR_dot, Differentiable ℝ (fun Gq ↦ ψ θ qR g qR_dot Gq))
    (hg_zero : ∀ g qR_dot Gq, gradScalar3 (fun g' ↦ ψ θ qR g' qR_dot Gq) g = 0)
    (hqd_zero : ∀ g qR_dot Gq, gradScalar3 (fun qd' ↦ ψ θ qR g qd' Gq) qR_dot = 0)
    (hG_zero : ∀ g qR_dot Gq, gradMat3 (fun G' ↦ ψ θ qR g qR_dot G') Gq = 0)
    (g₁ g₂ : Vec3) (qd₁ qd₂ : Vec3) (G₁ G₂ : Mat3) :
    ψ θ qR g₁ qd₁ G₁ = ψ θ qR g₂ qd₂ G₂ := by
  have h1 : ψ θ qR g₁ qd₁ G₁ = ψ θ qR g₂ qd₁ G₁ :=
    is_const_of_fderiv_eq_zero (hg_diff qd₁ G₁)
      (fun g ↦ (gradScalar3_eq_zero_iff_fderiv_eq_zero _ g).mp (hg_zero g qd₁ G₁)) g₁ g₂
  have h2 : ψ θ qR g₂ qd₁ G₁ = ψ θ qR g₂ qd₂ G₁ :=
    is_const_of_fderiv_eq_zero (hqd_diff g₂ G₁)
      (fun qd ↦ (gradScalar3_eq_zero_iff_fderiv_eq_zero _ qd).mp (hqd_zero g₂ qd G₁)) qd₁ qd₂
  have h3 : ψ θ qR g₂ qd₂ G₁ = ψ θ qR g₂ qd₂ G₂ :=
    is_const_of_fderiv_eq_zero (hG_diff g₂ qd₂)
      (fun Gq ↦ (gradMat3_eq_zero_iff_fderiv_eq_zero _ Gq).mp (hG_zero g₂ qd₂ Gq)) G₁ G₂
  exact h1.trans (h2.trans h3)

/-- Chain-rule expansion of $\psi(\theta, \mathbf{q}_{\mathrm{R}}, \nabla_{\mathrm{R}}\theta,
\nabla_{\mathrm{R}}\mathbf{q}_{\mathrm{R}})$ (`main.tex:1484-1494`). -/
theorem nonlocal_basic_clausius_duhem_substitution
    {ψ : ℝ → Vec3 → Vec3 → Mat3 → ℝ}
    {θ : Vec3 → ℝ → ℝ} {qR : Vec3 → ℝ → Vec3}
    {ρR η ζ divkR : ℝ} {X : Vec3} {t : ℝ}
    (hθ_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ θ p.1 p.2) (X, t))
    (hqR_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ qR p.1 p.2) (X, t))
    (hψ_diff : DifferentiableAt ℝ
      (fun p : ℝ × Vec3 × Vec3 × Mat3 ↦ ψ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (θ X t, qR X t, gradScalar3 (fun Y ↦ θ Y t) X, vecGrad3 (fun Y ↦ qR Y t) X))
    (hCD : ρR * (deriv (fun s ↦
        ψ (θ X s) (qR X s) (gradScalar3 (fun Y ↦ θ Y s) X) (vecGrad3 (fun Y ↦ qR Y s) X)) t +
        η * deriv (fun s ↦ θ X s) t) +
      (θ X t)⁻¹ * ⟪qR X t, gradScalar3 (fun Y ↦ θ Y t) X⟫_ℝ +
      θ X t * divkR = -ρR * θ X t * ζ) :
    let θ₀ := θ X t
    let qR₀ := qR X t
    let g₀ := gradScalar3 (fun Y ↦ θ Y t) X
    let Gq₀ := vecGrad3 (fun Y ↦ qR Y t) X
    let θ_dot := deriv (fun s ↦ θ X s) t
    let qR_dot := deriv (fun s ↦ qR X s) t
    let g_dot := gradScalar3 (fun Y ↦ deriv (fun s ↦ θ Y s) t) X
    let Gq_dot := vecGrad3 (fun Y ↦ deriv (fun s ↦ qR Y s) t) X
    ρR * (deriv (fun τ ↦ ψ τ qR₀ g₀ Gq₀) θ₀ + η) * θ_dot +
      ρR * ⟪gradScalar3 (fun q' ↦ ψ θ₀ q' g₀ Gq₀) qR₀, qR_dot⟫_ℝ +
      ρR * ⟪gradScalar3 (fun g' ↦ ψ θ₀ qR₀ g' Gq₀) g₀, g_dot⟫_ℝ +
      ρR * frobeniusInner (gradMat3 (fun G' ↦ ψ θ₀ qR₀ g₀ G') Gq₀) Gq_dot +
      θ₀⁻¹ * ⟪qR₀, g₀⟫_ℝ + θ₀ * divkR = -ρR * θ₀ * ζ := by
  have hγ : ContDiffAt ℝ 2 (fun s ↦ qR X s) t :=
    hqR_C2.comp t (contDiff_const.prodMk contDiff_id).contDiffAt
  have hopen_γ : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u ↦ qR X u) s :=
    (hγ.eventually (by simp)).mp
      (Filter.Eventually.of_forall fun s hs ↦ hs.differentiableAt (by simp))
  have hev_γ : (fun s ↦ deriv (fun u ↦ qR X u) s) =ᶠ[nhds t]
      fun s ↦ fderiv ℝ (fun u ↦ qR X u) s 1 := by
    filter_upwards [hopen_γ] with s hs
    exact (fderiv_apply_one_eq_deriv).symm
  have hqR_ddot_diff : DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ qR X u) s) t :=
    ((hγ.hasFDerivAt_fderiv_apply le_rfl (1 : ℝ)).differentiableAt).congr_of_eventuallyEq hev_γ
  let proj : (ℝ × Vec3 × Vec3 × Vec3 × Mat3) → (ℝ × Vec3 × Vec3 × Mat3) :=
    fun p ↦ (p.1, p.2.1, p.2.2.1, p.2.2.2.2)
  have hproj_diff : Differentiable ℝ proj :=
    differentiable_fst.prodMk (differentiable_snd.fst.prodMk
      (differentiable_snd.snd.fst.prodMk differentiable_snd.snd.snd.snd))
  have hcomp_diff : DifferentiableAt ℝ
      (fun p : ℝ × Vec3 × Vec3 × Vec3 × Mat3 ↦ ψ p.1 p.2.1 p.2.2.1 p.2.2.2.2)
      (θ X t, qR X t, gradScalar3 (fun Y ↦ θ Y t) X,
        deriv (fun s ↦ qR X s) t, vecGrad3 (fun Y ↦ qR Y t) X) := by
    exact hψ_diff.comp (θ X t, qR X t, gradScalar3 (fun Y ↦ θ Y t) X,
      deriv (fun s ↦ qR X s) t, vecGrad3 (fun Y ↦ qR Y t) X) hproj_diff.differentiableAt
  have hsub := nonlocal_rate_clausius_duhem_substitution
    (ψ := fun τ q g _ Gq ↦ ψ τ q g Gq) hθ_C2 hqR_C2 hqR_ddot_diff hcomp_diff hCD
  have hqd0 : gradScalar3 (fun _ : Vec3 ↦ ψ (θ X t) (qR X t)
      (gradScalar3 (fun Y ↦ θ Y t) X) (vecGrad3 (fun Y ↦ qR Y t) X))
      (deriv (fun s ↦ qR X s) t) = 0 :=
    (gradScalar3_eq_zero_iff_fderiv_eq_zero _ _).mpr (hasFDerivAt_const _ _).fderiv
  dsimp only at hsub; rw [hqd0, inner_zero_left, mul_zero, add_zero] at hsub; exact hsub

/-- **Coleman--Noll characterization for basic nonlocal models** (`main.tex:1484-1498`,
`\eqref{eq:ine_nl}`): arbitrariness of rates yields $\psi = \psi(\theta)$,
$\eta = -\partial_\theta \psi$, and $\theta^{-2} \mathbf{q}_{\mathrm{R}} \cdot
\nabla_{\mathrm{R}}\theta + \nabla_{\mathrm{R}} \cdot \mathbf{k}_{\mathrm{R}} =
-\rho_{\mathrm{R}} \zeta \le 0$. -/
theorem nonlocal_basic_coleman_noll_iff
    {ψ : ℝ → Vec3 → Vec3 → Mat3 → ℝ}
    {ρR θ η ζ divkR : ℝ} {qR g : Vec3} {Gq : Mat3}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hζ : 0 ≤ ζ) :
    (∀ (θ_dot : ℝ) (qR_dot g_dot : Vec3) (Gq_dot : Mat3),
      ρR * (deriv (fun τ ↦ ψ τ qR g Gq) θ + η) * θ_dot +
        ρR * ⟪gradScalar3 (fun q' ↦ ψ θ q' g Gq) qR, qR_dot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun g' ↦ ψ θ qR g' Gq) g, g_dot⟫_ℝ +
        ρR * frobeniusInner (gradMat3 (fun G' ↦ ψ θ qR g G') Gq) Gq_dot +
        θ⁻¹ * ⟪qR, g⟫_ℝ + θ * divkR = -ρR * θ * ζ) ↔
      gradScalar3 (fun q' ↦ ψ θ q' g Gq) qR = 0 ∧
        gradScalar3 (fun g' ↦ ψ θ qR g' Gq) g = 0 ∧
        gradMat3 (fun G' ↦ ψ θ qR g G') Gq = 0 ∧
        η = -deriv (fun τ ↦ ψ τ qR g Gq) θ ∧
        (θ ^ 2)⁻¹ * ⟪qR, g⟫_ℝ + divkR = -ρR * ζ ∧
        -ρR * ζ ≤ 0 := by
  have hθne : θ ≠ 0 := ne_of_gt hθ
  have hneg : -ρR * ζ ≤ 0 := by
    have hp : 0 ≤ ρR * ζ := mul_nonneg (le_of_lt hρR) hζ; linarith
  have hdiv_iff : θ⁻¹ * ⟪qR, g⟫_ℝ + θ * divkR = -ρR * θ * ζ ↔
      (θ ^ 2)⁻¹ * ⟪qR, g⟫_ℝ + divkR = -ρR * ζ := by
    constructor
    · intro h
      have h1 : (θ ^ 2)⁻¹ * ⟪qR, g⟫_ℝ + divkR = θ⁻¹ * (θ⁻¹ * ⟪qR, g⟫_ℝ + θ * divkR) := by
        field_simp [hθne]
      rw [h1, h]; field_simp [hθne]
    · intro h
      have h1 : θ⁻¹ * ⟪qR, g⟫_ℝ + θ * divkR = θ * ((θ ^ 2)⁻¹ * ⟪qR, g⟫_ℝ + divkR) := by
        field_simp [hθne]
      rw [h1, h]; ring
  have hlin := linear_four_rates_zero_iff (ρR := ρR)
    (c_θ := deriv (fun τ ↦ ψ τ qR g Gq) θ + η)
    (const_lhs := θ⁻¹ * ⟪qR, g⟫_ℝ + θ * divkR) (rhs := -ρR * θ * ζ)
    (u₁ := gradScalar3 (fun q' ↦ ψ θ q' g Gq) qR)
    (u₂ := gradScalar3 (fun g' ↦ ψ θ qR g' Gq) g)
    (M₁ := gradMat3 (fun G' ↦ ψ θ qR g G') Gq) hρR
  constructor
  · intro hall
    have hall' : ∀ θ_dot qR_dot g_dot Gq_dot,
        ρR * (deriv (fun τ ↦ ψ τ qR g Gq) θ + η) * θ_dot +
          ρR * ⟪gradScalar3 (fun q' ↦ ψ θ q' g Gq) qR, qR_dot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun g' ↦ ψ θ qR g' Gq) g, g_dot⟫_ℝ +
          ρR * frobeniusInner (gradMat3 (fun G' ↦ ψ θ qR g G') Gq) Gq_dot +
          (θ⁻¹ * ⟪qR, g⟫_ℝ + θ * divkR) = -ρR * θ * ζ := by
      intro θ_dot qR_dot g_dot Gq_dot; linarith [hall θ_dot qR_dot g_dot Gq_dot]
    rcases hlin.mp hall' with ⟨hq, hg, hG, hc, h0⟩
    exact ⟨hq, hg, hG, by linarith, hdiv_iff.mp h0, hneg⟩
  · rintro ⟨hq, hg, hG, hη, hred, _⟩ θ_dot qR_dot g_dot Gq_dot
    have h := hlin.mpr ⟨hq, hg, hG, by linarith, hdiv_iff.mpr hred⟩ θ_dot qR_dot g_dot Gq_dot
    linarith

/-- State-variable reduction $\psi = \psi(\theta)$ for basic nonlocal models (`main.tex:1496`). -/
theorem nonlocal_basic_psi_independent
    {ψ : ℝ → Vec3 → Vec3 → Mat3 → ℝ} {θ : ℝ}
    (hq_diff : ∀ g Gq, Differentiable ℝ (fun q ↦ ψ θ q g Gq))
    (hg_diff : ∀ q Gq, Differentiable ℝ (fun g ↦ ψ θ q g Gq))
    (hG_diff : ∀ q g, Differentiable ℝ (fun Gq ↦ ψ θ q g Gq))
    (hq_zero : ∀ q g Gq, gradScalar3 (fun q' ↦ ψ θ q' g Gq) q = 0)
    (hg_zero : ∀ q g Gq, gradScalar3 (fun g' ↦ ψ θ q g' Gq) g = 0)
    (hG_zero : ∀ q g Gq, gradMat3 (fun G' ↦ ψ θ q g G') Gq = 0)
    (q₁ q₂ : Vec3) (g₁ g₂ : Vec3) (G₁ G₂ : Mat3) :
    ψ θ q₁ g₁ G₁ = ψ θ q₂ g₂ G₂ := by
  have h1 : ψ θ q₁ g₁ G₁ = ψ θ q₂ g₁ G₁ :=
    is_const_of_fderiv_eq_zero (hq_diff g₁ G₁)
      (fun q ↦ (gradScalar3_eq_zero_iff_fderiv_eq_zero _ q).mp (hq_zero q g₁ G₁)) q₁ q₂
  have h2 := nonlocal_rate_psi_independent (ψ := fun τ _ g qd Gq ↦ ψ τ q₂ g Gq) (qR := 0)
    (fun _ Gq ↦ hg_diff q₂ Gq) (fun _ _ ↦ differentiable_const _)
    (fun g _ ↦ hG_diff q₂ g) (fun g _ Gq ↦ hg_zero q₂ g Gq)
    (fun _ _ _ ↦ (gradScalar3_eq_zero_iff_fderiv_eq_zero _ _).mpr (hasFDerivAt_const _ _).fderiv)
    (fun g _ Gq ↦ hG_zero q₂ g Gq) g₁ g₂ 0 0 G₁ G₂
  exact h1.trans h2

/-! ### Section 6.1 & 6.2.1: Guyer--Krumhansl Extra Flux & Nonlocal Fourier Consistency -/

/-- Extra entropy flux $\mathbf{k}_{\mathrm{R}} = -\ell^2 [\mathbf{q}_{\mathrm{R}}
\nabla_{\mathrm{R}}\mathbf{q}_{\mathrm{R}} + 2(\nabla_{\mathrm{R}}\cdot\mathbf{q}_{\mathrm{R}})
\mathbf{q}_{\mathrm{R}}]$ (`main.tex:1507, 1562`). -/
noncomputable def guyerKrumhanslExtraFlux (ℓ : ℝ) (qR : Vec3 → Vec3) (X : Vec3) : Vec3 :=
  -(ℓ ^ 2) • (vecConvectiveGrad3 qR X + (2 * divVec3 qR X) • qR X)

lemma guyerKrumhanslExtraFlux_def (ℓ : ℝ) (qR : Vec3 → Vec3) (X : Vec3) :
    guyerKrumhanslExtraFlux ℓ qR X =
      -(ℓ ^ 2) • (vecConvectiveGrad3 qR X + (2 * divVec3 qR X) • qR X) := by rfl

@[simp, grind =]
lemma guyerKrumhanslExtraFlux_apply (ℓ : ℝ) (qR : Vec3 → Vec3) (X : Vec3) (j : Fin 3) :
    guyerKrumhanslExtraFlux ℓ qR X j =
      -(ℓ ^ 2) * (vecConvectiveGrad3 qR X j + 2 * divVec3 qR X * qR X j) := by
  simp [guyerKrumhanslExtraFlux_def]; ring

/-- **Vector calculus divergence identity for the Guyer--Krumhansl extra entropy flux**
(`main.tex:1511, 1567`). -/
theorem div_guyerk_extra_flux (ℓ : ℝ) {qR : Vec3 → Vec3} {X : Vec3}
    (hqR : ContDiffAt ℝ 2 qR X) :
    divVec3 (guyerKrumhanslExtraFlux ℓ qR) X =
      -(ℓ ^ 2) * (frobeniusInner (vecGrad3 qR X) (vecGrad3 qR X) +
        2 * (divVec3 qR X) ^ 2 +
        ⟪laplacianVec3 qR X + (2 : ℝ) • gradScalar3 (divVec3 qR) X, qR X⟫_ℝ) := by
  have hqi := vec_coord_diff (hqR.differentiableAt (by simp))
  have hp := vec_partial_diff hqR
  have hdiv_diff := differentiableAt_divVec3 hqR
  have hterm : ∀ j : Fin 3,
      partialScalar3 j (fun Y ↦ guyerKrumhanslExtraFlux ℓ qR Y j) X =
        -(ℓ ^ 2) *
          ((∑ i : Fin 3,
              (partialScalar3 j (fun Y ↦ qR Y i) X * partialScalar3 j (fun Y ↦ qR Y i) X +
              qR X i * partialScalar3 j (partialScalar3 j (fun Y ↦ qR Y i)) X)) +
            2 * (partialScalar3 j (divVec3 qR) X * qR X j +
              divVec3 qR X * partialScalar3 j (fun Y ↦ qR Y j) X)) := by
    intro j
    have hconv_diff := differentiableAt_vecConvectiveGrad3 hqR j
    have hdivq_diff : DifferentiableAt ℝ (fun Y ↦ 2 * divVec3 qR Y * qR Y j) X :=
      ((differentiableAt_const (2 : ℝ)).mul hdiv_diff).mul (hqi j)
    have hfn : (fun Y ↦ guyerKrumhanslExtraFlux ℓ qR Y j) =
        fun Y ↦ -(ℓ ^ 2) * (vecConvectiveGrad3 qR Y j + 2 * divVec3 qR Y * qR Y j) := by
      ext Y; simp [guyerKrumhanslExtraFlux_apply]
    rw [hfn, partialScalar3_smul j (-(ℓ ^ 2))
      (f := fun Y ↦ vecConvectiveGrad3 qR Y j + 2 * divVec3 qR Y * qR Y j)
      (hconv_diff.add hdivq_diff), partialScalar3_add j hconv_diff hdivq_diff]
    have hconv_d : partialScalar3 j (fun Y ↦ vecConvectiveGrad3 qR Y j) X =
        ∑ i : Fin 3, (partialScalar3 j (fun Y ↦ qR Y i) X * partialScalar3 j (fun Y ↦ qR Y i) X +
          qR X i * partialScalar3 j (partialScalar3 j (fun Y ↦ qR Y i)) X) := by
      have hfn2 : (fun Y ↦ vecConvectiveGrad3 qR Y j) =
          fun Y ↦ ∑ i ∈ (Finset.univ : Finset (Fin 3)),
            qR Y i * partialScalar3 j (fun Z ↦ qR Z i) Y := by
        ext Y; simp [vecConvectiveGrad3_apply]
      rw [hfn2, partialScalar3_sum Finset.univ
        (f := fun i Y ↦ qR Y i * partialScalar3 j (fun Z ↦ qR Z i) Y) j
        (fun i _ ↦ (hqi i).mul (hp i j))]
      refine Finset.sum_congr rfl fun i _ ↦ partialScalar3_mul j (hqi i) (hp i j)
    have hdivq_d : partialScalar3 j (fun Y ↦ 2 * divVec3 qR Y * qR Y j) X =
        2 * (partialScalar3 j (divVec3 qR) X * qR X j +
          divVec3 qR X * partialScalar3 j (fun Y ↦ qR Y j) X) := by
      have hfn3 : (fun Y ↦ 2 * divVec3 qR Y * qR Y j) =
          fun Y ↦ 2 * (divVec3 qR Y * qR Y j) := by ext Y; ring
      rw [hfn3, partialScalar3_smul j 2 (f := fun Y ↦ divVec3 qR Y * qR Y j)
        (hdiv_diff.mul (hqi j)), partialScalar3_mul j hdiv_diff (hqi j)]
    rw [hconv_d, hdivq_d]
  rw [divVec3_apply]; simp_rw [hterm, ← Finset.mul_sum]; congr 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hfrob : (∑ i : Fin 3, ∑ j : Fin 3,
      partialScalar3 j (fun Y ↦ qR Y i) X * partialScalar3 j (fun Y ↦ qR Y i) X) =
      frobeniusInner (vecGrad3 qR X) (vecGrad3 qR X) := by
    rw [frobeniusInner_eq_sum]; simp [vecGrad3_apply]
  have hlap : (∑ j : Fin 3, ∑ i : Fin 3,
      qR X i * partialScalar3 j (partialScalar3 j (fun Y ↦ qR Y i)) X) =
      ⟪laplacianVec3 qR X, qR X⟫_ℝ := by
    rw [Finset.sum_comm]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      laplacianVec3_apply, laplacianScalar3_apply, Finset.mul_sum]
  have hgraddiv : (∑ j : Fin 3, partialScalar3 j (divVec3 qR) X * qR X j) =
      ⟪gradScalar3 (divVec3 qR) X, qR X⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [gradScalar3_apply]; ring
  rw [hfrob, hlap, hgraddiv, ← divVec3_apply, inner_add_left, real_inner_smul_left]; ring

/-- **Thermodynamic consistency of the nonlocal Fourier law** (`main.tex:1503-1519`,
`\eqref{eq:nlFourier}`, `\eqref{eq:nl_F_diss}`, `\eqref{eq:intemedia}`). -/
theorem nonlocal_fourier_consistency
    {ρR θ κ lamSq ℓ ζ : ℝ} {qR : Vec3 → Vec3} {gradθ : Vec3} {X : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hκ : κ ≠ 0) (hlam : lamSq ≠ 0)
    (hqR : ContDiffAt ℝ 2 qR X)
    (hnlF : qR X = -(κ • gradθ) +
      lamSq • (laplacianVec3 qR X + (2 : ℝ) • gradScalar3 (divVec3 qR) X))
    (hζ_eq : ρR * ζ = (ℓ ^ 2 / lamSq) * ⟪qR X, qR X⟫_ℝ +
      ℓ ^ 2 * (frobeniusInner (vecGrad3 qR X) (vecGrad3 qR X) + 2 * (divVec3 qR X) ^ 2)) :
    let L_GK := laplacianVec3 qR X + (2 : ℝ) • gradScalar3 (divVec3 qR) X
    ((θ ^ 2)⁻¹ * ⟪qR X, gradθ⟫_ℝ + divVec3 (guyerKrumhanslExtraFlux ℓ qR) X + ρR * ζ =
      ((κ * θ ^ 2)⁻¹ - ℓ ^ 2 / lamSq) * ⟪qR X, -qR X + lamSq • L_GK⟫_ℝ) ∧
    (κ = lamSq / (ℓ ^ 2 * θ ^ 2) → ℓ ≠ 0 → 0 ≤ lamSq →
      (θ ^ 2)⁻¹ * ⟪qR X, gradθ⟫_ℝ + divVec3 (guyerKrumhanslExtraFlux ℓ qR) X = -ρR * ζ ∧
      0 ≤ ζ) := by
  intro L_GK
  have hθne : θ ≠ 0 := ne_of_gt hθ
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  have hgradθ : gradθ = κ⁻¹ • (-qR X + lamSq • L_GK) := by
    have h1 : κ • gradθ = -qR X + lamSq • L_GK := by
      dsimp only [L_GK] at hnlF ⊢; rw [hnlF]; abel
    calc gradθ = (κ⁻¹ * κ) • gradθ := by rw [inv_mul_cancel₀ hκ, one_smul]
      _ = κ⁻¹ • (κ • gradθ) := (smul_smul κ⁻¹ κ gradθ).symm
      _ = κ⁻¹ • (-qR X + lamSq • L_GK) := by rw [h1]
  have hq_term : (θ ^ 2)⁻¹ * ⟪qR X, gradθ⟫_ℝ =
      (κ * θ ^ 2)⁻¹ * ⟪qR X, -qR X + lamSq • L_GK⟫_ℝ := by
    rw [hgradθ, real_inner_smul_right, mul_inv]; ring
  have hdiv_term : divVec3 (guyerKrumhanslExtraFlux ℓ qR) X + ρR * ζ =
      -(ℓ ^ 2 / lamSq) * ⟪qR X, -qR X + lamSq • L_GK⟫_ℝ := by
    rw [div_guyerk_extra_flux ℓ hqR, hζ_eq, inner_add_right, inner_neg_right,
      real_inner_smul_right, real_inner_comm L_GK (qR X)]
    dsimp only [L_GK]; field_simp [hlam]; ring
  have hfactor :
      (θ ^ 2)⁻¹ * ⟪qR X, gradθ⟫_ℝ + divVec3 (guyerKrumhanslExtraFlux ℓ qR) X + ρR * ζ =
        ((κ * θ ^ 2)⁻¹ - ℓ ^ 2 / lamSq) * ⟪qR X, -qR X + lamSq • L_GK⟫_ℝ := by
    rw [hq_term, add_assoc, hdiv_term]; ring
  refine ⟨hfactor, fun hrel hℓ hlam_nn ↦ ?_⟩
  have hpre : (κ * θ ^ 2)⁻¹ - ℓ ^ 2 / lamSq = 0 := by
    rw [hrel]; field_simp [hℓ, hθne, hlam]; ring
  have hred : (θ ^ 2)⁻¹ * ⟪qR X, gradθ⟫_ℝ + divVec3 (guyerKrumhanslExtraFlux ℓ qR) X = -ρR * ζ := by
    rw [hpre, zero_mul] at hfactor; linarith
  have hρζ_nn : 0 ≤ ρR * ζ := by
    rw [hζ_eq]
    exact add_nonneg
      (mul_nonneg (div_nonneg (sq_nonneg ℓ) hlam_nn) (real_inner_self_nonneg : 0 ≤ ⟪qR X, qR X⟫_ℝ))
      (mul_nonneg (sq_nonneg ℓ)
        (add_nonneg (frobeniusInner_self_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))))
  have hζ_nn : 0 ≤ ζ := by
    have hm := mul_nonneg (inv_nonneg.mpr (le_of_lt hρR)) hρζ_nn
    rwa [← mul_assoc, inv_mul_cancel₀ hρne, one_mul] at hm
  exact ⟨hred, hζ_nn⟩

/-- Reciprocal temperature gradient $\nabla_{\mathrm{R}}(\theta^{-1}) = -\theta^{-2}
\nabla_{\mathrm{R}}\theta$ (`main.tex:1554`). -/
lemma gradScalar3_inv_scalar {θ : Vec3 → ℝ} {X : Vec3}
    (hθ_diff : DifferentiableAt ℝ θ X) (hθ_pos : 0 < θ X) :
    gradScalar3 (fun Y ↦ (θ Y)⁻¹) X = -((θ X ^ 2)⁻¹ • gradScalar3 θ X) := by
  have hθ0 : θ X ≠ 0 := ne_of_gt hθ_pos
  ext K
  rw [gradScalar3_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, gradScalar3_apply,
    partialScalar3_def, partialScalar3_def]
  have hcomp : HasFDerivAt ((fun z : ℝ ↦ z⁻¹) ∘ θ)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(θ X ^ 2)⁻¹)).comp (fderiv ℝ θ X)) X :=
    HasFDerivAt.comp X (hasFDerivAt_inv hθ0) hθ_diff.hasFDerivAt
  change fderiv ℝ ((fun z : ℝ ↦ z⁻¹) ∘ θ) X (EuclideanSpace.single K 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]; ring

/-- **Representation-Lemma constitutive formula for rate-type nonlocal heat conduction**
(`main.tex:1546-1555`, `\eqref{Hypo_mat_GK}`). -/
theorem nonlocal_rate_representation_iff
    {dψ_q qR qR_dot gradInvθ gθ : Vec3} {ρR θ ζ divkR : ℝ}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hdψ : dψ_q ≠ 0)
    (hinv : gradInvθ = -((θ ^ 2)⁻¹ • gθ)) :
    let N := ‖dψ_q‖⁻¹ • dψ_q
    (ρR * ⟪dψ_q, qR_dot⟫_ℝ + θ⁻¹ * ⟪qR, gθ⟫_ℝ + θ * divkR = -ρR * θ * ζ) ↔
      ∃ G : Vec3,
        qR_dot =
          ((⟪qR, gradInvθ⟫_ℝ - ρR * ζ - divkR) * (θ / (ρR * ‖dψ_q‖))) • N +
            matAct (1 - vecOuter N N) G := by
  intro N
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  have hθne : θ ≠ 0 := ne_of_gt hθ
  have hnorm_ne : ‖dψ_q‖ ≠ 0 := norm_ne_zero_iff.mpr hdψ
  have hinner_inv : ⟪qR, gradInvθ⟫_ℝ = -(θ ^ 2)⁻¹ * ⟪qR, gθ⟫_ℝ := by
    rw [hinv, inner_neg_right, real_inner_smul_right]; ring
  have heq_proj :
      (ρR * ⟪dψ_q, qR_dot⟫_ℝ + θ⁻¹ * ⟪qR, gθ⟫_ℝ + θ * divkR = -ρR * θ * ζ) ↔
        ⟪qR_dot, N⟫_ℝ = (⟪qR, gradInvθ⟫_ℝ - ρR * ζ - divkR) * (θ / (ρR * ‖dψ_q‖)) := by
    dsimp only [N]; rw [real_inner_smul_right, real_inner_comm qR_dot dψ_q, hinner_inv]
    constructor
    · intro h
      have h1 : ρR * ⟪qR_dot, dψ_q⟫_ℝ = -(θ⁻¹ * ⟪qR, gθ⟫_ℝ + θ * divkR + ρR * θ * ζ) := by linarith
      calc ‖dψ_q‖⁻¹ * ⟪qR_dot, dψ_q⟫_ℝ
          = (ρR * ‖dψ_q‖)⁻¹ * (ρR * ⟪qR_dot, dψ_q⟫_ℝ) := by field_simp [hρne, hnorm_ne]
        _ = (ρR * ‖dψ_q‖)⁻¹ * (-(θ⁻¹ * ⟪qR, gθ⟫_ℝ + θ * divkR + ρR * θ * ζ)) := by rw [h1]
        _ = (-(θ ^ 2)⁻¹ * ⟪qR, gθ⟫_ℝ - ρR * ζ - divkR) * (θ / (ρR * ‖dψ_q‖)) := by
              field_simp [hρne, hθne, hnorm_ne]; ring
    · intro h
      have hm : ρR * ⟪qR_dot, dψ_q⟫_ℝ = (-(θ ^ 2)⁻¹ * ⟪qR, gθ⟫_ℝ - ρR * ζ - divkR) * θ := by
        have h0 := congrArg (fun z ↦ (ρR * ‖dψ_q‖) * z) h
        calc ρR * ⟪qR_dot, dψ_q⟫_ℝ
            = (ρR * ‖dψ_q‖) * (‖dψ_q‖⁻¹ * ⟪qR_dot, dψ_q⟫_ℝ) := by field_simp [hρne, hnorm_ne]
          _ = (ρR * ‖dψ_q‖) *
                ((-(θ ^ 2)⁻¹ * ⟪qR, gθ⟫_ℝ - ρR * ζ - divkR) * (θ / (ρR * ‖dψ_q‖))) := h0
          _ = (-(θ ^ 2)⁻¹ * ⟪qR, gθ⟫_ℝ - ρR * ζ - divkR) * θ := by field_simp [hρne, hnorm_ne]
      have hθinv : (θ ^ 2)⁻¹ * θ = θ⁻¹ := by field_simp [hθne]
      linarith [show (-(θ ^ 2)⁻¹ * ⟪qR, gθ⟫_ℝ - ρR * ζ - divkR) * θ =
        -(((θ ^ 2)⁻¹ * θ) * ⟪qR, gθ⟫_ℝ) - ρR * θ * ζ - θ * divkR by ring,
        show ((θ ^ 2)⁻¹ * θ) * ⟪qR, gθ⟫_ℝ = θ⁻¹ * ⟪qR, gθ⟫_ℝ by rw [hθinv]]
  exact heq_proj.trans (representation_lemma_vec3 (A := dψ_q) (Z := qR_dot)
    (g := (⟪qR, gradInvθ⟫_ℝ - ρR * ζ - divkR) * (θ / (ρR * ‖dψ_q‖))) hdψ).1

/-- Specific Helmholtz free energy $\psi(\theta, \mathbf{q}_{\mathrm{R}}) = \psi_0(\theta) +
\frac{\tau \theta}{2 \rho_{\mathrm{R}} \varkappa(\theta)} |\mathbf{q}_{\mathrm{R}}|^2$
(`main.tex:1558`, `\eqref{eq:GK_energy}`). -/
noncomputable def guyerKrumhanslFreeEnergy (ψ₀ : ℝ → ℝ) (ρR τ : ℝ) (ϰ : ℝ → ℝ)
    (θ : ℝ) (qR : Vec3) : ℝ :=
  ψ₀ θ + (τ * θ / (2 * ρR * ϰ θ)) * ⟪qR, qR⟫_ℝ

lemma guyerKrumhanslFreeEnergy_def (ψ₀ : ℝ → ℝ) (ρR τ : ℝ) (ϰ : ℝ → ℝ) (θ : ℝ) (qR : Vec3) :
    guyerKrumhanslFreeEnergy ψ₀ ρR τ ϰ θ qR =
      ψ₀ θ + (τ * θ / (2 * ρR * ϰ θ)) * ⟪qR, qR⟫_ℝ := by rfl

/-- Gradient identity $\rho_{\mathrm{R}} \partial_{\mathbf{q}_{\mathrm{R}}}\psi =
\frac{\tau \theta}{\varkappa(\theta)} \mathbf{q}_{\mathrm{R}}$ (`main.tex:1558, 1572`). -/
lemma gradScalar3_guyerKrumhanslFreeEnergy (ψ₀ : ℝ → ℝ) {ρR τ : ℝ} (ϰ : ℝ → ℝ) {θ : ℝ}
    (hρR : ρR ≠ 0) (qR : Vec3) :
    ρR • gradScalar3 (guyerKrumhanslFreeEnergy ψ₀ ρR τ ϰ θ) qR = (τ * θ / ϰ θ) • qR := by
  have hfn : guyerKrumhanslFreeEnergy ψ₀ ρR τ ϰ θ =
      fun x : Vec3 ↦ ψ₀ θ + (τ * θ / (2 * ρR * ϰ θ)) * ⟪x, matAct 1 x⟫_ℝ := by
    ext x; rw [guyerKrumhanslFreeEnergy_def, matAct_one]
  rw [hfn, gradScalar3_quadratic_symm Matrix.isSymm_one (ψ₀ θ) (τ * θ / (2 * ρR * ϰ θ)) qR,
    matAct_one, smul_smul]
  congr 1; field_simp [hρR]

/-- Specific internal entropy production $\zeta$ for Guyer--Krumhansl conductors
(`main.tex:1559`, `\eqref{eq:GK_energy}`). -/
noncomputable def guyerKrumhanslEntropySupply (ρR ℓ : ℝ) (ϰ : ℝ → ℝ) (θ : ℝ)
    (qR : Vec3) (gradqR : Mat3) (divqR : ℝ) : ℝ :=
  ρR⁻¹ * ((ϰ θ)⁻¹ * ⟪qR, qR⟫_ℝ + ℓ ^ 2 * frobeniusInner gradqR gradqR + 2 * ℓ ^ 2 * divqR ^ 2)

lemma guyerKrumhanslEntropySupply_def (ρR ℓ : ℝ) (ϰ : ℝ → ℝ) (θ : ℝ)
    (qR : Vec3) (gradqR : Mat3) (divqR : ℝ) :
    guyerKrumhanslEntropySupply ρR ℓ ϰ θ qR gradqR divqR =
      ρR⁻¹ * ((ϰ θ)⁻¹ * ⟪qR, qR⟫_ℝ + ℓ ^ 2 * frobeniusInner gradqR gradqR +
        2 * ℓ ^ 2 * divqR ^ 2) := by rfl

lemma guyerKrumhanslEntropySupply_nonneg {ρR ℓ θ : ℝ} {ϰ : ℝ → ℝ}
    (hρR : 0 < ρR) (hϰ : 0 < ϰ θ) (qR : Vec3) (gradqR : Mat3) (divqR : ℝ) :
    0 ≤ guyerKrumhanslEntropySupply ρR ℓ ϰ θ qR gradqR divqR := by
  rw [guyerKrumhanslEntropySupply_def]
  refine mul_nonneg (inv_nonneg.mpr (le_of_lt hρR)) (add_nonneg (add_nonneg ?_ ?_) ?_)
  · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hϰ)) (real_inner_self_nonneg : 0 ≤ ⟪qR, qR⟫_ℝ)
  · exact mul_nonneg (sq_nonneg ℓ) (frobeniusInner_self_nonneg gradqR)
  · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg ℓ)) (sq_nonneg divqR)


end Papers.arxiv_2312_09892
