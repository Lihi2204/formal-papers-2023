module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, C. Rodriguez, "Special
   Cosserat rods with rate-dependent evolving natural configurations", arXiv:2304.04633 (v1),
   https://arxiv.org/abs/2304.04633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_04633.FrameIndifference

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Constitutive Theory via Maximization of Total Dissipation Rate

This module formalizes Sections 4.1–4.2 of Rajagopal and Rodriguez (`arXiv:2304.04633v1`). For the
$L^\infty$ / $L^2$ regularity formulations and the Sections 4.3–4.5 pointwise comparisons and
constrained specializations, see `Papers.arxiv_2304_04633.ConstitutiveSpecializations`.

* Posited quadratic rate-dependent total dissipation functional (`eq:xichoice`) on positive
  definite symmetric viscosity tensors $(\mathfrak{M}, \mathfrak{N}, \mathfrak{M}_d,
  \mathfrak{N}_d)$ and its non-negativity (`eq:dissineq`).
* Derivation of the global dissipation balance constraint (`eq:const1`) along a $C^2$ rod motion
  from isothermal entropy production (`eq:diss1`), the kinematic identities $\partial_s \mathbf{w} =
  \mathbf{R} \partial_t \mathfrak{u}$ and $\partial_{st}^2 \mathbf{r} = \mathbf{R} \partial_t
  \mathfrak{v} + \mathbf{w} \times \mathbf{v}$, and the chain rule on $\psi$.
* **Proposition 4.1**: unique maximization of the total dissipation rate
  over inhomogeneous strain rates $(\dot{\mathfrak{u}}_d, \dot{\mathfrak{v}}_d,
  \dot{\mathfrak{u}}, \dot{\mathfrak{v}})$ subject to the global dissipation balance constraint
  (`eq:const`), yielding (`eq:mfmeq`–`eq:dotmfvpeq`) and (`eq:totdissipation`).
* **Proposition 4.2**: unique maximization over spatially uniform
  natural configuration rates $(\dot{\mathfrak{u}}_d, \dot{\mathfrak{v}}_d) \in (\mathbb{R}^3)^2$
  and $(\dot{\mathfrak{u}}, \dot{\mathfrak{v}})$ on $[0, L]$, yielding (`eq:mfmequnif`–
  `eq:dotmfvpequnif`) with the length scaling $L$ for general $L > 0$ (and the unit-length
  formulas when $L = 1$).
* **Assumption 4.3**: Rajagopal–Srinivasa maximum dissipation principle
  in both the inhomogeneous (`MaximizesTotalDissipation`) and uniform
  (`MaximizesUniformTotalDissipation`) spaces, characterizing (`eq:mconsteq`–`eq:vnatevol`) and
  (`eq:mconsteq`–`eq:vnatevolunif`) respectively.

## Main declarations

* `posDef_isSymm`, `posDef_mulVec_inv_mulVec`, `posDef_inv_mulVec_mulVec`, `posDef_inv_quad_eq`:
  positive definite symmetric $3 \times 3$ matrix identities.
* `pointwiseQuadDissipation`, `totalDissipation`, `dissipationSupply`: quadratic rate-dependent
  dissipation rate (`eq:xichoice`), its integral over $[0, L]$, and the balance supply functional.
* `totalDissipation_eq_supply_of_motion`: derivation of `eq:const1` along a $C^2$ `RodMotion`.
* `prop_maxdiss`: Proposition 4.1, unique constrained maximizer in the
  integrable setting.
* `prop_maxdissuniform`, `prop_maxdissuniform_unit`: Proposition 4.2,
  unique constrained maximizer for spatially homogeneous natural configuration evolution.
* `MaximizesTotalDissipation`, `maximizesTotalDissipation_iff_eq`,
  `MaximizesUniformTotalDissipation`, `maximizesUniformTotalDissipation_iff_eq`: Assumption 4.3
  variational characterization of (`eq:mconsteq`–`eq:vnatevol`) and
  (`eq:mconsteq`–`eq:vnatevolunif`).

## Source correspondence

* Section 4.1 (`eq:xichoice`, `eq:dissineq`): `pointwiseQuadDissipation`, `totalDissipation`,
  `totalDissipation_nonneg`.
* Section 4.2 (`eq:const1`, `Proposition 4.1` / `p:maxdiss`, `Proposition 4.2` / `p:maxdissuniform`,
  `Assumption 4.3` / `assum:rajsri`): `totalDissipation_eq_supply_of_motion`, `prop_maxdiss`,
  `prop_maxdissuniform`, `prop_maxdissuniform_unit`, `MaximizesTotalDissipation`,
  `maximizesTotalDissipation_iff_eq`, `MaximizesUniformTotalDissipation`,
  `maximizesUniformTotalDissipation_iff_eq`.

## Formalization Notes

* In Proposition 4.2 (`eq:dotmfupequnif`, `eq:dotmfvpequnif`, `eq:totdissipationunif`) and
  Assumption 4.3 (`eq:unatevolunif`–`eq:vnatevolunif`), for spatially uniform natural configuration
  rates $(\dot{\mathfrak{u}}_d, \dot{\mathfrak{v}}_d)$ and viscosity matrices $(\mathfrak{M}_d,
  \mathfrak{N}_d)$ on $[0, L]$, integrating $\dot{\mathfrak{u}}_d \cdot \mathfrak{M}_d
  \dot{\mathfrak{u}}_d$ over $[0, L]$ produces a factor $L$, so the unique maximizer satisfies
  $L \mathfrak{M}_d \dot{\mathfrak{u}}_d = -\int_0^L \partial_{\mathfrak{u}_d}\psi\,ds$ (reducing
  to the paper's formula at $L = 1$). See `Papers/arxiv_2304_04633/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2304_04633

open Matrix MeasureTheory intervalIntegral

/-! ### Positive definite symmetric `3 × 3` matrix lemmas -/

lemma posDef_isSymm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) : A.IsSymm := by
  ext i j
  simpa using congrFun (congrFun hA.1.eq i) j

lemma posDef_quad_pos {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (A *ᵥ x) := by
  have hx' : (Finsupp.equivFunOnFinite.symm x : Fin 3 →₀ ℝ) ≠ 0 := by
    intro h0
    exact hx (by ext i; exact congrFun (congrArg Finsupp.equivFunOnFinite h0) i)
  have hpos := hA.2 hx'
  simpa [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hpos

lemma posDef_quad_nonneg {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) (x : Fin 3 → ℝ) :
    0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (posDef_quad_pos hA hx).le

lemma posDef_quad_eq_zero_iff {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact (posDef_quad_pos hA hx).ne' h
  · rintro rfl; simp

lemma symm_dotProduct_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (x y : Fin 3 → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  have hAij : ∀ i j : Fin 3, A j i = A i j := fun i j ↦ congrFun (congrFun hA.eq i) j
  simp only [dotProduct, Fin.sum_univ_three, Matrix.mulVec, hAij]
  ring

lemma posDef_quad_sub_identity {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (x x₀ : Fin 3 → ℝ) :
    (x - x₀) ⬝ᵥ (A *ᵥ (x - x₀)) =
      x ⬝ᵥ (A *ᵥ x) - 2 * ((A *ᵥ x₀) ⬝ᵥ x) + x₀ ⬝ᵥ (A *ᵥ x₀) := by
  have hsymm : x ⬝ᵥ (A *ᵥ x₀) = x₀ ⬝ᵥ (A *ᵥ x) := symm_dotProduct_mulVec hA x x₀
  have hcomm : (A *ᵥ x₀) ⬝ᵥ x = x ⬝ᵥ (A *ᵥ x₀) := dotProduct_comm (A *ᵥ x₀) x
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  linarith

lemma posDef_mulVec_inv_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) (y : Fin 3 → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ y) = y := by
  have hdet : IsUnit A.det := IsUnit.mk0 A.det (Matrix.PosDef.det_pos hA).ne'
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

lemma posDef_inv_mulVec_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) (x : Fin 3 → ℝ) :
    A⁻¹ *ᵥ (A *ᵥ x) = x := by
  have hdet : IsUnit A.det := IsUnit.mk0 A.det (Matrix.PosDef.det_pos hA).ne'
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

lemma posDef_inv_quad_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) (y : Fin 3 → ℝ) :
    (A⁻¹ *ᵥ y) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ y)) = y ⬝ᵥ (A⁻¹ *ᵥ y) := by
  rw [posDef_mulVec_inv_mulVec hA, dotProduct_comm]

/-! ### Quadratic rate-dependent total dissipation rate (Section 4.1) -/

/-- Equation `(4.2)`: the point-wise quadratic rate-dependent dissipation integrand
`∂_t 𝔲 · 𝔐 ∂_t 𝔲 + ∂_t 𝔳 · 𝔑 ∂_t 𝔳 + ∂_t 𝔲_d · 𝔐_d ∂_t 𝔲_d + ∂_t 𝔳_d · 𝔑_d ∂_t 𝔳_d`. -/
def pointwiseQuadDissipation
    (M N Md Nd : Matrix (Fin 3) (Fin 3) ℝ)
    (dud dvd du dv : Fin 3 → ℝ) : ℝ :=
  du ⬝ᵥ (M *ᵥ du) + dv ⬝ᵥ (N *ᵥ dv) + dud ⬝ᵥ (Md *ᵥ dud) + dvd ⬝ᵥ (Nd *ᵥ dvd)

lemma pointwiseQuadDissipation_def
    (M N Md Nd : Matrix (Fin 3) (Fin 3) ℝ)
    (dud dvd du dv : Fin 3 → ℝ) :
    pointwiseQuadDissipation M N Md Nd dud dvd du dv =
      du ⬝ᵥ (M *ᵥ du) + dv ⬝ᵥ (N *ᵥ dv) + dud ⬝ᵥ (Md *ᵥ dud) + dvd ⬝ᵥ (Nd *ᵥ dvd) := rfl

lemma pointwiseQuadDissipation_nonneg
    {M N Md Nd : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hMd : Md.PosDef) (hNd : Nd.PosDef)
    (dud dvd du dv : Fin 3 → ℝ) :
    0 ≤ pointwiseQuadDissipation M N Md Nd dud dvd du dv := by
  unfold pointwiseQuadDissipation
  linarith [posDef_quad_nonneg hM du, posDef_quad_nonneg hN dv,
    posDef_quad_nonneg hMd dud, posDef_quad_nonneg hNd dvd]

lemma pointwiseQuadDissipation_eq_zero_iff
    {M N Md Nd : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hMd : Md.PosDef) (hNd : Nd.PosDef)
    (dud dvd du dv : Fin 3 → ℝ) :
    pointwiseQuadDissipation M N Md Nd dud dvd du dv = 0 ↔
      dud = 0 ∧ dvd = 0 ∧ du = 0 ∧ dv = 0 := by
  unfold pointwiseQuadDissipation
  have h1 := posDef_quad_nonneg hM du
  have h2 := posDef_quad_nonneg hN dv
  have h3 := posDef_quad_nonneg hMd dud
  have h4 := posDef_quad_nonneg hNd dvd
  constructor
  · intro hsum
    have hdu0 : du ⬝ᵥ (M *ᵥ du) = 0 := by linarith
    have hdv0 : dv ⬝ᵥ (N *ᵥ dv) = 0 := by linarith
    have hdud0 : dud ⬝ᵥ (Md *ᵥ dud) = 0 := by linarith
    have hdvd0 : dvd ⬝ᵥ (Nd *ᵥ dvd) = 0 := by linarith
    exact ⟨(posDef_quad_eq_zero_iff hMd dud).mp hdud0,
      (posDef_quad_eq_zero_iff hNd dvd).mp hdvd0,
      (posDef_quad_eq_zero_iff hM du).mp hdu0,
      (posDef_quad_eq_zero_iff hN dv).mp hdv0⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp

/-- Equation `(4.2)`: the total dissipation rate `∫_0^L ξ ds` obtained by integrating
`pointwiseQuadDissipation` over `[0, L]`. -/
noncomputable def totalDissipation (L : ℝ)
    (M N Md Nd : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (dud dvd du dv : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
    (dud s) (dvd s) (du s) (dv s)

lemma totalDissipation_def (L : ℝ)
    (M N Md Nd : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (dud dvd du dv : ℝ → Fin 3 → ℝ) :
    totalDissipation L M N Md Nd dud dvd du dv =
      ∫ s in (0 : ℝ)..L, pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
        (dud s) (dvd s) (du s) (dv s) := rfl

/-- Equation `(2.19)` (`eq:dissineq`): for `L ≥ 0` and positive definite viscosity tensors,
the posited total dissipation rate is non-negative. -/
theorem totalDissipation_nonneg {L : ℝ} (hL : 0 ≤ L)
    {M N Md Nd : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ s, (M s).PosDef) (hN : ∀ s, (N s).PosDef)
    (hMd : ∀ s, (Md s).PosDef) (hNd : ∀ s, (Nd s).PosDef)
    (dud dvd du dv : ℝ → Fin 3 → ℝ) :
    0 ≤ totalDissipation L M N Md Nd dud dvd du dv := by
  unfold totalDissipation
  exact intervalIntegral.integral_nonneg hL fun s _ ↦
    pointwiseQuadDissipation_nonneg (hM s) (hN s) (hMd s) (hNd s) (dud s) (dvd s) (du s) (dv s)

/-! ### Maximization of the total dissipation rate (Section 4.2) -/

/-- The global dissipation balance functional `(4.10)` / `(4.15)` / `(4.24)`:
`∫_0^L [(𝔪 - ∂_𝔲 ψ) · ȧ + (𝔫 - ∂_𝔳 ψ) · ḃ - ∂_{𝔲_d} ψ · ȧ_d - ∂_{𝔳_d} ψ · ḃ_d] ds`. -/
noncomputable def dissipationSupply (L : ℝ)
    (m_eff n_eff neg_grad_ud neg_grad_vd : ℝ → Fin 3 → ℝ)
    (ad bd a b : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L,
    (m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s + neg_grad_ud s ⬝ᵥ ad s + neg_grad_vd s ⬝ᵥ bd s)

lemma dissipationSupply_def (L : ℝ)
    (m_eff n_eff neg_grad_ud neg_grad_vd : ℝ → Fin 3 → ℝ)
    (ad bd a b : ℝ → Fin 3 → ℝ) :
    dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd ad bd a b =
      ∫ s in (0 : ℝ)..L,
        (m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s + neg_grad_ud s ⬝ᵥ ad s + neg_grad_vd s ⬝ᵥ bd s) := rfl

section MotionDerivs

open scoped Matrix.Norms.Frobenius

private lemma deriv_comp_rodMotion_psi
    {ψ_hat : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (M : RodMotion) {s t : ℝ}
    (hψ_diff : DifferentiableAt ℝ
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        ψ_hat p.1 p.2.1 p.2.2.1 p.2.2.2)
      (M.bodyUd s t, M.bodyVd s t, M.bodyU s t, M.bodyV s t))
    {dt_ud dt_vd dt_u dt_v : Fin 3 → ℝ}
    (hud : HasDerivAt (fun τ ↦ M.bodyUd s τ) dt_ud t)
    (hvd : HasDerivAt (fun τ ↦ M.bodyVd s τ) dt_vd t)
    (hu : HasDerivAt (fun τ ↦ M.bodyU s τ) dt_u t)
    (hv : HasDerivAt (fun τ ↦ M.bodyV s τ) dt_v t) :
    HasDerivAt (fun τ ↦ ψ_hat (M.bodyUd s τ) (M.bodyVd s τ) (M.bodyU s τ) (M.bodyV s τ))
      (gradVec (fderiv ℝ (fun z ↦ ψ_hat z (M.bodyVd s t) (M.bodyU s t) (M.bodyV s t))
          (M.bodyUd s t)) ⬝ᵥ dt_ud +
       gradVec (fderiv ℝ (fun z ↦ ψ_hat (M.bodyUd s t) z (M.bodyU s t) (M.bodyV s t))
          (M.bodyVd s t)) ⬝ᵥ dt_vd +
       gradVec (fderiv ℝ (fun z ↦ ψ_hat (M.bodyUd s t) (M.bodyVd s t) z (M.bodyV s t))
          (M.bodyU s t)) ⬝ᵥ dt_u +
       gradVec (fderiv ℝ (fun z ↦ ψ_hat (M.bodyUd s t) (M.bodyVd s t) (M.bodyU s t) z)
          (M.bodyV s t)) ⬝ᵥ dt_v) t := by
  let V := Fin 3 → ℝ
  let F : V × V × V × V → ℝ := fun p ↦ ψ_hat p.1 p.2.1 p.2.2.1 p.2.2.2
  let D : V × V × V × V →L[ℝ] ℝ :=
    fderiv ℝ F (M.bodyUd s t, M.bodyVd s t, M.bodyU s t, M.bodyV s t)
  have hF : HasFDerivAt F D (M.bodyUd s t, M.bodyVd s t, M.bodyU s t, M.bodyV s t) :=
    hψ_diff.hasFDerivAt
  have hcomp := hF.comp_hasDerivAt t (hud.prodMk (hvd.prodMk (hu.prodMk hv)))
  have h1_der := hF.comp (M.bodyUd s t)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (M.bodyUd s t) (M.bodyVd s t, M.bodyU s t, M.bodyV s t))
  have h2_der := hF.comp (M.bodyVd s t)
    ((hasFDerivAt_prodMk_right (𝕜 :=
      ℝ) (M.bodyUd s t) (M.bodyVd s t, M.bodyU s t, M.bodyV s t)).comp
      (M.bodyVd s t)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (M.bodyVd s t) (M.bodyU s t, M.bodyV s t)))
  have h3_der := hF.comp (M.bodyU s t)
    ((hasFDerivAt_prodMk_right (𝕜 :=
      ℝ) (M.bodyUd s t) (M.bodyVd s t, M.bodyU s t, M.bodyV s t)).comp
      (M.bodyU s t)
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) (M.bodyVd s t) (M.bodyU s t, M.bodyV s t)).comp
        (M.bodyU s t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (M.bodyU s t) (M.bodyV s t))))
  have h4_der := hF.comp (M.bodyV s t)
    ((hasFDerivAt_prodMk_right (𝕜 :=
      ℝ) (M.bodyUd s t) (M.bodyVd s t, M.bodyU s t, M.bodyV s t)).comp
      (M.bodyV s t)
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) (M.bodyVd s t) (M.bodyU s t, M.bodyV s t)).comp
        (M.bodyV s t) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (M.bodyU s t) (M.bodyV s t))))
  have h1 : fderiv ℝ (fun z ↦ ψ_hat z (M.bodyVd s t) (M.bodyU s t) (M.bodyV s t))
      (M.bodyUd s t) = D.comp (ContinuousLinearMap.inl ℝ V (V × V × V)) := h1_der.fderiv
  have h2 : fderiv ℝ (fun z ↦ ψ_hat (M.bodyUd s t) z (M.bodyU s t) (M.bodyV s t))
      (M.bodyVd s t) = D.comp ((ContinuousLinearMap.inr ℝ V (V × V × V)).comp
        (ContinuousLinearMap.inl ℝ V (V × V))) := h2_der.fderiv
  have h3 : fderiv ℝ (fun z ↦ ψ_hat (M.bodyUd s t) (M.bodyVd s t) z (M.bodyV s t))
      (M.bodyU s t) = D.comp ((ContinuousLinearMap.inr ℝ V (V × V × V)).comp
        ((ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inl ℝ V V))) :=
    h3_der.fderiv
  have h4 : fderiv ℝ (fun z ↦ ψ_hat (M.bodyUd s t) (M.bodyVd s t) (M.bodyU s t) z)
      (M.bodyV s t) = D.comp ((ContinuousLinearMap.inr ℝ V (V × V × V)).comp
        ((ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inr ℝ V V))) :=
    h4_der.fderiv
  rw [h1, h2, h3, h4, gradVec_dotProduct, gradVec_dotProduct,
    gradVec_dotProduct, gradVec_dotProduct]
  have hsum :
      D.comp (ContinuousLinearMap.inl ℝ V (V × V × V)) dt_ud +
        D.comp ((ContinuousLinearMap.inr ℝ V (V × V × V)).comp
          (ContinuousLinearMap.inl ℝ V (V × V))) dt_vd +
        D.comp ((ContinuousLinearMap.inr ℝ V (V × V × V)).comp
          ((ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inl ℝ V V))) dt_u +
        D.comp ((ContinuousLinearMap.inr ℝ V (V × V × V)).comp
          ((ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inr ℝ V V))) dt_v =
      D (dt_ud, dt_vd, dt_u, dt_v) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add]
    exact congrArg D (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp))))
  simpa only [Function.comp_def, hsum] using hcomp

private lemma rodMotion_hasDerivAt_mat_t
    {R : ℝ → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hR : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (R p.1 p.2).1)) (s t : ℝ) :
    HasDerivAt (fun τ ↦ (R s τ).1)
      (Matrix.of fun i j ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ (R p.1 p.2).1 i j) (s, t) (0, 1)) t := by
  change HasDerivAt (fun τ (i j : Fin 3) ↦ (R s τ).1 i j)
    (fun i j ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ (R p.1 p.2).1 i j) (s, t) (0, 1)) t
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
  let evalIJ : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcomp : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (R p.1 p.2).1 i j) (s, t) :=
    evalIJ.differentiableAt.comp (s, t) ((hR.differentiable (by norm_num)).differentiableAt)
  exact hcomp.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

private lemma rodMotion_hasDerivAt_bodyU (M : RodMotion) (s t : ℝ) :
    HasDerivAt (fun τ ↦ M.bodyU s τ) (deriv (fun τ ↦ M.bodyU s τ) t) t := by
  obtain ⟨_, hdt, _⟩ := hasDerivAt_space_angularVel_eq (s₀ := s) (t₀ := t) M.contDiff_R.contDiffAt
  exact hdt.deriv ▸ hdt

private lemma rodMotion_hasDerivAt_bodyUd (M : RodMotion) (s t : ℝ) :
    HasDerivAt (fun τ ↦ M.bodyUd s τ) (deriv (fun τ ↦ M.bodyUd s τ) t) t := by
  obtain ⟨_, hdt, _⟩ := hasDerivAt_space_angularVel_eq (s₀ := s) (t₀ := t) M.contDiff_Rd.contDiffAt
  exact hdt.deriv ▸ hdt

private lemma rodMotion_hasDerivAt_body_vec
    {R : ℝ → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {v : ℝ → ℝ → Fin 3 → ℝ}
    (hR : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (R p.1 p.2).1))
    (hv : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v p.1 p.2)) (s t : ℝ) :
    HasDerivAt (fun τ ↦ frameCoord (R s τ) (v s τ))
      (deriv (fun τ ↦ frameCoord (R s τ) (v s τ)) t) t := by
  have hRt := rodMotion_hasDerivAt_mat_t hR s t
  have hdiff_v : DifferentiableAt ℝ (fun τ ↦ v s τ) t :=
    ((hv.differentiable (by norm_num)).differentiableAt).comp t
      ((differentiableAt_const s).prodMk differentiableAt_id)
  have hcomp : (fun τ ↦ frameCoord (R s τ) (v s τ)) = fun τ ↦ (R s τ).1ᵀ *ᵥ v s τ := by
    ext τ i; exact congrFun (frameCoord_eq_transpose_mulVec (R s τ) (v s τ)) i
  exact (hcomp ▸ (hasDerivAt_matrix_mulVec (hasDerivAt_matrix_transpose hRt)
    hdiff_v.hasDerivAt).differentiableAt).hasDerivAt

private lemma rodMotion_motion_kinematics_pt (M : RodMotion) {s t : ℝ}
    {ds_w dst_r : Fin 3 → ℝ}
    (hdsw : HasDerivAt (fun σ ↦ M.w σ t) ds_w s)
    (hdstr : HasDerivAt (fun τ ↦ M.v s τ) dst_r t) :
    ds_w = (M.R s t).1 *ᵥ deriv (fun τ ↦ M.bodyU s τ) t ∧
    dst_r = (M.R s t).1 *ᵥ deriv (fun τ ↦ M.bodyV s τ) t + M.w s t ⨯₃ M.v s t := by
  obtain ⟨dt_u_kin, hbu_kin, hw_kin⟩ :=
    hasDerivAt_space_angularVel_eq (s₀ := s) (t₀ := t) M.contDiff_R.contDiffAt
  have hbu_fn : (fun τ ↦ frameCoord (M.R s τ) (rotAxialDeriv (M.R s τ)
      (Matrix.of fun i j ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ (M.R p.1 p.2).1 i j) (s, τ) (1, 0)))) =
      fun τ ↦ M.bodyU s τ := rfl
  have hw_fn : (fun σ ↦ rotAxialDeriv (M.R σ t)
      (Matrix.of fun i j ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ (M.R p.1 p.2).1 i j) (σ, t) (0, 1))) =
      fun σ ↦ M.w σ t := rfl
  rw [hbu_fn] at hbu_kin
  rw [hw_fn, ← hbu_kin.deriv] at hw_kin
  have hRt := rodMotion_hasDerivAt_mat_t M.contDiff_R s t
  have htan_conv := hasDerivAt_tangent_convected hRt
    (rodMotion_hasDerivAt_body_vec M.contDiff_R M.contDiff_v s t)
  have htan_eq : (fun τ ↦ (M.R s τ).1 *ᵥ frameCoord (M.R s τ) (M.v s τ)) = fun τ ↦ M.v s τ := by
    ext τ i; exact congrFun (mulVec_frameCoord (M.R s τ) (M.v s τ)) i
  have hmv_eq : (M.R s t).1 *ᵥ frameCoord (M.R s t) (M.v s t) = M.v s t :=
    mulVec_frameCoord (M.R s t) (M.v s t)
  have hbv_eq : (fun τ ↦ frameCoord (M.R s τ) (M.v s τ)) = fun τ ↦ M.bodyV s τ := rfl
  have hw_eq : rotAxialDeriv (M.R s t)
      (Matrix.of fun i j ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ (M.R p.1 p.2).1 i j) (s, t) (0, 1)) =
      M.w s t := rfl
  have htan_conv' : HasDerivAt (fun τ ↦ M.v s τ)
      ((M.R s t).1 *ᵥ deriv (fun τ ↦ M.bodyV s τ) t + M.w s t ⨯₃ M.v s t) t := by
    simpa only [htan_eq, hmv_eq, hbv_eq, hw_eq] using htan_conv
  exact ⟨HasDerivAt.unique hdsw hw_kin, HasDerivAt.unique hdstr htan_conv'⟩

/-- Equation `(4.10)` (`eq:const1`): along a `C^2` rod motion `M` on `[0, L]` satisfying the
isothermal energy/entropy production relation `(2.25)` (`eq:diss1`) and the posited quadratic
dissipation `(4.2)` (`eq:xichoice`), substituting `∂_s w = R ∂_t 𝔲`,
`∂_{st}^2 r = R ∂_t 𝔳 + w × v`, `(v × n) · w = n · (w × v)`, and the chain rule for
`ψ̂(𝔲_d, 𝔳_d, 𝔲, 𝔳)` yields `totalDissipation = dissipationSupply`. -/
theorem totalDissipation_eq_supply_of_motion (L : ℝ) {θ₀ : ℝ} (hθ : θ₀ ≠ 0)
    (M : RodMotion) (t : ℝ)
    (m_sp n_sp ds_w dst_r : ℝ → ℝ → Fin 3 → ℝ)
    (r_heat dt_e dt_eta xi : ℝ → ℝ)
    (ψ_hat : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (ViscM ViscN ViscMd ViscNd : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hψ_diff : ∀ s ∈ Set.uIcc 0 L, DifferentiableAt ℝ
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        ψ_hat p.1 p.2.1 p.2.2.1 p.2.2.2)
      (M.bodyUd s t, M.bodyVd s t, M.bodyU s t, M.bodyV s t))
    (hdsw : ∀ s ∈ Set.uIcc 0 L, HasDerivAt (fun σ ↦ M.w σ t) (ds_w s t) s)
    (hdstr : ∀ s ∈ Set.uIcc 0 L, HasDerivAt (fun τ ↦ M.v s τ) (dst_r s t) t)
    (henergy : ∀ s ∈ Set.uIcc 0 L,
      dt_e s = n_sp s t ⬝ᵥ dst_r s t + m_sp s t ⬝ᵥ ds_w s t -
        (M.v s t ⨯₃ n_sp s t) ⬝ᵥ M.w s t + r_heat s)
    (hentropy : ∀ s ∈ Set.uIcc 0 L, dt_eta s = r_heat s / θ₀ + xi s / θ₀)
    (hpsi_law : ∀ s ∈ Set.uIcc 0 L,
      HasDerivAt (fun τ ↦ ψ_hat (M.bodyUd s τ) (M.bodyVd s τ) (M.bodyU s τ) (M.bodyV s τ))
        (dt_e s - θ₀ * dt_eta s) t)
    (hxichoice : ∫ s in (0 : ℝ)..L, xi s =
      totalDissipation L ViscM ViscN ViscMd ViscNd
        (fun s ↦ deriv (fun τ ↦ M.bodyUd s τ) t)
        (fun s ↦ deriv (fun τ ↦ M.bodyVd s τ) t)
        (fun s ↦ deriv (fun τ ↦ M.bodyU s τ) t)
        (fun s ↦ deriv (fun τ ↦ M.bodyV s τ) t)) :
    totalDissipation L ViscM ViscN ViscMd ViscNd
        (fun s ↦ deriv (fun τ ↦ M.bodyUd s τ) t)
        (fun s ↦ deriv (fun τ ↦ M.bodyVd s τ) t)
        (fun s ↦ deriv (fun τ ↦ M.bodyU s τ) t)
        (fun s ↦ deriv (fun τ ↦ M.bodyV s τ) t) =
      dissipationSupply L
        (fun s ↦ frameCoord (M.R s t) (m_sp s t) -
          gradVec (fderiv ℝ (fun z ↦ ψ_hat (M.bodyUd s t) (M.bodyVd s t) z (M.bodyV s t))
            (M.bodyU s t)))
        (fun s ↦ frameCoord (M.R s t) (n_sp s t) -
          gradVec (fderiv ℝ (fun z ↦ ψ_hat (M.bodyUd s t) (M.bodyVd s t) (M.bodyU s t) z)
            (M.bodyV s t)))
        (fun s ↦ -gradVec (fderiv ℝ
          (fun z ↦ ψ_hat z (M.bodyVd s t) (M.bodyU s t) (M.bodyV s t)) (M.bodyUd s t)))
        (fun s ↦ -gradVec (fderiv ℝ
          (fun z ↦ ψ_hat (M.bodyUd s t) z (M.bodyU s t) (M.bodyV s t)) (M.bodyVd s t)))
        (fun s ↦ deriv (fun τ ↦ M.bodyUd s τ) t)
        (fun s ↦ deriv (fun τ ↦ M.bodyVd s τ) t)
        (fun s ↦ deriv (fun τ ↦ M.bodyU s τ) t)
        (fun s ↦ deriv (fun τ ↦ M.bodyV s τ) t) := by
  rw [← hxichoice, isothermal_total_dissipation_eq L hθ r_heat dt_e dt_eta
      (fun s ↦ dt_e s - θ₀ * dt_eta s) xi (fun s ↦ m_sp s t) (fun s ↦ n_sp s t)
      (fun s ↦ ds_w s t) (fun s ↦ dst_r s t) (fun s ↦ M.v s t) (fun s ↦ M.w s t)
      henergy hentropy (fun _ _ ↦ rfl), dissipationSupply_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  obtain ⟨hdsw_eq, hdstr_eq⟩ := rodMotion_motion_kinematics_pt M (hdsw s hs) (hdstr s hs)
  have hpsi_chain := deriv_comp_rodMotion_psi M (hψ_diff s hs)
    (rodMotion_hasDerivAt_bodyUd M s t)
    (rodMotion_hasDerivAt_body_vec M.contDiff_Rd M.contDiff_vd s t)
    (rodMotion_hasDerivAt_bodyU M s t)
    (rodMotion_hasDerivAt_body_vec M.contDiff_R M.contDiff_v s t)
  have hbodyVd_fn : (fun τ ↦ frameCoord (M.R_d s τ) (M.v_d s τ)) = fun τ ↦ M.bodyVd s τ := rfl
  have hbodyV_fn : (fun τ ↦ frameCoord (M.R s τ) (M.v s τ)) = fun τ ↦ M.bodyV s τ := rfl
  rw [hbodyVd_fn, hbodyV_fn] at hpsi_chain
  have hdt_psi_eq := HasDerivAt.unique (hpsi_law s hs) hpsi_chain
  have hconv := pointwiseDissipation_convected_eq (M.R s t) (m_sp s t) (n_sp s t)
    (ds_w s t) (dst_r s t) (M.v s t) (M.w s t)
    (deriv (fun τ ↦ M.bodyUd s τ) t) (deriv (fun τ ↦ M.bodyVd s τ) t)
    (deriv (fun τ ↦ M.bodyU s τ) t) (deriv (fun τ ↦ M.bodyV s τ) t)
    (gradVec (fderiv ℝ (fun z ↦ ψ_hat z (M.bodyVd s t) (M.bodyU s t) (M.bodyV s t))
      (M.bodyUd s t)))
    (gradVec (fderiv ℝ (fun z ↦ ψ_hat (M.bodyUd s t) z (M.bodyU s t) (M.bodyV s t))
      (M.bodyVd s t)))
    (gradVec (fderiv ℝ (fun z ↦ ψ_hat (M.bodyUd s t) (M.bodyVd s t) z (M.bodyV s t))
      (M.bodyU s t)))
    (gradVec (fderiv ℝ (fun z ↦ ψ_hat (M.bodyUd s t) (M.bodyVd s t) (M.bodyU s t) z)
      (M.bodyV s t)))
    hdsw_eq hdstr_eq
  rw [hdt_psi_eq, hconv, neg_dotProduct, neg_dotProduct]
  ring

end MotionDerivs

/-- **Proposition 4.1**: for fixed fields on `[0, L]` with `0 ≤ L` and
positive definite symmetric viscosity matrices `M, N, M_d, N_d`, the rate tuple determined by
`(4.11)`–`(4.14)`:
* `M u̇* = m - ∂_u ψ`,
* `N v̇* = n - ∂_v ψ`,
* `M_d u̇_d* = -∂_{u_d} ψ`,
* `N_d v̇_d* = -∂_{v_d} ψ`,
satisfies the global constraint `(4.15)` with maximum dissipation `(4.18)`, maximizes
`totalDissipation` among all integrable competitors satisfying `(4.15)`, and is unique a.e. on
`Set.Ioc 0 L` whenever equality holds. -/
theorem prop_maxdiss {L : ℝ} (hL : 0 ≤ L)
    {M N Md Nd : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ s, (M s).PosDef) (hN : ∀ s, (N s).PosDef)
    (hMd : ∀ s, (Md s).PosDef) (hNd : ∀ s, (Nd s).PosDef)
    (m_eff n_eff neg_grad_ud neg_grad_vd : ℝ → Fin 3 → ℝ)
    (hint_star : IntervalIntegrable (fun s ↦
      pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
        ((Md s)⁻¹ *ᵥ neg_grad_ud s) ((Nd s)⁻¹ *ᵥ neg_grad_vd s)
        ((M s)⁻¹ *ᵥ m_eff s) ((N s)⁻¹ *ᵥ n_eff s)) volume 0 L) :
    let dud_star : ℝ → Fin 3 → ℝ := fun s ↦ (Md s)⁻¹ *ᵥ neg_grad_ud s
    let dvd_star : ℝ → Fin 3 → ℝ := fun s ↦ (Nd s)⁻¹ *ᵥ neg_grad_vd s
    let du_star : ℝ → Fin 3 → ℝ := fun s ↦ (M s)⁻¹ *ᵥ m_eff s
    let dv_star : ℝ → Fin 3 → ℝ := fun s ↦ (N s)⁻¹ *ᵥ n_eff s
    (∀ s, M s *ᵥ du_star s = m_eff s ∧ N s *ᵥ dv_star s = n_eff s ∧
      Md s *ᵥ dud_star s = neg_grad_ud s ∧ Nd s *ᵥ dvd_star s = neg_grad_vd s) ∧
    totalDissipation L M N Md Nd dud_star dvd_star du_star dv_star =
      dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
        dud_star dvd_star du_star dv_star ∧
    totalDissipation L M N Md Nd dud_star dvd_star du_star dv_star =
      ∫ s in (0 : ℝ)..L,
        (m_eff s ⬝ᵥ ((M s)⁻¹ *ᵥ m_eff s) + n_eff s ⬝ᵥ ((N s)⁻¹ *ᵥ n_eff s) +
         neg_grad_ud s ⬝ᵥ ((Md s)⁻¹ *ᵥ neg_grad_ud s) +
         neg_grad_vd s ⬝ᵥ ((Nd s)⁻¹ *ᵥ neg_grad_vd s)) ∧
    ∀ (ad bd a b : ℝ → Fin 3 → ℝ),
      IntervalIntegrable (fun s ↦
        pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s) (ad s) (bd s) (a s) (b s))
        volume 0 L →
      IntervalIntegrable (fun s ↦
        m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s + neg_grad_ud s ⬝ᵥ ad s + neg_grad_vd s ⬝ᵥ bd s)
        volume 0 L →
      totalDissipation L M N Md Nd ad bd a b =
        dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd ad bd a b →
      totalDissipation L M N Md Nd ad bd a b ≤
        totalDissipation L M N Md Nd dud_star dvd_star du_star dv_star ∧
      (totalDissipation L M N Md Nd ad bd a b =
        totalDissipation L M N Md Nd dud_star dvd_star du_star dv_star →
        ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L),
          ad s = dud_star s ∧ bd s = dvd_star s ∧ a s = du_star s ∧ b s = dv_star s) := by
  intro dud_star dvd_star du_star dv_star
  have heq_star : ∀ s, M s *ᵥ du_star s = m_eff s ∧ N s *ᵥ dv_star s = n_eff s ∧
      Md s *ᵥ dud_star s = neg_grad_ud s ∧ Nd s *ᵥ dvd_star s = neg_grad_vd s := fun s ↦
    ⟨posDef_mulVec_inv_mulVec (hM s) (m_eff s), posDef_mulVec_inv_mulVec (hN s) (n_eff s),
     posDef_mulVec_inv_mulVec (hMd s) (neg_grad_ud s),
     posDef_mulVec_inv_mulVec (hNd s) (neg_grad_vd s)⟩
  have hsupply_star :
      totalDissipation L M N Md Nd dud_star dvd_star du_star dv_star =
        dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
          dud_star dvd_star du_star dv_star := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    obtain ⟨h1, h2, h3, h4⟩ := heq_star s
    unfold pointwiseQuadDissipation
    rw [h1, h2, h3, h4, dotProduct_comm (du_star s), dotProduct_comm (dv_star s),
      dotProduct_comm (dud_star s), dotProduct_comm (dvd_star s)]
  have hval_star :
      totalDissipation L M N Md Nd dud_star dvd_star du_star dv_star =
        ∫ s in (0 : ℝ)..L,
          (m_eff s ⬝ᵥ ((M s)⁻¹ *ᵥ m_eff s) + n_eff s ⬝ᵥ ((N s)⁻¹ *ᵥ n_eff s) +
           neg_grad_ud s ⬝ᵥ ((Md s)⁻¹ *ᵥ neg_grad_ud s) +
           neg_grad_vd s ⬝ᵥ ((Nd s)⁻¹ *ᵥ neg_grad_vd s)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [pointwiseQuadDissipation, dud_star, dvd_star, du_star, dv_star,
      posDef_inv_quad_eq (hM s), posDef_inv_quad_eq (hN s),
      posDef_inv_quad_eq (hMd s), posDef_inv_quad_eq (hNd s)]
  refine ⟨heq_star, hsupply_star, hval_star, fun ad bd a b hint_q hint_l hconstr ↦ ?_⟩
  have hdiff_pt : (fun s ↦ pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
      (ad s - dud_star s) (bd s - dvd_star s) (a s - du_star s) (b s - dv_star s)) =
      fun s ↦ pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s) (ad s) (bd s) (a s) (b s) -
        2 * (m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s +
          neg_grad_ud s ⬝ᵥ ad s + neg_grad_vd s ⬝ᵥ bd s) +
        pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
          (dud_star s) (dvd_star s) (du_star s) (dv_star s) := funext fun s ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := heq_star s
    unfold pointwiseQuadDissipation
    rw [posDef_quad_sub_identity (posDef_isSymm (hM s)) (a s) (du_star s),
      posDef_quad_sub_identity (posDef_isSymm (hN s)) (b s) (dv_star s),
      posDef_quad_sub_identity (posDef_isSymm (hMd s)) (ad s) (dud_star s),
      posDef_quad_sub_identity (posDef_isSymm (hNd s)) (bd s) (dvd_star s), h1, h2, h3, h4]
    ring
  have hint_diff : IntervalIntegrable (fun s ↦ pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
      (ad s - dud_star s) (bd s - dvd_star s) (a s - du_star s) (b s - dv_star s)) volume 0 L :=
    hdiff_pt ▸ (hint_q.sub (hint_l.const_mul 2)).add hint_star
  have hdiff_int : totalDissipation L M N Md Nd (fun s ↦ ad s - dud_star s)
      (fun s ↦ bd s - dvd_star s) (fun s ↦ a s - du_star s) (fun s ↦ b s - dv_star s) =
      totalDissipation L M N Md Nd dud_star dvd_star du_star dv_star -
        totalDissipation L M N Md Nd ad bd a b := by
    unfold totalDissipation
    rw [hdiff_pt, intervalIntegral.integral_add (hint_q.sub (hint_l.const_mul 2)) hint_star,
      intervalIntegral.integral_sub hint_q (hint_l.const_mul 2),
        intervalIntegral.integral_const_mul]
    have hconstr' : ∫ s in (0 : ℝ)..L,
        (m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s + neg_grad_ud s ⬝ᵥ ad s + neg_grad_vd s ⬝ᵥ bd s) =
        ∫ s in (0 : ℝ)..L,
          pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s) (ad s) (bd s) (a s) (b s) :=
      hconstr.symm
    linarith
  have hdiff_nonneg := totalDissipation_nonneg hL hM hN hMd hNd
    (fun s ↦ ad s - dud_star s) (fun s ↦ bd s - dvd_star s)
    (fun s ↦ a s - du_star s) (fun s ↦ b s - dv_star s)
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hzero : ∫ s in (0 : ℝ)..L, pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
      (ad s - dud_star s) (bd s - dvd_star s) (a s - du_star s) (b s - dv_star s) = 0 := by
    change totalDissipation L M N Md Nd _ _ _ _ = 0; linarith
  rw [intervalIntegral.integral_of_le hL,
    integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun s ↦ pointwiseQuadDissipation_nonneg (hM s) (hN s) (hMd s) (hNd s) _ _ _ _)
      hint_diff.1] at hzero
  filter_upwards [hzero] with s hs
  obtain ⟨h1, h2, h3, h4⟩ :=
    (pointwiseQuadDissipation_eq_zero_iff (hM s) (hN s) (hMd s) (hNd s) _ _ _ _).mp hs
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3, sub_eq_zero.mp h4⟩

/-- **Proposition 4.2 (`\label{p:maxdissuniform}`, general length `L > 0`)**: when the natural
configuration rates `(u̇_d, v̇_d) ∈ ℝ³ × ℝ³` and their viscosity tensors `M_d, N_d` are uniform in
`s ∈ [0, L]`, the unique constrained maximizer satisfies
`L M_d u̇_d* = -∫_0^L ∂_{u_d} ψ ds` and `L N_d v̇_d* = -∫_0^L ∂_{v_d} ψ ds`, together with the
local laws `M u̇* = m - ∂_u ψ` and `N v̇* = n - ∂_v ψ`. -/
theorem prop_maxdissuniform {L : ℝ} (hL : 0 < L)
    {M N : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ s, (M s).PosDef) (hN : ∀ s, (N s).PosDef)
    {Md Nd : Matrix (Fin 3) (Fin 3) ℝ}
    (hMd : Md.PosDef) (hNd : Nd.PosDef)
    (m_eff n_eff neg_grad_ud neg_grad_vd : ℝ → Fin 3 → ℝ)
    (hint_ud : IntervalIntegrable neg_grad_ud volume 0 L)
    (hint_vd : IntervalIntegrable neg_grad_vd volume 0 L)
    (hint_uv_star : IntervalIntegrable (fun s ↦
      m_eff s ⬝ᵥ ((M s)⁻¹ *ᵥ m_eff s) + n_eff s ⬝ᵥ ((N s)⁻¹ *ᵥ n_eff s)) volume 0 L) :
    let int_ud : Fin 3 → ℝ := ∫ s in (0 : ℝ)..L, neg_grad_ud s
    let int_vd : Fin 3 → ℝ := ∫ s in (0 : ℝ)..L, neg_grad_vd s
    let dud_star : Fin 3 → ℝ := (L⁻¹) • (Md⁻¹ *ᵥ int_ud)
    let dvd_star : Fin 3 → ℝ := (L⁻¹) • (Nd⁻¹ *ᵥ int_vd)
    let du_star : ℝ → Fin 3 → ℝ := fun s ↦ (M s)⁻¹ *ᵥ m_eff s
    let dv_star : ℝ → Fin 3 → ℝ := fun s ↦ (N s)⁻¹ *ᵥ n_eff s
    ((∀ s, M s *ᵥ du_star s = m_eff s ∧ N s *ᵥ dv_star s = n_eff s) ∧
      L • (Md *ᵥ dud_star) = int_ud ∧ L • (Nd *ᵥ dvd_star) = int_vd) ∧
    totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd)
        (fun _ ↦ dud_star) (fun _ ↦ dvd_star) du_star dv_star =
      dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
        (fun _ ↦ dud_star) (fun _ ↦ dvd_star) du_star dv_star ∧
    totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd)
        (fun _ ↦ dud_star) (fun _ ↦ dvd_star) du_star dv_star =
      (∫ s in (0 : ℝ)..L,
        (m_eff s ⬝ᵥ ((M s)⁻¹ *ᵥ m_eff s) + n_eff s ⬝ᵥ ((N s)⁻¹ *ᵥ n_eff s))) +
      L⁻¹ * (int_ud ⬝ᵥ (Md⁻¹ *ᵥ int_ud)) + L⁻¹ * (int_vd ⬝ᵥ (Nd⁻¹ *ᵥ int_vd)) ∧
    ∀ (ad bd : Fin 3 → ℝ) (a b : ℝ → Fin 3 → ℝ),
      IntervalIntegrable (fun s ↦
        pointwiseQuadDissipation (M s) (N s) Md Nd ad bd (a s) (b s)) volume 0 L →
      IntervalIntegrable (fun s ↦
        m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s + neg_grad_ud s ⬝ᵥ ad + neg_grad_vd s ⬝ᵥ bd)
        volume 0 L →
      totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd) (fun _ ↦ ad) (fun _ ↦ bd) a b =
        dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
          (fun _ ↦ ad) (fun _ ↦ bd) a b →
      totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd) (fun _ ↦ ad) (fun _ ↦ bd) a b ≤
        totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd)
          (fun _ ↦ dud_star) (fun _ ↦ dvd_star) du_star dv_star ∧
      (totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd) (fun _ ↦ ad) (fun _ ↦ bd) a b =
        totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd)
          (fun _ ↦ dud_star) (fun _ ↦ dvd_star) du_star dv_star →
        ad = dud_star ∧ bd = dvd_star ∧
        ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L), a s = du_star s ∧ b s = dv_star s) := by
  intro int_ud int_vd dud_star dvd_star du_star dv_star
  have hL0 : L ≠ 0 := hL.ne'
  have hdud_eq : L • (Md *ᵥ dud_star) = int_ud := by
    simp only [dud_star, Matrix.mulVec_smul, posDef_mulVec_inv_mulVec hMd, smul_smul,
      mul_inv_cancel₀ hL0, one_smul]
  have hdvd_eq : L • (Nd *ᵥ dvd_star) = int_vd := by
    simp only [dvd_star, Matrix.mulVec_smul, posDef_mulVec_inv_mulVec hNd, smul_smul,
      mul_inv_cancel₀ hL0, one_smul]
  have hval_star :
      totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd)
          (fun _ ↦ dud_star) (fun _ ↦ dvd_star) du_star dv_star =
        (∫ s in (0 : ℝ)..L,
          (m_eff s ⬝ᵥ ((M s)⁻¹ *ᵥ m_eff s) + n_eff s ⬝ᵥ ((N s)⁻¹ *ᵥ n_eff s))) +
        L⁻¹ * (int_ud ⬝ᵥ (Md⁻¹ *ᵥ int_ud)) + L⁻¹ * (int_vd ⬝ᵥ (Nd⁻¹ *ᵥ int_vd)) := by
    have hfun : (fun s ↦ pointwiseQuadDissipation (M s) (N s) Md Nd dud_star dvd_star
        (du_star s) (dv_star s)) =
        fun s ↦ (m_eff s ⬝ᵥ ((M s)⁻¹ *ᵥ m_eff s) + n_eff s ⬝ᵥ ((N s)⁻¹ *ᵥ n_eff s)) +
          (dud_star ⬝ᵥ (Md *ᵥ dud_star) + dvd_star ⬝ᵥ (Nd *ᵥ dvd_star)) := by
      ext s
      simp only [pointwiseQuadDissipation, du_star, dv_star, posDef_inv_quad_eq (hM s),
        posDef_inv_quad_eq (hN s)]
      ring
    have hq1 : dud_star ⬝ᵥ (Md *ᵥ dud_star) = L⁻¹ ^ 2 * (int_ud ⬝ᵥ (Md⁻¹ *ᵥ int_ud)) := by
      simp only [dud_star, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        posDef_inv_quad_eq hMd, smul_eq_mul]; ring
    have hq2 : dvd_star ⬝ᵥ (Nd *ᵥ dvd_star) = L⁻¹ ^ 2 * (int_vd ⬝ᵥ (Nd⁻¹ *ᵥ int_vd)) := by
      simp only [dvd_star, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        posDef_inv_quad_eq hNd, smul_eq_mul]; ring
    rw [totalDissipation_def, hfun,
      intervalIntegral.integral_add hint_uv_star intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hq1, hq2]
    field_simp [hL0]; ring
  have hint_dot_int : ∀ {f : ℝ → Fin 3 → ℝ}, IntervalIntegrable f volume 0 L → ∀ v : Fin 3 → ℝ,
      IntervalIntegrable (fun s ↦ f s ⬝ᵥ v) volume 0 L := fun {f} hf v ↦ by
    have h : IntervalIntegrable (fun s ↦ (dotProductCLM v) (f s)) volume 0 L :=
      ⟨(dotProductCLM v).integrable_comp hf.1, (dotProductCLM v).integrable_comp hf.2⟩
    simpa only [dotProductCLM_apply, dotProduct_comm] using h
  have hint_dot_comm : ∀ {f : ℝ → Fin 3 → ℝ}, IntervalIntegrable f volume 0 L → ∀ v : Fin 3 → ℝ,
      ∫ s in (0 : ℝ)..L, f s ⬝ᵥ v = (∫ s in (0 : ℝ)..L, f s) ⬝ᵥ v := fun hf v ↦ by
    simpa only [dotProductCLM_apply, dotProduct_comm] using
      (dotProductCLM v).intervalIntegral_comp_comm hf
  have hint_ab_of : ∀ {ad bd : Fin 3 → ℝ} {a b : ℝ → Fin 3 → ℝ},
      IntervalIntegrable (fun s ↦
        m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s + neg_grad_ud s ⬝ᵥ ad + neg_grad_vd s ⬝ᵥ bd)
        volume 0 L →
      IntervalIntegrable (fun s ↦ m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s) volume 0 L := by
    intro ad bd a b hl
    have h2 : IntervalIntegrable (fun s ↦ (m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s) +
        neg_grad_ud s ⬝ᵥ ad) volume 0 L := by
      simpa only [add_sub_cancel_right] using hl.sub (hint_dot_int hint_vd bd)
    simpa only [add_sub_cancel_right] using h2.sub (hint_dot_int hint_ud ad)
  have hsupply_eval : ∀ (ad bd : Fin 3 → ℝ) (a b : ℝ → Fin 3 → ℝ),
      IntervalIntegrable (fun s ↦
        m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s + neg_grad_ud s ⬝ᵥ ad + neg_grad_vd s ⬝ᵥ bd)
        volume 0 L →
      dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd (fun _ ↦ ad) (fun _ ↦ bd) a b =
        dissipationSupply L m_eff n_eff (fun _ ↦ L⁻¹ • int_ud) (fun _ ↦ L⁻¹ • int_vd)
          (fun _ ↦ ad) (fun _ ↦ bd) a b := by
    intro ad bd a b hl
    have hab := hint_ab_of hl
    have hud_int := hint_dot_int hint_ud ad
    have hvd_int := hint_dot_int hint_vd bd
    have hfun1 : (fun s ↦ m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s +
        neg_grad_ud s ⬝ᵥ ad + neg_grad_vd s ⬝ᵥ bd) =
        fun s ↦ ((m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s) + neg_grad_ud s ⬝ᵥ ad) +
          neg_grad_vd s ⬝ᵥ bd := by ext s; ring
    have hfun2 : (fun s ↦ m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s +
        (L⁻¹ • int_ud) ⬝ᵥ ad + (L⁻¹ • int_vd) ⬝ᵥ bd) =
        fun s ↦ ((m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s) + (L⁻¹ • int_ud) ⬝ᵥ ad) +
          (L⁻¹ • int_vd) ⬝ᵥ bd := by ext s; ring
    unfold dissipationSupply
    rw [hfun1, hfun2, intervalIntegral.integral_add (hab.add hud_int) hvd_int,
      intervalIntegral.integral_add hab hud_int,
      intervalIntegral.integral_add (hab.add intervalIntegrable_const) intervalIntegrable_const,
      intervalIntegral.integral_add hab intervalIntegrable_const,
      hint_dot_comm hint_ud ad, hint_dot_comm hint_vd bd,
      intervalIntegral.integral_const, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, smul_eq_mul, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hL0, one_mul, one_mul]
  have hdud_eq_fn : (fun _ : ℝ ↦ dud_star) = fun _ ↦ Md⁻¹ *ᵥ (L⁻¹ • int_ud) := by
    ext s; simp only [dud_star, Matrix.mulVec_smul]
  have hdvd_eq_fn : (fun _ : ℝ ↦ dvd_star) = fun _ ↦ Nd⁻¹ *ᵥ (L⁻¹ • int_vd) := by
    ext s; simp only [dvd_star, Matrix.mulVec_smul]
  have hint_star : IntervalIntegrable (fun s ↦ pointwiseQuadDissipation (M s) (N s) Md Nd
      dud_star dvd_star (du_star s) (dv_star s)) volume 0 L := by
    have hfun : (fun s ↦ pointwiseQuadDissipation (M s) (N s) Md Nd dud_star dvd_star
        (du_star s) (dv_star s)) =
        fun s ↦ (m_eff s ⬝ᵥ ((M s)⁻¹ *ᵥ m_eff s) + n_eff s ⬝ᵥ ((N s)⁻¹ *ᵥ n_eff s)) +
          (dud_star ⬝ᵥ (Md *ᵥ dud_star) + dvd_star ⬝ᵥ (Nd *ᵥ dvd_star)) := by
      ext s
      simp only [pointwiseQuadDissipation, du_star, dv_star, posDef_inv_quad_eq (hM s),
        posDef_inv_quad_eq (hN s)]
      ring
    rw [hfun]; exact hint_uv_star.add intervalIntegrable_const
  have hint_star' : IntervalIntegrable (fun s ↦ pointwiseQuadDissipation (M s) (N s) Md Nd
      (Md⁻¹ *ᵥ (L⁻¹ • int_ud)) (Nd⁻¹ *ᵥ (L⁻¹ • int_vd))
      ((M s)⁻¹ *ᵥ m_eff s) ((N s)⁻¹ *ᵥ n_eff s)) volume 0 L := by
    change IntervalIntegrable (fun s ↦ pointwiseQuadDissipation (M s) (N s) Md Nd
      ((fun _ : ℝ ↦ Md⁻¹ *ᵥ (L⁻¹ • int_ud)) s) ((fun _ : ℝ ↦ Nd⁻¹ *ᵥ (L⁻¹ • int_vd)) s)
      (du_star s) (dv_star s)) volume 0 L
    rw [← hdud_eq_fn, ← hdvd_eq_fn]; exact hint_star
  obtain ⟨_, hsup_const, _, hopt⟩ := prop_maxdiss hL.le hM hN (fun _ ↦ hMd) (fun _ ↦ hNd)
    m_eff n_eff (fun _ ↦ L⁻¹ • int_ud) (fun _ ↦ L⁻¹ • int_vd) hint_star'
  rw [← hdud_eq_fn, ← hdvd_eq_fn] at hsup_const hopt
  have hint_l_star : IntervalIntegrable (fun s ↦
      m_eff s ⬝ᵥ du_star s + n_eff s ⬝ᵥ dv_star s +
      neg_grad_ud s ⬝ᵥ dud_star + neg_grad_vd s ⬝ᵥ dvd_star) volume 0 L := by
    have h1 : (fun s ↦ m_eff s ⬝ᵥ du_star s + n_eff s ⬝ᵥ dv_star s) =
        fun s ↦ m_eff s ⬝ᵥ ((M s)⁻¹ *ᵥ m_eff s) + n_eff s ⬝ᵥ ((N s)⁻¹ *ᵥ n_eff s) := rfl
    have hfun : (fun s ↦ m_eff s ⬝ᵥ du_star s + n_eff s ⬝ᵥ dv_star s +
        neg_grad_ud s ⬝ᵥ dud_star + neg_grad_vd s ⬝ᵥ dvd_star) =
        fun s ↦ ((m_eff s ⬝ᵥ du_star s + n_eff s ⬝ᵥ dv_star s) +
          neg_grad_ud s ⬝ᵥ dud_star) + neg_grad_vd s ⬝ᵥ dvd_star := by ext s; ring
    rw [hfun]
    exact ((h1 ▸ hint_uv_star).add (hint_dot_int hint_ud dud_star)).add
      (hint_dot_int hint_vd dvd_star)
  have hsupply_star :
      totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd)
          (fun _ ↦ dud_star) (fun _ ↦ dvd_star) du_star dv_star =
        dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
          (fun _ ↦ dud_star) (fun _ ↦ dvd_star) du_star dv_star := by
    rw [hsupply_eval dud_star dvd_star du_star dv_star hint_l_star]; exact hsup_const
  refine ⟨⟨fun s ↦ ⟨posDef_mulVec_inv_mulVec (hM s) (m_eff s),
      posDef_mulVec_inv_mulVec (hN s) (n_eff s)⟩, hdud_eq, hdvd_eq⟩,
    hsupply_star, hval_star, fun ad bd a b hint_q hint_l hconstr ↦ ?_⟩
  have hint_l_const : IntervalIntegrable (fun s ↦ m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s +
      (L⁻¹ • int_ud) ⬝ᵥ ad + (L⁻¹ • int_vd) ⬝ᵥ bd) volume 0 L := by
    have hfun : (fun s ↦ m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s +
        (L⁻¹ • int_ud) ⬝ᵥ ad + (L⁻¹ • int_vd) ⬝ᵥ bd) =
        fun s ↦ ((m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s) + (L⁻¹ • int_ud) ⬝ᵥ ad) +
          (L⁻¹ • int_vd) ⬝ᵥ bd := by ext s; ring
    rw [hfun]
    exact ((hint_ab_of hint_l).add intervalIntegrable_const).add intervalIntegrable_const
  rw [hsupply_eval ad bd a b hint_l] at hconstr
  obtain ⟨hle, huniq⟩ := hopt (fun _ ↦ ad) (fun _ ↦ bd) a b hint_q hint_l_const hconstr
  refine ⟨hle, fun heq ↦ ?_⟩
  have hae := huniq heq
  have : NeZero (volume.restrict (Set.Ioc 0 L)) :=
    ⟨by simp [Measure.restrict_eq_zero, not_le.mpr hL]⟩
  obtain ⟨s₀, hs₀⟩ := hae.exists
  exact ⟨hs₀.1, hs₀.2.1, by filter_upwards [hae] with s hs; exact ⟨hs.2.2.1, hs.2.2.2⟩⟩

/-- Unit-length specialization (`L = 1`) of Proposition 4.2,
recovering `M_d u̇_d = -∫_0^1 ∂_{u_d} ψ ds` and `N_d v̇_d = -∫_0^1 ∂_{v_d} ψ ds`. -/
theorem prop_maxdissuniform_unit
    {Md Nd : Matrix (Fin 3) (Fin 3) ℝ}
    (hMd : Md.PosDef) (hNd : Nd.PosDef)
    (neg_grad_ud neg_grad_vd : ℝ → Fin 3 → ℝ) :
    let dud_star : Fin 3 → ℝ := Md⁻¹ *ᵥ ∫ s in (0 : ℝ)..1, neg_grad_ud s
    let dvd_star : Fin 3 → ℝ := Nd⁻¹ *ᵥ ∫ s in (0 : ℝ)..1, neg_grad_vd s
    Md *ᵥ dud_star = ∫ s in (0 : ℝ)..1, neg_grad_ud s ∧
    Nd *ᵥ dvd_star = ∫ s in (0 : ℝ)..1, neg_grad_vd s :=
  ⟨posDef_mulVec_inv_mulVec hMd _, posDef_mulVec_inv_mulVec hNd _⟩

/-! ### Rajagopal–Srinivasa maximum total dissipation principle (Assumption 4.3) -/

private lemma intervalIntegrable_congr_Ioc_ae {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 L)
    (hae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L), f s = g s) :
    IntervalIntegrable f volume 0 L :=
  hg.congr_ae ((Set.uIoc_of_le hL).symm ▸ hae.mono fun _ h ↦ h.symm)

private lemma intervalIntegral_congr_Ioc_ae {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (hae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L), f s = g s) :
    ∫ s in (0 : ℝ)..L, f s = ∫ s in (0 : ℝ)..L, g s :=
  intervalIntegral.integral_congr_ae_restrict ((Set.uIoc_of_le hL).symm ▸ hae)

private lemma intervalIntegrable_dotProduct_const {L : ℝ} {f : ℝ → Fin 3 → ℝ}
    (hf : IntervalIntegrable f volume 0 L) (v : Fin 3 → ℝ) :
    IntervalIntegrable (fun s ↦ f s ⬝ᵥ v) volume 0 L := by
  have h : IntervalIntegrable (fun s ↦ (dotProductCLM v) (f s)) volume 0 L :=
    ⟨(dotProductCLM v).integrable_comp hf.1, (dotProductCLM v).integrable_comp hf.2⟩
  simpa only [dotProductCLM_apply, dotProduct_comm] using h

/-- **Assumption 4.3 (`\label{assum:rajsri}`, inhomogeneous space)**: at fixed time `t` and fixed
fields `(m_eff, n_eff, -∂_{u_d} ψ, -∂_{v_d} ψ)` on `[0, L]`, the integrable rate tuple
`(dud, dvd, du, dv)` maximizes `totalDissipation` among all integrable tuples `(ad, bd, a, b)`
satisfying the global dissipation balance constraint `totalDissipation = dissipationSupply`. -/
def MaximizesTotalDissipation (L : ℝ)
    (M N Md Nd : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (m_eff n_eff neg_grad_ud neg_grad_vd dud dvd du dv : ℝ → Fin 3 → ℝ) : Prop :=
  IntervalIntegrable (fun s ↦
    pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s) (dud s) (dvd s) (du s) (dv s))
    volume 0 L ∧
  IntervalIntegrable (fun s ↦
    m_eff s ⬝ᵥ du s + n_eff s ⬝ᵥ dv s + neg_grad_ud s ⬝ᵥ dud s + neg_grad_vd s ⬝ᵥ dvd s)
    volume 0 L ∧
  totalDissipation L M N Md Nd dud dvd du dv =
    dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd dud dvd du dv ∧
  ∀ (ad bd a b : ℝ → Fin 3 → ℝ),
    IntervalIntegrable (fun s ↦
      pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s) (ad s) (bd s) (a s) (b s))
      volume 0 L →
    IntervalIntegrable (fun s ↦
      m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s + neg_grad_ud s ⬝ᵥ ad s + neg_grad_vd s ⬝ᵥ bd s)
      volume 0 L →
    totalDissipation L M N Md Nd ad bd a b =
      dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd ad bd a b →
    totalDissipation L M N Md Nd ad bd a b ≤
      totalDissipation L M N Md Nd dud dvd du dv

/-- **Assumption 4.3 (`\label{assum:rajsri}`, `eq:mconsteq`–`eq:vnatevol`)**: under the hypotheses
of Proposition 4.1 (`prop_maxdiss`), maximizing total dissipation in the inhomogeneous space is
equivalent a.e. on `(0, L]` to the constitutive and evolution laws `M u̇ = m - ∂_u ψ`,
`N v̇ = n - ∂_v ψ`, `M_d u̇_d = -∂_{u_d} ψ`, `N_d v̇_d = -∂_{v_d} ψ`. -/
theorem maximizesTotalDissipation_iff_eq {L : ℝ} (hL : 0 ≤ L)
    {M N Md Nd : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ s, (M s).PosDef) (hN : ∀ s, (N s).PosDef)
    (hMd : ∀ s, (Md s).PosDef) (hNd : ∀ s, (Nd s).PosDef)
    (m_eff n_eff neg_grad_ud neg_grad_vd : ℝ → Fin 3 → ℝ)
    (hint_star : IntervalIntegrable (fun s ↦
      pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
        ((Md s)⁻¹ *ᵥ neg_grad_ud s) ((Nd s)⁻¹ *ᵥ neg_grad_vd s)
        ((M s)⁻¹ *ᵥ m_eff s) ((N s)⁻¹ *ᵥ n_eff s)) volume 0 L)
    (dud dvd du dv : ℝ → Fin 3 → ℝ) :
    MaximizesTotalDissipation L M N Md Nd m_eff n_eff neg_grad_ud neg_grad_vd dud dvd du dv ↔
      ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L),
        M s *ᵥ du s = m_eff s ∧ N s *ᵥ dv s = n_eff s ∧
        Md s *ᵥ dud s = neg_grad_ud s ∧ Nd s *ᵥ dvd s = neg_grad_vd s := by
  let dud_star : ℝ → Fin 3 → ℝ := fun s ↦ (Md s)⁻¹ *ᵥ neg_grad_ud s
  let dvd_star : ℝ → Fin 3 → ℝ := fun s ↦ (Nd s)⁻¹ *ᵥ neg_grad_vd s
  let du_star : ℝ → Fin 3 → ℝ := fun s ↦ (M s)⁻¹ *ᵥ m_eff s
  let dv_star : ℝ → Fin 3 → ℝ := fun s ↦ (N s)⁻¹ *ᵥ n_eff s
  obtain ⟨heq_star, hsup_star, _, hopt⟩ :=
    prop_maxdiss hL hM hN hMd hNd m_eff n_eff neg_grad_ud neg_grad_vd hint_star
  have hl_eq_star : (fun s ↦ m_eff s ⬝ᵥ du_star s + n_eff s ⬝ᵥ dv_star s +
      neg_grad_ud s ⬝ᵥ dud_star s + neg_grad_vd s ⬝ᵥ dvd_star s) =
      fun s ↦ pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
        (dud_star s) (dvd_star s) (du_star s) (dv_star s) := funext fun s ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := heq_star s
    unfold pointwiseQuadDissipation
    rw [h1, h2, h3, h4, dotProduct_comm (du_star s), dotProduct_comm (dv_star s),
      dotProduct_comm (dud_star s), dotProduct_comm (dvd_star s)]
  have hint_l_star : IntervalIntegrable (fun s ↦
      m_eff s ⬝ᵥ du_star s + n_eff s ⬝ᵥ dv_star s +
      neg_grad_ud s ⬝ᵥ dud_star s + neg_grad_vd s ⬝ᵥ dvd_star s) volume 0 L :=
    hl_eq_star ▸ hint_star
  have heq_iff : ∀ s,
      (M s *ᵥ du s = m_eff s ∧ N s *ᵥ dv s = n_eff s ∧
        Md s *ᵥ dud s = neg_grad_ud s ∧ Nd s *ᵥ dvd s = neg_grad_vd s) ↔
      (dud s = dud_star s ∧ dvd s = dvd_star s ∧ du s = du_star s ∧ dv s = dv_star s) := fun s ↦
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦
      ⟨by rw [← posDef_inv_mulVec_mulVec (hMd s) (dud s), h3],
       by rw [← posDef_inv_mulVec_mulVec (hNd s) (dvd s), h4],
       by rw [← posDef_inv_mulVec_mulVec (hM s) (du s), h1],
       by rw [← posDef_inv_mulVec_mulVec (hN s) (dv s), h2]⟩,
     fun ⟨h1, h2, h3, h4⟩ ↦
      ⟨by rw [h3]; exact (heq_star s).1, by rw [h4]; exact (heq_star s).2.1,
       by rw [h1]; exact (heq_star s).2.2.1, by rw [h2]; exact (heq_star s).2.2.2⟩⟩
  constructor
  · rintro ⟨hq, hl, hconstr, hmax⟩
    have hle := (hopt dud dvd du dv hq hl hconstr).1
    have hge := hmax dud_star dvd_star du_star dv_star hint_star hint_l_star hsup_star
    filter_upwards [(hopt dud dvd du dv hq hl hconstr).2 (le_antisymm hle hge)] with s hs
    exact (heq_iff s).mpr hs
  · intro hae
    have hae_star : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L),
        dud s = dud_star s ∧ dvd s = dvd_star s ∧ du s = du_star s ∧ dv s = dv_star s := by
      filter_upwards [hae] with s hs; exact (heq_iff s).mp hs
    have hq_ae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L),
        pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s) (dud s) (dvd s) (du s) (dv s) =
          pointwiseQuadDissipation (M s) (N s) (Md s) (Nd s)
            (dud_star s) (dvd_star s) (du_star s) (dv_star s) := by
      filter_upwards [hae_star] with s ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]
    have hl_ae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L),
        m_eff s ⬝ᵥ du s + n_eff s ⬝ᵥ dv s + neg_grad_ud s ⬝ᵥ dud s + neg_grad_vd s ⬝ᵥ dvd s =
          m_eff s ⬝ᵥ du_star s + n_eff s ⬝ᵥ dv_star s +
            neg_grad_ud s ⬝ᵥ dud_star s + neg_grad_vd s ⬝ᵥ dvd_star s := by
      filter_upwards [hae_star] with s ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]
    have htot : totalDissipation L M N Md Nd dud dvd du dv =
        totalDissipation L M N Md Nd dud_star dvd_star du_star dv_star := by
      rw [totalDissipation_def, totalDissipation_def]
      exact intervalIntegral_congr_Ioc_ae hL hq_ae
    have hsup : dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd dud dvd du dv =
        dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
          dud_star dvd_star du_star dv_star := by
      rw [dissipationSupply_def, dissipationSupply_def]
      exact intervalIntegral_congr_Ioc_ae hL hl_ae
    refine ⟨intervalIntegrable_congr_Ioc_ae hL hint_star hq_ae,
      intervalIntegrable_congr_Ioc_ae hL hint_l_star hl_ae,
      by rw [htot, hsup, hsup_star], fun ad bd a b had_q had_l had_c ↦ ?_⟩
    rw [htot]
    exact (hopt ad bd a b had_q had_l had_c).1

/-- **Assumption 4.3 (`\label{assum:rajsri}`, uniform natural configuration space)**: at fixed
time `t` and fixed fields `(m_eff, n_eff, -∂_{u_d} ψ, -∂_{v_d} ψ)` on `[0, L]`, the tuple
`(dud, dvd, du, dv)` with spatially uniform `(dud, dvd) ∈ (ℝ³)²` maximizes `totalDissipation`
among all `(ad, bd) ∈ (ℝ³)²` and integrable `(a, b)` satisfying the global dissipation balance
constraint `totalDissipation = dissipationSupply`. -/
def MaximizesUniformTotalDissipation (L : ℝ)
    (M N : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (Md Nd : Matrix (Fin 3) (Fin 3) ℝ)
    (m_eff n_eff neg_grad_ud neg_grad_vd : ℝ → Fin 3 → ℝ)
    (dud dvd : Fin 3 → ℝ) (du dv : ℝ → Fin 3 → ℝ) : Prop :=
  IntervalIntegrable (fun s ↦
    pointwiseQuadDissipation (M s) (N s) Md Nd dud dvd (du s) (dv s)) volume 0 L ∧
  IntervalIntegrable (fun s ↦
    m_eff s ⬝ᵥ du s + n_eff s ⬝ᵥ dv s + neg_grad_ud s ⬝ᵥ dud + neg_grad_vd s ⬝ᵥ dvd)
    volume 0 L ∧
  totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd) (fun _ ↦ dud) (fun _ ↦ dvd) du dv =
    dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
      (fun _ ↦ dud) (fun _ ↦ dvd) du dv ∧
  ∀ (ad bd : Fin 3 → ℝ) (a b : ℝ → Fin 3 → ℝ),
    IntervalIntegrable (fun s ↦
      pointwiseQuadDissipation (M s) (N s) Md Nd ad bd (a s) (b s)) volume 0 L →
    IntervalIntegrable (fun s ↦
      m_eff s ⬝ᵥ a s + n_eff s ⬝ᵥ b s + neg_grad_ud s ⬝ᵥ ad + neg_grad_vd s ⬝ᵥ bd)
      volume 0 L →
    totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd) (fun _ ↦ ad) (fun _ ↦ bd) a b =
      dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
        (fun _ ↦ ad) (fun _ ↦ bd) a b →
    totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd) (fun _ ↦ ad) (fun _ ↦ bd) a b ≤
      totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd) (fun _ ↦ dud) (fun _ ↦ dvd) du dv

/-- **Assumption 4.3 (`\label{assum:rajsri}`, `eq:mconsteq`–`eq:vnatevolunif`)**: under the
hypotheses of Proposition 4.2 (`prop_maxdissuniform`), maximizing total dissipation in the uniform
natural-configuration space is equivalent to `M u̇ = m - ∂_u ψ` and `N v̇ = n - ∂_v ψ` a.e. on
`(0, L]` together with the length-scaled uniform evolution equations
`L • (M_d u̇_d) = -∫_0^L ∂_{u_d} ψ ds`, `L • (N_d v̇_d) = -∫_0^L ∂_{v_d} ψ ds` (reducing to
`eq:unatevolunif`–`eq:vnatevolunif` when `L = 1`). -/
theorem maximizesUniformTotalDissipation_iff_eq {L : ℝ} (hL : 0 < L)
    {M N : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ s, (M s).PosDef) (hN : ∀ s, (N s).PosDef)
    {Md Nd : Matrix (Fin 3) (Fin 3) ℝ}
    (hMd : Md.PosDef) (hNd : Nd.PosDef)
    (m_eff n_eff neg_grad_ud neg_grad_vd : ℝ → Fin 3 → ℝ)
    (hint_ud : IntervalIntegrable neg_grad_ud volume 0 L)
    (hint_vd : IntervalIntegrable neg_grad_vd volume 0 L)
    (hint_uv_star : IntervalIntegrable (fun s ↦
      m_eff s ⬝ᵥ ((M s)⁻¹ *ᵥ m_eff s) + n_eff s ⬝ᵥ ((N s)⁻¹ *ᵥ n_eff s)) volume 0 L)
    (dud dvd : Fin 3 → ℝ) (du dv : ℝ → Fin 3 → ℝ) :
    MaximizesUniformTotalDissipation L M N Md Nd m_eff n_eff neg_grad_ud neg_grad_vd
        dud dvd du dv ↔
      (∀ᵐ s ∂volume.restrict (Set.Ioc 0 L),
        M s *ᵥ du s = m_eff s ∧ N s *ᵥ dv s = n_eff s) ∧
      L • (Md *ᵥ dud) = ∫ s in (0 : ℝ)..L, neg_grad_ud s ∧
      L • (Nd *ᵥ dvd) = ∫ s in (0 : ℝ)..L, neg_grad_vd s := by
  let int_ud : Fin 3 → ℝ := ∫ s in (0 : ℝ)..L, neg_grad_ud s
  let int_vd : Fin 3 → ℝ := ∫ s in (0 : ℝ)..L, neg_grad_vd s
  let dud_star : Fin 3 → ℝ := (L⁻¹) • (Md⁻¹ *ᵥ int_ud)
  let dvd_star : Fin 3 → ℝ := (L⁻¹) • (Nd⁻¹ *ᵥ int_vd)
  let du_star : ℝ → Fin 3 → ℝ := fun s ↦ (M s)⁻¹ *ᵥ m_eff s
  let dv_star : ℝ → Fin 3 → ℝ := fun s ↦ (N s)⁻¹ *ᵥ n_eff s
  obtain ⟨heq_star, hsup_star, _, hopt⟩ := prop_maxdissuniform hL hM hN hMd hNd
    m_eff n_eff neg_grad_ud neg_grad_vd hint_ud hint_vd hint_uv_star
  have hint_star : IntervalIntegrable (fun s ↦ pointwiseQuadDissipation (M s) (N s) Md Nd
      dud_star dvd_star (du_star s) (dv_star s)) volume 0 L := by
    have hfun : (fun s ↦ pointwiseQuadDissipation (M s) (N s) Md Nd dud_star dvd_star
        (du_star s) (dv_star s)) =
        fun s ↦ (m_eff s ⬝ᵥ ((M s)⁻¹ *ᵥ m_eff s) + n_eff s ⬝ᵥ ((N s)⁻¹ *ᵥ n_eff s)) +
          (dud_star ⬝ᵥ (Md *ᵥ dud_star) + dvd_star ⬝ᵥ (Nd *ᵥ dvd_star)) := by
      ext s
      simp only [pointwiseQuadDissipation, du_star, dv_star, posDef_inv_quad_eq (hM s),
        posDef_inv_quad_eq (hN s)]
      ring
    rw [hfun]; exact hint_uv_star.add intervalIntegrable_const
  have hint_l_star : IntervalIntegrable (fun s ↦
      m_eff s ⬝ᵥ du_star s + n_eff s ⬝ᵥ dv_star s +
      neg_grad_ud s ⬝ᵥ dud_star + neg_grad_vd s ⬝ᵥ dvd_star) volume 0 L := by
    have h1 : (fun s ↦ m_eff s ⬝ᵥ du_star s + n_eff s ⬝ᵥ dv_star s) =
        fun s ↦ m_eff s ⬝ᵥ ((M s)⁻¹ *ᵥ m_eff s) + n_eff s ⬝ᵥ ((N s)⁻¹ *ᵥ n_eff s) := rfl
    have hfun : (fun s ↦ m_eff s ⬝ᵥ du_star s + n_eff s ⬝ᵥ dv_star s +
        neg_grad_ud s ⬝ᵥ dud_star + neg_grad_vd s ⬝ᵥ dvd_star) =
        fun s ↦ ((m_eff s ⬝ᵥ du_star s + n_eff s ⬝ᵥ dv_star s) +
          neg_grad_ud s ⬝ᵥ dud_star) + neg_grad_vd s ⬝ᵥ dvd_star := by ext s; ring
    rw [hfun]
    exact ((h1 ▸ hint_uv_star).add (intervalIntegrable_dotProduct_const hint_ud dud_star)).add
      (intervalIntegrable_dotProduct_const hint_vd dvd_star)
  have hdud_iff : L • (Md *ᵥ dud) = int_ud ↔ dud = dud_star :=
    ⟨fun h ↦ by
      have h' : Md *ᵥ dud = L⁻¹ • int_ud := by
        simpa only [smul_smul, inv_mul_cancel₀ hL.ne', one_smul] using congrArg (L⁻¹ • ·) h
      rw [← posDef_inv_mulVec_mulVec hMd dud, h', Matrix.mulVec_smul],
     fun h ↦ by rw [h]; exact heq_star.2.1⟩
  have hdvd_iff : L • (Nd *ᵥ dvd) = int_vd ↔ dvd = dvd_star :=
    ⟨fun h ↦ by
      have h' : Nd *ᵥ dvd = L⁻¹ • int_vd := by
        simpa only [smul_smul, inv_mul_cancel₀ hL.ne', one_smul] using congrArg (L⁻¹ • ·) h
      rw [← posDef_inv_mulVec_mulVec hNd dvd, h', Matrix.mulVec_smul],
     fun h ↦ by rw [h]; exact heq_star.2.2⟩
  have huv_iff : ∀ s, (M s *ᵥ du s = m_eff s ∧ N s *ᵥ dv s = n_eff s) ↔
      (du s = du_star s ∧ dv s = dv_star s) := fun s ↦
    ⟨fun ⟨h1, h2⟩ ↦
      ⟨by rw [← posDef_inv_mulVec_mulVec (hM s) (du s), h1],
       by rw [← posDef_inv_mulVec_mulVec (hN s) (dv s), h2]⟩,
     fun ⟨h1, h2⟩ ↦ ⟨by rw [h1]; exact (heq_star.1 s).1, by rw [h2]; exact (heq_star.1 s).2⟩⟩
  constructor
  · rintro ⟨hq, hl, hconstr, hmax⟩
    have hle := (hopt dud dvd du dv hq hl hconstr).1
    have hge := hmax dud_star dvd_star du_star dv_star hint_star hint_l_star hsup_star
    obtain ⟨h1, h2, h3⟩ := (hopt dud dvd du dv hq hl hconstr).2 (le_antisymm hle hge)
    refine ⟨?_, hdud_iff.mpr h1, hdvd_iff.mpr h2⟩
    filter_upwards [h3] with s hs; exact (huv_iff s).mpr hs
  · rintro ⟨hae, hdud_eq, hdvd_eq⟩
    have hdud_s := hdud_iff.mp hdud_eq
    have hdvd_s := hdvd_iff.mp hdvd_eq
    have hae_star : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L),
        du s = du_star s ∧ dv s = dv_star s := by
      filter_upwards [hae] with s hs; exact (huv_iff s).mp hs
    have hq_ae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L),
        pointwiseQuadDissipation (M s) (N s) Md Nd dud dvd (du s) (dv s) =
          pointwiseQuadDissipation (M s) (N s) Md Nd dud_star dvd_star
            (du_star s) (dv_star s) := by
      filter_upwards [hae_star] with s ⟨h1, h2⟩; rw [hdud_s, hdvd_s, h1, h2]
    have hl_ae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L),
        m_eff s ⬝ᵥ du s + n_eff s ⬝ᵥ dv s + neg_grad_ud s ⬝ᵥ dud + neg_grad_vd s ⬝ᵥ dvd =
          m_eff s ⬝ᵥ du_star s + n_eff s ⬝ᵥ dv_star s +
            neg_grad_ud s ⬝ᵥ dud_star + neg_grad_vd s ⬝ᵥ dvd_star := by
      filter_upwards [hae_star] with s ⟨h1, h2⟩; rw [hdud_s, hdvd_s, h1, h2]
    have htot : totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd) (fun _ ↦ dud) (fun _ ↦ dvd)
          du dv =
        totalDissipation L M N (fun _ ↦ Md) (fun _ ↦ Nd) (fun _ ↦ dud_star) (fun _ ↦ dvd_star)
          du_star dv_star := by
      rw [totalDissipation_def, totalDissipation_def]
      exact intervalIntegral_congr_Ioc_ae hL.le hq_ae
    have hsup : dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
          (fun _ ↦ dud) (fun _ ↦ dvd) du dv =
        dissipationSupply L m_eff n_eff neg_grad_ud neg_grad_vd
          (fun _ ↦ dud_star) (fun _ ↦ dvd_star) du_star dv_star := by
      rw [dissipationSupply_def, dissipationSupply_def]
      exact intervalIntegral_congr_Ioc_ae hL.le hl_ae
    refine ⟨intervalIntegrable_congr_Ioc_ae hL.le hint_star hq_ae,
      intervalIntegrable_congr_Ioc_ae hL.le hint_l_star hl_ae,
      by rw [htot, hsup, hsup_star], fun ad bd a b had_q had_l had_c ↦ ?_⟩
    rw [htot]
    exact (hopt ad bd a b had_q had_l had_c).1

end Papers.arxiv_2304_04633
