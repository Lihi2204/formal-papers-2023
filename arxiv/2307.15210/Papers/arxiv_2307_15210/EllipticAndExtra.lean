module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Bethan Turner, "Integrable
   scattering theory with higher derivative Hamiltonians", arXiv:2307.15210 (v1),
   https://arxiv.org/abs/2307.15210v1, DOI: https://doi.org/10.1140/epjp/s13360-023-04726-3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LaxPair
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2307_15210.CalogeroModels
public import Papers.arxiv_2307_15210.Defs
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2307_15210.HigherChargeScattering
import Papers.arxiv_2307_15210.LaxAndCharges
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

/-!
# Elliptic Factorization, Full $A_2$ Involution, Lax Spatial Ordering, and Additional Bounds

Supplemental formalization covering all remaining claims from Sections 1–4 of
`arXiv:2307.15210v1` under standard Lean axioms:

1. **Elliptic Jacobi factorization solution** (`Calogero.tex:74–77`):
   $f(x) = 1 / \mathrm{sn}(k, x)$, $V(x) = 1 / \mathrm{sn}^2(k, x)$ satisfies
   `IsCalogeroFactorization` and $\{Q_2, Q_3\} = 0$ on `PhaseSpace 3`.
2. **Full $5 \times 5$ Poisson involution** (`Calogero.tex:115–121`):
   $\{Q_i, Q_j\} = 0$ for all $1 \le i, j \le 5$ on `PhaseSpace 3`.
3. **Spatial ordering along arbitrary $H = Q_m$ Lax flows** (`Calogero.tex:163–166`):
   $Q_2$ conservation along any $A_n$ Lax pair `(anLaxMatrix, M)` implies persistent spatial
   ordering and uniform separation bounds for rational Calogero and hyperbolic Calogero–Moser
   under every higher-charge flow $H = Q_m$.
4. **Figure 1 Marchioro `q_i^a` rational enclosures** (`Calogero.tex:305`) and **$A_2$-Calogero
   $H = Q_3$ asymptotic zero phase shifts** (`Calogero.tex:348–362`, repaired `(p_3^a)^2 t` in
   `δ₁`).
-/

public section

namespace Papers.arxiv_2307_15210

open scoped InnerProductSpace Real Topology
open Filter

/-! ### 1. Elliptic Jacobi Factorization Solution (`Calogero.tex:74–77, 120`) -/

/-- Elliptic Jacobi factorization function `f(x) = 1 / sn(k, x)` (`Calogero.tex:75–76`). -/
noncomputable def jacobiF (k x : ℝ) : ℝ :=
  1 / TauCeti.Real.jacobiSn k x

/-- Derivative of `jacobiF k`: `f'(x) = -cn(k, x) dn(k, x) / sn(k, x)^2`. -/
noncomputable def jacobiFp (k x : ℝ) : ℝ :=
  -TauCeti.Real.jacobiCn k x * TauCeti.Real.jacobiDn k x / TauCeti.Real.jacobiSn k x ^ 2

/-- Elliptic Jacobi CMS potential `V(x) = 1 / sn(k, x)^2` (`Calogero.tex:76`). -/
noncomputable def jacobiV (k x : ℝ) : ℝ :=
  1 / TauCeti.Real.jacobiSn k x ^ 2

theorem jacobiF_apply (k x : ℝ) : jacobiF k x = 1 / TauCeti.Real.jacobiSn k x := by rfl

theorem jacobiFp_apply (k x : ℝ) :
    jacobiFp k x =
      -TauCeti.Real.jacobiCn k x * TauCeti.Real.jacobiDn k x /
        TauCeti.Real.jacobiSn k x ^ 2 := by rfl

theorem jacobiV_apply (k x : ℝ) :
    jacobiV k x = 1 / TauCeti.Real.jacobiSn k x ^ 2 := by rfl

/-- Oddness of `jacobiF k`. -/
theorem jacobiF_odd (k : ℝ) : Function.Odd (jacobiF k) := fun x ↦ by
  simp only [jacobiF_apply, TauCeti.Real.jacobiSn_neg]; ring

/-- Evenness of `jacobiFp k`. -/
theorem jacobiFp_even (k x : ℝ) : jacobiFp k (-x) = jacobiFp k x := by
  simp only [jacobiFp_apply, TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg,
    TauCeti.Real.jacobiDn_neg]
  ring

/-- Derivative relation `HasDerivAt (jacobiF k) (jacobiFp k x) x` when `k^2 < 1` and
`sn(k, x) ≠ 0`. -/
theorem hasDerivAt_jacobiF {k x : ℝ} (hk : k ^ 2 < 1) (hx : TauCeti.Real.jacobiSn k x ≠ 0) :
    HasDerivAt (jacobiF k) (jacobiFp k x) x := by
  have hd : HasDerivAt (fun t ↦ (TauCeti.Real.jacobiSn k t)⁻¹)
      (-(TauCeti.Real.jacobiCn k x * TauCeti.Real.jacobiDn k x) /
        TauCeti.Real.jacobiSn k x ^ 2) x :=
    (TauCeti.Real.hasDerivAt_jacobiSn hk x).inv hx
  have heq : (fun t ↦ (TauCeti.Real.jacobiSn k t)⁻¹) = jacobiF k := by
    ext t; simp [jacobiF, one_div]
  rw [← heq]
  refine hd.congr_deriv ?_; simp [jacobiFp]

/-- The elliptic pair `(1 / sn(k, x), 1 / sn^2(k, x))` satisfies `IsCalogeroFactorization` on
`{x : ℝ | sn(k, x) ≠ 0}` whenever `k^2 < 1` (`Calogero.tex:74–76`). -/
theorem jacobiF_isCalogeroFactorization {k : ℝ} (hk : k ^ 2 < 1) :
    IsCalogeroFactorization (jacobiF k) (jacobiFp k) (jacobiV k)
      {x : ℝ | TauCeti.Real.jacobiSn k x ≠ 0} := by
  rw [isCalogeroFactorization_iff]
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, fun x hx y hy hxy hV ↦ ?_⟩
  · simpa [TauCeti.Real.jacobiSn_neg] using hx
  · simp only [Set.mem_ofPred_eq] at hx
    simp only [jacobiV_apply, jacobiF_apply, TauCeti.Real.jacobiSn_neg]
    field_simp [hx]
  · simp only [Set.mem_ofPred_eq] at hx hy hxy
    set sx := TauCeti.Real.jacobiSn k x
    set sy := TauCeti.Real.jacobiSn k y
    set cx := TauCeti.Real.jacobiCn k x
    set cy := TauCeti.Real.jacobiCn k y
    set dx := TauCeti.Real.jacobiDn k x
    set dy := TauCeti.Real.jacobiDn k y
    have hden_pos : 0 < 1 - k ^ 2 * sx ^ 2 * sy ^ 2 :=
      TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk x y
    have hsn_add : TauCeti.Real.jacobiSn k (x + y) =
        (sx * cy * dy + sy * cx * dx) / (1 - k ^ 2 * sx ^ 2 * sy ^ 2) :=
      TauCeti.Real.jacobiSn_add hk x y
    have hnum_ne : sx * cy * dy + sy * cx * dx ≠ 0 := fun h0 ↦
      hxy (by rw [hsn_add, h0, zero_div])
    have hsq : sy ^ 2 - sx ^ 2 ≠ 0 := fun h0 ↦ hV <| by
      simp only [jacobiV_apply]
      rw [show TauCeti.Real.jacobiSn k y ^ 2 = TauCeti.Real.jacobiSn k x ^ 2 by
        change sy ^ 2 = sx ^ 2; linarith]
    have hcx2 : cx ^ 2 = 1 - sx ^ 2 := by
      linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k x]
    have hcy2 : cy ^ 2 = 1 - sy ^ 2 := by
      linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k y]
    have hdx2 : dx ^ 2 = 1 - k ^ 2 * sx ^ 2 := TauCeti.Real.jacobiDn_sq hk.le x
    have hdy2 : dy ^ 2 = 1 - k ^ 2 * sy ^ 2 := TauCeti.Real.jacobiDn_sq hk.le y
    have hVdiff : 1 / sx ^ 2 - 1 / sy ^ 2 = (sy ^ 2 - sx ^ 2) / (sx ^ 2 * sy ^ 2) := by
      field_simp [hx, hy]
    have hnum_eq : (1 / sx) * (-cy * dy / sy ^ 2) - (-cx * dx / sx ^ 2) * (1 / sy) =
        (sy * cx * dx - sx * cy * dy) / (sx ^ 2 * sy ^ 2) := by
      field_simp [hx, hy]; ring
    simp only [jacobiF_apply, jacobiFp_apply, jacobiV_apply]
    rw [hsn_add, one_div_div, hVdiff, hnum_eq,
      div_div_div_cancel_right₀ (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 hy)),
      div_eq_div_iff hnum_ne hsq]
    trans sy ^ 2 * cx ^ 2 * dx ^ 2 - sx ^ 2 * cy ^ 2 * dy ^ 2
    · rw [hcx2, hcy2, hdx2, hdy2]; ring
    · ring

private lemma jacobi_threeBody_clear (sx sy cx dx cy dy num den nc nd : ℝ)
    (hsx : sx ≠ 0) (hsy : sy ≠ 0) (hnum : num ≠ 0)
    (hpoly : -cx * dx * sy * (den ^ 2 * sy ^ 2 - num ^ 2) * num -
      cy * dy * sx * (num ^ 2 - den ^ 2 * sx ^ 2) * num -
      nc * nd * den * sx * sy * (sy ^ 2 - sx ^ 2) = 0) :
    let sxy := num / den
    let cxy := nc / den
    let dxy := nd / den
    (1 / sx) * (-cx * dx / sx ^ 2) * ((1 / sxy) ^ 2 - (1 / sy) ^ 2) +
      (1 / sy) * (-cy * dy / sy ^ 2) * ((1 / sx) ^ 2 - (1 / sxy) ^ 2) +
      (1 / sxy) * (-cxy * dxy / sxy ^ 2) * ((1 / sx) ^ 2 - (1 / sy) ^ 2) = 0 := by
  intro sxy cxy dxy
  dsimp only [sxy, cxy, dxy]
  field_simp [hsx, hsy, hnum]
  linear_combination hpoly

private theorem jacobi_threeBody_alg (k sx cx dx sy cy dy : ℝ)
    (hsx : sx ≠ 0) (hsy : sy ≠ 0)
    (hnum : sx * cy * dy + sy * cx * dx ≠ 0)
    (hcx2 : cx ^ 2 = 1 - sx ^ 2) (hcy2 : cy ^ 2 = 1 - sy ^ 2)
    (hdx2 : dx ^ 2 = 1 - k ^ 2 * sx ^ 2) (hdy2 : dy ^ 2 = 1 - k ^ 2 * sy ^ 2) :
    let den := 1 - k ^ 2 * sx ^ 2 * sy ^ 2
    let sxy := (sx * cy * dy + sy * cx * dx) / den
    let cxy := (cx * cy - sx * dx * sy * dy) / den
    let dxy := (dx * dy - k ^ 2 * sx * cx * sy * cy) / den
    (1 / sx) * (-cx * dx / sx ^ 2) * ((1 / sxy) ^ 2 - (1 / sy) ^ 2) +
      (1 / sy) * (-cy * dy / sy ^ 2) * ((1 / sx) ^ 2 - (1 / sxy) ^ 2) +
      (1 / sxy) * (-cxy * dxy / sxy ^ 2) * ((1 / sx) ^ 2 - (1 / sy) ^ 2) = 0 := by
  have hcx3 : cx ^ 3 = cx * (1 - sx ^ 2) := by rw [pow_succ, hcx2]; ring
  have hcx4 : cx ^ 4 = (1 - sx ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hcx2]
  have hcy3 : cy ^ 3 = cy * (1 - sy ^ 2) := by rw [pow_succ, hcy2]; ring
  have hcy4 : cy ^ 4 = (1 - sy ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hcy2]
  have hdx3 : dx ^ 3 = dx * (1 - k ^ 2 * sx ^ 2) := by rw [pow_succ, hdx2]; ring
  have hdx4 : dx ^ 4 = (1 - k ^ 2 * sx ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hdx2]
  have hdy3 : dy ^ 3 = dy * (1 - k ^ 2 * sy ^ 2) := by rw [pow_succ, hdy2]; ring
  have hdy4 : dy ^ 4 = (1 - k ^ 2 * sy ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hdy2]
  refine jacobi_threeBody_clear sx sy cx dx cy dy _ _ _ _ hsx hsy hnum ?_
  ring_nf
  simp only [hcx4, hcx3, hcx2, hdx4, hdx3, hdx2, hcy4, hcy3, hcy2, hdy4, hdy3, hdy2]
  ring

/-- Elliptic three-body algebraic identity for `jacobiF k` when `k^2 < 1` and `sn ≠ 0` at
`x, y, x + y`. -/
theorem threeBodyIdentity_jacobi {k : ℝ} (hk : k ^ 2 < 1) {x y : ℝ}
    (hx : TauCeti.Real.jacobiSn k x ≠ 0) (hy : TauCeti.Real.jacobiSn k y ≠ 0)
    (hxy : TauCeti.Real.jacobiSn k (x + y) ≠ 0) :
    jacobiF k x * jacobiFp k x * (jacobiF k (x + y) ^ 2 - jacobiF k y ^ 2) +
      jacobiF k y * jacobiFp k y * (jacobiF k x ^ 2 - jacobiF k (x + y) ^ 2) +
      jacobiF k (x + y) * jacobiFp k (x + y) * (jacobiF k x ^ 2 - jacobiF k y ^ 2) = 0 := by
  have hsn_add := TauCeti.Real.jacobiSn_add hk x y
  have hcn_add := TauCeti.Real.jacobiCn_add hk x y
  have hdn_add := TauCeti.Real.jacobiDn_add hk x y
  have hnum_ne : TauCeti.Real.jacobiSn k x * TauCeti.Real.jacobiCn k y *
      TauCeti.Real.jacobiDn k y + TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiCn k x *
      TauCeti.Real.jacobiDn k x ≠ 0 := fun h0 ↦ hxy (by rw [hsn_add, h0, zero_div])
  have hcx2 : TauCeti.Real.jacobiCn k x ^ 2 = 1 - TauCeti.Real.jacobiSn k x ^ 2 := by
    linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k x]
  have hcy2 : TauCeti.Real.jacobiCn k y ^ 2 = 1 - TauCeti.Real.jacobiSn k y ^ 2 := by
    linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k y]
  simp only [jacobiF_apply, jacobiFp_apply, hsn_add, hcn_add, hdn_add]
  exact jacobi_threeBody_alg k (TauCeti.Real.jacobiSn k x) (TauCeti.Real.jacobiCn k x)
    (TauCeti.Real.jacobiDn k x) (TauCeti.Real.jacobiSn k y) (TauCeti.Real.jacobiCn k y)
    (TauCeti.Real.jacobiDn k y) hx hy hnum_ne hcx2 hcy2
    (TauCeti.Real.jacobiDn_sq hk.le x) (TauCeti.Real.jacobiDn_sq hk.le y)

/-- Poisson involution `{Q₂, Q₃} = 0` for the elliptic Jacobi potential `1 / sn^2(k, x)`
(`Calogero.tex:76, 120`). -/
theorem poissonBracket_a2Q2_a2Q3_jacobi {k : ℝ} (hk : k ^ 2 < 1) (g : ℝ) {x : PhaseSpace 3}
    (h0 : TauCeti.Real.jacobiSn k (x.1 0 - x.1 1) ≠ 0)
    (h1 : TauCeti.Real.jacobiSn k (x.1 1 - x.1 2) ≠ 0)
    (h2 : TauCeti.Real.jacobiSn k (x.1 0 - x.1 2) ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      (a2Q2 (jacobiF k) g) (a2Q3 (jacobiF k) g) x = 0 := by
  have hd : ∀ j : Fin 3,
      HasDerivAt (jacobiF k) (jacobiFp k ⟪a2Root j, x.1⟫_ℝ) ⟪a2Root j, x.1⟫_ℝ := fun j ↦ by
    fin_cases j <;> exact hasDerivAt_jacobiF hk (by simpa using ‹_›)
  rw [poissonBracket_a2Q2_a2Q3_eq g hd]
  have hadd : ⟪a2Root 2, x.1⟫_ℝ = ⟪a2Root 0, x.1⟫_ℝ + ⟪a2Root 1, x.1⟫_ℝ := by
    rw [a2Root_two_eq_add, inner_add_left]
  rw [hadd, threeBodyIdentity_jacobi hk (by simpa using h0) (by simpa using h1)
    (by simpa [← hadd] using h2), mul_zero]

/-! ### 2. Full $5 \times 5$ Poisson Involution `{Qᵢ, Qⱼ} = 0` ($1 \le i, j \le 5$) -/

private theorem poissonBracket_add_left' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) {F₁ F₂ G : V → ℝ} {x : V}
    (h₁ : DifferentiableAt ℝ F₁ x) (h₂ : DifferentiableAt ℝ F₂ x) :
    ω.poissonBracket (fun y ↦ F₁ y + F₂ y) G x =
      ω.poissonBracket F₁ G x + ω.poissonBracket F₂ G x := by
  have hd := h₁.hasFDerivAt.fun_add h₂.hasFDerivAt
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hd.fderiv, add_apply]

private theorem poissonBracket_sub_left' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) {F₁ F₂ G : V → ℝ} {x : V}
    (h₁ : DifferentiableAt ℝ F₁ x) (h₂ : DifferentiableAt ℝ F₂ x) :
    ω.poissonBracket (fun y ↦ F₁ y - F₂ y) G x =
      ω.poissonBracket F₁ G x - ω.poissonBracket F₂ G x := by
  have hd := h₁.hasFDerivAt.fun_sub h₂.hasFDerivAt
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hd.fderiv, sub_apply]

private theorem poissonBracket_mul_left' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) {F₁ F₂ G : V → ℝ} {x : V}
    (h₁ : DifferentiableAt ℝ F₁ x) (h₂ : DifferentiableAt ℝ F₂ x) :
    ω.poissonBracket (fun y ↦ F₁ y * F₂ y) G x =
      F₁ x * ω.poissonBracket F₂ G x + ω.poissonBracket F₁ G x * F₂ x := by
  have hd := h₁.hasFDerivAt.fun_mul h₂.hasFDerivAt
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private theorem poissonBracket_pow_left' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) {F G : V → ℝ} {x : V}
    (hF : DifferentiableAt ℝ F x) (k : ℕ) :
    ω.poissonBracket (fun y ↦ F y ^ k) G x =
      (k : ℝ) * F x ^ (k - 1) * ω.poissonBracket F G x := by
  have hd := hF.hasFDerivAt.pow k
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hd.fderiv]
  simp only [smul_apply, nsmul_eq_mul, smul_eq_mul]

private lemma differentiableAt_div_const' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    DifferentiableAt ℝ (fun y ↦ f y / c) x := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

private theorem poissonBracket_div_const_left' {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω : TauCeti.SymplecticForm V) {F G : V → ℝ}
    (c : ℝ) (x : V) :
    ω.poissonBracket (fun y ↦ F y / c) G x = ω.poissonBracket F G x / c := by
  simp only [div_eq_mul_inv, mul_comm _ c⁻¹]
  exact ω.poissonBracket_const_mul_left c⁻¹ F G x

private theorem poissonBracket_a2Q4_left (f : ℝ → ℝ) (g : ℝ) (H : PhaseSpace 3 → ℝ)
    {x : PhaseSpace 3}
    (hd1 : DifferentiableAt ℝ a2Q1 x) (hd2 : DifferentiableAt ℝ (a2Q2 f g) x)
    (hd3 : DifferentiableAt ℝ (a2Q3 f g) x)
    (hb1 : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      a2Q1 H x = 0)
    (hb2 : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      (a2Q2 f g) H x = 0)
    (hb3 : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      (a2Q3 f g) H x = 0) :
    DifferentiableAt ℝ (a2Q4 f g) x ∧
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
        (a2Q4 f g) H x = 0 := by
  let ω := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))
  have ht1 : DifferentiableAt ℝ (fun y ↦ a2Q1 y ^ 4 / (24 : ℝ)) x :=
    differentiableAt_div_const' (hd1.fun_pow 4) (24 : ℝ)
  have ht2 : DifferentiableAt ℝ (fun y ↦ a2Q1 y ^ 2 * a2Q2 f g y / (2 : ℝ)) x :=
    differentiableAt_div_const' ((hd1.fun_pow 2).fun_mul hd2) (2 : ℝ)
  have ht3 : DifferentiableAt ℝ (fun y ↦ a2Q1 y * a2Q3 f g y) x := hd1.fun_mul hd3
  have ht4 : DifferentiableAt ℝ (fun y ↦ a2Q2 f g y ^ 2 / (2 : ℝ)) x :=
    differentiableAt_div_const' (hd2.fun_pow 2) (2 : ℝ)
  have hd : DifferentiableAt ℝ (a2Q4 f g) x := by
    rw [show a2Q4 f g = fun y ↦ a2Q1 y ^ 4 / (24 : ℝ) - a2Q1 y ^ 2 * a2Q2 f g y / (2 : ℝ) +
        a2Q1 y * a2Q3 f g y + a2Q2 f g y ^ 2 / (2 : ℝ) from funext (a2Q4_def f g)]
    exact ((ht1.fun_sub ht2).fun_add ht3).fun_add ht4
  refine ⟨hd, ?_⟩
  rw [show a2Q4 f g = fun y ↦ (a2Q1 y ^ 4 / (24 : ℝ) - a2Q1 y ^ 2 * a2Q2 f g y / (2 : ℝ) +
      a2Q1 y * a2Q3 f g y) + a2Q2 f g y ^ 2 / (2 : ℝ) from funext (a2Q4_def f g),
    poissonBracket_add_left' ω ((ht1.fun_sub ht2).fun_add ht3) ht4,
    poissonBracket_add_left' ω (ht1.fun_sub ht2) ht3,
    poissonBracket_sub_left' ω ht1 ht2,
    poissonBracket_div_const_left' ω (24 : ℝ), poissonBracket_div_const_left' ω (2 : ℝ),
    poissonBracket_div_const_left' ω (2 : ℝ), poissonBracket_pow_left' ω hd1 4,
    poissonBracket_mul_left' ω (hd1.fun_pow 2) hd2, poissonBracket_pow_left' ω hd1 2,
    poissonBracket_mul_left' ω hd1 hd3, poissonBracket_pow_left' ω hd2 2,
    hb1, hb2, hb3]
  ring

private theorem poissonBracket_a2Q5_left (f : ℝ → ℝ) (g : ℝ) (H : PhaseSpace 3 → ℝ)
    {x : PhaseSpace 3}
    (hd1 : DifferentiableAt ℝ a2Q1 x) (hd2 : DifferentiableAt ℝ (a2Q2 f g) x)
    (hd3 : DifferentiableAt ℝ (a2Q3 f g) x) (hd4 : DifferentiableAt ℝ (a2Q4 f g) x)
    (hb1 : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      a2Q1 H x = 0)
    (hb2 : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      (a2Q2 f g) H x = 0)
    (hb3 : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      (a2Q3 f g) H x = 0)
    (hb4 : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      (a2Q4 f g) H x = 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      (a2Q5 f g) H x = 0 := by
  let ω := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))
  have ht1 : DifferentiableAt ℝ (fun y ↦ a2Q1 y ^ 5 / (80 : ℝ)) x :=
    differentiableAt_div_const' (hd1.fun_pow 5) (80 : ℝ)
  have ht2 : DifferentiableAt ℝ (fun y ↦ a2Q1 y ^ 3 * a2Q2 f g y / (12 : ℝ)) x :=
    differentiableAt_div_const' ((hd1.fun_pow 3).fun_mul hd2) (12 : ℝ)
  have ht3 : DifferentiableAt ℝ (fun y ↦ a2Q1 y * a2Q2 f g y ^ 2 / (4 : ℝ)) x :=
    differentiableAt_div_const' (hd1.fun_mul (hd2.fun_pow 2)) (4 : ℝ)
  have ht4 : DifferentiableAt ℝ (fun y ↦ a2Q1 y * a2Q4 f g y / (2 : ℝ)) x :=
    differentiableAt_div_const' (hd1.fun_mul hd4) (2 : ℝ)
  have ht5 : DifferentiableAt ℝ (fun y ↦ a2Q2 f g y * a2Q3 f g y) x := hd2.fun_mul hd3
  rw [show a2Q5 f g = fun y ↦ (a2Q1 y ^ 5 / (80 : ℝ) - a2Q1 y ^ 3 * a2Q2 f g y / (12 : ℝ) -
      a2Q1 y * a2Q2 f g y ^ 2 / (4 : ℝ) + a2Q1 y * a2Q4 f g y / (2 : ℝ)) +
      a2Q2 f g y * a2Q3 f g y from funext (a2Q5_def f g),
    poissonBracket_add_left' ω (((ht1.fun_sub ht2).fun_sub ht3).fun_add ht4) ht5,
    poissonBracket_add_left' ω ((ht1.fun_sub ht2).fun_sub ht3) ht4,
    poissonBracket_sub_left' ω (ht1.fun_sub ht2) ht3,
    poissonBracket_sub_left' ω ht1 ht2,
    poissonBracket_div_const_left' ω (80 : ℝ), poissonBracket_div_const_left' ω (12 : ℝ),
    poissonBracket_div_const_left' ω (4 : ℝ), poissonBracket_div_const_left' ω (2 : ℝ),
    poissonBracket_pow_left' ω hd1 5, poissonBracket_mul_left' ω (hd1.fun_pow 3) hd2,
    poissonBracket_pow_left' ω hd1 3, poissonBracket_mul_left' ω hd1 (hd2.fun_pow 2),
    poissonBracket_pow_left' ω hd2 2, poissonBracket_mul_left' ω hd1 hd4,
    poissonBracket_mul_left' ω hd2 hd3, hb1, hb2, hb3, hb4]
  ring

/-- Full $5 \times 5$ Poisson involution `{anCharge f g i, anCharge f g j} = 0` for all
$1 \le i, j \le 5$ on $A_2$ (`Calogero.tex:115–121`) whenever `0 ≤ g`, `f` is differentiable at
the root inner products, and `{a2Q2, a2Q3} = 0`. -/
theorem a2Charge_poissonBracket_eq_zero {f fp : ℝ → ℝ} {g : ℝ} (hg : 0 ≤ g) {x : PhaseSpace 3}
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, x.1⟫_ℝ) ⟪a2Root j, x.1⟫_ℝ)
    (h23 : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
      (a2Q2 f g) (a2Q3 f g) x = 0) :
    ∀ i j : Fin 5,
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).poissonBracket
        (anCharge f g (i.1 + 1)) (anCharge f g (j.1 + 1)) x = 0 := by
  let ω := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))
  have hd1 : DifferentiableAt ℝ a2Q1 x := (hasFDerivAt_a2Q1 x).differentiableAt
  have hd2 : DifferentiableAt ℝ (a2Q2 f g) x := (hasFDerivAt_a2Q2 g hf).differentiableAt
  have hd3 : DifferentiableAt ℝ (a2Q3 f g) x := (hasFDerivAt_a2Q3 g hf).differentiableAt
  have h12 : ω.poissonBracket a2Q1 (a2Q2 f g) x = 0 := poissonBracket_a2Q1_a2Q2 g hf
  have h13 : ω.poissonBracket a2Q1 (a2Q3 f g) x = 0 := poissonBracket_a2Q1_a2Q3 g hf
  have h21 : ω.poissonBracket (a2Q2 f g) a2Q1 x = 0 := by
    rw [← ω.neg_poissonBracket, h12, neg_zero]
  have h31 : ω.poissonBracket (a2Q3 f g) a2Q1 x = 0 := by
    rw [← ω.neg_poissonBracket, h13, neg_zero]
  have h32 : ω.poissonBracket (a2Q3 f g) (a2Q2 f g) x = 0 := by
    rw [← ω.neg_poissonBracket, h23, neg_zero]
  obtain ⟨hd4, h41⟩ := poissonBracket_a2Q4_left f g a2Q1 hd1 hd2 hd3
    (ω.poissonBracket_self a2Q1 x) h21 h31
  obtain ⟨_, h42⟩ := poissonBracket_a2Q4_left f g (a2Q2 f g) hd1 hd2 hd3 h12
    (ω.poissonBracket_self (a2Q2 f g) x) h32
  obtain ⟨_, h43⟩ := poissonBracket_a2Q4_left f g (a2Q3 f g) hd1 hd2 hd3 h13 h23
    (ω.poissonBracket_self (a2Q3 f g) x)
  have h14 : ω.poissonBracket a2Q1 (a2Q4 f g) x = 0 := by
    rw [← ω.neg_poissonBracket, h41, neg_zero]
  have h24 : ω.poissonBracket (a2Q2 f g) (a2Q4 f g) x = 0 := by
    rw [← ω.neg_poissonBracket, h42, neg_zero]
  have h34 : ω.poissonBracket (a2Q3 f g) (a2Q4 f g) x = 0 := by
    rw [← ω.neg_poissonBracket, h43, neg_zero]
  have h44 : ω.poissonBracket (a2Q4 f g) (a2Q4 f g) x = 0 := ω.poissonBracket_self (a2Q4 f g) x
  have h51 : ω.poissonBracket (a2Q5 f g) a2Q1 x = 0 := poissonBracket_a2Q5_left f g a2Q1
    hd1 hd2 hd3 hd4 (ω.poissonBracket_self _ x) h21 h31 h41
  have h52 : ω.poissonBracket (a2Q5 f g) (a2Q2 f g) x = 0 := poissonBracket_a2Q5_left f g
    (a2Q2 f g) hd1 hd2 hd3 hd4 h12 (ω.poissonBracket_self _ x) h32 h42
  have h53 : ω.poissonBracket (a2Q5 f g) (a2Q3 f g) x = 0 := poissonBracket_a2Q5_left f g
    (a2Q3 f g) hd1 hd2 hd3 hd4 h13 h23 (ω.poissonBracket_self _ x) h43
  have h54 : ω.poissonBracket (a2Q5 f g) (a2Q4 f g) x = 0 := poissonBracket_a2Q5_left f g
    (a2Q4 f g) hd1 hd2 hd3 hd4 h14 h24 h34 h44
  have h15 : ω.poissonBracket a2Q1 (a2Q5 f g) x = 0 := by
    rw [← ω.neg_poissonBracket, h51, neg_zero]
  have h25 : ω.poissonBracket (a2Q2 f g) (a2Q5 f g) x = 0 := by
    rw [← ω.neg_poissonBracket, h52, neg_zero]
  have h35 : ω.poissonBracket (a2Q3 f g) (a2Q5 f g) x = 0 := by
    rw [← ω.neg_poissonBracket, h53, neg_zero]
  have h45 : ω.poissonBracket (a2Q4 f g) (a2Q5 f g) x = 0 := by
    rw [← ω.neg_poissonBracket, h54, neg_zero]
  have he1 : anCharge f g 1 = a2Q1 := funext (a2Charge_one_eq_a2Q1 f g)
  have he2 : anCharge f g 2 = a2Q2 f g := funext (a2Charge_two_eq_a2Q2 f hg)
  have he3 : anCharge f g 3 = a2Q3 f g := funext (a2Charge_three_eq_a2Q3 f hg)
  have he4 : anCharge f g 4 = a2Q4 f g := funext (a2Charge_four_eq_a2Q4 f hg)
  have he5 : anCharge f g 5 = a2Q5 f g := funext (a2Charge_five_eq_a2Q5 f hg)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.reduceAdd, he1, he2, he3, he4, he5]
  all_goals first
    | exact ω.poissonBracket_self _ x
    | exact h12 | exact h13 | exact h14 | exact h15
    | exact h21 | exact h23 | exact h24 | exact h25
    | exact h31 | exact h32 | exact h34 | exact h35
    | exact h41 | exact h42 | exact h43 | exact h45
    | exact h51 | exact h52 | exact h53 | exact h54

/-! ### 3. Spatial Ordering Persistence Along Arbitrary $H = Q_m$ Lax Flows
(`Calogero.tex:163–166`) -/

/-- Any charge `anCharge f g m` is conserved along any trajectory `(q, p)` admitting a Lax pair
`(anLaxMatrix f g (q s) (p s), M s)` (`Calogero.tex:106, 163–169`). -/
theorem anCharge_eq_of_isLaxPair {n : ℕ} (f : ℝ → ℝ) (g : ℝ) (m : ℕ)
    {q p : ℝ → EuclideanSpace ℝ (Fin (n + 1))} {M : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hLM : ∀ t : ℝ, Matrix.IsLaxPairAt (fun s ↦ anLaxMatrix f g (q s) (p s)) M t)
    (t t₀ : ℝ) :
    anCharge f g m (q t, p t) = anCharge f g m (q t₀, p t₀) := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [anCharge_succ]
    rw [Matrix.trace_pow_eq_of_isLaxPairOn convex_univ (fun s _ ↦ hLM s) (k + 1)
      (Set.mem_univ t) (Set.mem_univ t₀)]

private theorem anLaxMatrix_sq_trace_re {n : ℕ} (f : ℝ → ℝ) {g : ℝ} (hg : 0 ≤ g)
    (q p : EuclideanSpace ℝ (Fin (n + 1))) :
    ((anLaxMatrix f g q p ^ 2).trace).re =
      ∑ i : Fin (n + 1), p i ^ 2 + 2 * g *
        ∑ i : Fin (n + 1), ∑ j ∈ (Finset.univ.filter fun j ↦ i < j), f (q i - q j) ^ 2 := by
  have hsq : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg
  rw [pow_two, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  have hterm : ∀ i k : Fin (n + 1), (anLaxMatrix f g q p i k * anLaxMatrix f g q p k i).re =
      if k = i then p i ^ 2 else g * f (q (min i k) - q (max i k)) ^ 2 := fun i k ↦ by
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · rw [ite_eq_right hlt.ne', anLaxMatrix_lt f g q p hlt,
        anLaxMatrix_gt f g q p hlt, min_eq_left hlt.le, max_eq_right hlt.le]
      have hre : (Complex.I * (Real.sqrt g : ℂ) * (f (q i - q k) : ℂ) *
          (-Complex.I * (Real.sqrt g : ℂ) * (f (q i - q k) : ℂ))).re =
          (Real.sqrt g * Real.sqrt g) * f (q i - q k) ^ 2 := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          sub_zero, zero_sub, one_mul, zero_add, neg_zero]
        ring
      rw [hre, hsq]
    · simp [sq]
    · rw [ite_eq_right hgt.ne, anLaxMatrix_gt f g q p hgt,
        anLaxMatrix_lt f g q p hgt, min_eq_right hgt.le, max_eq_left hgt.le]
      have hre : (-Complex.I * (Real.sqrt g : ℂ) * (f (q k - q i) : ℂ) *
          (Complex.I * (Real.sqrt g : ℂ) * (f (q k - q i) : ℂ))).re =
          (Real.sqrt g * Real.sqrt g) * f (q k - q i) ^ 2 := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          sub_zero, zero_sub, one_mul, zero_add, neg_zero]
        ring
      rw [hre, hsq]
  simp_rw [hterm]
  have hsplit : ∀ i : Fin (n + 1),
      (∑ k : Fin (n + 1), if k = i then p i ^ 2 else g * f (q (min i k) - q (max i k)) ^ 2) =
      p i ^ 2 + ∑ k ∈ Finset.univ.erase i, g * f (q (min i k) - q (max i k)) ^ 2 := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
    congr 1; exact Finset.sum_congr rfl fun k hk ↦ ite_eq_right (Finset.ne_of_mem_erase hk)
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  have hsymm :
      (∑ i : Fin (n + 1), ∑ k ∈ Finset.univ.erase i, g * f (q (min i k) - q (max i k)) ^ 2) =
      2 * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), g * f (q i - q j) ^ 2 := by
    have h1 : ∀ i : Fin (n + 1),
        (∑ k ∈ Finset.univ.erase i, g * f (q (min i k) - q (max i k)) ^ 2) =
        (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), g * f (q i - q j) ^ 2) +
          ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), g * f (q j - q i) ^ 2 := fun i ↦ by
      have hdisj : Disjoint (Finset.univ.filter fun j ↦ i < j)
          (Finset.univ.filter fun j ↦ j < i) :=
        Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ h1.asymm h2
      have hunion : Finset.univ.erase i =
          (Finset.univ.filter fun j ↦ i < j) ∪ (Finset.univ.filter fun j ↦ j < i) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ⟨fun h ↦ lt_or_gt_of_ne h.symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij := (Finset.mem_filter.mp hj).2
        rw [min_eq_left hij.le, max_eq_right hij.le]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji := (Finset.mem_filter.mp hj).2
        rw [min_eq_right hji.le, max_eq_left hji.le]
    simp_rw [h1, Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), g * f (q j - q i) ^ 2) =
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), g * f (q i - q j) ^ 2 := by
      have hl :
          (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), g * f (q j - q i) ^ 2) =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            if j < i then g * f (q j - q i) ^ 2 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter]
      have hr :
          (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), g * f (q i - q j) ^ 2) =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            if i < j then g * f (q i - q j) ^ 2 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter]
      rw [hl, hr, Finset.sum_comm]
    rw [hswap]; ring
  rw [hsymm]
  simp_rw [← Finset.mul_sum]
  ring

/-- For every `n : ℕ` and `0 ≤ g`, `anCharge f g 2` equals the canonical $A_n$ positive-root
`cmsHamiltonian` with potential `fun x ↦ f x ^ 2`. -/
theorem anCharge_two_eq_cmsHamiltonian {n : ℕ} (f : ℝ → ℝ) {g : ℝ} (hg : 0 ≤ g)
    (x : PhaseSpace (n + 1)) :
    anCharge f g 2 x =
      cmsHamiltonian
        (fun e : {e : Fin (n + 1) × Fin (n + 1) // e.1 < e.2} ↦ typeAPosRoot e.1.1 e.1.2)
        (fun _ ↦ g) (fun t ↦ f t ^ 2) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, anCharge_succ, show (1 + 1 : ℕ) = 2 from rfl,
    anLaxMatrix_sq_trace_re f hg, cmsHamiltonian_def]
  have hsum_pair : (∑ e : {e : Fin (n + 1) × Fin (n + 1) // e.1 < e.2},
        g * f ⟪typeAPosRoot e.1.1 e.1.2, x.1⟫_ℝ ^ 2) =
      g * ∑ i : Fin (n + 1), ∑ j ∈ (Finset.univ.filter fun j ↦ i < j), f (x.1 i - x.1 j) ^ 2 := by
    simp only [inner_typeAPosRoot, ← Finset.mul_sum]
    congr 1
    have hr : (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          f (x.1 i - x.1 j) ^ 2) =
        ∑ p ∈ Finset.univ.sigma (fun i : Fin (n + 1) ↦ Finset.univ.filter fun j ↦ i < j),
          f (x.1 p.1 - x.1 p.2) ^ 2 :=
      Finset.sum_sigma' Finset.univ (fun i ↦ Finset.univ.filter fun j ↦ i < j)
        (fun i j ↦ f (x.1 i - x.1 j) ^ 2)
    rw [hr]
    refine Finset.sum_bij (fun e _ ↦ ⟨e.1.1, e.1.2⟩) ?_ ?_ ?_ ?_
    · intro e _; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact e.2
    · intro ⟨⟨a1, a2⟩, ha⟩ _ ⟨⟨b1, b2⟩, hb⟩ _ h
      obtain ⟨rfl, rfl⟩ := Sigma.mk.inj h
      rfl
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact ⟨⟨(p.1, p.2), hp⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum_pair]; norm_num; ring

/-- Spatial ordering preservation along ANY higher-charge $H = Q_m$ Lax flow of the rational
$A_n$-Calogero system (`Calogero.tex:163–166`): conservation of $Q_2$ via the common Lax matrix
`anLaxMatrix` maintains `q t j < q t i` and the uniform separation `√(g / E)` for all `t`. -/
theorem calogero_spatial_ordering_of_isLaxPair {n : ℕ} {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin (n + 1))} {M : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hq : Continuous q)
    (hLM : ∀ t : ℝ, Matrix.IsLaxPairAt (fun s ↦ anLaxMatrix calogeroF g (q s) (p s)) M t)
    {t₀ : ℝ} (hinit : ∀ i j : Fin (n + 1), i < j → q t₀ j < q t₀ i) :
    let E := anCharge calogeroF g 2 (q t₀, p t₀)
    ∀ t (i j : Fin (n + 1)), i < j → Real.sqrt (g / E) ≤ q t i - q t j ∧ q t j < q t i := by
  intro E
  have hE : ∀ t, cmsHamiltonian
      (fun e : {e : Fin (n + 1) × Fin (n + 1) // e.1 < e.2} ↦ typeAPosRoot e.1.1 e.1.2)
      (fun _ ↦ g) calogeroV (q t, p t) ≤ E := fun t ↦ by
    have hV : (fun t ↦ calogeroF t ^ 2) = calogeroV := funext fun x ↦ by
      simp [calogeroF_apply, calogeroV_apply]
    rw [← hV, ← anCharge_two_eq_cmsHamiltonian calogeroF hg.le,
      anCharge_eq_of_isLaxPair calogeroF g 2 hLM t t₀]
  exact calogero_spatial_ordering_of_energy_le hg hq hE hinit

/-- Spatial ordering preservation along ANY higher-charge $H = Q_m$ Lax flow of the hyperbolic
$A_n$-Calogero–Moser system (`Calogero.tex:163–166`). -/
theorem calogeroMoser_spatial_ordering_of_isLaxPair {n : ℕ} {g : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin (n + 1))} {M : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hq : Continuous q)
    (hLM : ∀ t : ℝ, Matrix.IsLaxPairAt (fun s ↦ anLaxMatrix calogeroMoserF g (q s) (p s)) M t)
    {t₀ : ℝ} (hinit : ∀ i j : Fin (n + 1), i < j → q t₀ j < q t₀ i) :
    let E := anCharge calogeroMoserF g 2 (q t₀, p t₀)
    ∀ t (i j : Fin (n + 1)), i < j →
      Real.arsinh (Real.sqrt (g / E)) ≤ q t i - q t j ∧ q t j < q t i := by
  intro E
  have hE : ∀ t, cmsHamiltonian
      (fun e : {e : Fin (n + 1) × Fin (n + 1) // e.1 < e.2} ↦ typeAPosRoot e.1.1 e.1.2)
      (fun _ ↦ g) calogeroMoserV (q t, p t) ≤ E := fun t ↦ by
    have hV : (fun t ↦ calogeroMoserF t ^ 2) = calogeroMoserV := funext fun x ↦ by
      simp [calogeroMoserF_apply, calogeroMoserV_apply]
    rw [← hV, ← anCharge_two_eq_cmsHamiltonian calogeroMoserF hg.le,
      anCharge_eq_of_isLaxPair calogeroMoserF g 2 hLM t t₀]
  exact calogeroMoser_spatial_ordering_of_energy_le hg hq hE hinit

/-! ### 4. Figure 1 Intercept Enclosures & $A_2$-Calogero $H = Q_3$ Zero Phase Shifts -/

private lemma sin_mem_Icc_of_bound (x lo hi : ℝ) (hxlo : lo ≤ x) (hxhi : x ≤ hi)
    (hlo0 : 0 ≤ lo) (hhi1 : hi ≤ 1) :
    Real.sin x ∈ Set.Icc (lo - lo ^ 3 / 6 - hi ^ 5 / 100)
      (hi - hi ^ 3 / 6 + hi ^ 5 / 100) := by
  have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb := abs_le.mp (Real.sin_bound hx1)
  have hax : |x| ≤ hi := abs_le.mpr ⟨by linarith, by linarith⟩
  have hax5 : |x| ^ 5 / 100 ≤ hi ^ 5 / 100 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hax 5) (by norm_num)
  have hf_mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → a - a ^ 3 / 6 ≤ b - b ^ 3 / 6 := by
    intro a b ha hab hb1
    have hdiff : (b - b ^ 3 / 6) - (a - a ^ 3 / 6) =
        (b - a) * (1 - (a ^ 2 + a * b + b ^ 2) / 6) := by ring
    have hle : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
    nlinarith [sub_nonneg.mpr hab]
  have hf1 := hf_mono lo x hlo0 hxlo (hxhi.trans hhi1)
  have hf2 := hf_mono x hi (hlo0.trans hxlo) hxhi hhi1
  exact ⟨by linarith, by linarith⟩

private lemma cos_nine_mem_Icc :
    Real.cos (-9) ∈ Set.Icc (-91114 / 100000 : ℝ) (-91112 / 100000) := by
  set t : ℝ := 3 * π - 9
  have hpi_lo : (3141592 / 1000000 : ℝ) < π := by linarith [Real.pi_gt_d6]
  have hpi_hi : π < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have ht_lo : (212388 / 1000000 : ℝ) ≤ t / 2 := by dsimp [t]; linarith
  have ht_hi : t / 2 ≤ (212390 / 1000000 : ℝ) := by dsimp [t]; linarith
  have hs := sin_mem_Icc_of_bound (t / 2) _ _ ht_lo ht_hi (by norm_num) (by norm_num)
  have hs_lo : (210785 / 1000000 : ℝ) ≤ Real.sin (t / 2) := by
    linarith [hs.1, show (210785 / 1000000 : ℝ) ≤ 212388 / 1000000 -
      (212388 / 1000000) ^ 3 / 6 - (212390 / 1000000) ^ 5 / 100 by norm_num]
  have hs_hi : Real.sin (t / 2) ≤ (210798 / 1000000 : ℝ) := by
    linarith [hs.2, show (212390 / 1000000 : ℝ) - (212390 / 1000000) ^ 3 / 6 +
      (212390 / 1000000) ^ 5 / 100 ≤ 210798 / 1000000 by norm_num]
  have h2t : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    rw [show t = 2 * (t / 2) by ring, Real.cos_two_mul', Real.cos_sq']; ring
  have hcos9 : Real.cos (-9) = -(1 - 2 * Real.sin (t / 2) ^ 2) := by
    rw [Real.cos_neg, show (9 : ℝ) = π - t + 2 * π by dsimp [t]; ring, Real.cos_add_two_pi,
      Real.cos_pi_sub, h2t]
  rw [hcos9]
  have hsq_lo : (210785 / 1000000 : ℝ) ^ 2 ≤ Real.sin (t / 2) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hs_lo 2
  have hsq_hi : Real.sin (t / 2) ^ 2 ≤ (210798 / 1000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hs_hi 2
  exact ⟨by linarith [show (-91114 / 100000 : ℝ) ≤ -(1 - 2 * (210785 / 1000000) ^ 2) by norm_num],
    by linarith [show -(1 - 2 * (210798 / 1000000 : ℝ) ^ 2) ≤ -91112 / 100000 by norm_num]⟩

/-- Certified rational enclosures for the Figure 1 (`Calogero.tex:305`) Marchioro asymptotes
`marchioroQInf (3 / 2) (1 / 4) 4 (-3)` matching `(-1.50968, 2.54580, -1.03612)`. -/
theorem marchioroQInf_fig1_bounds :
    9 * (1 / 4 : ℝ) < 2 * (4 : ℝ) ^ 2 ∧
      Real.cos (3 * (-3 : ℝ)) ^ 2 < 1 - 9 * (1 / 4 : ℝ) / (2 * (4 : ℝ) ^ 2) ∧
      marchioroQInf (3 / 2) (1 / 4) 4 (-3) 0 ∈ Set.Ioo (-1511 / 1000 : ℝ) (-1508 / 1000) ∧
      marchioroQInf (3 / 2) (1 / 4) 4 (-3) 1 ∈ Set.Ioo (2544 / 1000 : ℝ) (2547 / 1000) ∧
      marchioroQInf (3 / 2) (1 / 4) 4 (-3) 2 ∈ Set.Ioo (-1038 / 1000 : ℝ) (-1035 / 1000) := by
  have hc9 := cos_nine_mem_Icc
  rw [show (-9 : ℝ) = 3 * (-3 : ℝ) by ring] at hc9
  have hc9_sq : Real.cos (3 * (-3)) ^ 2 ∈ Set.Icc ((91112 / 100000 : ℝ) ^ 2)
      ((91114 / 100000 : ℝ) ^ 2) := by
    have ha : (91112 / 100000 : ℝ) ≤ -Real.cos (3 * (-3)) := by linarith [hc9.2]
    have hb : -Real.cos (3 * (-3)) ≤ (91114 / 100000 : ℝ) := by linarith [hc9.1]
    rw [show Real.cos (3 * (-3)) ^ 2 = (-Real.cos (3 * (-3))) ^ 2 by ring]
    exact ⟨pow_le_pow_left₀ (by norm_num) ha 2,
      pow_le_pow_left₀ (le_trans (by norm_num) ha) hb 2⟩
  have hcos_lt : Real.cos (3 * (-3 : ℝ)) ^ 2 < 1 - 9 * (1 / 4 : ℝ) / (2 * (4 : ℝ) ^ 2) := by
    linarith [hc9_sq.2, show ((91114 / 100000 : ℝ) ^ 2) < 1 - 9 * (1 / 4) / (2 * 4 ^ 2) by norm_num]
  have hκ2 : marchioroKappa (1 / 4) 4 ^ 2 = 119 / 128 := by
    rw [marchioroKappa_def, Real.sq_sqrt (by norm_num)]; norm_num
  set rt := Real.sqrt (marchioroKappa (1 / 4) 4 ^ 2 - Real.cos (3 * (-3)) ^ 2)
  have hrt_lo : (31545 / 100000 : ℝ) < rt :=
    Real.lt_sqrt_of_sq_lt (by rw [hκ2]; linarith [hc9_sq.2,
      show (31545 / 100000 : ℝ) ^ 2 < 119 / 128 - (91114 / 100000) ^ 2 by norm_num])
  have hrt_hi : rt < (31552 / 100000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 31552 / 100000)).mpr (by
      rw [hκ2]; linarith [hc9_sq.1,
        show 119 / 128 - (91112 / 100000 : ℝ) ^ 2 < (31552 / 100000) ^ 2 by norm_num])
  have hpi_lo : (3141592 / 1000000 : ℝ) < π := by linarith [Real.pi_gt_d6]
  have hpi_hi : π < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  set φ := marchioroPhiInf (1 / 4) 4 (-3)
  have hcb : rt < Real.cos (3 * (41655 / 100000 : ℝ)) := by
    have hsb := sin_mem_Icc_of_bound (π / 2 - 3 * (41655 / 100000))
      (3141592 / 2000000 - 3 * 41655 / 100000) (3141593 / 2000000 - 3 * 41655 / 100000)
      (by linarith) (by linarith) (by norm_num) (by norm_num)
    rw [← Real.sin_pi_div_two_sub]
    linarith [hsb.1, hrt_hi, show (31552 / 100000 : ℝ) < (3141592 / 2000000 - 3 * 41655 / 100000) -
      (3141592 / 2000000 - 3 * 41655 / 100000) ^ 3 / 6 -
      (3141593 / 2000000 - 3 * 41655 / 100000) ^ 5 / 100 by norm_num]
  have hca : Real.cos (3 * (41667 / 100000 : ℝ)) < rt := by
    have hsa := sin_mem_Icc_of_bound (π / 2 - 3 * (41667 / 100000))
      (3141592 / 2000000 - 3 * 41667 / 100000) (3141593 / 2000000 - 3 * 41667 / 100000)
      (by linarith) (by linarith) (by norm_num) (by norm_num)
    rw [← Real.sin_pi_div_two_sub]
    linarith [hsa.2, hrt_lo, show (3141593 / 2000000 - 3 * 41667 / 100000 : ℝ) -
      (3141593 / 2000000 - 3 * 41667 / 100000) ^ 3 / 6 +
      (3141593 / 2000000 - 3 * 41667 / 100000) ^ 5 / 100 < 31545 / 100000 by norm_num]
  have hφ_lo : (41655 / 100000 : ℝ) < φ := by
    have hle := Real.arccos_lt_arccos (by linarith [Real.neg_one_le_cos (3 * (41655 / 100000))])
      hcb (Real.cos_le_one _)
    rw [Real.arccos_cos (by norm_num) (by linarith)] at hle
    dsimp [φ]; rw [marchioroPhiInf_def]; change 1 / 3 * Real.arccos rt > 41655 / 100000; linarith
  have hφ_hi : φ < (41667 / 100000 : ℝ) := by
    have hle := Real.arccos_lt_arccos (Real.neg_one_le_cos _) hca
      (by linarith [Real.cos_le_one (3 * (41667 / 100000))])
    rw [Real.arccos_cos (by norm_num) (by linarith)] at hle
    dsimp [φ]; rw [marchioroPhiInf_def]; change 1 / 3 * Real.arccos rt < 41667 / 100000; linarith
  have hsφ_lo : (40437 / 100000 : ℝ) ≤ Real.sin φ := by
    have hs := (sin_mem_Icc_of_bound φ (41655 / 100000) (41667 / 100000) hφ_lo.le hφ_hi.le
      (by norm_num) (by norm_num)).1
    linarith [show (40437 / 100000 : ℝ) ≤ 41655 / 100000 - (41655 / 100000) ^ 3 / 6 -
      (41667 / 100000) ^ 5 / 100 by norm_num]
  have hsφ_hi : Real.sin φ ≤ (40475 / 100000 : ℝ) := by
    have hs := (sin_mem_Icc_of_bound φ (41655 / 100000) (41667 / 100000) hφ_lo.le hφ_hi.le
      (by norm_num) (by norm_num)).2
    linarith [show (41667 / 100000 : ℝ) - (41667 / 100000) ^ 3 / 6 +
      (41667 / 100000) ^ 5 / 100 ≤ 40475 / 100000 by norm_num]
  have hs2 := sin_mem_Icc_of_bound (φ / 2) (41655 / 200000) (41667 / 200000)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hs2_lo : (20675 / 100000 : ℝ) ≤ Real.sin (φ / 2) := by
    linarith [hs2.1, show (20675 / 100000 : ℝ) ≤ (41655 / 200000) -
      (41655 / 200000) ^ 3 / 6 - (41667 / 200000) ^ 5 / 100 by norm_num]
  have hs2_hi : Real.sin (φ / 2) ≤ (20685 / 100000 : ℝ) := by
    linarith [hs2.2, show (41667 / 200000 : ℝ) - (41667 / 200000) ^ 3 / 6 +
      (41667 / 200000) ^ 5 / 100 ≤ 20685 / 100000 by norm_num]
  have hs2_sq_lo : (20675 / 100000 : ℝ) ^ 2 ≤ Real.sin (φ / 2) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hs2_lo 2
  have hs2_sq_hi : Real.sin (φ / 2) ^ 2 ≤ (20685 / 100000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hs2_hi 2
  have hcφ_lo : (91442 / 100000 : ℝ) ≤ Real.cos φ := by
    rw [show φ = 2 * (φ / 2) by ring, Real.cos_two_mul', Real.cos_sq']
    linarith [hs2_sq_hi, show (91442 / 100000 : ℝ) ≤ 1 - 2 * (20685 / 100000) ^ 2 by norm_num]
  have hcφ_hi : Real.cos φ ≤ (91452 / 100000 : ℝ) := by
    rw [show φ = 2 * (φ / 2) by ring, Real.cos_two_mul', Real.cos_sq']
    linarith [hs2_sq_lo, show 1 - 2 * (20675 / 100000 : ℝ) ^ 2 ≤ 91452 / 100000 by norm_num]
  have hr3_lo : (173205 / 100000 : ℝ) < Real.sqrt 3 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr3_hi : Real.sqrt 3 < (173206 / 100000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 173206 / 100000)).mpr (by norm_num)
  have hc18 : Real.cos (6 * (-3)) ∈ Set.Icc (66027 / 100000 : ℝ) (66036 / 100000) := by
    rw [show (6 * (-3 : ℝ)) = 2 * (3 * (-3 : ℝ)) by ring, Real.cos_two_mul]
    exact ⟨by linarith [hc9_sq.1,
        show (66027 / 100000 : ℝ) ≤ 2 * (91112 / 100000) ^ 2 - 1 by norm_num],
      by linarith [hc9_sq.2,
        show 2 * (91114 / 100000 : ℝ) ^ 2 - 1 ≤ 66036 / 100000 by norm_num]⟩
  set den := 3 * Real.sqrt (3 / 2) * Real.sqrt (1 + 9 * (1 / 4) / 4 ^ 2 + Real.cos (6 * (-3)))
  set c := 4 * Real.cos (3 * (-3)) / den
  have hden2 : den ^ 2 = (27 / 2) * (73 / 64 + Real.cos (6 * (-3))) := by
    dsimp [den]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by linarith [hc18.1])]; ring
  have hden_pos : 0 < den := by
    dsimp [den]
    have hs1 : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
    have hs2' : 0 < Real.sqrt (1 + 9 * (1 / 4) / 4 ^ 2 + Real.cos (6 * (-3))) :=
      Real.sqrt_pos.mpr (by linarith [hc18.1])
    positivity
  have hden_lo : (49306 / 10000 : ℝ) ≤ den :=
    le_of_pow_le_pow_left₀ two_ne_zero hden_pos.le (by
      rw [hden2]; linarith [hc18.1, show (49306 / 10000 : ℝ) ^ 2 ≤
        (27 / 2) * (73 / 64 + 66027 / 100000) by norm_num])
  have hden_hi : den ≤ (49310 / 10000 : ℝ) :=
    le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by
      rw [hden2]; linarith [hc18.2, show (27 / 2) * (73 / 64 + 66036 / 100000 : ℝ) ≤
        (49310 / 10000) ^ 2 by norm_num])
  have hc_lo : (-7392 / 10000 : ℝ) ≤ c := by
    dsimp [c]; rw [le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonpos_left hden_lo (by norm_num : (-7392 / 10000 : ℝ) ≤ 0)
    linarith [hc9.1, hmul]
  have hc_hi : c ≤ (-73905 / 100000 : ℝ) := by
    dsimp [c]; rw [div_le_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonpos_left hden_hi (by norm_num : (-73905 / 100000 : ℝ) ≤ 0)
    linarith [hc9.2, hmul]
  have hr3s_lo : (173205 / 100000 : ℝ) * (40437 / 100000) ≤ Real.sqrt 3 * Real.sin φ :=
    mul_le_mul hr3_lo.le hsφ_lo (by norm_num) (by linarith)
  have hr3s_hi : Real.sqrt 3 * Real.sin φ ≤ (173206 / 100000 : ℝ) * (40475 / 100000) :=
    mul_le_mul hr3_hi.le hsφ_hi (by linarith) (by norm_num)
  have hc_fold (i : Fin 3) : marchioroQInf (3 / 2) (1 / 4) 4 (-3) i = match i with
      | 0 => c * (3 * Real.cos φ - Real.sqrt 3 * Real.sin φ)
      | 1 => c * (-3 * Real.cos φ - Real.sqrt 3 * Real.sin φ)
      | 2 => c * (2 * Real.sqrt 3 * Real.sin φ) := by
    fin_cases i <;> simp [marchioroQInf_zero, marchioroQInf_one, marchioroQInf_two, c, den, φ]
  refine ⟨by norm_num, hcos_lt, ?_, ?_, ?_⟩
  · rw [hc_fold 0]
    have hm_lo : (20421 / 10000 : ℝ) ≤ 3 * Real.cos φ - Real.sqrt 3 * Real.sin φ := by
      linarith [hcφ_lo, hr3s_hi]
    have hm_hi : 3 * Real.cos φ - Real.sqrt 3 * Real.sin φ ≤ (20432 / 10000 : ℝ) := by
      linarith [hcφ_hi, hr3s_lo]
    have hq_lo : (-7392 / 10000 : ℝ) * (20432 / 10000) ≤
        c * (3 * Real.cos φ - Real.sqrt 3 * Real.sin φ) := by
      have hpos := mul_le_mul (neg_le_neg hc_lo) hm_hi (by linarith) (by norm_num)
      linarith
    have hq_hi : c * (3 * Real.cos φ - Real.sqrt 3 * Real.sin φ) ≤
        (-73905 / 100000 : ℝ) * (20421 / 10000) := by
      have hpos := mul_le_mul (neg_le_neg hc_hi) hm_lo (by norm_num) (by linarith)
      linarith
    exact ⟨lt_of_lt_of_le (by norm_num) hq_lo, lt_of_le_of_lt hq_hi (by norm_num)⟩
  · rw [hc_fold 1]
    have hm_lo : (-34447 / 10000 : ℝ) ≤ -3 * Real.cos φ - Real.sqrt 3 * Real.sin φ := by
      linarith [hcφ_hi, hr3s_hi]
    have hm_hi : -3 * Real.cos φ - Real.sqrt 3 * Real.sin φ ≤ (-34435 / 10000 : ℝ) := by
      linarith [hcφ_lo, hr3s_lo]
    have hq_lo : (-73905 / 100000 : ℝ) * (-34435 / 10000) ≤
        c * (-3 * Real.cos φ - Real.sqrt 3 * Real.sin φ) := by
      have hpos := mul_le_mul (neg_le_neg hc_hi) (neg_le_neg hm_hi) (by norm_num) (by linarith)
      linarith
    have hq_hi : c * (-3 * Real.cos φ - Real.sqrt 3 * Real.sin φ) ≤
        (-7392 / 10000 : ℝ) * (-34447 / 10000) := by
      have hpos := mul_le_mul (neg_le_neg hc_lo) (neg_le_neg hm_lo) (by linarith) (by norm_num)
      linarith
    exact ⟨lt_of_lt_of_le (by norm_num) hq_lo, lt_of_le_of_lt hq_hi (by norm_num)⟩
  · rw [hc_fold 2]
    have hm_lo : (14007 / 10000 : ℝ) ≤ 2 * Real.sqrt 3 * Real.sin φ := by linarith [hr3s_lo]
    have hm_hi : 2 * Real.sqrt 3 * Real.sin φ ≤ (14022 / 10000 : ℝ) := by linarith [hr3s_hi]
    have hq_lo : (-7392 / 10000 : ℝ) * (14022 / 10000) ≤ c * (2 * Real.sqrt 3 * Real.sin φ) := by
      have hpos := mul_le_mul (neg_le_neg hc_lo) hm_hi (by linarith) (by norm_num)
      linarith
    have hq_hi : c * (2 * Real.sqrt 3 * Real.sin φ) ≤ (-73905 / 100000 : ℝ) * (14007 / 10000) := by
      have hpos := mul_le_mul (neg_le_neg hc_hi) hm_lo (by norm_num) (by linarith)
      linarith
    exact ⟨lt_of_lt_of_le (by norm_num) hq_lo, lt_of_le_of_lt hq_hi (by norm_num)⟩

/-- Zero overall classical phase shifts `δ₁ = δ₂ = δ₃ = 0` for the $A_2$-Calogero $H = Q_3$
scattering asymptotics (`Calogero.tex:348–362`, with repaired velocity `2 * (p_3^a)^2 * t` in `δ₁`).
-/
theorem a2Calogero_q3_asymp_phaseShift_eq_zero {q : ℝ → Fin 3 → ℝ} {qInf pInf : Fin 3 → ℝ}
    (htop0 : Tendsto (fun t ↦ q t 0 - (qInf 2 + pInf 2 ^ 2 * t)) atTop (𝓝 0))
    (htop1 : Tendsto (fun t ↦ q t 1 - (qInf 0 + pInf 0 ^ 2 * t)) atTop (𝓝 0))
    (htop2 : Tendsto (fun t ↦ q t 2 - (qInf 1 + pInf 1 ^ 2 * t)) atTop (𝓝 0))
    (hbot0 : Tendsto (fun t ↦ q t 0 - (qInf 1 + pInf 1 ^ 2 * t)) atBot (𝓝 0))
    (hbot1 : Tendsto (fun t ↦ q t 1 - (qInf 0 + pInf 0 ^ 2 * t)) atBot (𝓝 0))
    (hbot2 : Tendsto (fun t ↦ q t 2 - (qInf 2 + pInf 2 ^ 2 * t)) atBot (𝓝 0)) :
    Tendsto (fun t ↦ q t 0 - q (-t) 2 - 2 * pInf 2 ^ 2 * t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ q t 1 - q (-t) 1 - 2 * pInf 0 ^ 2 * t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ q t 2 - q (-t) 0 - 2 * pInf 1 ^ 2 * t) atTop (𝓝 0) := by
  have hb0 := hbot0.comp tendsto_neg_atTop_atBot
  have hb1 := hbot1.comp tendsto_neg_atTop_atBot
  have hb2 := hbot2.comp tendsto_neg_atTop_atBot
  refine ⟨?_, ?_, ?_⟩
  · simpa [sub_self] using (htop0.sub hb2).congr fun t ↦ by dsimp [Function.comp_def]; ring
  · simpa [sub_self] using (htop1.sub hb1).congr fun t ↦ by dsimp [Function.comp_def]; ring
  · simpa [sub_self] using (htop2.sub hb0).congr fun t ↦ by dsimp [Function.comp_def]; ring

end Papers.arxiv_2307_15210
