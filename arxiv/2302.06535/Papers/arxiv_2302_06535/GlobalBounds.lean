module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hudson, Xingjie Helen Li, "Dynamical
   properties of coarse-grained linear SDEs", arXiv:2302.06535v2,
   https://arxiv.org/abs/2302.06535. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06535.Autocovariance
public import Papers.arxiv_2302_06535.MatrixJensen

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Global Pointwise-in-Time Autocovariance Error Bounds (Theorem 4) and Counterexamples

Theorem 4 (`th:NDError`) scalar (`n = 1`) Loewner bounds, arbitrary-dimension trace, MSD, and
spectral-order eigenvalue bounds, small-lag Approach 2 nonpositivity under `(1 - C).PosDef`, and
`N = 3, n = 2` counterexamples to multi-dimensional Loewner bounds over `ℝ`, standard axioms.

## Source correspondence & errata

Corresponds to `LinearCG_MMS_accepted.tex`: Section 4.6, Theorem 4, Appendix A.2. On
`tridiagCounterexampleA`
and `coordProj23`, all four Loewner bounds fail near `τ = 0`, `C * B⁻¹ * C ≠ B⁻¹`, and `1 - C` is
singular (see `README.md#formalization-notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2302_06535
open Asymptotics Filter Matrix Topology
open scoped MatrixOrder InnerProductSpace

private lemma toSymm {ι : Type*} {M : Matrix ι ι ℝ} (h : M.IsHermitian) : M.IsSymm := by
  simpa [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using h
private lemma toHerm {ι : Type*} {M : Matrix ι ι ℝ} (h : M.IsSymm) : M.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact h.eq
private lemma posDet {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (h : M.PosDef) :
    IsUnit M.det := (isUnit_iff_isUnit_det M).mp h.isUnit
private lemma posSymm {ι : Type*} {M : Matrix ι ι ℝ} (h : M.PosDef) : M.IsSymm :=
  toSymm h.isHermitian
private abbrev eigU {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) : Matrix ι ι ℝ := hM.eigenvectorUnitary
private lemma exp_pi_apply {ι : Type*} [Finite ι] (v : ι → ℝ) (i : ι) :
    NormedSpace.exp v i = Real.exp (v i) := by
  have := Fintype.ofFinite ι; let L := Pi.evalAddMonoidHom (fun _ : ι ↦ ℝ) i
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) v).map L (continuous_apply i)
  rw [show (⇑L ∘ fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • v ^ k) =
    fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (v i) ^ k from funext fun k ↦ by simp [L]] at h1
  exact (h1.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (v i))).trans
    (congrFun Real.exp_eq_exp_ℝ (v i)).symm

/-! ### 1. Spectral Exponential and Functional Calculus Identities -/
section SpectralIdentities
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
private lemma exp_conj_orthogonal {Q : Matrix ι ι ℝ} (hQ : Q * Qᵀ = 1) (M : Matrix ι ι ℝ) :
    NormedSpace.exp (Q * M * Qᵀ) = Q * NormedSpace.exp M * Qᵀ := by
  rw [← inv_eq_right_inv hQ, exp_conj Q M ⟨⟨Q, Qᵀ, hQ, mul_eq_one_comm.mp hQ⟩, rfl⟩]
/-- Orthogonal conjugation commutes with the matrix inverse. -/
theorem inv_conj_orthogonal {Q : Matrix ι ι ℝ} (hQ : Q * Qᵀ = 1) (M : Matrix ι ι ℝ) :
    (Q * M * Qᵀ)⁻¹ = Q * M⁻¹ * Qᵀ := by
  by_cases hM : IsUnit M.det
  · refine inv_eq_right_inv ?_; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Qᵀ,
      mul_eq_one_comm.mp hQ, Matrix.one_mul, ← Matrix.mul_assoc M, mul_nonsing_inv M hM,
      Matrix.one_mul, hQ]
  · have hn : ¬ IsUnit (Q * M * Qᵀ).det := fun h ↦ by
      rw [det_mul, det_mul, IsUnit.mul_iff, IsUnit.mul_iff] at h; exact hM h.1.2
    rw [nonsing_inv_apply_not_isUnit _ hn, nonsing_inv_apply_not_isUnit _ hM,
      Matrix.mul_zero, Matrix.zero_mul]
private lemma uMulUt {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : eigU hM * (eigU hM)ᵀ = 1 := by
  simpa [star_eq_conjTranspose, eigU] using mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
private lemma specR {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    M = eigU hM * diagonal hM.eigenvalues * (eigU hM)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def, eigU] using
    hM.spectral_theorem
private lemma uConjMul {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (d₁ d₂ : ι → ℝ) :
    (eigU hM * diagonal d₁ * (eigU hM)ᵀ) * (eigU hM * diagonal d₂ * (eigU hM)ᵀ) =
      eigU hM * diagonal (fun i ↦ d₁ i * d₂ i) * (eigU hM)ᵀ := by
  have hUt : (eigU hM)ᵀ * eigU hM = 1 := by
    simpa [star_eq_conjTranspose, eigU] using mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (eigU hM)ᵀ, hUt, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal d₁), diagonal_mul_diagonal]
private lemma specInv {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    M⁻¹ = eigU hM.isHermitian * diagonal (fun i ↦ (hM.isHermitian.eigenvalues i)⁻¹) *
      (eigU hM.isHermitian)ᵀ := by
  rw [← cfc_inv_of_posDef hM, cfc_eq_eigenvectorUnitary (fun x : ℝ ↦ x⁻¹) hM.isHermitian]; rfl
/-- Spectral functional calculus of `x ↦ Real.exp (-τ * x)` on `M` equals `exp ((-τ) • M)`. -/
theorem cfc_exp_neg_smul {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (τ : ℝ) :
    cfc (fun x : ℝ ↦ Real.exp (-τ * x)) M = NormedSpace.exp ((-τ) • M) := by
  rw [show (-τ) • M = eigU hM * diagonal (fun i ↦ -τ * hM.eigenvalues i) * (eigU hM)ᵀ by
      conv_lhs => rw [specR hM]; rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases h : i = j <;> simp [h], exp_conj_orthogonal (uMulUt hM),
    exp_diagonal, show NormedSpace.exp (fun i : ι ↦ -τ * hM.eigenvalues i) =
      fun i : ι ↦ Real.exp (-τ * hM.eigenvalues i) from funext (exp_pi_apply _)]
  exact cfc_eq_eigenvectorUnitary _ hM
/-- Spectral functional calculus of `x ↦ x * exp (-τ / x)` on `M⁻¹` equals `M⁻¹ * exp (-τ M)`. -/
theorem cfc_autocov_eq {M : Matrix ι ι ℝ} (hM : M.PosDef) (τ : ℝ) :
    cfc (fun x : ℝ ↦ x * Real.exp (-τ / x)) M⁻¹ = M⁻¹ * NormedSpace.exp ((-τ) • M) := by
  rw [specInv hM, cfc_orthogonal_diagonal (uMulUt hM.isHermitian), ← cfc_exp_neg_smul
    hM.isHermitian τ, cfc_eq_eigenvectorUnitary _ hM.isHermitian]; symm
  rw [show (↑hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) = eigU hM.isHermitian from rfl,
    uConjMul hM.isHermitian]; congr 2; exact congrArg diagonal (funext fun i ↦ by simp)
/-- Spectral functional calculus for the Approach 1 upper-bound kernel on `M⁻¹`. -/
theorem cfc_upper_eq {M : Matrix ι ι ℝ} (hM : M.PosDef) (τ : ℝ) :
    cfc (fun x : ℝ ↦ (τ ^ 2 / 2) / x - x * Real.exp (-τ / x)) M⁻¹ =
      (τ ^ 2 / 2) • M - M⁻¹ * NormedSpace.exp ((-τ) • M) := by
  have hU := uMulUt hM.isHermitian; rw [← cfc_autocov_eq hM τ, specInv hM,
    cfc_orthogonal_diagonal hU, cfc_orthogonal_diagonal hU, show diagonal ((fun x : ℝ ↦
      (τ ^ 2 / 2) / x - x * Real.exp (-τ / x)) ∘ fun i ↦ (hM.isHermitian.eigenvalues i)⁻¹) =
      (τ ^ 2 / 2) • diagonal hM.isHermitian.eigenvalues - diagonal ((fun x : ℝ ↦
        x * Real.exp (-τ / x)) ∘ fun i ↦ (hM.isHermitian.eigenvalues i)⁻¹) by
      ext i j; by_cases hij : i = j <;> simp [hij, div_inv_eq_mul],
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← specR hM.isHermitian]
/-- Hermiticity of `cgAutocovFull β A Φ τ`. -/
theorem isHermitian_cgAutocovFull (β : ℝ) {A : Matrix ι ι ℝ} (hA : A.PosDef) (Φ : Matrix κ ι ℝ)
    (τ : ℝ) : (cgAutocovFull β A Φ τ).IsHermitian := by
  rw [cgAutocovFull_apply, ← neg_smul, Matrix.mul_assoc Φ _ _, ← cfc_autocov_eq hA τ]
  exact toHerm ((isSymm_conj Φ (isSymm_cfc _ A⁻¹)).smul β⁻¹)
/-- Positive semidefiniteness of `cgAutocovFull β A Φ τ`. -/
theorem posSemidef_cgAutocovFull [Finite κ] {β : ℝ} (hβ : 0 ≤ β) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (Φ : Matrix κ ι ℝ) (τ : ℝ) : (cgAutocovFull β A Φ τ).PosSemidef := by
  rw [cgAutocovFull_apply, ← neg_smul, Matrix.mul_assoc Φ _ _, ← cfc_autocov_eq hA τ]
  exact (posSemidef_conj Φ (posSemidef_cfc_of_posDef hA.inv fun _ hx ↦
    mul_nonneg hx.le (Real.exp_pos _).le)).smul (inv_nonneg.mpr hβ)
section FinKappa
variable [Fintype κ] [DecidableEq κ]
/-- Hermiticity of `cgAutocovApp1 β A Φ τ`. -/
theorem isHermitian_cgAutocovApp1 (β : ℝ) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef)
    (hΦ : Φ * Φᵀ = 1) (τ : ℝ) : (cgAutocovApp1 β A Φ τ).IsHermitian := by
  rw [cgAutocovApp1_apply, ← neg_smul, ← cfc_autocov_eq (posDef_cgEffectiveDrift hA hΦ) τ]
  exact toHerm ((isSymm_cfc _ (cgEffectiveDrift A Φ)⁻¹).smul β⁻¹)
/-- Hermiticity of `cgAutocovApp2 β A Φ τ`. -/
theorem isHermitian_cgAutocovApp2 (β : ℝ) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef)
    (hΦ : Φ * Φᵀ = 1) (τ : ℝ) : (cgAutocovApp2 β A Φ τ).IsHermitian := by
  have hAs := posSymm hA; rw [cgAutocovApp2_apply, ← neg_smul]
  refine toHerm (IsSymm.smul ?_ β⁻¹); rw [IsSymm, transpose_mul,
    (isSymm_cgEffectiveDrift Φ hAs).inv.eq, ← exp_transpose, transpose_smul, transpose_mul,
    (isSymm_cgRescaling Φ hAs).eq, (isSymm_cgEffectiveDrift Φ hAs).eq,
    posDef_exp_smul_mul_inv_eq (posDef_cgEffectiveDrift hA hΦ) (cgRescaling A Φ) (-τ)]
/-- Positive semidefiniteness of `cgAutocovApp1 β A Φ τ`. -/
theorem posSemidef_cgAutocovApp1 {β : ℝ} (hβ : 0 ≤ β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (τ : ℝ) : (cgAutocovApp1 β A Φ τ).PosSemidef := by
  rw [cgAutocovApp1_apply, ← neg_smul, ← cfc_autocov_eq (posDef_cgEffectiveDrift hA hΦ) τ]
  exact (posSemidef_cfc_of_posDef (posDef_cgEffectiveDrift hA hΦ).inv fun _ hx ↦
    mul_nonneg hx.le (Real.exp_pos _).le).smul (inv_nonneg.mpr hβ)
end FinKappa
end SpectralIdentities

/-! ### 2. Convexity and Monotonicity of Auxiliary Scalar Functions -/
section ScalarConvexity
private lemma convexOn_of_hasDerivAt2 {D : Set ℝ} (hD : Convex ℝ D) (hint : interior D = Set.Ioi 0)
    {f f' : ℝ → ℝ} (f'' : ℝ → ℝ) (hcont : ContinuousOn f D)
    (h1 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (h2 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f' (f'' x) x)
    (hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f'' x) : ConvexOn ℝ D f := by
  have hd2 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv f) (f'' x) x := fun x hx ↦
    (h2 x hx).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ (h1 y hy).deriv
  exact convexOn_of_deriv2_nonneg hD hcont
    (hint ▸ fun x hx ↦ (h1 x hx).differentiableAt.differentiableWithinAt)
    (hint ▸ fun x hx ↦ (hd2 x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [hint] at hx; rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
        (hd2 x hx).deriv]; exact hnn x hx
private lemma hd_cdiv (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c / t) (-c / x ^ 2) x := by
  simpa only [div_eq_mul_inv] using ((hasDerivAt_inv hx).const_mul c).congr_deriv (by ring)
private lemma hd_exp_ndiv (τ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-τ / t)) ((τ / x ^ 2) * Real.exp (-τ / x)) x :=
  ((Real.hasDerivAt_exp _).comp x ((hd_cdiv (-τ) hx).congr_deriv (by ring))).congr_deriv
    (mul_comm _ _)
private lemma hd_exp_nmul (τ y : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-τ * t)) (-τ * Real.exp (-τ * y)) y :=
  ((Real.hasDerivAt_exp _).comp y ((hasDerivAt_id y).const_mul (-τ))).congr_deriv (by simp; ring)
private lemma hd_upper (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (τ ^ 2 / 2) / t - t * Real.exp (-τ / t))
      (-(τ ^ 2 / 2) / x ^ 2 - (1 + τ / x) * Real.exp (-τ / x)) x :=
  ((hd_cdiv (τ ^ 2 / 2) hx.ne').sub ((hasDerivAt_id x).mul
    (hd_exp_ndiv τ hx.ne'))).congr_deriv (by simp; field_simp [hx.ne'])
/-- Monotonicity of `x ↦ x * Real.exp (-τ / x)` on `(0, +∞)` for `0 ≤ τ`. -/
theorem monotoneOn_autocovKernel {τ : ℝ} (hτ : 0 ≤ τ) :
    MonotoneOn (fun x : ℝ ↦ x * Real.exp (-τ / x)) (Set.Ioi 0) := fun x hx _ _ hxy ↦
  mul_le_mul hxy (Real.exp_le_exp.mpr <| by
    rw [neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_left hτ hx hxy)
    (Real.exp_pos _).le (le_trans hx.le hxy)
/-- Convexity of `x ↦ x * Real.exp (-τ / x)` on `(0, +∞)` for `0 ≤ τ`. -/
theorem convexOn_autocovKernel {τ : ℝ} (_hτ : 0 ≤ τ) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x * Real.exp (-τ / x)) := by
  have h1 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t ↦ t * Real.exp (-τ / t))
      ((1 + τ / x) * Real.exp (-τ / x)) x := fun x hx ↦ ((hasDerivAt_id x).mul
    (hd_exp_ndiv τ (ne_of_gt hx))).congr_deriv (by have := ne_of_gt hx; simp; field_simp)
  exact convexOn_of_hasDerivAt2 (convex_Ioi 0) interior_Ioi
    (fun x ↦ (τ ^ 2 / x ^ 3) * Real.exp (-τ / x))
    (fun x hx ↦ (h1 x hx).differentiableAt.continuousAt.continuousWithinAt) h1
    (fun x hx ↦ (((hd_cdiv τ (ne_of_gt hx)).const_add 1).mul (hd_exp_ndiv τ
      (ne_of_gt hx))).congr_deriv (by have := ne_of_gt hx; field_simp; ring))
    fun x hx ↦ by positivity [hx.out.le]
/-- Antitonicity of `x ↦ (τ ^ 2 / 2) / x - x * Real.exp (-τ / x)` on `(0, +∞)` for `0 ≤ τ`. -/
theorem antitoneOn_upperAutocovKernel {τ : ℝ} (_hτ : 0 ≤ τ) :
    AntitoneOn (fun x : ℝ ↦ (τ ^ 2 / 2) / x - x * Real.exp (-τ / x)) (Set.Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
    (fun x hx ↦ (hd_upper τ hx).differentiableAt.continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun x hx ↦ (hd_upper τ hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx; rw [(hd_upper τ hx).deriv, neg_div]; have : 0 < x := hx
    linarith [show 0 ≤ (τ ^ 2 / 2) / x ^ 2 by positivity,
      show 0 ≤ (1 + τ / x) * Real.exp (-τ / x) by positivity]
/-- Convexity of `x ↦ (τ ^ 2 / 2) / x - x * Real.exp (-τ / x)` on `(0, +∞)` for `0 ≤ τ`. -/
theorem convexOn_upperAutocovKernel {τ : ℝ} (hτ : 0 ≤ τ) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ (τ ^ 2 / 2) / x - x * Real.exp (-τ / x)) :=
  convexOn_of_hasDerivAt2 (convex_Ioi 0) interior_Ioi
    (fun x ↦ (τ ^ 2 / x ^ 3) * (1 - Real.exp (-τ / x)))
    (fun x hx ↦ (hd_upper τ hx).differentiableAt.continuousAt.continuousWithinAt)
    (fun _ hx ↦ hd_upper τ hx) (fun x hx ↦ by
      have hx0 := ne_of_gt hx
      have hp : HasDerivAt (fun t : ℝ ↦ -(τ ^ 2 / 2) / t ^ 2) (τ ^ 2 / x ^ 3) x := by
        simp only [div_eq_mul_inv]; refine (((hasDerivAt_pow 2 x).inv
          (pow_ne_zero 2 hx0)).const_mul (-(τ ^ 2 / 2))).congr_deriv ?_; simp; field_simp
      exact (hp.sub (((hd_cdiv τ hx0).const_add 1).mul (hd_exp_ndiv τ hx0))).congr_deriv
        (by field_simp; ring)) fun x hx ↦ mul_nonneg (by positivity [hx.out.le])
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ)
      hx.out.le)))
/-- Convexity of `y ↦ y * Real.exp (-τ * y) + τ * y ^ 2` on `[0, +∞)` for `0 ≤ τ`. -/
theorem convexOn_app2LowerKernel {τ : ℝ} (hτ : 0 ≤ τ) :
    ConvexOn ℝ (Set.Ici 0) (fun y : ℝ ↦ y * Real.exp (-τ * y) + τ * y ^ 2) :=
  convexOn_of_hasDerivAt2 (convex_Ici 0) interior_Ici
    (fun y ↦ τ * (2 - (2 - τ * y) * Real.exp (-τ * y))) (by fun_prop)
    (fun y _ ↦ (((hasDerivAt_id y).mul (hd_exp_nmul τ y)).add ((hasDerivAt_pow 2 y).const_mul
      τ)).congr_deriv (by simp; ring))
    (fun y _ ↦ (((((hasDerivAt_id y).const_mul τ).const_sub 1).mul (hd_exp_nmul τ y)).add
      ((hasDerivAt_id y).const_mul (2 * τ))).congr_deriv (by simp; ring)) fun y hy ↦ by
      have hexp : Real.exp (-τ * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ, hy.out])
      refine mul_nonneg hτ ?_; by_cases h2' : 0 ≤ 2 - τ * y
      · linarith [mul_le_of_le_one_right h2' hexp, mul_nonneg hτ hy.out.le]
      · linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h2') (Real.exp_pos (-τ * y)).le]
/-- Convexity of `y ↦ (τ ^ 2 / 2) * y ^ 3 - τ * y ^ 2 - y * Real.exp (-τ * y)` on `[0, +∞)`. -/
theorem convexOn_app2UpperKernel {τ : ℝ} (hτ : 0 ≤ τ) :
    ConvexOn ℝ (Set.Ici 0)
      (fun y : ℝ ↦ (τ ^ 2 / 2) * y ^ 3 - τ * y ^ 2 - y * Real.exp (-τ * y)) :=
  convexOn_of_hasDerivAt2 (convex_Ici 0) interior_Ici
    (fun y ↦ τ * (3 * τ * y - 2 + (2 - τ * y) * Real.exp (-τ * y))) (by fun_prop)
    (fun y _ ↦ ((((hasDerivAt_pow 3 y).const_mul (τ ^ 2 / 2)).sub ((hasDerivAt_pow 2 y).const_mul
      τ)).sub ((hasDerivAt_id y).mul (hd_exp_nmul τ y))).congr_deriv (by simp; ring))
    (fun y _ ↦ ((((hasDerivAt_pow 2 y).const_mul (3 * τ ^ 2 / 2)).sub ((hasDerivAt_id y).const_mul
      (2 * τ))).sub ((((hasDerivAt_id y).const_mul τ).const_sub 1).mul
      (hd_exp_nmul τ y))).congr_deriv (by simp; ring)) fun y hy ↦ by
      have hu : 0 ≤ τ * y := mul_nonneg hτ hy.out.le
      have hexp_le : Real.exp (-τ * y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp_ge : 1 - τ * y ≤ Real.exp (-τ * y) := by linarith [Real.add_one_le_exp (-τ * y)]
      refine mul_nonneg hτ ?_; by_cases h2' : 0 ≤ 2 - τ * y
      · have hm := mul_le_mul_of_nonneg_left hexp_ge h2'; nlinarith [sq_nonneg (τ * y)]
      · have hm := mul_le_mul_of_nonpos_left hexp_le (le_of_not_ge h2'); linarith
end ScalarConvexity

/-! ### 3. Theorem 4 Bounds (Scalar, Trace, Spectral, and Small-Lag Nonpositivity) -/
section Theorem4Bounds
/-- Hermiticity of `(β⁻¹ * τ ^ 2 / 2) • cgDirectDrift A Φ - cgAutocovFull β A Φ τ`. -/
theorem isHermitian_sub_cgDirectDrift_cgAutocovFull {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (Φ : Matrix κ ι ℝ) (hA : A.PosDef) (β τ : ℝ) :
    ((β⁻¹ * τ ^ 2 / 2) • cgDirectDrift A Φ - cgAutocovFull β A Φ τ).IsHermitian :=
  (toHerm ((isSymm_cgDirectDrift Φ (posSymm hA)).smul _)).sub (isHermitian_cgAutocovFull β hA Φ τ)
private lemma le_of_smul_le_smul {κ : Type*} {β : ℝ} (hβ : 0 < β)
    {L R : Matrix κ κ ℝ} (h : β • L ≤ β • R) : L ≤ R := by
  have hp := (Matrix.le_iff.mp h).smul (inv_nonneg.mpr hβ.le)
  rw [← smul_sub, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul] at hp; exact Matrix.le_iff.mpr hp
private lemma univ_eq_sing {κ : Type*} [Fintype κ] [Subsingleton κ] (k₀ : κ) :
    (Finset.univ : Finset κ) = {k₀} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ k₀, fun k _ ↦ Subsingleton.elim k k₀⟩
private lemma subsingleton_matrix_le_iff {κ : Type*} [Finite κ] [Subsingleton κ] (k₀ : κ)
    {M N : Matrix κ κ ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian) : M ≤ N ↔ M k₀ k₀ ≤ N k₀ k₀ := by
  have := Fintype.ofFinite κ; have hu := univ_eq_sing k₀
  refine ⟨fun h ↦ ?_, fun h ↦ Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg
    (hN.sub hM) fun v ↦ ?_)⟩
  · have hv := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
    rw [star_trivial] at hv; simpa [dotProduct, mulVec, hu, sub_nonneg] using hv
  · rw [star_trivial, show v ⬝ᵥ ((N - M) *ᵥ v) = (v k₀) ^ 2 * (N k₀ k₀ - M k₀ k₀) by
      simp [dotProduct, mulVec, hu, sq]; ring]; exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)
private lemma subsingleton_le_of_entry {κ : Type*} [Finite κ] [Subsingleton κ] {L R : Matrix κ κ ℝ}
    (hL : L.IsHermitian) (hR : R.IsHermitian) (h : ∀ k₀ : κ, L k₀ k₀ ≤ R k₀ k₀) : L ≤ R := by
  by_cases hne : Nonempty κ
  · obtain ⟨k₀⟩ := hne; exact (subsingleton_matrix_le_iff k₀ hL hR).mpr (h k₀)
  · have : IsEmpty κ := not_nonempty_iff.mp hne; exact le_of_eq (Subsingleton.elim _ _)
private lemma subsingleton_mul_entry {κ : Type*} [Fintype κ] [Subsingleton κ] (k₀ : κ)
    (M N : Matrix κ κ ℝ) : (M * N) k₀ k₀ = M k₀ k₀ * N k₀ k₀ := by
  rw [Matrix.mul_apply, univ_eq_sing k₀, Finset.sum_singleton]
private lemma subsingleton_inv_entry {κ : Type*} [Fintype κ] [DecidableEq κ] [Subsingleton κ]
    (k₀ : κ) {M : Matrix κ κ ℝ} (hM : M k₀ k₀ ≠ 0) : M⁻¹ k₀ k₀ = (M k₀ k₀)⁻¹ := by
  have hdet : IsUnit M.det := by
    rw [show M = diagonal (fun _ ↦ M k₀ k₀) from by
      ext i j; simp [Subsingleton.elim i k₀, Subsingleton.elim j k₀], det_diagonal,
      univ_eq_sing k₀, Finset.prod_singleton]; exact hM.isUnit
  have h1 := congrFun (congrFun (mul_nonsing_inv M hdet) k₀) k₀
  rw [subsingleton_mul_entry k₀, one_apply_eq] at h1; exact eq_inv_of_mul_eq_one_right h1

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
/-- Hermiticity of `(β⁻¹ * τ ^ 2 / 2) • cgEffectiveDrift A Φ - cgAutocovApp1 β A Φ τ`. -/
theorem isHermitian_sub_cgEffectiveDrift_cgAutocovApp1 {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (β τ : ℝ) :
    ((β⁻¹ * τ ^ 2 / 2) • cgEffectiveDrift A Φ - cgAutocovApp1 β A Φ τ).IsHermitian :=
  (toHerm ((isSymm_cgEffectiveDrift Φ (posSymm hA)).smul _)).sub
    (isHermitian_cgAutocovApp1 β hA hΦ τ)
private lemma eigenvaluesInc_smul_pos {M : Matrix κ κ ℝ} (hM : M.IsHermitian) {c : ℝ} (hc : 0 < c)
    (k : Fin (Fintype.card κ)) :
    (toHerm ((toSymm hM).smul c)).eigenvaluesInc k = c * hM.eigenvaluesInc k := by
  let σ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card κ))
  let w := hM.eigenvectorBasis.reindex σ.symm
  have hw : ∀ r, (c • M).toEuclideanLin (w r) = (c * hM.eigenvalues₀ r) • w r := fun r ↦ by
    ext i; have hm := congrFun (hM.mulVec_eigenvectorBasis (σ r)) i
    simp only [toLpLin_apply, WithLp.ofLp_toLp, smul_mulVec, Pi.smul_apply, smul_eq_mul,
      PiLp.smul_apply, w, OrthonormalBasis.reindex_apply, Equiv.symm_symm] at hm ⊢
    rw [hm, IsHermitian.eigenvalues_apply_equivOfCardEq hM r]; simp [σ, mul_assoc]
  simpa only [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀] using congrFun
    (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis (isSymmetric_toEuclideanLin_iff.mpr
      (toHerm ((toSymm hM).smul c))) finrank_euclideanSpace w
      (fun _ _ hr ↦ mul_le_mul_of_nonneg_left (hM.eigenvalues₀_antitone hr) hc.le) hw) k.rev
private lemma cfc_autocov_conj_full {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (τ : ℝ) :
    cfc (fun x : ℝ ↦ x * Real.exp (-τ / x)) (Φ * A⁻¹ * Φᵀ) = β • cgAutocovApp1 β A Φ τ ∧
      Φ * cfc (fun x : ℝ ↦ x * Real.exp (-τ / x)) A⁻¹ * Φᵀ = β • cgAutocovFull β A Φ τ := by
  rw [← inv_cgEffectiveDrift hA hΦ, cfc_autocov_eq (posDef_cgEffectiveDrift hA hΦ) τ,
    cfc_autocov_eq hA τ, cgAutocovApp1_apply, cgAutocovFull_apply]
  exact ⟨by simp only [← neg_smul, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul],
    by simp only [← neg_smul, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, Matrix.mul_assoc]⟩
private lemma cfc_upper_conj_full {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (τ : ℝ) :
    cfc (fun x : ℝ ↦ (τ ^ 2 / 2) / x - x * Real.exp (-τ / x)) (Φ * A⁻¹ * Φᵀ) =
        β • ((β⁻¹ * τ ^ 2 / 2) • cgEffectiveDrift A Φ - cgAutocovApp1 β A Φ τ) ∧
      Φ * cfc (fun x : ℝ ↦ (τ ^ 2 / 2) / x - x * Real.exp (-τ / x)) A⁻¹ * Φᵀ =
        β • ((β⁻¹ * τ ^ 2 / 2) • cgDirectDrift A Φ - cgAutocovFull β A Φ τ) := by
  rw [← inv_cgEffectiveDrift hA hΦ, cfc_upper_eq (posDef_cgEffectiveDrift hA hΦ) τ,
    cfc_upper_eq hA τ, cgAutocovApp1_apply, cgAutocovFull_apply]
  constructor <;> simp only [smul_sub, smul_smul, show β * (β⁻¹ * τ ^ 2 / 2) = τ ^ 2 / 2 by
    field_simp, mul_inv_cancel₀ hβ.ne', one_smul, ← neg_smul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, cgDirectDrift_def, Matrix.mul_assoc]
/-- Theorem 4 (`th:NDError`, scalar `n = 1` Approach 1 lower bound): `R₁(τ) ≤ R(τ)`. -/
theorem cgAutocovApp1_le_cgAutocovFull_of_subsingleton [Subsingleton κ] {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    cgAutocovApp1 β A Φ τ ≤ cgAutocovFull β A Φ τ := by
  obtain ⟨h1, h2⟩ := cfc_autocov_conj_full hβ hA hΦ τ
  have h := cfc_conj_le_of_subsingleton (convexOn_autocovKernel hτ) hA.inv hΦ
  rw [h1, h2] at h; exact le_of_smul_le_smul hβ h
/-- Zero-lower-bound form of `cgAutocovApp1_le_cgAutocovFull_of_subsingleton`. -/
theorem zero_le_cgAutocovFull_sub_cgAutocovApp1_of_subsingleton [Subsingleton κ] {β : ℝ}
    (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ cgAutocovFull β A Φ τ - cgAutocovApp1 β A Φ τ := by
  rw [Matrix.le_iff, sub_zero]
  exact Matrix.le_iff.mp (cgAutocovApp1_le_cgAutocovFull_of_subsingleton hβ hA hΦ hτ)
/-- Theorem 4 (`th:NDError`, scalar `n = 1` Approach 1 upper bound). -/
theorem cgAutocovFull_sub_cgAutocovApp1_le_of_subsingleton [Subsingleton κ] {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    cgAutocovFull β A Φ τ - cgAutocovApp1 β A Φ τ ≤
      (β⁻¹ * τ ^ 2 / 2) • (cgDirectDrift A Φ - cgEffectiveDrift A Φ) := by
  obtain ⟨h1, h2⟩ := cfc_upper_conj_full hβ hA hΦ τ
  have h := cfc_conj_le_of_subsingleton (convexOn_upperAutocovKernel hτ) hA.inv hΦ
  rw [h1, h2] at h; refine Matrix.le_iff.mpr ?_
  convert Matrix.le_iff.mp (le_of_smul_le_smul hβ h) using 1; rw [smul_sub]; abel
/-- Schur complement rewrite `cgDirectDrift A Φ - cgEffectiveDrift A Φ = α * A₁⁻¹ * αᵀ`. -/
theorem cgDirectDrift_sub_cgEffectiveDrift_eq_schur {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    {Ψ : Matrix μ ι ℝ} (hA : A.PosDef) (hΦΨ : IsOrthogonalComplementRows Φ Ψ) :
    cgDirectDrift A Φ - cgEffectiveDrift A Φ =
      cgCoupling A Φ Ψ * (cgOrthDrift A Ψ)⁻¹ * (cgCoupling A Φ Ψ)ᵀ := by
  rw [cgEffectiveDrift_eq_schur hA hΦΨ, sub_sub_cancel]
/-- Schur-complement form of `cgAutocovFull_sub_cgAutocovApp1_le_of_subsingleton`. -/
theorem cgAutocovFull_sub_cgAutocovApp1_le_schur_of_subsingleton [Subsingleton κ] {β : ℝ}
    (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} {Ψ : Matrix μ ι ℝ} (hA : A.PosDef)
    (hΦΨ : IsOrthogonalComplementRows Φ Ψ) {τ : ℝ} (hτ : 0 ≤ τ) :
    cgAutocovFull β A Φ τ - cgAutocovApp1 β A Φ τ ≤
      (β⁻¹ * τ ^ 2 / 2) • (cgCoupling A Φ Ψ * (cgOrthDrift A Ψ)⁻¹ * (cgCoupling A Φ Ψ)ᵀ) := by
  rw [← cgDirectDrift_sub_cgEffectiveDrift_eq_schur hA hΦΨ]
  exact cgAutocovFull_sub_cgAutocovApp1_le_of_subsingleton hβ hA
    (isOrthogonalComplementRows_iff.mp hΦΨ).1 hτ
private lemma subsingleton_app2_bounds [Subsingleton κ] {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (k₀ : κ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (β⁻¹ * τ) * (cgRescaling A Φ k₀ k₀ - 1) ≤
        cgAutocovFull β A Φ τ k₀ k₀ - cgAutocovApp2 β A Φ τ k₀ k₀ ∧
      cgAutocovFull β A Φ τ k₀ k₀ - cgAutocovApp2 β A Φ τ k₀ k₀ ≤
        (β⁻¹ * τ ^ 2 / 2) * (cgDirectDrift A Φ k₀ k₀ -
          (cgRescaling A Φ * cgEffectiveDrift A Φ * cgRescaling A Φ) k₀ k₀) +
          (β⁻¹ * τ) * (cgRescaling A Φ k₀ k₀ - 1) := by
  let U := eigU hA.isHermitian; let μ := hA.isHermitian.eigenvalues
  have hU := uMulUt hA.isHermitian
  let p : ι → ℝ := fun i ↦ (Φ * U) k₀ i ^ 2; let S₁ := ∑ i : ι, p i * (μ i)⁻¹
  let S₂ := ∑ i : ι, p i * (μ i)⁻¹ ^ 2; let q : ι → ℝ := fun i ↦ p i * (μ i)⁻¹ ^ 2 / S₂
  have hq : ∀ d : ι → ℝ, (Φ * (U * diagonal d * Uᵀ) * Φᵀ) k₀ k₀ = ∑ i, p i * d i := fun d ↦ by
    rw [show Φ * (U * diagonal d * Uᵀ) * Φᵀ = (Φ * U) * diagonal d * (Φ * U)ᵀ by
      rw [transpose_mul]; simp [Matrix.mul_assoc]]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_eq_single i
      (fun j _ hj ↦ by rw [Matrix.diagonal_apply_ne _ hj, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.diagonal_apply_eq]
    dsimp [p]; ring
  have hp1 : ∑ i : ι, p i = 1 := by
    have h1 := hq (fun _ ↦ 1)
    rw [diagonal_one, Matrix.mul_one, hU, Matrix.mul_one, hΦ, one_apply_eq] at h1
    simpa using h1.symm
  have hA0 : cgDirectDrift A Φ k₀ k₀ = ∑ i : ι, p i * μ i := by
    rw [cgDirectDrift_def, specR hA.isHermitian]; exact hq μ
  have hS1_eq : (Φ * A⁻¹ * Φᵀ) k₀ k₀ = S₁ := by rw [specInv hA]; exact hq _
  have hS2_eq : (Φ * (A⁻¹ ^ 2) * Φᵀ : Matrix κ κ ℝ) k₀ k₀ = S₂ := by
    conv_lhs => rw [sq, specInv hA, uConjMul hA.isHermitian]
    rw [hq]; simp only [S₂, μ, sq]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hp1 ▸ one_ne_zero)
  have hi₀p : 0 < p i₀ := lt_of_le_of_ne (sq_nonneg _) hi₀.symm
  have hS1_pos : 0 < S₁ := Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (inv_nonneg.mpr
    (hA.eigenvalues_pos i).le)) ⟨i₀, Finset.mem_univ _, mul_pos hi₀p (inv_pos.mpr
    (hA.eigenvalues_pos i₀))⟩
  have hS2_pos : 0 < S₂ := Finset.sum_pos' (fun i _ ↦ by dsimp [p]; positivity) ⟨i₀,
    Finset.mem_univ _, mul_pos hi₀p (sq_pos_of_pos (inv_pos.mpr (hA.eigenvalues_pos i₀)))⟩
  have hB_eq : cgEffectiveDrift A Φ k₀ k₀ = S₁⁻¹ := by
    rw [cgEffectiveDrift_def, subsingleton_inv_entry k₀ (hS1_eq ▸ hS1_pos.ne'), hS1_eq]
  have hC_eq : cgRescaling A Φ k₀ k₀ = S₁ ^ 2 / S₂ := by
    have hne : (cgEffectiveDrift A Φ * (Φ * (A⁻¹ ^ 2) * Φᵀ) * cgEffectiveDrift A Φ :
        Matrix κ κ ℝ) k₀ k₀ ≠ 0 := by
      rw [subsingleton_mul_entry k₀, subsingleton_mul_entry k₀, hB_eq, hS2_eq]; positivity
    rw [cgRescaling_def, subsingleton_inv_entry k₀ hne, subsingleton_mul_entry k₀,
      subsingleton_mul_entry k₀, hB_eq, hS2_eq]; field_simp
  have hR_eq : β * cgAutocovFull β A Φ τ k₀ k₀ =
      ∑ i : ι, p i * ((μ i)⁻¹ * Real.exp (-τ * μ i)) := by
    rw [cgAutocovFull_apply, ← neg_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hβ.ne', one_mul, Matrix.mul_assoc Φ A⁻¹ _, ← cfc_autocov_eq hA τ, specInv hA,
      cfc_orthogonal_diagonal hU, hq]; simp [div_inv_eq_mul]; rfl
  have hR2_eq : cgAutocovApp2 β A Φ τ k₀ k₀ = β⁻¹ * (S₁ * Real.exp (-τ * (S₁ / S₂))) := by
    have hexp : ∀ M : Matrix κ κ ℝ, (NormedSpace.exp M) k₀ k₀ = Real.exp (M k₀ k₀) := fun M ↦ by
      rw [show M = diagonal (fun _ ↦ M k₀ k₀) from by ext i j; simp [Subsingleton.elim i k₀,
        Subsingleton.elim j k₀], exp_diagonal, diagonal_apply_eq, exp_pi_apply, diagonal_apply_eq]
    rw [cgAutocovApp2_apply, Matrix.smul_apply, smul_eq_mul, subsingleton_mul_entry k₀,
      subsingleton_inv_entry k₀ (by rw [hB_eq]; exact inv_ne_zero hS1_pos.ne'), hB_eq, inv_inv,
      hexp, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, subsingleton_mul_entry k₀, hB_eq,
      hC_eq]
    congr 2; field_simp
  have hq_nn : ∀ i ∈ Finset.univ, 0 ≤ q i := fun i _ ↦ by dsimp [q, p]; positivity
  have hq_sum : ∑ i ∈ Finset.univ, q i = 1 := by
    simp only [q, ← Finset.sum_div]; exact div_self hS2_pos.ne'
  have hq_mean : ∑ i : ι, q i * μ i = S₁ / S₂ := by
    simp only [q, div_mul_eq_mul_div, ← Finset.sum_div]; exact congrArg (· / S₂)
      (Finset.sum_congr rfl fun i _ ↦ by have := (hA.eigenvalues_pos i).ne'; field_simp)
  have hsum_id : ∀ c₃ c₂ c₁ : ℝ, S₂ * ∑ i : ι, q i * (c₃ * μ i ^ 3 + c₂ * μ i ^ 2 +
      c₁ * (μ i * Real.exp (-τ * μ i))) = c₃ * cgDirectDrift A Φ k₀ k₀ + c₂ +
      c₁ * (β * cgAutocovFull β A Φ τ k₀ k₀) := fun c₃ c₂ c₁ ↦ by
    have ht : ∀ i : ι, S₂ * (q i * (c₃ * μ i ^ 3 + c₂ * μ i ^ 2 + c₁ * (μ i * Real.exp
        (-τ * μ i)))) = c₃ * (p i * μ i) + c₂ * p i + c₁ * (p i * ((μ i)⁻¹ *
        Real.exp (-τ * μ i))) := fun i ↦ by
      have hμ' : μ i ≠ 0 := (hA.eigenvalues_pos i).ne'; dsimp [q]; field_simp [hS2_pos.ne', hμ']
    rw [Finset.mul_sum]; simp only [ht, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, mul_one,
      ← hA0, ← hR_eq]
  have hjen : ∀ {f : ℝ → ℝ}, ConvexOn ℝ (Set.Ici 0) f →
      S₂ * f (S₁ / S₂) ≤ S₂ * ∑ i : ι, q i * f (μ i) := fun hc ↦ by
    dsimp only [μ] at hq_mean ⊢; simpa [hq_mean, smul_eq_mul] using mul_le_mul_of_nonneg_left
      (hc.map_sum_le hq_nn hq_sum fun i _ ↦ Set.mem_Ici.mpr (hA.eigenvalues_pos i).le) hS2_pos.le
  have hm_l := hjen (convexOn_app2LowerKernel hτ); have hm_u := hjen (convexOn_app2UpperKernel hτ)
  have hs0 := hsum_id 0 τ 1; simp only [zero_mul, zero_add, one_mul] at hs0
  simp_rw [add_comm (τ * _)] at hs0; have hs1 := hsum_id (τ ^ 2 / 2) (-τ) (-1)
  simp_rw [show ∀ x : ι, τ ^ 2 / 2 * μ x ^ 3 + -τ * μ x ^ 2 + -1 * (μ x * Real.exp (-τ * μ x)) =
    τ ^ 2 / 2 * μ x ^ 3 - τ * μ x ^ 2 - μ x * Real.exp (-τ * μ x) from fun _ ↦ by ring,
    show τ ^ 2 / 2 * cgDirectDrift A Φ k₀ k₀ + -τ + -1 * (β * cgAutocovFull β A Φ τ k₀ k₀) =
      τ ^ 2 / 2 * cgDirectDrift A Φ k₀ k₀ - τ - β * cgAutocovFull β A Φ τ k₀ k₀ by ring] at hs1
  rw [hs0, show S₂ * ((S₁ / S₂) * Real.exp (-τ * (S₁ / S₂)) + τ * (S₁ / S₂) ^ 2) = β *
    cgAutocovApp2 β A Φ τ k₀ k₀ + τ * cgRescaling A Φ k₀ k₀ by
    rw [hR2_eq, hC_eq]; field_simp [hS2_pos.ne', hβ.ne']] at hm_l
  rw [hs1, show S₂ * ((τ ^ 2 / 2) * (S₁ / S₂) ^ 3 - τ * (S₁ / S₂) ^ 2 - (S₁ / S₂) * Real.exp
    (-τ * (S₁ / S₂))) = (τ ^ 2 / 2) * (cgRescaling A Φ * cgEffectiveDrift A Φ * cgRescaling A Φ)
    k₀ k₀ - τ * cgRescaling A Φ k₀ k₀ - β * cgAutocovApp2 β A Φ τ k₀ k₀ by
    rw [subsingleton_mul_entry k₀, subsingleton_mul_entry k₀, hC_eq, hB_eq, hR2_eq]
    field_simp [hS2_pos.ne', hβ.ne']] at hm_u
  refine ⟨le_of_mul_le_mul_left (by simp only [mul_sub]; field_simp; linarith) hβ,
    le_of_mul_le_mul_left (by simp only [mul_sub, mul_add]; field_simp; linarith) hβ⟩
/-- Theorem 4 (`th:NDError`, scalar `n = 1` Approach 2 lower bound). -/
theorem smul_cgRescaling_sub_one_le_cgAutocovFull_sub_cgAutocovApp2_of_subsingleton
    [Subsingleton κ] {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef)
    (hΦ : Φ * Φᵀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    (β⁻¹ * τ) • (cgRescaling A Φ - 1) ≤ cgAutocovFull β A Φ τ - cgAutocovApp2 β A Φ τ :=
  subsingleton_le_of_entry (toHerm (((isSymm_cgRescaling Φ (posSymm hA)).sub isSymm_one).smul _))
    ((isHermitian_cgAutocovFull β hA Φ τ).sub (isHermitian_cgAutocovApp2 β hA hΦ τ)) fun k₀ ↦ by
      simpa [sub_apply, smul_apply, one_apply_eq, smul_eq_mul] using
        (subsingleton_app2_bounds hβ hA hΦ k₀ hτ).1
/-- Theorem 4 (`th:NDError`, scalar `n = 1` Approach 2 upper bound). -/
theorem cgAutocovFull_sub_cgAutocovApp2_le_of_subsingleton [Subsingleton κ] {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    cgAutocovFull β A Φ τ - cgAutocovApp2 β A Φ τ ≤
      (β⁻¹ * τ ^ 2 / 2) •
        (cgDirectDrift A Φ - cgRescaling A Φ * cgEffectiveDrift A Φ * cgRescaling A Φ) +
      (β⁻¹ * τ) • (cgRescaling A Φ - 1) := by
  have hCBCs : (cgRescaling A Φ * cgEffectiveDrift A Φ * cgRescaling A Φ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, (isSymm_cgEffectiveDrift Φ (posSymm hA)).eq,
      (isSymm_cgRescaling Φ (posSymm hA)).eq, mul_assoc]
  refine subsingleton_le_of_entry ((isHermitian_cgAutocovFull β hA Φ τ).sub
    (isHermitian_cgAutocovApp2 β hA hΦ τ)) (toHerm ((((isSymm_cgDirectDrift Φ (posSymm hA)).sub
    hCBCs).smul _).add (((isSymm_cgRescaling Φ (posSymm hA)).sub isSymm_one).smul _))) fun k₀ ↦ ?_
  simpa [add_apply, sub_apply, smul_apply, one_apply_eq, smul_eq_mul] using
    (subsingleton_app2_bounds hβ hA hΦ k₀ hτ).2
private lemma subsingleton_rescaling_one_schur_zero [Subsingleton κ] {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (k₀ : κ)
    (hc1 : cgRescaling A Φ k₀ k₀ = 1) :
    cgDirectDrift A Φ k₀ k₀ -
      (cgRescaling A Φ * cgEffectiveDrift A Φ * cgRescaling A Φ) k₀ k₀ = 0 := by
  have hu := univ_eq_sing k₀; obtain ⟨Ψ, hΦΨ⟩ := exists_orthogonalComplementRows_fintype hΦ
  let α := cgCoupling A Φ Ψ; let A₁ := cgOrthDrift A Ψ; let S := α * (A₁⁻¹ ^ 2) * αᵀ
  have hblk := congrFun (congrFun (inv_cgRescaling_eq_block hA hΦΨ) k₀) k₀
  rw [subsingleton_inv_entry k₀ (hc1 ▸ one_ne_zero)] at hblk
  change (cgRescaling A Φ k₀ k₀)⁻¹ = (1 + S) k₀ k₀ at hblk
  rw [hc1, inv_one, Matrix.add_apply, one_apply_eq] at hblk
  let ones : κ → ℝ := fun _ ↦ 1; let v := αᵀ *ᵥ ones
  have hsq0 : (A₁⁻¹ *ᵥ v) ⬝ᵥ (A₁⁻¹ *ᵥ v) = 0 := by
    calc (A₁⁻¹ *ᵥ v) ⬝ᵥ (A₁⁻¹ *ᵥ v) = (v ᵥ* A₁⁻¹) ⬝ᵥ (A₁⁻¹ *ᵥ v) := by
          rw [← mulVec_transpose, (isSymm_cgOrthDrift Ψ (posSymm hA)).inv.eq]
      _ = v ⬝ᵥ (A₁⁻¹ *ᵥ (A₁⁻¹ *ᵥ v)) := (dotProduct_mulVec v _ _).symm
      _ = ones ⬝ᵥ (S *ᵥ ones) := by
          dsimp [v]; conv_lhs => arg 1; rw [mulVec_transpose]
          rw [← dotProduct_mulVec]; simp only [S, sq, mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by simpa [ones, dotProduct, mulVec, hu] using (by linarith : S k₀ k₀ = 0)
  rw [subsingleton_mul_entry k₀, subsingleton_mul_entry k₀, hc1, mul_one, one_mul,
    cgEffectiveDrift_eq_schur hA hΦΨ, Matrix.sub_apply, sub_sub_cancel]
  simpa [ones, dotProduct, mulVec, hu] using show ones ⬝ᵥ ((α * A₁⁻¹ * αᵀ) *ᵥ ones) = 0 by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, show αᵀ *ᵥ ones = v from rfl,
      dotProduct_self_eq_zero.mp hsq0, mulVec_zero, dotProduct_zero]
/-- Theorem 4 (`th:NDError`, scalar `n = 1` Approach 2 small-lag sandwich). -/
theorem cgAutocovFull_sub_cgAutocovApp2_small_time_of_subsingleton [Subsingleton κ] {β : ℝ}
    (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    ∃ τ_star : ℝ, 0 < τ_star ∧ ∀ τ ∈ Set.Icc (0 : ℝ) τ_star,
      (β⁻¹ * τ) • (cgRescaling A Φ - 1) ≤ cgAutocovFull β A Φ τ - cgAutocovApp2 β A Φ τ ∧
      cgAutocovFull β A Φ τ - cgAutocovApp2 β A Φ τ ≤ (β⁻¹ * τ) • (1 - cgRescaling A Φ) := by
  by_cases hne : Nonempty κ
  · obtain ⟨k₀⟩ := hne; have hu := univ_eq_sing k₀; let c := cgRescaling A Φ k₀ k₀
    let d := cgDirectDrift A Φ k₀ k₀ -
      (cgRescaling A Φ * cgEffectiveDrift A Φ * cgRescaling A Φ) k₀ k₀
    have hc_le : c ≤ 1 := by
      simpa [c] using (subsingleton_matrix_le_iff k₀ (toHerm (isSymm_cgRescaling Φ (posSymm hA)))
        isHermitian_one).mp (cgRescaling_le_one hA hΦ)
    have hp : ∀ {M : Matrix κ κ ℝ}, M.PosDef → 0 < M k₀ k₀ := fun hM ↦ by
      simpa [dotProduct, mulVec, hu] using hM.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ))
        fun h0 ↦ by have := congrFun h0 k₀; norm_num at this
    have hd_nn : 0 ≤ d := by
      have hB_le := (subsingleton_matrix_le_iff k₀ (toHerm (isSymm_cgEffectiveDrift Φ
        (posSymm hA))) (toHerm (isSymm_cgDirectDrift Φ (posSymm hA)))).mp
        (cgEffectiveDrift_le_cgDirectDrift hA hΦ)
      dsimp [d]; rw [subsingleton_mul_entry k₀, subsingleton_mul_entry k₀]
      have hc2 : c * c ≤ 1 := (mul_le_mul_of_nonneg_left hc_le (hp
        (posDef_cgRescaling hA hΦ)).le).trans (by linarith)
      change 0 ≤ cgDirectDrift A Φ k₀ k₀ - c * cgEffectiveDrift A Φ k₀ k₀ * c
      nlinarith [mul_nonneg (sub_nonneg.mpr hc2) (hp (posDef_cgEffectiveDrift hA hΦ)).le]
    let T : ℝ := if c = 1 then 1 else 4 * (1 - c) / (d + 1)
    have hT : 0 < T := by
      by_cases hc1 : c = 1
      · simp [T, hc1]
      · have := lt_of_le_of_ne hc_le hc1; simp only [T, hc1, ↓reduceIte]; positivity
    refine ⟨T, hT, fun τ hτ ↦
      ⟨smul_cgRescaling_sub_one_le_cgAutocovFull_sub_cgAutocovApp2_of_subsingleton hβ hA hΦ hτ.1,
        subsingleton_le_of_entry ((isHermitian_cgAutocovFull β hA Φ τ).sub
          (isHermitian_cgAutocovApp2 β hA hΦ τ)) (toHerm ((isSymm_one.sub
          (isSymm_cgRescaling Φ (posSymm hA))).smul _)) fun k₁ ↦ ?_⟩⟩
    rw [Subsingleton.elim k₁ k₀, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply_eq, smul_eq_mul]
    refine (subsingleton_app2_bounds hβ hA hΦ k₀ hτ.1).2.trans ?_
    change (β⁻¹ * τ ^ 2 / 2) * d + (β⁻¹ * τ) * (c - 1) ≤ (β⁻¹ * τ) * (1 - c)
    by_cases hc1 : c = 1
    · dsimp [d]; rw [hc1, subsingleton_rescaling_one_schur_zero hA hΦ k₀ hc1]; ring_nf; rfl
    · have htd : τ * d ≤ 4 * (1 - c) := by
        have := (le_div_iff₀ (by positivity : 0 < d + 1)).mp (by simpa [T, hc1] using hτ.2 : τ ≤ _)
        nlinarith [hτ.1]
      rw [← sub_nonpos, show (β⁻¹ * τ ^ 2 / 2) * d + (β⁻¹ * τ) * (c - 1) - (β⁻¹ * τ) * (1 - c) =
        (β⁻¹ * τ / 2) * (τ * d - 4 * (1 - c)) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (by have := hτ.1; positivity) (sub_nonpos.mpr htd)
  · have : IsEmpty κ := not_nonempty_iff.mp hne
    exact ⟨1, zero_lt_one, fun _ _ ↦ ⟨le_of_eq (Subsingleton.elim _ _),
      le_of_eq (Subsingleton.elim _ _)⟩⟩
/-- Arbitrary-dimension trace lower bound for Approach 1 (`tr R₁(τ) ≤ tr R(τ)`). -/
theorem trace_cgAutocovApp1_le_cgAutocovFull {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    (cgAutocovApp1 β A Φ τ).trace ≤ (cgAutocovFull β A Φ τ).trace := by
  obtain ⟨h1, h2⟩ := cfc_autocov_conj_full hβ hA hΦ τ
  have h := trace_cfc_conj_le_of_convexOn (convexOn_autocovKernel hτ) hA.inv hΦ
  rw [h1, h2, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at h
  exact le_of_mul_le_mul_left h hβ
/-- Arbitrary-dimension trace upper bound for Approach 1. -/
theorem trace_cgAutocovFull_sub_cgAutocovApp1_le {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    (cgAutocovFull β A Φ τ - cgAutocovApp1 β A Φ τ).trace ≤
      (β⁻¹ * τ ^ 2 / 2) * (cgDirectDrift A Φ - cgEffectiveDrift A Φ).trace := by
  obtain ⟨h1, h2⟩ := cfc_upper_conj_full hβ hA hΦ τ
  have h := trace_cfc_conj_le_of_convexOn (convexOn_upperAutocovKernel hτ) hA.inv hΦ
  rw [h1, h2, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at h
  have htr := le_of_mul_le_mul_left h hβ; simp only [trace_sub, trace_smul, smul_eq_mul] at htr ⊢
  linarith
/-- Approach 1 predicts a faster or equal zero-initial mean-squared displacement (`D ≤ D₁`). -/
theorem cgMSDFullZero_le_cgMSDApp1 {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    cgMSDFullZero β A Φ τ ≤ cgMSDApp1 β A Φ τ := by
  have htr := trace_cgAutocovApp1_le_cgAutocovFull hβ hA hΦ (by linarith : 0 ≤ 2 * τ)
  rw [cgMSDFullZero_apply, cgMSDApp1_apply]
  simp only [cgAutocovFull_apply, cgAutocovApp1_apply, trace_smul, smul_eq_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, trace_sub, Matrix.mul_assoc, inv_cgEffectiveDrift hA hΦ]
    at htr ⊢
  rw [← neg_smul] at htr; simp only [← neg_smul, mul_sub] at htr ⊢; linarith
private lemma eigenvaluesInc_le_of_smul_congr {β : ℝ} (hβ : 0 < β) {A B C D : Matrix κ κ ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : A = β • C) (hD : B = β • D)
    (hC' : C.IsHermitian) (hD' : D.IsHermitian) {k : Fin (Fintype.card κ)}
    (h : hA.eigenvaluesInc k ≤ hB.eigenvaluesInc k) : hC'.eigenvaluesInc k ≤ hD'.eigenvaluesInc k :=
  by rw [IsHermitian.eigenvaluesInc_congr hC _ (toHerm ((toSymm hC').smul β)),
    eigenvaluesInc_smul_pos hC' hβ k, IsHermitian.eigenvaluesInc_congr hD _
    (toHerm ((toSymm hD').smul β)), eigenvaluesInc_smul_pos hD' hβ k] at h
     exact le_of_mul_le_mul_left h hβ
/-- Arbitrary-dimension spectral-order inequality for Approach 1. -/
theorem eigenvaluesInc_cgAutocovApp1_le_cgAutocovFull {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (k : Fin (Fintype.card κ)) :
    (isHermitian_cgAutocovApp1 β hA hΦ τ).eigenvaluesInc k ≤
      (isHermitian_cgAutocovFull β hA Φ τ).eigenvaluesInc k := by
  obtain ⟨h1, h2⟩ := cfc_autocov_conj_full hβ hA hΦ τ
  exact eigenvaluesInc_le_of_smul_congr hβ _ _ h1 h2 _ _
    (eigenvaluesInc_cfc_conj_le_of_monotoneOn_convexOn hA.inv hΦ
      (monotoneOn_autocovKernel hτ) (convexOn_autocovKernel hτ) k)
/-- Arbitrary-dimension spectral-order upper-bound inequality for Approach 1. -/
theorem eigenvaluesInc_cgAutocovApp1_upper_le {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (k : Fin (Fintype.card κ)) :
    (isHermitian_sub_cgEffectiveDrift_cgAutocovApp1 hA hΦ β τ).eigenvaluesInc k ≤
      (isHermitian_sub_cgDirectDrift_cgAutocovFull Φ hA β τ).eigenvaluesInc k := by
  obtain ⟨h1, h2⟩ := cfc_upper_conj_full hβ hA hΦ τ
  exact eigenvaluesInc_le_of_smul_congr hβ _ _ h1 h2 _ _
    (eigenvaluesInc_cfc_conj_le_of_antitoneOn_convexOn hA.inv hΦ
      (antitoneOn_upperAutocovKernel hτ) (convexOn_upperAutocovKernel hτ) k)
section FrobeniusBounds
open scoped Matrix.Norms.Frobenius
private lemma abs_dotProduct_mulVec_le_frobenius (M : Matrix κ κ ℝ) (v : κ → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ ‖M‖ * (v ⬝ᵥ v) := by
  have hcs : (v ⬝ᵥ (M *ᵥ v)) ^ 2 ≤
      (∑ p : κ × κ, (M p.1 p.2) ^ 2) * (∑ p : κ × κ, (v p.1 * v p.2) ^ 2) := by
    rw [show v ⬝ᵥ (M *ᵥ v) = ∑ p : κ × κ, M p.1 p.2 * (v p.1 * v p.2) by
      rw [Fintype.sum_prod_type]; simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hm : ∑ p : κ × κ, (M p.1 p.2) ^ 2 = ‖M‖ ^ 2 := by
    rw [Fintype.sum_prod_type, frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  have hv : ∑ p : κ × κ, (v p.1 * v p.2) ^ 2 = (v ⬝ᵥ v) ^ 2 := by
    rw [Fintype.sum_prod_type, dotProduct, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hm, hv, ← mul_pow] at hcs; exact abs_le.mpr (abs_le_of_sq_le_sq' hcs (mul_nonneg
    (norm_nonneg M) (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ mul_self_nonneg (v i))))
/-- Arbitrary-dimension small-`τ` Approach 2 nonpositivity and sandwich under `(1 - C).PosDef`. -/
theorem exists_small_tau_cgAutocovFull_sub_cgAutocovApp2_le_zero {β : ℝ} (hβ : 0 < β)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1)
    (hC : (1 - cgRescaling A Φ).PosDef) :
    ∃ τ_star : ℝ, 0 < τ_star ∧ ∀ τ ∈ Set.Icc (0 : ℝ) τ_star,
      cgAutocovFull β A Φ τ - cgAutocovApp2 β A Φ τ ≤ 0 ∧
      cgAutocovFull β A Φ τ - cgAutocovApp2 β A Φ τ ≤ (β⁻¹ * τ) • (1 - cgRescaling A Φ) := by
  by_cases hne : Nonempty κ
  · let B := cgEffectiveDrift A Φ; let C := cgRescaling A Φ
    let D : ℝ → Matrix κ κ ℝ := fun τ ↦
      β • (cgAutocovFull β A Φ τ - cgAutocovApp2 β A Φ τ) - τ • (C - 1)
    have hD_big : D =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 2) := by
      have hq : (fun τ : ℝ ↦ (τ ^ 2 / 2) • (cgDirectDrift A Φ - C * B * C)) =O[𝓝 0]
          (fun τ : ℝ ↦ τ ^ 2) := IsBigO.of_bound (‖cgDirectDrift A Φ - C * B * C‖ / 2)
        (Filter.Eventually.of_forall fun τ : ℝ ↦ show ‖(τ ^ 2 / 2) • (cgDirectDrift A Φ -
          C * B * C)‖ ≤ _ * ‖τ ^ 2‖ by rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
      have h32 : (fun τ : ℝ ↦ τ ^ 3) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 2) := IsBigO.of_bound 1 <| by
        filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
          with τ hτ; rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ]
        exact mul_le_of_le_one_right (sq_nonneg _) (abs_le.mpr hτ)
      refine (((cgAutocovFull_shortTime_isBigO hβ hA hΦ).sub
        (cgAutocovApp2_shortTime_isBigO hβ hA hΦ)).trans h32 |>.add hq).congr'
        (Filter.Eventually.of_forall fun τ ↦ by dsimp only [D, B, C]; simp_rw [smul_sub]; abel)
        EventuallyEq.rfl
    obtain ⟨K, _, hK⟩ := hD_big.exists_pos
    rw [isBigOWith_iff, Metric.nhds_basis_ball.eventually_iff] at hK; obtain ⟨δ, hδ, hKδ⟩ := hK
    let c₀ := hC.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩
    have hc₀ : 0 < c₀ := posDef_eigenvaluesInc_pos hC ⟨0, Fintype.card_pos⟩
    have hray : ∀ v : κ → ℝ, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((1 - C) *ᵥ v) := fun v ↦ by
      by_cases hv0 : v = 0
      · subst hv0; simp
      · have hr := IsHermitian.eigenvaluesInc_zero_le_rayleighQuotient hC.isHermitian hv0
        rw [rayleighQuotient_def] at hr; exact (le_div_iff₀ (by
          simpa [star_trivial] using (PosDef.one (n := κ) (R := ℝ)).dotProduct_mulVec_pos hv0)).mp
          hr
    refine ⟨min (δ / 2) (c₀ / (K + 1)), lt_min (by positivity) (by positivity), fun τ hτ ↦ ?_⟩
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
    · simp [cgAutocovFull_apply, cgAutocovApp2_apply, inv_cgEffectiveDrift hA hΦ]
    · have hD_bd : ‖D τ‖ ≤ K * τ ^ 2 := by
        simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using hKδ (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ0]
          exact lt_of_le_of_lt (hτ.2.trans (min_le_left _ _)) (by linarith))
      have hKτ : K * τ ≤ c₀ := by
        have := (le_div_iff₀ (by positivity : 0 < K + 1)).mp (hτ.2.trans (min_le_right _ _))
        nlinarith [hτ0]
      have hpsd : ∀ m : ℝ, 1 ≤ m → ∀ M : Matrix κ κ ℝ, M.IsHermitian →
          β • M = (m * τ) • (1 - C) - D τ → (0 : Matrix κ κ ℝ) ≤ M := fun m hm M hMh hMeq ↦ by
        rw [Matrix.le_iff, sub_zero]; refine PosSemidef.of_dotProduct_mulVec_nonneg hMh fun v ↦ ?_
        rw [star_trivial]; let vv := v ⬝ᵥ v
        have hvv : 0 ≤ vv := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ mul_self_nonneg (v i)
        have hcs := (abs_le.mp ((abs_dotProduct_mulVec_le_frobenius (D τ) v).trans
          (mul_le_mul_of_nonneg_right hD_bd hvv))).2
        have h1 : c₀ * vv ≤ m * (v ⬝ᵥ ((1 - C) *ᵥ v)) := (hray v).trans (le_mul_of_one_le_left
          (by simpa [star_trivial] using hC.posSemidef.dotProduct_mulVec_nonneg v) hm)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKτ hτ0.le) hvv
        have hps : 0 ≤ v ⬝ᵥ (((m * τ) • (1 - C) - D τ) *ᵥ v) := by
          rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
          nlinarith [mul_le_mul_of_nonneg_left h1 hτ0.le]
        rw [← hMeq, smul_mulVec, dotProduct_smul, smul_eq_mul] at hps
        exact nonneg_of_mul_nonneg_right hps hβ
      have hd_h := (isHermitian_cgAutocovFull β hA Φ τ).sub (isHermitian_cgAutocovApp2 β hA hΦ τ)
      refine ⟨?_, ?_⟩
      · rw [← sub_nonneg, zero_sub]
        exact hpsd 1 le_rfl _ hd_h.neg (by dsimp [D]; rw [one_mul]; module)
      · rw [← sub_nonneg]; refine hpsd 2 (by norm_num) _ ((toHerm ((isSymm_one.sub
          (isSymm_cgRescaling Φ (posSymm hA))).smul _)).sub hd_h) ?_
        dsimp [D]; simp only [smul_sub, smul_smul, show β * (β⁻¹ * τ) = τ by field_simp]; module
  · have : IsEmpty κ := not_nonempty_iff.mp hne
    exact ⟨1, zero_lt_one, fun _ _ ↦ ⟨le_of_eq (Subsingleton.elim _ _),
      le_of_eq (Subsingleton.elim _ _)⟩⟩

/-- Non-vacuity witness showing `A.PosDef`, `Φ * Φᵀ = 1`, and `(1 - cgRescaling A Φ).PosDef`
hold jointly on a concrete `2 × 2` diagonal drift and `1 × 2` projection. -/
theorem exists_posDef_one_sub_cgRescaling_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let Φ : Matrix (Fin 1) (Fin 2) ℝ := !![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    A.PosDef ∧ Φ * Φᵀ = 1 ∧ (1 - cgRescaling A Φ).PosDef := by
  dsimp only
  have hA : (Matrix.diagonal ![1, (2 : ℝ)]).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hΦ : !![1 / Real.sqrt 2, 1 / Real.sqrt 2] *
      (!![1 / Real.sqrt 2, 1 / Real.sqrt 2])ᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    simp; field_simp; rw [h2]; norm_num
  refine ⟨hA, hΦ, ?_⟩
  have hsym : (1 - cgRescaling (Matrix.diagonal ![1, (2 : ℝ)])
      !![1 / Real.sqrt 2, 1 / Real.sqrt 2]).IsHermitian :=
    toHerm (isSymm_one.sub (isSymm_cgRescaling _ (posSymm hA)))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
  have hAinv : (Matrix.diagonal ![1, (2 : ℝ)])⁻¹ = Matrix.diagonal ![1, 1 / 2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp_rw [Matrix.mul_apply, Fin.sum_univ_two]; norm_num [Matrix.diagonal_apply])
  have hB : cgEffectiveDrift (Matrix.diagonal ![1, (2 : ℝ)])
      !![1 / Real.sqrt 2, 1 / Real.sqrt 2] = !![4 / 3] := by
    rw [cgEffectiveDrift_def, hAinv]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    simp; field_simp; rw [h2]; norm_num
  have hC : cgRescaling (Matrix.diagonal ![1, (2 : ℝ)])
      !![1 / Real.sqrt 2, 1 / Real.sqrt 2] = !![9 / 10] := by
    rw [cgRescaling_def, hB, hAinv, sq, Matrix.diagonal_mul_diagonal]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    simp; field_simp; rw [h2]; norm_num
  have hC0 : cgRescaling (Matrix.diagonal ![1, (2 : ℝ)])
      !![1 / Real.sqrt 2, 1 / Real.sqrt 2] 0 0 = 9 / 10 := by rw [hC]; rfl
  rw [star_trivial]
  simp only [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.sub_apply, Matrix.one_apply_eq, hC0]
  have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
  nlinarith
end FrobeniusBounds
end Theorem4Bounds

/-! ### 4. Explicit `N = 3, n = 2` Counterexamples to Theorem 4 in Multi-Dimensional Setting -/
section Counterexamples
private lemma norm_entry_le_linftyOp' {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (i j : n) :
    |M i j| ≤ @norm (Matrix n n ℝ) Matrix.linftyOpNormedRing.toNorm M := by
  open scoped Matrix.Norms.Operator in rw [Matrix.linfty_opNorm_def]
  exact_mod_cast (Finset.single_le_sum (f := fun k ↦ ‖M i k‖₊) (fun _ _ ↦ by positivity)
    (Finset.mem_univ j)).trans (Finset.le_sup (f := fun r ↦ ∑ k, ‖M r k‖₊) (Finset.mem_univ i))
private lemma exp_neg_smul_taylor_entry_bound5 {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝 0, ∀ i j : n,
      |(NormedSpace.exp ((-τ) • M) - ∑ j ∈ Finset.range 5,
        (((-1 : ℝ) ^ j / (j.factorial : ℝ)) * τ ^ j) • (M ^ j)) i j| ≤ C * ‖τ ^ 5‖ := by
  let : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  have h0 := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ)
    (𝔸 := Matrix n n ℝ)).isBigO_sub_partialSum_pow 5
  have ht : Tendsto (fun τ : ℝ ↦ (-τ) • M) (𝓝 0) (𝓝 (0 : Matrix n n ℝ)) :=
    (continuous_neg.smul continuous_const).tendsto' 0 0 (by simp)
  have hnorm : (fun τ : ℝ ↦ ‖(-τ) • M‖ ^ 5) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 5) :=
    IsBigO.of_bound (‖M‖ ^ 5) <| Filter.Eventually.of_forall fun τ ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_smul, norm_neg,
        Real.norm_eq_abs, mul_pow, mul_comm, Real.norm_eq_abs, abs_pow]
  have hbig : (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • M) - ∑ j ∈ Finset.range 5,
      (((-1 : ℝ) ^ j / (j.factorial : ℝ)) * τ ^ j) • (M ^ j)) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 5) := by
    refine ((h0.comp_tendsto ht).congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
      EventuallyEq.rfl).trans hnorm
    dsimp only [Function.comp_def, FormalMultilinearSeries.partialSum]
    rw [zero_add]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [NormedSpace.expSeries_apply_eq, smul_pow, ← neg_one_mul τ, mul_pow, smul_smul,
      div_eq_inv_mul]; congr 1; ring
  obtain ⟨C, hCp, hC⟩ := hbig.exists_pos
  exact ⟨C, hCp, hC.bound.mono fun _ hτ i j ↦ (norm_entry_le_linftyOp' _ i j).trans hτ⟩
open scoped Matrix.Norms.Frobenius
open Fin (sum_univ_two sum_univ_three)
private lemma exp_neg_smul_taylor_order4 {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • M) - (1 - τ • M + (τ ^ 2 / 2) • (M ^ 2) -
      (τ ^ 3 / 6) • (M ^ 3) + (τ ^ 4 / 24) • (M ^ 4))) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 5) := by
  obtain ⟨C, _, hC⟩ := exp_neg_smul_taylor_entry_bound5 M
  refine IsBigO.of_bound ((Fintype.card n : ℝ) * C) ?_; filter_upwards [hC] with τ hτ
  rw [show 1 - τ • M + (τ ^ 2 / 2) • (M ^ 2) - (τ ^ 3 / 6) • (M ^ 3) + (τ ^ 4 / 24) • (M ^ 4) =
    ∑ j ∈ Finset.range 5, (((-1 : ℝ) ^ j / (j.factorial : ℝ)) * τ ^ j) • (M ^ j) by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
        Nat.cast_one, pow_zero, one_mul, div_one, pow_succ]; norm_num; module,
    frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]; refine Real.sqrt_le_iff.mpr ⟨by positivity, le_trans ?_ (by
    simp [nsmul_eq_mul]; ring_nf; rfl :
    ∑ _i : n, ∑ _j : n, (C * ‖τ ^ 5‖) ^ 2 ≤ ((Fintype.card n : ℝ) * C * ‖τ ^ 5‖) ^ 2)⟩
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hτ i j) 2
private abbrev tA := tridiagCounterexampleA
private abbrev tΦ := coordProj23
private abbrev tB := cgEffectiveDrift tA tΦ
private abbrev tC := cgRescaling tA tΦ
private def tridiagInv : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 4 : ℝ) • !![3, -2, 1; -2, 4, -2; 1, -2, 3]
private lemma tA_inv_eq : tA⁻¹ = tridiagInv := inv_eq_right_inv <| by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp_rw [Matrix.mul_apply, sum_univ_three]; simp [tridiagInv]; norm_num)
private lemma tB_eq : tB = !![2, 1; 1, 3 / 2] := by
  rw [tB, cgEffectiveDrift_def, tA_inv_eq]; refine inv_eq_left_inv ?_; ext i j
  fin_cases i <;> fin_cases j <;>
    (simp_rw [Matrix.mul_apply, Matrix.transpose_apply, sum_univ_two, sum_univ_three]
     simp [tridiagInv]; norm_num)
private lemma inv_tB_eq : tB⁻¹ = (1 / 4 : ℝ) • !![3, -2; -2, 4] := by
  rw [tB, inv_cgEffectiveDrift posDef_tridiagCounterexampleA coordProj23_mul_transpose_self,
    tA_inv_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp_rw [Matrix.mul_apply, Matrix.transpose_apply, sum_univ_three]
     simp [tridiagInv])
private lemma tC_eq : tC = !![1, 0; 0, 4 / 5] := by
  have hmid : tΦ * (tridiagInv ^ 2) * tΦᵀ = !![7 / 8, -1; -1, 3 / 2] := by
    ext i j; rw [tΦ, coordProj23_conj_apply]
    fin_cases i <;> fin_cases j <;> norm_num [sq, mul_apply, sum_univ_three, tridiagInv]
  rw [tC, cgRescaling_def, show cgEffectiveDrift tA tΦ = tB from rfl, tB_eq, tA_inv_eq, hmid]
  refine inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [mul_apply, sum_univ_two]
private lemma cgDirectDrift_t : cgDirectDrift tA tΦ = !![2, 1; 1, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (rw [cgDirectDrift_def]; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, sum_univ_three]
     simp)
private lemma tridiag_D2_app2 : cgDirectDrift tA tΦ - tC * tB * tC =
    !![0, 1 / 5; 1 / 5, 26 / 25] := by
  rw [cgDirectDrift_t, tC_eq, tB_eq]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply, sum_univ_two]
private lemma tridiag_D3_app1 : tΦ * tA ^ 2 * tΦᵀ - tB ^ 2 = !![0, 1 / 2; 1 / 2, 11 / 4] := by
  rw [tB_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    (simp_rw [Matrix.sub_apply, sq, Matrix.mul_apply, Matrix.transpose_apply, sum_univ_two,
       sum_univ_three]; simp) <;> norm_num
private lemma tridiag_D3_app2 :
    tΦ * tA ^ 2 * tΦᵀ - tC * tB * tC * tB * tC = !![1 / 5, 36 / 25; 36 / 25, 526 / 125] := by
  rw [tC_eq, tB_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    (simp_rw [Matrix.sub_apply, sq, Matrix.mul_apply, Matrix.transpose_apply, sum_univ_two,
       sum_univ_three]; simp; norm_num)
/-- Explicit `N = 3, n = 2` obstruction to the Appendix A.2 identity `C * B⁻¹ * C = B⁻¹`. -/
theorem rescaling_mul_inv_drift_mul_rescaling_ne :
    cgRescaling tridiagCounterexampleA coordProj23 *
        (cgEffectiveDrift tridiagCounterexampleA coordProj23)⁻¹ *
        cgRescaling tridiagCounterexampleA coordProj23 ≠
      (cgEffectiveDrift tridiagCounterexampleA coordProj23)⁻¹ := by
  intro h; have h01 := congrFun (congrFun h 0) 1; change (tC * tB⁻¹ * tC) 0 1 = tB⁻¹ 0 1 at h01
  rw [tC_eq, inv_tB_eq] at h01; norm_num [mul_apply, sum_univ_two] at h01
private lemma isBigO_eventually_bound {κ : Type*} [Fintype κ] {E : ℝ → Matrix κ κ ℝ} {k : ℕ}
    (hE : E =O[𝓝 0] (fun τ : ℝ ↦ τ ^ k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖E τ‖ ≤ C * τ ^ k := by
  obtain ⟨C, hC, h⟩ := hE.exists_pos; rw [isBigOWith_iff, Metric.nhds_basis_ball.eventually_iff]
    at h; obtain ⟨δ, hδ, hδE⟩ := h; refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with τ hτ0 hτδ
  have h1 := hδE (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ0]; exact hτδ)
  rwa [Real.norm_eq_abs, abs_of_pos (pow_pos hτ0 k)] at h1
private def mulConjCLM {m n : Type*} [Fintype n] (L : Matrix m n ℝ)
    (R : Matrix n m ℝ) : Matrix n n ℝ →L[ℝ] Matrix m m ℝ :=
  { toFun := fun M ↦ L * M * R, map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul],
    map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul],
    cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
private lemma inv_mul_pow_succ {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : IsUnit M.det) (k : ℕ) : M⁻¹ * M ^ (k + 1) = M ^ k := by
  rw [pow_succ' M k, ← Matrix.mul_assoc, nonsing_inv_mul M hM, Matrix.one_mul]
private lemma smul_not_le_of_eventually_not_nonneg {κ : Type*} {β : ℝ} (hβ : 0 ≤ β)
    {L R : ℝ → Matrix κ κ ℝ}
    (h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ¬ ((0 : Matrix κ κ ℝ) ≤ β • (R τ - L τ))) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ¬ (L τ ≤ R τ) := h.mono fun _ h0 hle ↦
  h0 (Matrix.le_iff.mpr (by rw [sub_zero]; exact (Matrix.le_iff.mp hle).smul hβ))
private lemma tridiag_not_le_of_sub_isBigO {β : ℝ} (hβ : 0 < β) (v : Fin 2 → ℝ)
    {L R : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {D : Matrix (Fin 2) (Fin 2) ℝ} (k k₁ : ℕ)
    (hk : k₁ = k + 1) {a : ℝ} (ha : 0 < a) (hD : v ⬝ᵥ (D *ᵥ v) = -a)
    (hE : (fun τ : ℝ ↦ β • (R τ - L τ) - (τ ^ k) • D) =O[𝓝 0] (fun τ ↦ τ ^ k₁)) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ¬ (L τ ≤ R τ) := by
  subst hk; obtain ⟨K, _, hK⟩ := isBigO_eventually_bound hE; let vv := v ⬝ᵥ v
  have hvv : 0 ≤ vv := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ mul_self_nonneg (v i)
  refine smul_not_le_of_eventually_not_nonneg hβ.le ?_
  filter_upwards [self_mem_nhdsWithin, hK, nhdsWithin_le_nhds (Iio_mem_nhds
    (by positivity : (0 : ℝ) < a / (vv * K + 1)))] with τ hτ0 hEτ hτs hle
  have hv := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v; rw [star_trivial, sub_zero,
    ← add_sub_cancel ((τ ^ k) • D) (β • (R τ - L τ)), add_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hD] at hv
  have h1 : (vv * K + 1) * τ < a := (lt_div_iff₀' (by positivity : 0 < vv * K + 1)).mp hτs
  have hlt : τ ^ k * (-a) + K * τ ^ (k + 1) * vv < 0 := by
    rw [pow_succ', show τ ^ k * (-a) + K * (τ * τ ^ k) * vv = τ ^ k * (vv * K * τ - a) by ring]
    exact mul_neg_of_pos_of_neg (pow_pos hτ0 k) (by nlinarith [hτ0.out])
  linarith [(abs_le.mp ((abs_dotProduct_mulVec_le_frobenius _ v).trans
    (mul_le_mul_of_nonneg_right hEτ hvv))).2]
private lemma eventually_not_nonneg_inv_vec {M E p : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (v : ℝ → Fin 2 → ℝ) (k : ℕ) {a b₁ b₂ c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hM : ∀ τ, M τ = E τ + p τ) (hE : E =O[𝓝 0] (fun τ : ℝ ↦ τ ^ (k + 3)))
    (hvv : ∀ τ, τ ≠ 0 → v τ ⬝ᵥ v τ = c / τ ^ 2 + 1)
    (hp : ∀ τ, τ ≠ 0 → v τ ⬝ᵥ (p τ *ᵥ v τ) = -a * τ ^ k + b₁ * τ ^ (k + 1) + b₂ * τ ^ (k + 2)) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ¬ ((0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M τ) := by
  obtain ⟨K, hKp, hK⟩ := isBigO_eventually_bound hE; let B := |b₁| + |b₂| + (c + 1) * K
  filter_upwards [self_mem_nhdsWithin, hK, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < a / (B + 1)))]
    with τ hτ0 hEτ hτ1 hτs hle
  have hτp : 0 < τ := hτ0; have hlt1 : τ < 1 := hτ1
  have hv := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (v τ)
  rw [star_trivial, sub_zero, hM τ, add_mulVec, dotProduct_add, hp τ hτp.ne'] at hv
  have hEb : v τ ⬝ᵥ (E τ *ᵥ v τ) ≤ (c + 1) * K * τ ^ (k + 1) := by
    have h1 := (abs_dotProduct_mulVec_le_frobenius (E τ) (v τ)).trans
      (mul_le_mul_of_nonneg_right hEτ (by rw [hvv τ hτp.ne']; positivity))
    rw [hvv τ hτp.ne', show K * τ ^ (k + 3) * (c / τ ^ 2 + 1) = c * K * τ ^ (k + 1) +
      K * τ ^ (k + 1) * τ ^ 2 by rw [show k + 3 = (k + 1) + 2 from rfl, pow_add]; field_simp
      [hτp.ne']] at h1
    have hp2 : K * τ ^ (k + 1) * τ ^ 2 ≤ K * τ ^ (k + 1) :=
      mul_le_of_le_one_right (mul_nonneg hKp.le (pow_nonneg hτp.le _)) (by nlinarith)
    exact (abs_le.mp (h1.trans (by linarith))).2
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self b₁) (pow_nonneg hτp.le (k + 1))
  have h2 : b₂ * τ ^ (k + 2) ≤ |b₂| * τ ^ (k + 1) :=
    (mul_le_mul_of_nonneg_right (le_abs_self b₂) (pow_nonneg hτp.le (k + 2))).trans
      (mul_le_mul_of_nonneg_left (by
        rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hτp.le _) hlt1.le) (abs_nonneg _))
  have hB : B * τ < a := by have := (lt_div_iff₀' (by positivity : 0 < B + 1)).mp hτs; nlinarith
  have hsum : b₁ * τ ^ (k + 1) + b₂ * τ ^ (k + 2) + v τ ⬝ᵥ (E τ *ᵥ v τ) ≤ B * (τ ^ k * τ) := by
    rw [← pow_succ _ k]; dsimp [B]; linarith
  linarith [mul_neg_of_pos_of_neg (pow_pos hτp k) (sub_neg.mpr hB),
    show -a * τ ^ k + B * (τ ^ k * τ) = τ ^ k * (B * τ - a) by ring]
/-- Explicit `N = 3, n = 2` counterexample disproving the Approach 1 Loewner lower bound. -/
theorem not_loewner_ndError_app1_lower {β : ℝ} (hβ : 0 < β) :
    ∃ τ > 0, ¬ ((0 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      cgAutocovFull β tridiagCounterexampleA coordProj23 τ -
        cgAutocovApp1 β tridiagCounterexampleA coordProj23 τ) := by
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun τ ↦ (τ ^ 2 / 2) • (cgDirectDrift tA tΦ - tB) -
    (τ ^ 3 / 6) • (tΦ * tA ^ 2 * tΦᵀ - tB ^ 2) + (τ ^ 4 / 24) • (tΦ * tA ^ 3 * tΦᵀ - tB ^ 3)
  let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun τ ↦
    β • (cgAutocovFull β tA tΦ τ - cgAutocovApp1 β tA tΦ τ) - P τ
  have hAu := posDet posDef_tridiagCounterexampleA
  have hBu := posDet (posDef_cgEffectiveDrift posDef_tridiagCounterexampleA
    coordProj23_mul_transpose_self)
  have hR_big : R =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 5) := by
    refine ((((mulConjCLM (tΦ * tA⁻¹) tΦᵀ).isBigO_comp _ _).trans (exp_neg_smul_taylor_order4
      tA)).sub (((mulConjCLM tB⁻¹ (1 : Matrix (Fin 2) (Fin 2) ℝ)).isBigO_comp _ _).trans
      (exp_neg_smul_taylor_order4 tB))).congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
      EventuallyEq.rfl
    have hA1 : tΦ * (tA⁻¹ * tΦᵀ) = tB⁻¹ := by rw [← Matrix.mul_assoc,
      inv_cgEffectiveDrift posDef_tridiagCounterexampleA coordProj23_mul_transpose_self]
    have hA2 : tΦ * (tA⁻¹ * (tA * tΦᵀ)) = 1 := by rw [← Matrix.mul_assoc tA⁻¹ tA,
      nonsing_inv_mul tA hAu, Matrix.one_mul, coordProj23_mul_transpose_self]
    have hAp : ∀ k : ℕ, tΦ * (tA⁻¹ * (tA ^ (k + 2) * tΦᵀ)) = tΦ * tA ^ (k + 1) * tΦᵀ :=
      fun k ↦ by
        rw [← Matrix.mul_assoc tA⁻¹ _, inv_mul_pow_succ hAu (k + 1)]; simp [Matrix.mul_assoc]
    have hA2' : tΦ * (tA⁻¹ * (tA ^ 2 * tΦᵀ)) = cgDirectDrift tA tΦ := by
      simpa [cgDirectDrift_def] using hAp 0
    change tΦ * tA⁻¹ * (NormedSpace.exp ((-τ) • tA) - ((1 : Matrix (Fin 3) (Fin 3) ℝ) - τ • tA +
        (τ ^ 2 / 2) • tA ^ 2 - (τ ^ 3 / 6) • tA ^ 3 + (τ ^ 4 / 24) • tA ^ 4)) * tΦᵀ -
      tB⁻¹ * (NormedSpace.exp ((-τ) • tB) - ((1 : Matrix (Fin 2) (Fin 2) ℝ) - τ • tB +
        (τ ^ 2 / 2) • tB ^ 2 - (τ ^ 3 / 6) • tB ^ 3 + (τ ^ 4 / 24) • tB ^ 4)) * 1 = R τ
    simp only [R, P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_one, hA1, hA2, hA2',
      hAp 1, hAp 2, nonsing_inv_mul tB hBu, inv_mul_pow_succ hBu 1, pow_one,
      inv_mul_pow_succ hBu 2, inv_mul_pow_succ hBu 3]
    rw [smul_sub, cgAutocovFull_apply, cgAutocovApp1_apply, ← neg_smul, ← neg_smul, smul_smul,
      smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, one_smul]; simp only [Matrix.mul_assoc]; module
  have hD2 : cgDirectDrift tA tΦ - tB = !![0, 0; 0, 1 / 2] := by
    rw [cgDirectDrift_t, tB_eq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hD4 : tΦ * tA ^ 3 * tΦᵀ - tB ^ 3 = !![1 / 2, 15 / 4; 15 / 4, 93 / 8] := by
    rw [tB_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp_rw [Matrix.sub_apply, pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_apply,
         Matrix.transpose_apply, sum_univ_two, sum_univ_three]; simp; norm_num)
  have hnot := smul_not_le_of_eventually_not_nonneg hβ.le (L := fun _ ↦ 0)
    (R := fun τ ↦ cgAutocovFull β tA tΦ τ - cgAutocovApp1 β tA tΦ τ) <| by
    simpa only [sub_zero] using eventually_not_nonneg_inv_vec (fun τ ↦ ![4 / τ, 1]) 2
      (a := 1 / 12) (b₁ := 19 / 24) (b₂ := 93 / 192) (c := 16) (by norm_num) (by norm_num)
      (M := fun τ ↦ β • (cgAutocovFull β tA tΦ τ - cgAutocovApp1 β tA tΦ τ)) (E := R) (p := P)
      (fun τ ↦ by dsimp [R]; abel) hR_big
      (fun τ hτ ↦ by simp [dotProduct, sum_univ_two]; field_simp [hτ]; ring)
      (fun τ hτ ↦ by
        dsimp [P]; rw [hD2, tridiag_D3_app1, hD4]; simp only [dotProduct, mulVec, sum_univ_two,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; field_simp [hτ]; ring)
  obtain ⟨τ, hτ, h⟩ := (hnot.and self_mem_nhdsWithin).exists; exact ⟨τ, h, hτ⟩
/-- Explicit `N = 3, n = 2` counterexample disproving the Approach 1 Loewner upper bound. -/
theorem not_loewner_ndError_app1_upper {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ¬ (cgAutocovFull β tridiagCounterexampleA coordProj23 τ -
        cgAutocovApp1 β tridiagCounterexampleA coordProj23 τ ≤
      (β⁻¹ * τ ^ 2 / 2) • (cgDirectDrift tridiagCounterexampleA coordProj23 -
        cgEffectiveDrift tridiagCounterexampleA coordProj23)) := by
  let D₃ := tΦ * tA ^ 2 * tΦᵀ - tB ^ 2
  refine tridiag_not_le_of_sub_isBigO hβ ![6, -1] 3 4 rfl (by norm_num : (0 : ℝ) < 13 / 24)
    (D := (1 / 6 : ℝ) • D₃) (by
      dsimp [D₃]; rw [smul_mulVec, dotProduct_smul, smul_eq_mul, tridiag_D3_app1]
      simp [dotProduct, mulVec, sum_univ_two]; norm_num) ?_
  refine ((cgAutocovFull_shortTime_order3_isBigO hβ posDef_tridiagCounterexampleA
    coordProj23_mul_transpose_self).sub (cgAutocovApp1_shortTime_order3_isBigO hβ
    posDef_tridiagCounterexampleA coordProj23_mul_transpose_self)).neg_left.congr'
    (Filter.Eventually.of_forall fun τ ↦ by
      dsimp only [D₃]; simp only [smul_sub, smul_smul, show β * (β⁻¹ * τ ^ 2 / 2) = τ ^ 2 / 2 by
        field_simp]; module) EventuallyEq.rfl
/-- Explicit `N = 3, n = 2` counterexample disproving the Approach 2 Loewner lower bound. -/
theorem not_loewner_ndError_app2_lower {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ¬ ((β⁻¹ * τ) • (cgRescaling tridiagCounterexampleA coordProj23 - 1) ≤
      cgAutocovFull β tridiagCounterexampleA coordProj23 τ -
        cgAutocovApp2 β tridiagCounterexampleA coordProj23 τ) := by
  let D₂ := cgDirectDrift tA tΦ - tC * tB * tC
  refine tridiag_not_le_of_sub_isBigO hβ ![5, -1] 2 3 rfl (by norm_num : (0 : ℝ) < 12 / 25)
    (D := (1 / 2 : ℝ) • D₂) (by
      dsimp [D₂]; rw [smul_mulVec, dotProduct_smul, smul_eq_mul, tridiag_D2_app2]
      simp [dotProduct, mulVec, sum_univ_two]; norm_num) ?_
  refine ((cgAutocovFull_shortTime_isBigO hβ posDef_tridiagCounterexampleA
    coordProj23_mul_transpose_self).sub (cgAutocovApp2_shortTime_isBigO hβ
    posDef_tridiagCounterexampleA coordProj23_mul_transpose_self)).congr'
    (Filter.Eventually.of_forall fun τ ↦ by
      dsimp only [D₂]; simp only [smul_sub, smul_smul, show β * (β⁻¹ * τ) = τ by field_simp]
      module) EventuallyEq.rfl
private lemma tridiag_app2_order3_sub_isBigO {β : ℝ} (hβ : 0 < β) :
    (fun τ : ℝ ↦ β • (cgAutocovFull β tA tΦ τ - cgAutocovApp2 β tA tΦ τ) - τ • (tC - 1) -
      (τ ^ 2 / 2) • (cgDirectDrift tA tΦ - tC * tB * tC) +
      (τ ^ 3 / 6) • (tΦ * tA ^ 2 * tΦᵀ - tC * tB * tC * tB * tC)) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 4) :=
  ((cgAutocovFull_shortTime_order3_isBigO hβ posDef_tridiagCounterexampleA
    coordProj23_mul_transpose_self).sub (cgAutocovApp2_shortTime_order3_isBigO hβ
    posDef_tridiagCounterexampleA coordProj23_mul_transpose_self)).congr'
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [smul_sub]; module) EventuallyEq.rfl
/-- Explicit `N = 3, n = 2` counterexample disproving the Approach 2 Loewner upper bound. -/
theorem not_loewner_ndError_app2_upper {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ¬ (cgAutocovFull β tridiagCounterexampleA coordProj23 τ -
        cgAutocovApp2 β tridiagCounterexampleA coordProj23 τ ≤
      (β⁻¹ * τ ^ 2 / 2) • (cgDirectDrift tridiagCounterexampleA coordProj23 -
        cgRescaling tridiagCounterexampleA coordProj23 *
          cgEffectiveDrift tridiagCounterexampleA coordProj23 *
          cgRescaling tridiagCounterexampleA coordProj23) +
        (β⁻¹ * τ) • (cgRescaling tridiagCounterexampleA coordProj23 - 1)) := by
  let D₃ := tΦ * tA ^ 2 * tΦᵀ - tC * tB * tC * tB * tC
  refine tridiag_not_le_of_sub_isBigO hβ ![6, -1] 3 4 rfl (by norm_num : (0 : ℝ) < 367 / 375)
    (D := (1 / 6 : ℝ) • D₃) (by
      dsimp [D₃]; rw [smul_mulVec, dotProduct_smul, smul_eq_mul, tridiag_D3_app2]
      simp [dotProduct, mulVec, sum_univ_two]; norm_num) ?_
  refine (tridiag_app2_order3_sub_isBigO hβ).neg_left.congr' (Filter.Eventually.of_forall fun τ ↦ by
    dsimp only [D₃]; simp only [smul_sub, smul_add, smul_smul,
      show β * (β⁻¹ * τ ^ 2 / 2) = τ ^ 2 / 2 by field_simp,
      show β * (β⁻¹ * τ) = τ by field_simp]; module) EventuallyEq.rfl
/-- Explicit `N = 3, n = 2` counterexample showing small-lag Approach 2 nonpositivity fails when
`1 - cgRescaling A Φ` is singular. -/
theorem not_loewner_ndError_app2_nonpos_singular {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ¬ (cgAutocovFull β tridiagCounterexampleA coordProj23 τ -
        cgAutocovApp2 β tridiagCounterexampleA coordProj23 τ ≤ 0) := by
  let D₂ := cgDirectDrift tA tΦ - tC * tB * tC
  let D₃ := tΦ * tA ^ 2 * tΦᵀ - tC * tB * tC * tB * tC
  have hD1 : tC - 1 = !![0, 0; 0, -1 / 5] := by
    rw [tC_eq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  exact smul_not_le_of_eventually_not_nonneg hβ.le <| by
    simpa only [zero_sub, smul_neg] using eventually_not_nonneg_inv_vec (fun τ ↦ ![3 / τ, 1]) 1
      (a := 1 / 10) (b₁ := 23 / 25) (b₂ := 263 / 375) (c := 9) (by norm_num) (by norm_num)
      (M := fun τ ↦ -(β • (cgAutocovFull β tA tΦ τ - cgAutocovApp2 β tA tΦ τ)))
      (p := fun τ ↦ -(τ • (tC - 1) + (τ ^ 2 / 2) • D₂ - (τ ^ 3 / 6) • D₃))
      (fun τ ↦ by abel) (tridiag_app2_order3_sub_isBigO hβ).neg_left
      (fun τ hτ ↦ by simp [dotProduct, sum_univ_two]; field_simp [hτ]; ring)
      (fun τ hτ ↦ by
        dsimp [D₂, D₃]; rw [hD1, tridiag_D2_app2, tridiag_D3_app2]; simp only [dotProduct, mulVec,
          sum_univ_two, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        field_simp [hτ]; ring)

/-- Standing-hypothesis non-vacuity witness for Theorem 4 (`th:NDError`): all Section 2 and
Theorem 4 hypotheses hold jointly on `(β = 1, τ = 1, n = 2, N = 3, tridiagCounterexampleA,
coordProj23, !![0, 0, 1])`. -/
theorem exists_ndError_standing_witness :
    ∃ (β τ : ℝ) (n N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin n) (Fin N) ℝ)
      (Ψ : Matrix (Fin (N - n)) (Fin N) ℝ),
      0 < β ∧ 0 < τ ∧ 0 < n ∧ n < N ∧ A.PosDef ∧ IsOrthogonalComplementRows Φ Ψ :=
  ⟨1, 1, 2, 3, tridiagCounterexampleA, coordProj23, !![0, 0, (1 : ℝ)],
    zero_lt_one, zero_lt_one, by decide, by decide, posDef_tridiagCounterexampleA,
    isOrthogonalComplementRows_coordProj23⟩

/-- Explicit `N = 3, n = 2` counterexample disproving the Approach 2 small-lag sandwich of Theorem 4
(`th:NDError`, lines 549–553). -/
theorem not_loewner_ndError_app2_small_time {β : ℝ} (hβ : 0 < β) :
    ¬ (∃ τ_star : ℝ, 0 < τ_star ∧ ∀ τ ∈ Set.Icc (0 : ℝ) τ_star,
      (β⁻¹ * τ) • (cgRescaling tridiagCounterexampleA coordProj23 - 1) ≤
          cgAutocovFull β tridiagCounterexampleA coordProj23 τ -
            cgAutocovApp2 β tridiagCounterexampleA coordProj23 τ ∧
        cgAutocovFull β tridiagCounterexampleA coordProj23 τ -
            cgAutocovApp2 β tridiagCounterexampleA coordProj23 τ ≤
          (β⁻¹ * τ) • (1 - cgRescaling tridiagCounterexampleA coordProj23)) := by
  rintro ⟨τ_star, hτs, hbd⟩
  have hmem : Set.Ioc (0 : ℝ) τ_star ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hτs
  obtain ⟨τ, hnot, hτ⟩ := ((not_loewner_ndError_app2_lower hβ).and hmem).exists
  exact hnot (hbd τ ⟨hτ.1.le, hτ.2⟩).1

/-- Literal disproof of the Approach 1 Loewner lower bound in Theorem 4 (`th:NDError`, line 542)
under all Section 2 and Theorem 4 hypotheses. -/
theorem not_thm_ndError_app1_lower :
    ¬ (∀ (n N : ℕ), 0 < n → n < N → ∀ (β : ℝ), 0 < β →
      ∀ (A : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin n) (Fin N) ℝ)
        (Ψ : Matrix (Fin (N - n)) (Fin N) ℝ),
        A.PosDef → IsOrthogonalComplementRows Φ Ψ → ∀ τ > (0 : ℝ),
          0 ≤ cgAutocovFull β A Φ τ - cgAutocovApp1 β A Φ τ) := by
  intro h
  obtain ⟨τ, hτ, hnot⟩ := not_loewner_ndError_app1_lower (β := 1) zero_lt_one
  exact hnot <| h 2 3 (by decide) (by decide) 1 zero_lt_one tridiagCounterexampleA coordProj23
    !![0, 0, (1 : ℝ)] posDef_tridiagCounterexampleA isOrthogonalComplementRows_coordProj23 τ hτ

/-- Literal disproof of the Approach 1 Loewner upper bound in Theorem 4 (`th:NDError`, line 542)
under all Section 2 and Theorem 4 hypotheses. -/
theorem not_thm_ndError_app1_upper :
    ¬ (∀ (n N : ℕ), 0 < n → n < N → ∀ (β : ℝ), 0 < β →
      ∀ (A : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin n) (Fin N) ℝ)
        (Ψ : Matrix (Fin (N - n)) (Fin N) ℝ),
        A.PosDef → IsOrthogonalComplementRows Φ Ψ → ∀ τ > (0 : ℝ),
          cgAutocovFull β A Φ τ - cgAutocovApp1 β A Φ τ ≤
            (β⁻¹ * τ ^ 2 / 2) • (cgDirectDrift A Φ - cgEffectiveDrift A Φ)) := by
  intro h
  obtain ⟨τ, hnot, hτ⟩ := ((not_loewner_ndError_app1_upper (β := 1) zero_lt_one).and
    self_mem_nhdsWithin).exists
  exact hnot <| h 2 3 (by decide) (by decide) 1 zero_lt_one tridiagCounterexampleA coordProj23
    !![0, 0, (1 : ℝ)] posDef_tridiagCounterexampleA isOrthogonalComplementRows_coordProj23 τ hτ

/-- Literal disproof of the Approach 2 Loewner lower bound in Theorem 4 (`th:NDError`, line 547)
under all Section 2 and Theorem 4 hypotheses. -/
theorem not_thm_ndError_app2_lower :
    ¬ (∀ (n N : ℕ), 0 < n → n < N → ∀ (β : ℝ), 0 < β →
      ∀ (A : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin n) (Fin N) ℝ)
        (Ψ : Matrix (Fin (N - n)) (Fin N) ℝ),
        A.PosDef → IsOrthogonalComplementRows Φ Ψ → ∀ τ > (0 : ℝ),
          (β⁻¹ * τ) • (cgRescaling A Φ - 1) ≤
            cgAutocovFull β A Φ τ - cgAutocovApp2 β A Φ τ) := by
  intro h
  obtain ⟨τ, hnot, hτ⟩ := ((not_loewner_ndError_app2_lower (β := 1) zero_lt_one).and
    self_mem_nhdsWithin).exists
  exact hnot <| h 2 3 (by decide) (by decide) 1 zero_lt_one tridiagCounterexampleA coordProj23
    !![0, 0, (1 : ℝ)] posDef_tridiagCounterexampleA isOrthogonalComplementRows_coordProj23 τ hτ

/-- Literal disproof of the Approach 2 Loewner upper bound in Theorem 4 (`th:NDError`, line 547)
under all Section 2 and Theorem 4 hypotheses. -/
theorem not_thm_ndError_app2_upper :
    ¬ (∀ (n N : ℕ), 0 < n → n < N → ∀ (β : ℝ), 0 < β →
      ∀ (A : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin n) (Fin N) ℝ)
        (Ψ : Matrix (Fin (N - n)) (Fin N) ℝ),
        A.PosDef → IsOrthogonalComplementRows Φ Ψ → ∀ τ > (0 : ℝ),
          cgAutocovFull β A Φ τ - cgAutocovApp2 β A Φ τ ≤
            (β⁻¹ * τ ^ 2 / 2) •
                (cgDirectDrift A Φ - cgRescaling A Φ * cgEffectiveDrift A Φ * cgRescaling A Φ) +
              (β⁻¹ * τ) • (cgRescaling A Φ - 1)) := by
  intro h
  obtain ⟨τ, hnot, hτ⟩ := ((not_loewner_ndError_app2_upper (β := 1) zero_lt_one).and
    self_mem_nhdsWithin).exists
  exact hnot <| h 2 3 (by decide) (by decide) 1 zero_lt_one tridiagCounterexampleA coordProj23
    !![0, 0, (1 : ℝ)] posDef_tridiagCounterexampleA isOrthogonalComplementRows_coordProj23 τ hτ

/-- Literal disproof of the Approach 2 small-lag sandwich in Theorem 4 (`th:NDError`, lines
549–553) under all Section 2 and Theorem 4 hypotheses. -/
theorem not_thm_ndError_app2_small_time :
    ¬ (∀ (n N : ℕ), 0 < n → n < N → ∀ (β : ℝ), 0 < β →
      ∀ (A : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin n) (Fin N) ℝ)
        (Ψ : Matrix (Fin (N - n)) (Fin N) ℝ),
        A.PosDef → IsOrthogonalComplementRows Φ Ψ →
          ∃ τ_star : ℝ, 0 < τ_star ∧ ∀ τ ∈ Set.Icc (0 : ℝ) τ_star,
            (β⁻¹ * τ) • (cgRescaling A Φ - 1) ≤ cgAutocovFull β A Φ τ - cgAutocovApp2 β A Φ τ ∧
              cgAutocovFull β A Φ τ - cgAutocovApp2 β A Φ τ ≤
                (β⁻¹ * τ) • (1 - cgRescaling A Φ)) := fun h ↦
  not_loewner_ndError_app2_small_time (β := 1) zero_lt_one <|
    h 2 3 (by decide) (by decide) 1 zero_lt_one tridiagCounterexampleA coordProj23
      !![0, 0, (1 : ℝ)] posDef_tridiagCounterexampleA isOrthogonalComplementRows_coordProj23

end Counterexamples
end Papers.arxiv_2302_06535
