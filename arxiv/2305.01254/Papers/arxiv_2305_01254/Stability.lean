module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Cheng, Tudor C. Ionescu,
   "Time-Domain Moment Matching for Second-Order Systems [Extended Version]", arXiv:2305.01254
   (v3), https://arxiv.org/abs/2305.01254. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2305_01254.SecondOrder

import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Stability-Preserving Second-Order Moment Matching

This module formalizes the stability portion of Section III-C
(`main_V05arXiv_ExtendedVersion.tex`, lines 540–602) of `arXiv:2305.01254v3` for the reduced model
families `Σ̂_G` (`SecondOrderSystem.reducedFamilyG`) and `Σ̂_H`
(`SecondOrderSystem.reducedFamilyH`), including sharpness counterexamples for the diagonal-factor
and transpose conditions in Proposition 4:

1. **Bernstein–Bhat criterion & ODE decay**: positive-definite `(M, D, K)` implies asymptotic
   stability over `ℂ`/`ℝ`, Hurwitz `companionMatrix`, and exponential/asymptotic ODE decay.
2. **Stability LMIs (Eqs. (19)–(20)) & feasibility**: Eqs. (19) and (20) preserve stability over
   `ℂ`/`ℝ`, with unconditional LMI feasibility theorems.
3. **Proposition 4 & sharpness counterexamples**: diagonal-factor parameterizations
   (`F₂ = Tᴴ D₂ T` for `Σ̂_G`; `F₂ = Z D₂ Zᴴ`, `H₁ = Rᴴ Qᴴ` for `Σ̂_H`), plus `Fin 2` sharpness
   counterexamples showing that relaxing diagonal factorization or the transpose on `Q` fails.

## Main declarations

- `SecondOrderSystem.isAsymptoticallyStable_of_posDef_complex`,
  `SecondOrderSystem.isAsymptoticallyStable_toComplex_of_posDef`,
  `SecondOrderSystem.companionMatrix_isHurwitzStable_of_posDef`,
  `SecondOrderSystem.exists_exp_decay_of_posDef_ode`,
  `SecondOrderSystem.tendsto_zero_of_posDef_ode`.
- `SecondOrderSystem.isAsymptoticallyStable_reducedFamilyG`,
  `SecondOrderSystem.isAsymptoticallyStable_reducedFamilyH`,
  `SecondOrderSystem.isAsymptoticallyStable_reducedFamilyG_of_diag_factor`,
  `SecondOrderSystem.isAsymptoticallyStable_reducedFamilyH_of_diag_factor`,
  `erratum_prop5_part1_counterexample`, `erratum_prop5_part2_counterexample`.

## Source correspondence

Corresponds to `main_V05arXiv_ExtendedVersion.tex`
(`arXiv:2305.01254v3`), Section III-C (`lines 540–602`): Eqs. (19)–(20) and Proposition 4.

## Formalization notes

In `arXiv:2305.01254v3`, Proposition 4 (`lines 562–582`) explicitly adopts the diagonal-factor
forms `F₂ = Tᵀ E_S T` and `F₂ = Z E_Q Zᵀ`, `H₁ = Rᵀ Qᵀ`; `erratum_prop5_part1_counterexample` and
`erratum_prop5_part2_counterexample` document the sharpness of both hypotheses (an arbitrary
`0 < F₂ < -T^* D Λ_S⁻¹ T` or non-transposed `H₁ = R^* Q` admits an unstable pole `s = 1`).
-/

public section

namespace Papers.arxiv_2305_01254

open Filter Polynomial
open scoped Matrix ComplexOrder Topology

/-! ### 1. Bernstein–Bhat Positive-Definite Stability Criterion and Homogeneous ODE Decay -/

private lemma eq_ofReal_re_of_pos {z : ℂ} (hz : 0 < z) : 0 < z.re ∧ z = (z.re : ℂ) := by
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hz
  exact ⟨hre, Complex.ext rfl him.symm⟩

private lemma re_neg_of_pos_quad_root {m d k : ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < k)
    {s : ℂ} (hs : s ^ 2 * (m : ℂ) + s * (d : ℂ) + (k : ℂ) = 0) : s.re < 0 := by
  have him : (2 * m * s.re + d) * s.im = 0 := by
    have h := congrArg Complex.im hs
    simp only [Complex.add_im, Complex.mul_im, sq, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im] at h
    linarith
  rcases mul_eq_zero.mp him with hlin | him0
  · nlinarith
  · have hre : m * s.re ^ 2 + d * s.re + k = 0 := by
      have h := congrArg Complex.re hs
      simp only [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.ofReal_im,
        him0, Complex.zero_re] at h
      linarith
    by_contra hge
    push Not at hge
    nlinarith [sq_nonneg s.re]

private lemma map_mul_ringHom {a b c 𝕜 𝕜' : Type*} [Fintype b] [NonAssocSemiring 𝕜]
    [NonAssocSemiring 𝕜'] (f : 𝕜 →+* 𝕜') (X : Matrix a b 𝕜) (Y : Matrix b c 𝕜) :
    (X * Y).map f = X.map f * Y.map f := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofRealHom_eq {a b : Type*} (A : Matrix a b ℝ) :
    A.map Complex.ofRealHom = A.map Complex.ofReal := rfl

private lemma inv_diagonal_of_ne_zero {ν K : Type*} [Fintype ν] [DecidableEq ν] [Field K]
    {v : ν → K} (hv : ∀ i, v i ≠ 0) :
    (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i ↦ (v i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hv i)]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

namespace SecondOrderSystem

section BernsteinBhat

/-- **Bernstein–Bhat stability criterion over `ℂ`**: if `sys : SecondOrderSystem n p q ℂ` has
`sys.M.PosDef`, `sys.D.PosDef`, and `sys.K.PosDef`, then `sys.IsAsymptoticallyStable`. -/
theorem isAsymptoticallyStable_of_posDef_complex {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℂ)
    (hM : sys.M.PosDef) (hD : sys.D.PosDef) (hK : sys.K.PosDef) :
    sys.IsAsymptoticallyStable := by
  rw [isAsymptoticallyStable_iff]
  intro s hs
  rw [mem_poleSet_iff, ← Matrix.exists_mulVec_eq_zero_iff] at hs
  obtain ⟨v, hv, hQv⟩ := hs
  have hquad : star v ⬝ᵥ (Matrix.quadPencilEval sys.M sys.D sys.K s *ᵥ v) = 0 := by
    rw [hQv, dotProduct_zero]
  rw [Matrix.quadPencilEval_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at hquad
  obtain ⟨hm, hm_eq⟩ := eq_ofReal_re_of_pos (hM.dotProduct_mulVec_pos hv)
  obtain ⟨hd, hd_eq⟩ := eq_ofReal_re_of_pos (hD.dotProduct_mulVec_pos hv)
  obtain ⟨hk, hk_eq⟩ := eq_ofReal_re_of_pos (hK.dotProduct_mulVec_pos hv)
  rw [hm_eq, hd_eq, hk_eq] at hquad
  exact re_neg_of_pos_quad_root hm hd hk hquad

private lemma map_nonsing_inv_ofReal {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    A⁻¹.map Complex.ofReal = (A.map Complex.ofReal)⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine (Matrix.inv_eq_right_inv ?_).symm
    have hmul : A.map Complex.ofReal * A⁻¹.map Complex.ofReal = (A * A⁻¹).map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply]
    rw [hmul, Matrix.mul_nonsing_inv A hA]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have hAC : ¬ IsUnit (A.map Complex.ofReal).det := by
      have hdet : (A.map Complex.ofReal).det = Complex.ofReal A.det :=
        (RingHom.map_det Complex.ofRealHom A).symm
      rw [hdet, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
      exact fun h ↦ hA (isUnit_iff_ne_zero.mpr h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.nonsing_inv_apply_not_isUnit _ hAC]
    ext i j; simp

/-- Complexification commutes with forming the companion state matrix `companionMatrix`. -/
theorem toComplex_companionMatrix {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℝ) :
    sys.toComplex.companionMatrix = sys.companionMatrix.map Complex.ofReal := by
  rw [companionMatrix_def, companionMatrix_def, map_M, map_D, map_K, map_ofRealHom_eq,
    map_ofRealHom_eq, map_ofRealHom_eq, ← map_nonsing_inv_ofReal]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [Matrix.fromBlocks_apply₁₁]
  · by_cases hij : i = j <;> simp [Matrix.fromBlocks_apply₁₂, hij]
  · simp [Matrix.fromBlocks_apply₂₁, Matrix.mul_apply]
  · simp [Matrix.fromBlocks_apply₂₂, Matrix.mul_apply]

/-- For a real second-order system with `IsUnit sys.M`, Hurwitz stability of `sys.companionMatrix`
(`Matrix.IsHurwitzStable`) is equivalent to asymptotic stability of `sys.toComplex`. -/
theorem companionMatrix_isHurwitzStable_iff {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℝ) (hM : IsUnit sys.M) :
    sys.companionMatrix.IsHurwitzStable ↔ sys.toComplex.IsAsymptoticallyStable := by
  have hMC : IsUnit sys.toComplex.M := by
    rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
    rw [map_M]
    change IsUnit (Complex.ofRealHom.mapMatrix sys.M).det
    rw [← RingHom.map_det Complex.ofRealHom sys.M]
    exact hM.map Complex.ofRealHom
  rw [Matrix.isHurwitzStable_iff, isAsymptoticallyStable_iff]
  have hspec : ∀ z : ℂ, aeval z sys.companionMatrix.charpoly = 0 ↔ z ∈ sys.toComplex.poleSet := by
    intro z
    rw [← mem_realMatrixSpectrum_iff_aeval_charpoly, mem_realMatrixSpectrum_iff,
      ← sys.toComplex_companionMatrix, sys.toComplex.matrixSpectrum_companionMatrix hMC]
  exact ⟨fun h z hz ↦ h z ((hspec z).mpr hz), fun h z hz ↦ h z ((hspec z).mp hz)⟩

/-- **Bernstein–Bhat stability criterion over `ℝ`**: if `sys : SecondOrderSystem n p q ℝ` satisfies
`sys.M.PosDef`, `sys.D.PosDef`, and `sys.K.PosDef`, then `sys.toComplex.IsAsymptoticallyStable`. -/
theorem isAsymptoticallyStable_toComplex_of_posDef {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℝ)
    (hM : sys.M.PosDef) (hD : sys.D.PosDef) (hK : sys.K.PosDef) :
    sys.toComplex.IsAsymptoticallyStable := by
  have hMC : sys.toComplex.M.PosDef := by rw [map_M, map_ofRealHom_eq]; exact hM.map_ofReal
  have hDC : sys.toComplex.D.PosDef := by rw [map_D, map_ofRealHom_eq]; exact hD.map_ofReal
  have hKC : sys.toComplex.K.PosDef := by rw [map_K, map_ofRealHom_eq]; exact hK.map_ofReal
  exact sys.toComplex.isAsymptoticallyStable_of_posDef_complex hMC hDC hKC

/-- Under `sys.M.PosDef`, `sys.D.PosDef`, and `sys.K.PosDef`, `sys.companionMatrix` is Hurwitz
stable (`Matrix.IsHurwitzStable`). -/
theorem companionMatrix_isHurwitzStable_of_posDef {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℝ)
    (hM : sys.M.PosDef) (hD : sys.D.PosDef) (hK : sys.K.PosDef) :
    sys.companionMatrix.IsHurwitzStable :=
  (sys.companionMatrix_isHurwitzStable_iff hM.isUnit).mpr
    (sys.isAsymptoticallyStable_toComplex_of_posDef hM hD hK)

private lemma hasDerivAt_sumElim_companion {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℝ) {x v : ℝ → n → ℝ} (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-(sys.M⁻¹ * sys.K) *ᵥ x t - (sys.M⁻¹ * sys.D) *ᵥ v t) t) (t : ℝ) :
    HasDerivAt (fun s ↦ Sum.elim (x s) (v s)) (sys.companionMatrix *ᵥ Sum.elim (x t) (v t)) t := by
  rw [hasDerivAt_pi]
  intro ij
  have hmul : sys.companionMatrix *ᵥ Sum.elim (x t) (v t) =
      Sum.elim (v t) (-(sys.M⁻¹ * sys.K) *ᵥ x t - (sys.M⁻¹ * sys.D) *ᵥ v t) := by
    rw [companionMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
      zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.neg_mulVec (v t) (sys.M⁻¹ * sys.D),
      ← sub_eq_add_neg]
  rw [hmul]
  rcases ij with i | i
  · simpa only [Sum.elim_inl] using hasDerivAt_pi.mp (hx t) i
  · simpa only [Sum.elim_inr] using hasDerivAt_pi.mp (hv t) i

/-- **Uniform exponential ODE decay**: under `sys.M.PosDef`, `sys.D.PosDef`, `sys.K.PosDef`, every
homogeneous trajectory of `x' = v`, `v' = -(M⁻¹ K) x - (M⁻¹ D) v` decays exponentially. -/
theorem exists_exp_decay_of_posDef_ode {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℝ)
    (hM : sys.M.PosDef) (hD : sys.D.PosDef) (hK : sys.K.PosDef) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ x v : ℝ → n → ℝ,
      (∀ s, HasDerivAt x (v s) s) →
      (∀ s, HasDerivAt v (-(sys.M⁻¹ * sys.K) *ᵥ x s - (sys.M⁻¹ * sys.D) *ᵥ v s) s) →
      ‖Sum.elim (x t) (v t)‖ ≤ C * Real.exp (-α * t) * ‖Sum.elim (x 0) (v 0)‖ := by
  obtain ⟨C, α, hC, hα, hbound⟩ :=
    (sys.companionMatrix_isHurwitzStable_of_posDef hM hD hK).exists_exp_decay
  exact ⟨C, α, hC, hα, fun t ht x v hx hv ↦
    hbound t ht (fun s ↦ Sum.elim (x s) (v s)) (sys.hasDerivAt_sumElim_companion hx hv)⟩

/-- **Asymptotic ODE convergence to zero**: under `sys.M.PosDef`, `sys.D.PosDef`, `sys.K.PosDef`,
every homogeneous trajectory `(x, v)` satisfies `Tendsto x atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0)`. -/
theorem tendsto_zero_of_posDef_ode {n p q : Type*} [Fintype n] [DecidableEq n]
    (sys : SecondOrderSystem n p q ℝ)
    (hM : sys.M.PosDef) (hD : sys.D.PosDef) (hK : sys.K.PosDef)
    {x v : ℝ → n → ℝ} (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-(sys.M⁻¹ * sys.K) *ᵥ x t - (sys.M⁻¹ * sys.D) *ᵥ v t) t) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) := by
  have hlim := (sys.companionMatrix_isHurwitzStable_of_posDef hM hD hK).tendsto_atTop_zero
    (sys.hasDerivAt_sumElim_companion hx hv)
  rw [tendsto_pi_nhds] at hlim
  exact ⟨tendsto_pi_nhds.mpr fun i ↦ hlim (Sum.inl i),
    tendsto_pi_nhds.mpr fun i ↦ hlim (Sum.inr i)⟩

/-- **Implicit homogeneous second-order ODE decay**: under `sys.M.PosDef`, `sys.D.PosDef`,
`sys.K.PosDef`, any solution of `x' = v` and `M v' + D v + K x = 0` decays to `0` as `t → +∞`. -/
theorem tendsto_zero_of_posDef_implicit_ode {n p q : Type*} [Fintype n]
    (sys : SecondOrderSystem n p q ℝ)
    (hM : sys.M.PosDef) (hD : sys.D.PosDef) (hK : sys.K.PosDef)
    {x v v' : ℝ → n → ℝ} (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (v' t) t)
    (hdyn : ∀ t, sys.M *ᵥ v' t + sys.D *ᵥ v t + sys.K *ᵥ x t = 0) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) := by
  classical
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  refine sys.tendsto_zero_of_posDef_ode hM hD hK hx fun t ↦ (hv t).congr_deriv ?_
  have hmul := congrArg (sys.M⁻¹ *ᵥ ·) (hdyn t)
  rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMdet,
    Matrix.one_mulVec] at hmul
  ext i
  have hi := congrFun hmul i
  simp only [Pi.add_apply, Pi.zero_apply, Pi.sub_apply, Matrix.neg_mulVec, Pi.neg_apply] at hi ⊢
  linarith

end BernsteinBhat

/-! ### 2. LMI Stability Preservation (`\label{pro:stab}`) and Feasibility -/

section Proposition4

/-- Scalar-ring homomorphism compatibility for `SecondOrderSystem.reducedFamilyG`. -/
@[simp, grind =]
theorem map_reducedFamilyG {n p q ν 𝕜 𝕜' : Type*} [Fintype n] [Fintype p] [Fintype ν]
    [DecidableEq ν] [CommRing 𝕜] [CommRing 𝕜'] (f : 𝕜 →+* 𝕜')
    (sys : SecondOrderSystem n p q 𝕜) (S : Matrix ν ν 𝕜) (L : Matrix p ν 𝕜)
    (PiMat : Matrix n ν 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (G : Matrix ν p 𝕜) (H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).map f =
      (sys.map f).reducedFamilyG (S.map f) (L.map f) (PiMat.map f) (F₂.map f) (F₁.map f)
        (G.map f) (H₁.map f) := by
  ext : 1
  · simp only [map_M, reducedFamilyG_M]
  · simp only [map_D, reducedFamilyG_D]
  · rw [map_K, reducedFamilyG_K, reducedFamilyG_K]
    ext i j; simp [Matrix.mul_apply, sq]
  · simp only [map_B, reducedFamilyG_B]
  · rw [map_Cp, reducedFamilyG_Cp, reducedFamilyG_Cp, map_Cp, map_Cv]
    ext i j; simp [Matrix.mul_apply]
  · simp only [map_Cv, reducedFamilyG_Cv]

/-- Scalar-ring homomorphism compatibility for `SecondOrderSystem.reducedFamilyH`. -/
@[simp, grind =]
theorem map_reducedFamilyH {n p q ν 𝕜 𝕜' : Type*} [Fintype n] [Fintype q] [Fintype ν]
    [DecidableEq ν] [CommRing 𝕜] [CommRing 𝕜'] (f : 𝕜 →+* 𝕜')
    (sys : SecondOrderSystem n p q 𝕜) (Q : Matrix ν ν 𝕜) (R : Matrix ν q 𝕜)
    (UpsMat : Matrix ν n 𝕜) (F₂ F₁ : Matrix ν ν 𝕜) (H₀ H₁ : Matrix q ν 𝕜) :
    (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).map f =
      (sys.map f).reducedFamilyH (Q.map f) (R.map f) (UpsMat.map f) (F₂.map f) (F₁.map f)
        (H₀.map f) (H₁.map f) := by
  ext : 1
  · simp only [map_M, reducedFamilyH_M]
  · simp only [map_D, reducedFamilyH_D]
  · rw [map_K, reducedFamilyH_K, reducedFamilyH_K]
    ext i j; simp [Matrix.mul_apply, sq]
  · simp only [map_B, reducedFamilyH_B, map_mul_ringHom]
  · simp only [map_Cp, reducedFamilyH_Cp]
  · simp only [map_Cv, reducedFamilyH_Cv]

/-- **Proposition 4 Part 1 over `ℂ` (`\label{pro:stab}`, `\eqref{eq:stabcond1}`)**: if `F₂.PosDef`,
`F₁.PosDef`, and `(G * L - F₂ * S ^ 2 - F₁ * S).PosDef`, then `sys.reducedFamilyG` is
asymptotically stable. -/
theorem isAsymptoticallyStable_reducedFamilyG {n p q ν : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν]
    (sys : SecondOrderSystem n p q ℂ) (S : Matrix ν ν ℂ) (L : Matrix p ν ℂ)
    (PiMat : Matrix n ν ℂ) {F₂ F₁ : Matrix ν ν ℂ} (G : Matrix ν p ℂ) (H₁ : Matrix q ν ℂ)
    (hF₂ : F₂.PosDef) (hF₁ : F₁.PosDef) (hK : (G * L - F₂ * S ^ 2 - F₁ * S).PosDef) :
    (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).IsAsymptoticallyStable :=
  (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).isAsymptoticallyStable_of_posDef_complex
    (by simpa using hF₂) (by simpa using hF₁) (by simpa using hK)

/-- **Proposition 4 Part 2 over `ℂ` (`\label{pro:stab}`, `\eqref{eq:stabcond2}`)**: if `F₂.PosDef`,
`F₁.PosDef`, and `(R * H₀ + Q * R * H₁ - Q ^ 2 * F₂ - Q * F₁).PosDef`, then `sys.reducedFamilyH` is
asymptotically stable. -/
theorem isAsymptoticallyStable_reducedFamilyH {n p q ν : Type*}
    [Fintype n] [Fintype q] [Fintype ν] [DecidableEq ν]
    (sys : SecondOrderSystem n p q ℂ) (Q : Matrix ν ν ℂ) (R : Matrix ν q ℂ)
    (UpsMat : Matrix ν n ℂ) {F₂ F₁ : Matrix ν ν ℂ} (H₀ H₁ : Matrix q ν ℂ)
    (hF₂ : F₂.PosDef) (hF₁ : F₁.PosDef)
    (hK : (R * H₀ + Q * R * H₁ - Q ^ 2 * F₂ - Q * F₁).PosDef) :
    (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).IsAsymptoticallyStable :=
  (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).isAsymptoticallyStable_of_posDef_complex
    (by simpa using hF₂) (by simpa using hF₁) (by simpa using hK)

/-- **Proposition 4 Part 1 over `ℝ` (`\label{pro:stab}`, `\eqref{eq:stabcond1}`)**: LMI feasibility
implies asymptotic stability of complexification and Hurwitz stability of `companionMatrix`. -/
theorem isAsymptoticallyStable_toComplex_reducedFamilyG {n p q ν : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν]
    (sys : SecondOrderSystem n p q ℝ) (S : Matrix ν ν ℝ) (L : Matrix p ν ℝ)
    (PiMat : Matrix n ν ℝ) {F₂ F₁ : Matrix ν ν ℝ} (G : Matrix ν p ℝ) (H₁ : Matrix q ν ℝ)
    (hF₂ : F₂.PosDef) (hF₁ : F₁.PosDef) (hK : (G * L - F₂ * S ^ 2 - F₁ * S).PosDef) :
    (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).toComplex.IsAsymptoticallyStable ∧
      (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).companionMatrix.IsHurwitzStable :=
  ⟨(sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).isAsymptoticallyStable_toComplex_of_posDef
      (by simpa using hF₂) (by simpa using hF₁) (by simpa using hK),
    (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).companionMatrix_isHurwitzStable_of_posDef
      (by simpa using hF₂) (by simpa using hF₁) (by simpa using hK)⟩

/-- **Proposition 4 Part 2 over `ℝ` (`\label{pro:stab}`, `\eqref{eq:stabcond2}`)**: LMI feasibility
implies asymptotic stability of complexification and Hurwitz stability of `companionMatrix`. -/
theorem isAsymptoticallyStable_toComplex_reducedFamilyH {n p q ν : Type*}
    [Fintype n] [Fintype q] [Fintype ν] [DecidableEq ν]
    (sys : SecondOrderSystem n p q ℝ) (Q : Matrix ν ν ℝ) (R : Matrix ν q ℝ)
    (UpsMat : Matrix ν n ℝ) {F₂ F₁ : Matrix ν ν ℝ} (H₀ H₁ : Matrix q ν ℝ)
    (hF₂ : F₂.PosDef) (hF₁ : F₁.PosDef)
    (hK : (R * H₀ + Q * R * H₁ - Q ^ 2 * F₂ - Q * F₁).PosDef) :
    (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).toComplex.IsAsymptoticallyStable ∧
      (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).companionMatrix.IsHurwitzStable :=
  ⟨(sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).isAsymptoticallyStable_toComplex_of_posDef
      (by simpa using hF₂) (by simpa using hF₁) (by simpa using hK),
    (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).companionMatrix_isHurwitzStable_of_posDef
      (by simpa using hF₂) (by simpa using hF₁) (by simpa using hK)⟩

end Proposition4

end SecondOrderSystem

/-- Feasibility of `\eqref{eq:stabcond1}` whenever `L.vecMul` is surjective. -/
theorem exists_stabcond1_of_surjective_vecMul {p ν 𝕜 : Type*}
    [Fintype p] [Fintype ν] [DecidableEq ν] [RCLike 𝕜]
    (S F₂ F₁ : Matrix ν ν 𝕜) {L : Matrix p ν 𝕜} (hL : Function.Surjective L.vecMul) :
    ∃ G : Matrix ν p 𝕜, (G * L - F₂ * S ^ 2 - F₁ * S).PosDef := by
  let W : Matrix ν ν 𝕜 := 1 + F₂ * S ^ 2 + F₁ * S
  choose g hg using fun i : ν ↦ hL (W i)
  refine ⟨Matrix.of g, ?_⟩
  have hGL : Matrix.of g * L = W := by ext i j; exact congrFun (hg i) j
  have hsub : W - F₂ * S ^ 2 - F₁ * S = 1 := by dsimp [W]; abel
  rw [hGL, hsub]; exact Matrix.PosDef.one

/-- Feasibility of `\eqref{eq:stabcond2}` whenever `R.mulVec` is surjective. -/
theorem exists_stabcond2_of_surjective_mulVec {q ν 𝕜 : Type*}
    [Fintype q] [Fintype ν] [DecidableEq ν] [RCLike 𝕜]
    (Q F₂ F₁ : Matrix ν ν 𝕜) {R : Matrix ν q 𝕜} (H₁ : Matrix q ν 𝕜)
    (hR : Function.Surjective R.mulVec) :
    ∃ H₀ : Matrix q ν 𝕜, (R * H₀ + Q * R * H₁ - Q ^ 2 * F₂ - Q * F₁).PosDef := by
  let W : Matrix ν ν 𝕜 := 1 - Q * R * H₁ + Q ^ 2 * F₂ + Q * F₁
  choose h hh using fun j : ν ↦ hR (fun i ↦ W i j)
  refine ⟨Matrix.of (fun r j ↦ h j r), ?_⟩
  have hRH : R * Matrix.of (fun r j ↦ h j r) = W := by ext i j; exact congrFun (hh j) i
  have hsub : W + Q * R * H₁ - Q ^ 2 * F₂ - Q * F₁ = 1 := by dsimp [W]; abel
  rw [hRH, hsub]; exact Matrix.PosDef.one

/-! ### 3. Diagonal-Factor Parameterizations (Proposition 5 Repairs and Counterexamples) -/

private lemma pos_stiffness_diag_entry {lam d d₂ : ℝ} (hlam : lam < 0)
    (hd₂_upper : d₂ < -d / lam) : 0 < -d₂ * lam ^ 2 - d * lam := by
  have hneg : 0 < -lam := neg_pos.mpr hlam
  have hdiv : -d / lam = d / (-lam) := by ring
  rw [hdiv, lt_div_iff₀ hneg] at hd₂_upper
  nlinarith

private lemma half_neg_inv_bounds {lam : ℝ} (hlam : lam < 0) :
    0 < -(1 : ℝ) / (2 * lam) ∧ -(1 : ℝ) / (2 * lam) < -1 / lam := by
  have hinv : 0 < 1 / (-lam) := one_div_pos.mpr (neg_pos.mpr hlam)
  have h1 : -(1 : ℝ) / (2 * lam) = (1 / 2 : ℝ) * (1 / (-lam)) := by ring
  have h2 : -(1 : ℝ) / lam = 1 * (1 / (-lam)) := by ring
  rw [h1, h2]
  exact ⟨by positivity, mul_lt_mul_of_pos_right (by norm_num) hinv⟩

private lemma diag_factor_posDef_G {p ν 𝕜 : Type*} [Fintype p] [Fintype ν] [DecidableEq ν]
    [RCLike 𝕜] {T : Matrix ν ν 𝕜} (hT : IsUnit T)
    {lamS d d₂ : ν → ℝ} (hlamS : ∀ i, lamS i < 0) (hd : ∀ i, 0 < d i)
    (hd₂ : ∀ i, 0 < d₂ i ∧ d₂ i < -d i / lamS i) (L : Matrix p ν 𝕜) :
    let ΛS : Matrix ν ν 𝕜 := Matrix.diagonal (fun i ↦ algebraMap ℝ 𝕜 (lamS i))
    let D : Matrix ν ν 𝕜 := Matrix.diagonal (fun i ↦ algebraMap ℝ 𝕜 (d i))
    let D₂ : Matrix ν ν 𝕜 := Matrix.diagonal (fun i ↦ algebraMap ℝ 𝕜 (d₂ i))
    let S := T⁻¹ * ΛS * T; let F₁ := Tᴴ * D * T; let F₂ := Tᴴ * D₂ * T
    F₁.PosDef ∧ F₂.PosDef ∧ (-Tᴴ * D * ΛS⁻¹ * T - F₂).PosDef ∧
      (Lᴴ * L - F₂ * S ^ 2 - F₁ * S).PosDef := by
  intro ΛS D D₂ S F₁ F₂
  have hTdet := (Matrix.isUnit_iff_isUnit_det _).mp hT
  have halg_pos : ∀ {r : ℝ}, 0 < r → (0 : 𝕜) < algebraMap ℝ 𝕜 r := fun hr ↦ by
    rw [RCLike.algebraMap_eq_ofReal]; exact RCLike.ofReal_pos.mpr hr
  have hF₁ : F₁.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff hT).mpr
    (Matrix.PosDef.diagonal fun i ↦ halg_pos (hd i))
  have hF₂ : F₂.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff hT).mpr
    (Matrix.PosDef.diagonal fun i ↦ halg_pos (hd₂ i).1)
  have hΛ_ne : ∀ i, algebraMap ℝ 𝕜 (lamS i) ≠ 0 := fun i ↦ by
    rw [RCLike.algebraMap_eq_ofReal]; exact RCLike.ofReal_ne_zero.mpr (hlamS i).ne
  have hLoewner : (-Tᴴ * D * ΛS⁻¹ * T - F₂).PosDef := by
    have hrew : -Tᴴ * D * ΛS⁻¹ * T - F₂ =
        star T * Matrix.diagonal (fun i ↦ algebraMap ℝ 𝕜 (-d i / lamS i - d₂ i)) * T := by
      dsimp [F₂, D, D₂, ΛS]; rw [inv_diagonal_of_ne_zero hΛ_ne, Matrix.star_eq_conjTranspose]
      have h1 : -Tᴴ * Matrix.diagonal (fun i ↦ algebraMap ℝ 𝕜 (d i)) *
          Matrix.diagonal (fun i ↦ (algebraMap ℝ 𝕜 (lamS i))⁻¹) * T -
          Tᴴ * Matrix.diagonal (fun i ↦ algebraMap ℝ 𝕜 (d₂ i)) * T =
          Tᴴ * (-(Matrix.diagonal (fun i ↦ algebraMap ℝ 𝕜 (d i)) *
            Matrix.diagonal (fun i ↦ (algebraMap ℝ 𝕜 (lamS i))⁻¹)) -
            Matrix.diagonal (fun i ↦ algebraMap ℝ 𝕜 (d₂ i))) * T := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [h1]; congr 2; ext i j; by_cases hij : i = j
      · subst hij; simp [map_sub, div_eq_mul_inv, neg_mul]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hrew]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hT).mpr
      (Matrix.PosDef.diagonal fun i ↦ halg_pos (sub_pos.mpr (hd₂ i).2))
  have hS_sq : S ^ 2 = T⁻¹ * ΛS ^ 2 * T := by
    dsimp [S]; rw [sq, sq]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T⁻¹, Matrix.mul_nonsing_inv _ hTdet, Matrix.one_mul]
  have hcore : -F₂ * S ^ 2 - F₁ * S =
      star T * Matrix.diagonal
        (fun i ↦ algebraMap ℝ 𝕜 (-d₂ i * (lamS i) ^ 2 - d i * lamS i)) * T := by
    rw [hS_sq]; dsimp [F₂, F₁, S]
    have hc1 : Tᴴ * D₂ * T * (T⁻¹ * ΛS ^ 2 * T) = Tᴴ * (D₂ * ΛS ^ 2) * T := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T T⁻¹, Matrix.mul_nonsing_inv _ hTdet, Matrix.one_mul]
    have hc2 : Tᴴ * D * T * (T⁻¹ * ΛS * T) = Tᴴ * (D * ΛS) * T := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T T⁻¹, Matrix.mul_nonsing_inv _ hTdet, Matrix.one_mul]
    rw [Matrix.neg_mul, hc1, hc2, Matrix.star_eq_conjTranspose]
    have hfac : -(Tᴴ * (D₂ * ΛS ^ 2) * T) - Tᴴ * (D * ΛS) * T =
        Tᴴ * (-(D₂ * ΛS ^ 2) - D * ΛS) * T := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul]
    rw [hfac]; congr 2; dsimp [D₂, D, ΛS]; ext i j; by_cases hij : i = j
    · subst hij; simp [sq, map_sub, map_mul, map_neg]
    · simp [sq, Matrix.diagonal_apply_ne _ hij]
  have hcore_pos : (-F₂ * S ^ 2 - F₁ * S).PosDef := by
    rw [hcore]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hT).mpr
      (Matrix.PosDef.diagonal fun i ↦ halg_pos (pos_stiffness_diag_entry (hlamS i) (hd₂ i).2))
  have heq : Lᴴ * L - F₂ * S ^ 2 - F₁ * S = Lᴴ * L + (-F₂ * S ^ 2 - F₁ * S) := by
    simp only [Matrix.neg_mul]; abel
  exact ⟨hF₁, hF₂, hLoewner,
    heq ▸ Matrix.PosDef.posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self L) hcore_pos⟩

private lemma diag_factor_posDef_H {q ν 𝕜 : Type*} [Fintype q] [Fintype ν] [DecidableEq ν]
    [RCLike 𝕜] {Z : Matrix ν ν 𝕜} (hZ : IsUnit Z)
    {lamQ d d₂ : ν → ℝ} (hlamQ : ∀ i, lamQ i < 0) (hd : ∀ i, 0 < d i)
    (hd₂ : ∀ i, 0 < d₂ i ∧ d₂ i < -d i / lamQ i) (R : Matrix ν q 𝕜) :
    let ΛQ : Matrix ν ν 𝕜 := Matrix.diagonal (fun i ↦ algebraMap ℝ 𝕜 (lamQ i))
    let D : Matrix ν ν 𝕜 := Matrix.diagonal (fun i ↦ algebraMap ℝ 𝕜 (d i))
    let D₂ : Matrix ν ν 𝕜 := Matrix.diagonal (fun i ↦ algebraMap ℝ 𝕜 (d₂ i))
    let Q := Z * ΛQ * Z⁻¹; let F₁ := Z * D * Zᴴ; let F₂ := Z * D₂ * Zᴴ
    F₁.PosDef ∧ F₂.PosDef ∧ (-Z * D * ΛQ⁻¹ * Zᴴ - F₂).PosDef ∧
      (R * Rᴴ + Q * R * (Rᴴ * Qᴴ) - Q ^ 2 * F₂ - Q * F₁).PosDef := by
  intro ΛQ D D₂ Q F₁ F₂
  obtain ⟨hF₁', hF₂', hLoewner', hcore'⟩ :=
    diag_factor_posDef_G (T := Zᴴ) hZ.star hlamQ hd hd₂ (0 : Matrix q ν 𝕜)
  have hF₁ : F₁.PosDef := by simpa [F₁] using hF₁'
  have hF₂ : F₂.PosDef := by simpa [F₂] using hF₂'
  have hLoewner : (-Z * D * ΛQ⁻¹ * Zᴴ - F₂).PosDef := by simpa [F₂] using hLoewner'
  have hΛQ_herm : ΛQᴴ = ΛQ := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [ΛQ, RCLike.algebraMap_eq_ofReal]
    · simp [ΛQ, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hQH : Qᴴ = (Zᴴ)⁻¹ * ΛQ * Zᴴ := by
    dsimp [Q]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_nonsing_inv, hΛQ_herm, Matrix.mul_assoc]
  have hcore_H : (-(F₂ * (Qᴴ) ^ 2) - F₁ * Qᴴ).PosDef := by
    rw [hQH]
    simpa only [Matrix.conjTranspose_zero, Matrix.mul_zero, zero_sub,
      Matrix.conjTranspose_conjTranspose, F₁, F₂, D, D₂, ΛQ] using hcore'
  have hcore_eq : -(Q ^ 2 * F₂) - Q * F₁ = (-(F₂ * (Qᴴ) ^ 2) - F₁ * Qᴴ)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul F₂ ((Qᴴ) ^ 2),
      Matrix.conjTranspose_mul F₁ Qᴴ, sq, sq, Matrix.conjTranspose_mul Qᴴ Qᴴ,
      Matrix.conjTranspose_conjTranspose Q, hF₂.isHermitian, hF₁.isHermitian]
  have hcore_pos : (-(Q ^ 2 * F₂) - Q * F₁).PosDef := by
    rw [hcore_eq, hcore_H.isHermitian]; exact hcore_H
  have hgram : (R * Rᴴ + Q * R * (Rᴴ * Qᴴ)).PosSemidef := by
    have hQR : (Q * R)ᴴ = Rᴴ * Qᴴ := Matrix.conjTranspose_mul Q R
    have h2 : Q * R * (Rᴴ * Qᴴ) = (Q * R) * (Q * R)ᴴ := by rw [hQR, Matrix.mul_assoc]
    rw [h2]
    exact (Matrix.posSemidef_self_mul_conjTranspose R).add
      (Matrix.posSemidef_self_mul_conjTranspose (Q * R))
  have heq : R * Rᴴ + Q * R * (Rᴴ * Qᴴ) - Q ^ 2 * F₂ - Q * F₁ =
      (R * Rᴴ + Q * R * (Rᴴ * Qᴴ)) + (-(Q ^ 2 * F₂) - Q * F₁) := by abel
  exact ⟨hF₁, hF₂, hLoewner, heq ▸ Matrix.PosDef.posSemidef_add hgram hcore_pos⟩

namespace SecondOrderSystem

section Proposition5Repairs

/-- **Sharp diagonal-factor repair of Proposition 5 Part 1 over `ℂ`**: choosing `F₁ = Tᴴ D T`,
`F₂ = Tᴴ D₂ T` (`0 < D₂ < -D Λ_S⁻¹` diagonal), and `G = Lᴴ` ensures asymptotic stability. -/
theorem isAsymptoticallyStable_reducedFamilyG_of_diag_factor {n p q ν : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν]
    (sys : SecondOrderSystem n p q ℂ) {T : Matrix ν ν ℂ} (hT : IsUnit T)
    {lamS d d₂ : ν → ℝ} (hlamS : ∀ i, lamS i < 0) (hd : ∀ i, 0 < d i)
    (hd₂ : ∀ i, 0 < d₂ i ∧ d₂ i < -d i / lamS i) (L : Matrix p ν ℂ)
    (PiMat : Matrix n ν ℂ) (H₁ : Matrix q ν ℂ) :
    let ΛS := Matrix.diagonal (fun i ↦ (lamS i : ℂ))
    let D := Matrix.diagonal (fun i ↦ (d i : ℂ))
    let D₂ := Matrix.diagonal (fun i ↦ (d₂ i : ℂ))
    let S := T⁻¹ * ΛS * T; let F₁ := Tᴴ * D * T; let F₂ := Tᴴ * D₂ * T
    F₁.PosDef ∧ F₂.PosDef ∧ (-Tᴴ * D * ΛS⁻¹ * T - F₂).PosDef ∧
      (Lᴴ * L - F₂ * S ^ 2 - F₁ * S).PosDef ∧
      (sys.reducedFamilyG S L PiMat F₂ F₁ Lᴴ H₁).IsAsymptoticallyStable := by
  intro ΛS D D₂ S F₁ F₂
  obtain ⟨hF₁, hF₂, hL, hK⟩ := diag_factor_posDef_G hT hlamS hd hd₂ L
  exact ⟨hF₁, hF₂, hL, hK, sys.isAsymptoticallyStable_reducedFamilyG S L PiMat Lᴴ H₁ hF₂ hF₁ hK⟩

/-- **Sharp diagonal-factor repair of Proposition 5 Part 2 over `ℂ`**: choosing `F₁ = Z D Zᴴ`,
`F₂ = Z D₂ Zᴴ` (`0 < D₂ < -D Λ_Q⁻¹` diagonal), `H₀ = Rᴴ`, `H₁ = Rᴴ * Qᴴ` ensures stability. -/
theorem isAsymptoticallyStable_reducedFamilyH_of_diag_factor {n p q ν : Type*}
    [Fintype n] [Fintype q] [Fintype ν] [DecidableEq ν]
    (sys : SecondOrderSystem n p q ℂ) {Z : Matrix ν ν ℂ} (hZ : IsUnit Z)
    {lamQ d d₂ : ν → ℝ} (hlamQ : ∀ i, lamQ i < 0) (hd : ∀ i, 0 < d i)
    (hd₂ : ∀ i, 0 < d₂ i ∧ d₂ i < -d i / lamQ i) (R : Matrix ν q ℂ) (UpsMat : Matrix ν n ℂ) :
    let ΛQ := Matrix.diagonal (fun i ↦ (lamQ i : ℂ))
    let D := Matrix.diagonal (fun i ↦ (d i : ℂ))
    let D₂ := Matrix.diagonal (fun i ↦ (d₂ i : ℂ))
    let Q := Z * ΛQ * Z⁻¹; let F₁ := Z * D * Zᴴ; let F₂ := Z * D₂ * Zᴴ
    F₁.PosDef ∧ F₂.PosDef ∧ (-Z * D * ΛQ⁻¹ * Zᴴ - F₂).PosDef ∧
      (R * Rᴴ + Q * R * (Rᴴ * Qᴴ) - Q ^ 2 * F₂ - Q * F₁).PosDef ∧
      (sys.reducedFamilyH Q R UpsMat F₂ F₁ Rᴴ (Rᴴ * Qᴴ)).IsAsymptoticallyStable := by
  intro ΛQ D D₂ Q F₁ F₂
  obtain ⟨hF₁, hF₂, hL, hK⟩ := diag_factor_posDef_H hZ hlamQ hd hd₂ R
  exact ⟨hF₁, hF₂, hL, hK,
    sys.isAsymptoticallyStable_reducedFamilyH Q R UpsMat Rᴴ (Rᴴ * Qᴴ) hF₂ hF₁ hK⟩

/-- Real diagonal-factor repair of Proposition 5 Part 1. -/
theorem isAsymptoticallyStable_toComplex_reducedFamilyG_of_diag_factor {n p q ν : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν]
    (sys : SecondOrderSystem n p q ℝ) {T : Matrix ν ν ℝ} (hT : IsUnit T)
    {lamS d d₂ : ν → ℝ} (hlamS : ∀ i, lamS i < 0) (hd : ∀ i, 0 < d i)
    (hd₂ : ∀ i, 0 < d₂ i ∧ d₂ i < -d i / lamS i) (L : Matrix p ν ℝ)
    (PiMat : Matrix n ν ℝ) (H₁ : Matrix q ν ℝ) :
    let S := T⁻¹ * Matrix.diagonal lamS * T
    let F₁ := Tᵀ * Matrix.diagonal d * T; let F₂ := Tᵀ * Matrix.diagonal d₂ * T
    F₁.PosDef ∧ F₂.PosDef ∧ (Lᵀ * L - F₂ * S ^ 2 - F₁ * S).PosDef ∧
      (sys.reducedFamilyG S L PiMat F₂ F₁ Lᵀ H₁).toComplex.IsAsymptoticallyStable := by
  intro S F₁ F₂
  obtain ⟨hF₁, hF₂, _, hK⟩ := diag_factor_posDef_G hT hlamS hd hd₂ L
  simp only [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_real_eq_id, id_eq,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hF₁ hF₂ hK
  exact ⟨hF₁, hF₂, hK,
    (sys.isAsymptoticallyStable_toComplex_reducedFamilyG S L PiMat Lᵀ H₁ hF₂ hF₁ hK).1⟩

/-- Real diagonal-factor repair of Proposition 5 Part 2. -/
theorem isAsymptoticallyStable_toComplex_reducedFamilyH_of_diag_factor {n p q ν : Type*}
    [Fintype n] [Fintype q] [Fintype ν] [DecidableEq ν]
    (sys : SecondOrderSystem n p q ℝ) {Z : Matrix ν ν ℝ} (hZ : IsUnit Z)
    {lamQ d d₂ : ν → ℝ} (hlamQ : ∀ i, lamQ i < 0) (hd : ∀ i, 0 < d i)
    (hd₂ : ∀ i, 0 < d₂ i ∧ d₂ i < -d i / lamQ i) (R : Matrix ν q ℝ) (UpsMat : Matrix ν n ℝ) :
    let Q := Z * Matrix.diagonal lamQ * Z⁻¹
    let F₁ := Z * Matrix.diagonal d * Zᵀ; let F₂ := Z * Matrix.diagonal d₂ * Zᵀ
    F₁.PosDef ∧ F₂.PosDef ∧ (R * Rᵀ + Q * R * (Rᵀ * Qᵀ) - Q ^ 2 * F₂ - Q * F₁).PosDef ∧
      (sys.reducedFamilyH Q R UpsMat F₂ F₁ Rᵀ (Rᵀ * Qᵀ)).toComplex.IsAsymptoticallyStable := by
  intro Q F₁ F₂
  obtain ⟨hF₁, hF₂, _, hK⟩ := diag_factor_posDef_H hZ hlamQ hd hd₂ R
  simp only [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_real_eq_id, id_eq,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hF₁ hF₂ hK
  exact ⟨hF₁, hF₂, hK,
    (sys.isAsymptoticallyStable_toComplex_reducedFamilyH Q R UpsMat Rᵀ (Rᵀ * Qᵀ) hF₂ hF₁ hK).1⟩

end Proposition5Repairs

end SecondOrderSystem

/-- Unconditional feasibility of `\eqref{eq:stabcond1}` for negative real diagonalizable `S`. -/
theorem exists_stabcond1_of_diag_neg {p ν : Type*} [Fintype p] [Fintype ν] [DecidableEq ν]
    {T : Matrix ν ν ℂ} (hT : IsUnit T) {lamS : ν → ℝ} (hlamS : ∀ i, lamS i < 0)
    (L : Matrix p ν ℂ) :
    let S := T⁻¹ * Matrix.diagonal (fun i ↦ (lamS i : ℂ)) * T
    ∃ (F₂ F₁ : Matrix ν ν ℂ) (G : Matrix ν p ℂ),
      F₂.PosDef ∧ F₁.PosDef ∧ (G * L - F₂ * S ^ 2 - F₁ * S).PosDef := by
  intro S
  obtain ⟨hF₁, hF₂, _, hK⟩ :=
    diag_factor_posDef_G hT hlamS (fun _ ↦ zero_lt_one) (fun i ↦ half_neg_inv_bounds (hlamS i)) L
  exact ⟨_, _, Lᴴ, hF₂, hF₁, hK⟩

/-- Unconditional feasibility of `\eqref{eq:stabcond2}` for negative real diagonalizable `Q`. -/
theorem exists_stabcond2_of_diag_neg {q ν : Type*} [Fintype q] [Fintype ν] [DecidableEq ν]
    {Z : Matrix ν ν ℂ} (hZ : IsUnit Z) {lamQ : ν → ℝ} (hlamQ : ∀ i, lamQ i < 0)
    (R : Matrix ν q ℂ) :
    let Q := Z * Matrix.diagonal (fun i ↦ (lamQ i : ℂ)) * Z⁻¹
    ∃ (F₂ F₁ : Matrix ν ν ℂ) (H₀ H₁ : Matrix q ν ℂ),
      F₂.PosDef ∧ F₁.PosDef ∧ (R * H₀ + Q * R * H₁ - Q ^ 2 * F₂ - Q * F₁).PosDef := by
  intro Q
  obtain ⟨hF₁, hF₂, _, hK⟩ :=
    diag_factor_posDef_H hZ hlamQ (fun _ ↦ zero_lt_one) (fun i ↦ half_neg_inv_bounds (hlamQ i)) R
  exact ⟨_, _, Rᴴ, Rᴴ * Qᴴ, hF₂, hF₁, hK⟩

section CounterexampleHelpers

private lemma posDef_fin2_real {A : Matrix (Fin 2) (Fin 2) ℝ} (hsym : A 0 1 = A 1 0)
    (h00 : 0 < A 0 0) (hdet : 0 < A 0 0 * A 1 1 - (A 0 1) ^ 2) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hsym]
  · have hexp : star x ⬝ᵥ (A *ᵥ x) =
        (1 / A 0 0) * ((A 0 0 * x 0 + A 0 1 * x 1) ^ 2 +
          (A 0 0 * A 1 1 - (A 0 1) ^ 2) * (x 1) ^ 2) := by
      simp only [Fin.sum_univ_two, Fin.isValue, dotProduct, Matrix.mulVec, star_trivial, ← hsym]
      field_simp [h00.ne']; ring
    rw [hexp]
    refine mul_pos (one_div_pos.mpr h00) ?_
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (by ext i; fin_cases i <;> assumption)
      have hnz : A 0 0 * x 0 + A 0 1 * x 1 ≠ 0 := by
        rw [hx1, mul_zero, add_zero]; exact mul_ne_zero h00.ne' hx0
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hnz) (mul_nonneg hdet.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hx1))

private lemma isObservable_diagonal_fin2 {s₀ s₁ l₀ l₁ : ℂ} (hs : s₀ ≠ s₁)
    (hl₀ : l₀ ≠ 0) (hl₁ : l₁ ≠ 0) :
    Matrix.IsObservable (Matrix.diagonal ![s₀, s₁]) (Matrix.of ![![l₀, l₁]]) := by
  rw [Matrix.isObservable_iff_pbh]
  intro lam v hv heig hLv
  have he0 := congrFun heig 0
  have he1 := congrFun heig 1
  simp only [Fin.isValue, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul] at he0 he1
  have hL0 := congrFun hLv 0
  simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_one, Pi.zero_apply] at hL0
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (by ext i; fin_cases i <;> assumption)
    rw [hv0, mul_zero, zero_add] at hL0
    exact mul_ne_zero hl₁ hv1 hL0
  · have hlam : lam = s₀ := mul_right_cancel₀ hv0 he0.symm
    have hv1 : v 1 = 0 := by
      rw [hlam] at he1
      exact (mul_eq_zero.mp (by linear_combination he1 : (s₁ - s₀) * v 1 = 0)).resolve_left
        (sub_ne_zero.mpr hs.symm)
    rw [hv1, mul_zero, add_zero] at hL0
    exact mul_ne_zero hl₀ hv0 hL0

private lemma not_real_mem_unit_pencil_poleSet {p q : Type*}
    (B : Matrix (Fin 2) p ℂ) (Cp : Matrix q (Fin 2) ℂ) (Cv : Matrix q (Fin 2) ℂ) (r : ℝ) :
    (r : ℂ) ∉ (SecondOrderSystem.mk (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 B Cp Cv).poleSet := by
  rw [SecondOrderSystem.mem_poleSet_iff]
  have hQ : Matrix.quadPencilEval (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 (r : ℂ) =
      ((r ^ 2 + r + 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.quadPencilEval_apply]
  rw [hQ, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, pow_eq_zero_iff two_ne_zero,
    Complex.ofReal_eq_zero]
  exact (by nlinarith [sq_nonneg (r + 1 / 2)] : 0 < r ^ 2 + r + 1).ne'

end CounterexampleHelpers

/-- **Genuine-carrier counterexample to Proposition 5 Part 1 (`0 < F₂ < -T^* D Λ_S⁻¹ T`)**:
on `Fin 2`, `T = 1`, `Λ_S = diag(-1, -6)`, `D = 1`, observable `L = [[2, 7/2]]`, `F₁ = 1`,
`G = Lᴴ`, and `F₂ = [[1/2, -1/5], [-1/5, 1/12]]` satisfy all stated hypotheses yet `(1 : ℂ)` is a
pole of `sys.reducedFamilyG`, refuting `IsAsymptoticallyStable`. -/
theorem erratum_prop5_part1_counterexample :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ)
      (T : Matrix (Fin 2) (Fin 2) ℂ) (lamS d : Fin 2 → ℝ)
      (L : Matrix (Fin 1) (Fin 2) ℂ) (PiMat : Matrix (Fin 2) (Fin 2) ℂ)
      (F₂ : Matrix (Fin 2) (Fin 2) ℂ) (H₁ : Matrix (Fin 1) (Fin 2) ℂ),
      let ΛS := Matrix.diagonal (fun i ↦ (lamS i : ℂ))
      let D := Matrix.diagonal (fun i ↦ (d i : ℂ))
      let S := T⁻¹ * ΛS * T; let F₁ := Tᴴ * D * T
      sys.IsAsymptoticallyStable ∧ IsUnit T ∧ (∀ i, lamS i < 0) ∧ (∀ i, 0 < d i) ∧
      Matrix.IsObservable S L ∧ Disjoint (matrixSpectrum S) sys.poleSet ∧
      sys.IsRightSecondOrderSylvester S L PiMat ∧
      F₂.PosDef ∧ (-Tᴴ * D * ΛS⁻¹ * T - F₂).PosDef ∧
      (1 : ℂ) ∈ (sys.reducedFamilyG S L PiMat F₂ F₁ Lᴴ H₁).poleSet ∧
      ¬ (sys.reducedFamilyG S L PiMat F₂ F₁ Lᴴ H₁).IsAsymptoticallyStable := by
  let sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := 1, K := 1, B := Matrix.of ![![1], ![1]],
      Cp := Matrix.of ![![1, 0]], Cv := Matrix.of ![![0, 1]] }
  let T : Matrix (Fin 2) (Fin 2) ℂ := 1; let lamS : Fin 2 → ℝ := ![-1, -6]
  let d : Fin 2 → ℝ := ![1, 1]
  let L : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ), (7 / 2 : ℂ)]]
  let PiMat : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(2 : ℂ), (7 / 62 : ℂ)], ![(2 : ℂ), (7 / 62 : ℂ)]]
  let F₂R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(1 / 2 : ℝ), -(1 / 5 : ℝ)], ![-(1 / 5 : ℝ), (1 / 12 : ℝ)]]
  let F₂ : Matrix (Fin 2) (Fin 2) ℂ := F₂R.map Complex.ofReal
  refine ⟨sys, T, lamS, d, L, PiMat, F₂, 0, ?_⟩; dsimp only
  have hS_eq : T⁻¹ * Matrix.diagonal (fun i ↦ (lamS i : ℂ)) * T =
      Matrix.diagonal ![(-1 : ℂ), (-6 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, lamS]
  have hF₂_pos : F₂.PosDef := (posDef_fin2_real (by simp [F₂R]) (by simp [F₂R])
    (by simp [F₂R]; norm_num)).map_ofReal
  have hDiff_pos : (-Tᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      (Matrix.diagonal (fun i ↦ (lamS i : ℂ)))⁻¹ * T - F₂).PosDef := by
    let UR : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![(1 / 2 : ℝ), (1 / 5 : ℝ)], ![(1 / 5 : ℝ), (1 / 12 : ℝ)]]
    have hne : ∀ i : Fin 2, (lamS i : ℂ) ≠ 0 := fun i ↦ by fin_cases i <;> simp [lamS]
    have hUR : -Tᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
        (Matrix.diagonal (fun i ↦ (lamS i : ℂ)))⁻¹ * T - F₂ = UR.map Complex.ofReal := by
      rw [inv_diagonal_of_ne_zero hne]; ext i j; fin_cases i <;> fin_cases j <;>
        simp only [T, d, lamS, F₂, F₂R, UR, Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply,
          Matrix.conjTranspose_one, Matrix.diagonal_apply, Matrix.one_apply, Matrix.map_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] <;> norm_num
    rw [hUR]
    exact (posDef_fin2_real (by simp [UR]) (by simp [UR]) (by simp [UR]; norm_num)).map_ofReal
  have hpole : (1 : ℂ) ∈
      (sys.reducedFamilyG (T⁻¹ * Matrix.diagonal (fun i ↦ (lamS i : ℂ)) * T) L PiMat F₂
        (Tᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * T) Lᴴ 0).poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff, SecondOrderSystem.reducedFamilyG_M,
      SecondOrderSystem.reducedFamilyG_D, SecondOrderSystem.reducedFamilyG_K, hS_eq]
    have hQ1 : Matrix.quadPencilEval F₂ (Tᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * T)
        (Lᴴ * L - F₂ * (Matrix.diagonal ![(-1 : ℂ), (-6 : ℂ)]) ^ 2 -
          (Tᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * T) *
            Matrix.diagonal ![(-1 : ℂ), (-6 : ℂ)]) 1 =
        Matrix.of ![![(6 : ℂ), (14 : ℂ)], ![(7 : ℂ), (49 / 3 : ℂ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.quadPencilEval_apply, T, d, L, F₂, F₂R, sq, Matrix.sub_apply,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_one,
          Matrix.diagonal_apply, Matrix.one_apply, Matrix.map_apply, Matrix.of_apply,
          Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.empty_val',
          ↓reduceIte, Fin.reduceEq] <;> norm_num
    rw [hQ1, Matrix.det_fin_two]; norm_num
  refine ⟨sys.isAsymptoticallyStable_of_posDef_complex .one .one .one, isUnit_one,
    fun i ↦ by fin_cases i <;> simp [lamS], fun i ↦ by fin_cases i <;> simp [d], ?_, ?_, ?_,
    hF₂_pos, hDiff_pos, hpole, fun hstab ↦ by
      have hlt := SecondOrderSystem.isAsymptoticallyStable_iff.mp hstab 1 hpole; norm_num at hlt⟩
  · rw [hS_eq]; exact isObservable_diagonal_fin2 (by norm_num) (by norm_num) (by norm_num)
  · rw [hS_eq, matrixSpectrum_diagonal, Set.disjoint_left]; rintro z ⟨i, rfl⟩; fin_cases i
    · simpa [sys] using not_real_mem_unit_pencil_poleSet sys.B sys.Cp sys.Cv (-1)
    · simpa [sys] using not_real_mem_unit_pencil_poleSet sys.B sys.Cp sys.Cv (-6)
  · rw [SecondOrderSystem.isRightSecondOrderSylvester_iff, hS_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [sys, PiMat, L, sq, Matrix.add_apply, Matrix.mul_apply, Matrix.one_mul,
        Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val',
        Matrix.empty_val', ↓reduceIte, Fin.reduceEq] <;> norm_num

/-- **Genuine-carrier counterexample to Proposition 5 Part 2 (`H₁ = R^* Q`)**: even with
diagonal `0 < D₂ < -D Λ_Q⁻¹`, taking `Z = [[1, 1], [0, 1]]`, `Λ_Q = diag(-1, -2)`, `D = 1`,
`D₂ = diag(1/2, 1/4)`, controllable `R = [[-9/2], [3/2]]`, `H₀ = Rᴴ`, and `H₁ = Rᴴ * Q` yields
`(1 : ℂ)` as a pole of `sys.reducedFamilyH`, refuting `IsAsymptoticallyStable`. -/
theorem erratum_prop5_part2_counterexample :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ)
      (Z : Matrix (Fin 2) (Fin 2) ℂ) (lamQ d d₂ : Fin 2 → ℝ)
      (R : Matrix (Fin 2) (Fin 1) ℂ) (UpsMat : Matrix (Fin 2) (Fin 2) ℂ),
      let ΛQ := Matrix.diagonal (fun i ↦ (lamQ i : ℂ))
      let D := Matrix.diagonal (fun i ↦ (d i : ℂ))
      let D₂ := Matrix.diagonal (fun i ↦ (d₂ i : ℂ))
      let Q := Z * ΛQ * Z⁻¹; let F₁ := Z * D * Zᴴ; let F₂ := Z * D₂ * Zᴴ
      sys.IsAsymptoticallyStable ∧ IsUnit Z ∧ (∀ i, lamQ i < 0) ∧ (∀ i, 0 < d i) ∧
      (∀ i, 0 < d₂ i ∧ d₂ i < -d i / lamQ i) ∧ Matrix.IsControllable Q R ∧
      Disjoint (matrixSpectrum Q) sys.poleSet ∧ sys.IsLeftSecondOrderSylvester Q R UpsMat ∧
      F₂.PosDef ∧ (-Z * D * ΛQ⁻¹ * Zᴴ - F₂).PosDef ∧
      (1 : ℂ) ∈ (sys.reducedFamilyH Q R UpsMat F₂ F₁ Rᴴ (Rᴴ * Q)).poleSet ∧
      ¬ (sys.reducedFamilyH Q R UpsMat F₂ F₁ Rᴴ (Rᴴ * Q)).IsAsymptoticallyStable := by
  let sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := 1, K := 1, B := Matrix.of ![![1], ![1]],
      Cp := Matrix.of ![![1, 0]], Cv := Matrix.of ![![0, 1]] }
  let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1], ![0, 1]]
  let Zinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), -1], ![0, 1]]
  let lamQ : Fin 2 → ℝ := ![-1, -2]; let d : Fin 2 → ℝ := ![1, 1]
  let d₂ : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  let R : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(-9 / 2 : ℂ)], ![(3 / 2 : ℂ)]]
  let UpsMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(-11 / 2 : ℂ), 5], ![(1 / 2 : ℂ), -1]]
  refine ⟨sys, Z, lamQ, d, d₂, R, UpsMat, ?_⟩; dsimp only
  have hZ_unit : IsUnit Z := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]; simp [Z]
  have hZinv : Z⁻¹ = Zinv := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Z, Zinv, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte] <;> norm_num)
  have hQ_eq : Z * Matrix.diagonal (fun i ↦ (lamQ i : ℂ)) * Z⁻¹ =
      Matrix.of ![![(-1 : ℂ), -1], ![0, -2]] := by
    rw [hZinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Z, Zinv, lamQ, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        Fin.reduceEq] <;> norm_num
  have hlamQ : ∀ i : Fin 2, lamQ i < 0 := fun i ↦ by fin_cases i <;> simp [lamQ]
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> simp [d]
  have hd₂ : ∀ i : Fin 2, 0 < d₂ i ∧ d₂ i < -d i / lamQ i := fun i ↦ by
    fin_cases i <;> simp [d, d₂, lamQ] <;> norm_num
  obtain ⟨_, hF₂_pos, hLoewner, _, _⟩ :=
    sys.isAsymptoticallyStable_reducedFamilyH_of_diag_factor hZ_unit hlamQ hd hd₂ R UpsMat
  have hpole : (1 : ℂ) ∈
      (sys.reducedFamilyH (Z * Matrix.diagonal (fun i ↦ (lamQ i : ℂ)) * Z⁻¹) R UpsMat
        (Z * Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) * Zᴴ)
        (Z * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Zᴴ)
        Rᴴ (Rᴴ * (Z * Matrix.diagonal (fun i ↦ (lamQ i : ℂ)) * Z⁻¹))).poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff, SecondOrderSystem.reducedFamilyH_M,
      SecondOrderSystem.reducedFamilyH_D, SecondOrderSystem.reducedFamilyH_K, hQ_eq]
    let Q₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(-1 : ℂ), -1], ![0, -2]]
    let F₂₀ := Z * Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) * Zᴴ
    let F₁₀ := Z * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Zᴴ
    have hP1 : Matrix.quadPencilEval F₂₀ F₁₀
        (R * Rᴴ + Q₀ * R * (Rᴴ * Q₀) - Q₀ ^ 2 * F₂₀ - Q₀ * F₁₀) 1 =
        Matrix.of ![![(38 : ℂ), 0], ![(-18 : ℂ), 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.quadPencilEval_apply, F₂₀, F₁₀, Q₀, Z, d, d₂, R, sq, Matrix.add_apply,
          Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val', Matrix.empty_val',
          ↓reduceIte, Fin.reduceEq] <;> norm_num
    rw [hP1, Matrix.det_fin_two]; norm_num
  refine ⟨sys.isAsymptoticallyStable_of_posDef_complex .one .one .one,
    hZ_unit, hlamQ, hd, hd₂, ?_, ?_, ?_, hF₂_pos, hLoewner, hpole, fun hstab ↦ by
      have hlt := SecondOrderSystem.isAsymptoticallyStable_iff.mp hstab 1 hpole; norm_num at hlt⟩
  · rw [hQ_eq, Matrix.isControllable_iff_pbh]
    intro lam v hv heig hRv
    have he0 := congrFun heig 0; have he1 := congrFun heig 1; have hR0 := congrFun hRv 0
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      R] at he0 he1 hR0
    have hv1' : v 1 = 3 * v 0 := by linear_combination (2 / 3 : ℂ) * hR0
    have hv0_ne : v 0 ≠ 0 := fun hv0 ↦ by
      have hv10 : v 1 = 0 := by rw [hv0, mul_zero] at hv1'; exact hv1'
      exact hv (by ext i; fin_cases i <;> assumption)
    have hsub : (lam + 1) * v 0 = 0 := by linear_combination -he0
    have hlam : lam = -1 := by linear_combination (mul_eq_zero.mp hsub).resolve_right hv0_ne
    rw [hlam, hv1'] at he1
    exact hv0_ne ((mul_eq_zero.mp (by linear_combination he1 : (-4 : ℂ) * v 0 = 0)).resolve_left
      (by norm_num))
  · rw [hQ_eq, Set.disjoint_left]; intro z hz; rw [mem_matrixSpectrum_iff] at hz
    have hdetQ : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Matrix.of ![![(-1 : ℂ), -1], ![0, -2]]).det = (z + 1) * (z + 2) := by
      rw [Matrix.det_fin_two]; simp
    rw [hdetQ, mul_eq_zero] at hz; rcases hz with h1 | h2
    · have hz1 : z = (-1 : ℝ) := by push_cast; linear_combination h1
      rw [hz1]; simpa [sys] using not_real_mem_unit_pencil_poleSet sys.B sys.Cp sys.Cv (-1)
    · have hz2 : z = (-2 : ℝ) := by push_cast; linear_combination h2
      rw [hz2]; simpa [sys] using not_real_mem_unit_pencil_poleSet sys.B sys.Cp sys.Cv (-2)
  · rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff, hQ_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [sys, R, UpsMat, sq, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_one,
        Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val',
        Matrix.empty_val'] <;> norm_num


end Papers.arxiv_2305_01254
