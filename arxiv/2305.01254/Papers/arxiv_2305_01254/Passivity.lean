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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2305_01254.Stability

/-!
# Passivity-Preserving Second-Order Moment Matching and Galerkin Reduction

This module formalizes the passivity portion of Section III-C
(`main_V05arXiv_ExtendedVersion.tex`, lines 605–647) of `arXiv:2305.01254v3` for the reduced model
families `Σ̂_G` (`SecondOrderSystem.reducedFamilyG`) and `Σ̂_H`
(`SecondOrderSystem.reducedFamilyH`), including full-rank Galerkin congruence theorems and
rank-drop sharpness witnesses for Proposition 6 and Remark 2:

1. **Structural, time-domain, and positive-real passivity (Eq. (21))**:
   storage energy dissipation, integral supply-rate inequality, and positive-realness.
2. **Proposition 5 (Eq. (22))**: LMI passivity preservation over `ℂ` and `ℝ`.
3. **Proposition 6 & Remark 2**: Galerkin identities, full-rank congruence theorems
   (`Function.Injective PiMat.mulVec` / `Function.Injective UpsMatᴴ.mulVec`), and `Fin 2`
   rank-drop sharpness counterexamples.

## Main declarations

- `SecondOrderSystem.SatisfiesPassivityCondition`,
  `SecondOrderSystem.SatisfiesRealPassivityCondition`, `SecondOrderSystem.storageEnergy`,
  `SecondOrderSystem.storageEnergy_sub_le_integral_supply`,
  `SecondOrderSystem.SatisfiesPassivityCondition.posSemidef_transferFun_add_conjTranspose`,
  `SecondOrderSystem.satisfiesPassivityCondition_reducedFamilyG`,
  `SecondOrderSystem.satisfiesPassivityCondition_reducedFamilyH`,
  `SecondOrderSystem.reducedFamilyG_galerkin_K_and_Cp`,
  `SecondOrderSystem.reducedFamilyH_galerkin_K_and_Cp`,
  `SecondOrderSystem.isAsymptoticallyStable_and_passive_galerkinG`,
  `SecondOrderSystem.isAsymptoticallyStable_and_passive_galerkinH`,
  `erratum_prop7_rank_drop_counterexample`, `erratum_prop7_part2_rank_drop_counterexample`.

## Source correspondence

Corresponds to `main_V05arXiv_ExtendedVersion.tex`
(`arXiv:2305.01254v3`), Section III-C (`lines 605–647`): Eq. (21), Proposition 5, Proposition 6,
and Remark 2.

## Formalization notes

Proposition 6 uses the standing full-rank assumption on `Π` and `Υ` (`line 473`, reiterated in
Remark 2 at `line 646`), made explicit as `Function.Injective PiMat.mulVec` /
`Function.Injective UpsMatᴴ.mulVec`; `erratum_prop7_rank_drop_counterexample` and
`erratum_prop7_part2_rank_drop_counterexample` verify that Galerkin congruence loses positive
definiteness if rank drops.
-/

public section

namespace Papers.arxiv_2305_01254

open MeasureTheory
open scoped Matrix ComplexOrder

/-! ### 4. Structural, Time-Domain, and Positive-Real Passivity and Propositions 6–7 -/

private lemma map_ofRealHom_eq {a b : Type*} (A : Matrix a b ℝ) :
    A.map Complex.ofRealHom = A.map Complex.ofReal := rfl

namespace SecondOrderSystem

section PassivityTheory

/-- Structural passivity condition `\eqref{eq:passM}` over `ℂ`: `M, D, K > 0`, `C_v = Bᴴ`,
and `C_p = 0`. -/
def SatisfiesPassivityCondition {n p : Type*} (sys : SecondOrderSystem n p p ℂ) : Prop :=
  sys.M.PosDef ∧ sys.D.PosDef ∧ sys.K.PosDef ∧ sys.Cv = sys.Bᴴ ∧ sys.Cp = 0

theorem satisfiesPassivityCondition_def {n p : Type*} (sys : SecondOrderSystem n p p ℂ) :
    sys.SatisfiesPassivityCondition =
      (sys.M.PosDef ∧ sys.D.PosDef ∧ sys.K.PosDef ∧ sys.Cv = sys.Bᴴ ∧ sys.Cp = 0) := by rfl

@[simp, grind =]
theorem satisfiesPassivityCondition_iff {n p : Type*} {sys : SecondOrderSystem n p p ℂ} :
    sys.SatisfiesPassivityCondition ↔
      sys.M.PosDef ∧ sys.D.PosDef ∧ sys.K.PosDef ∧ sys.Cv = sys.Bᴴ ∧ sys.Cp = 0 := by rfl

/-- Structural passivity condition `\eqref{eq:passM}` over `ℝ`: `M, D, K > 0`, `C_v = Bᵀ`,
and `C_p = 0`. -/
def SatisfiesRealPassivityCondition {n p : Type*} (sys : SecondOrderSystem n p p ℝ) : Prop :=
  sys.M.PosDef ∧ sys.D.PosDef ∧ sys.K.PosDef ∧ sys.Cv = sys.Bᵀ ∧ sys.Cp = 0

theorem satisfiesRealPassivityCondition_def {n p : Type*} (sys : SecondOrderSystem n p p ℝ) :
    sys.SatisfiesRealPassivityCondition =
      (sys.M.PosDef ∧ sys.D.PosDef ∧ sys.K.PosDef ∧ sys.Cv = sys.Bᵀ ∧ sys.Cp = 0) := by rfl

@[simp, grind =]
theorem satisfiesRealPassivityCondition_iff {n p : Type*} {sys : SecondOrderSystem n p p ℝ} :
    sys.SatisfiesRealPassivityCondition ↔
      sys.M.PosDef ∧ sys.D.PosDef ∧ sys.K.PosDef ∧ sys.Cv = sys.Bᵀ ∧ sys.Cp = 0 := by rfl

/-- Complexification preserves and reflects `\eqref{eq:passM}`. -/
theorem satisfiesPassivityCondition_toComplex_iff {n p : Type*} [Finite n]
    {sys : SecondOrderSystem n p p ℝ} :
    sys.toComplex.SatisfiesPassivityCondition ↔ sys.SatisfiesRealPassivityCondition := by
  rw [satisfiesPassivityCondition_iff, satisfiesRealPassivityCondition_iff]
  have hCv : sys.Cv.map Complex.ofReal = (sys.B.map Complex.ofReal)ᴴ ↔ sys.Cv = sys.Bᵀ :=
    ⟨fun h ↦ by ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h i) j,
      fun h ↦ by rw [h]; ext i j; simp [Matrix.conjTranspose_apply]⟩
  have hCp : sys.Cp.map Complex.ofReal = 0 ↔ sys.Cp = 0 :=
    ⟨fun h ↦ by ext i j; simpa using congrFun (congrFun h i) j,
      fun h ↦ by rw [h]; ext i j; simp⟩
  simp only [map_M, map_D, map_K, map_Cv, map_B, map_Cp, map_ofRealHom_eq,
    Matrix.posDef_map_ofReal_iff, hCv, hCp]

/-- `SatisfiesPassivityCondition` implies asymptotic stability. -/
theorem SatisfiesPassivityCondition.isAsymptoticallyStable {n p : Type*} [Fintype n] [DecidableEq n]
    {sys : SecondOrderSystem n p p ℂ} (hpass : sys.SatisfiesPassivityCondition) :
    sys.IsAsymptoticallyStable := by
  rw [satisfiesPassivityCondition_iff] at hpass
  exact sys.isAsymptoticallyStable_of_posDef_complex hpass.1 hpass.2.1 hpass.2.2.1

/-- `SatisfiesRealPassivityCondition` implies asymptotic stability and Hurwitz companion matrix. -/
theorem SatisfiesRealPassivityCondition.isAsymptoticallyStable_toComplex {n p : Type*}
    [Fintype n] [DecidableEq n] {sys : SecondOrderSystem n p p ℝ}
    (hpass : sys.SatisfiesRealPassivityCondition) :
    sys.toComplex.IsAsymptoticallyStable ∧ sys.companionMatrix.IsHurwitzStable := by
  rw [satisfiesRealPassivityCondition_iff] at hpass
  exact ⟨sys.isAsymptoticallyStable_toComplex_of_posDef hpass.1 hpass.2.1 hpass.2.2.1,
    sys.companionMatrix_isHurwitzStable_of_posDef hpass.1 hpass.2.1 hpass.2.2.1⟩

/-- Mechanical quadratic storage energy `V(x, v) = (1 / 2) * (x ⬝ᵥ K x + v ⬝ᵥ M v)`. -/
noncomputable def storageEnergy {n p q : Type*} [Fintype n] (sys : SecondOrderSystem n p q ℝ)
    (x v : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (sys.K *ᵥ x) + v ⬝ᵥ (sys.M *ᵥ v))

theorem storageEnergy_def {n p q : Type*} [Fintype n] (sys : SecondOrderSystem n p q ℝ)
    (x v : n → ℝ) :
    sys.storageEnergy x v = (1 / 2 : ℝ) * (x ⬝ᵥ (sys.K *ᵥ x) + v ⬝ᵥ (sys.M *ᵥ v)) := by rfl

@[simp, grind =]
theorem storageEnergy_zero {n p q : Type*} [Fintype n] (sys : SecondOrderSystem n p q ℝ) :
    sys.storageEnergy 0 0 = 0 := by simp [storageEnergy_def]

/-- Nonnegativity of `storageEnergy` when `sys.M` and `sys.K` are positive semidefinite. -/
theorem storageEnergy_nonneg {n p q : Type*} [Fintype n] {sys : SecondOrderSystem n p q ℝ}
    (hM : sys.M.PosSemidef) (hK : sys.K.PosSemidef) (x v : n → ℝ) :
    0 ≤ sys.storageEnergy x v := by
  rw [storageEnergy_def]
  have hx : 0 ≤ x ⬝ᵥ (sys.K *ᵥ x) := by simpa using hK.dotProduct_mulVec_nonneg x
  have hv : 0 ≤ v ⬝ᵥ (sys.M *ᵥ v) := by simpa using hM.dotProduct_mulVec_nonneg v
  positivity

/-- **Exact time-domain power-balance identity**: along any trajectory of `M v' + D v + K x = B u`,
`x' = v`, `y = C_p x + C_v v` under `SatisfiesRealPassivityCondition`,
`d/dt V(x(t), v(t)) = u(t) ⬝ᵥ y(t) - v(t) ⬝ᵥ (D *ᵥ v(t))`. -/
theorem hasDerivAt_storageEnergy {n p : Type*} [Fintype n] [Fintype p]
    {sys : SecondOrderSystem n p p ℝ} (hpass : sys.SatisfiesRealPassivityCondition)
    {x v v' : ℝ → n → ℝ} {u y : ℝ → p → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (v' t) t)
    (hdyn : ∀ t, sys.M *ᵥ v' t + sys.D *ᵥ v t + sys.K *ᵥ x t = sys.B *ᵥ u t)
    (hy : ∀ t, y t = sys.Cp *ᵥ x t + sys.Cv *ᵥ v t) (t : ℝ) :
    HasDerivAt (fun s ↦ sys.storageEnergy (x s) (v s))
      (u t ⬝ᵥ y t - v t ⬝ᵥ (sys.D *ᵥ v t)) t := by
  obtain ⟨hM, _, hK, hCv, hCp⟩ := satisfiesRealPassivityCondition_iff.mp hpass
  have hsum : (fun s ↦ sys.storageEnergy (x s) (v s)) =
      fun s ↦ (1 / 2 : ℝ) * (x s ⬝ᵥ (sys.K *ᵥ x s)) + (1 / 2 : ℝ) * (v s ⬝ᵥ (sys.M *ᵥ v s)) := by
    ext s; simp [storageEnergy_def, mul_add]
  rw [hsum]
  refine ((Matrix.hasDerivAt_half_dotProduct_mulVec hK.isHermitian (hx t)).add
    (Matrix.hasDerivAt_half_dotProduct_mulVec hM.isHermitian (hv t))).congr_deriv ?_
  have hKT : sys.Kᵀ = sys.K := by
    ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hK.isHermitian i) j
  have hsymK : x t ⬝ᵥ (sys.K *ᵥ v t) = v t ⬝ᵥ (sys.K *ᵥ x t) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKT, dotProduct_comm]
  have hMv : sys.M *ᵥ v' t = sys.B *ᵥ u t - sys.D *ᵥ v t - sys.K *ᵥ x t := by
    ext i; have hi := congrFun (hdyn t) i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
  have hBu : v t ⬝ᵥ (sys.B *ᵥ u t) = u t ⬝ᵥ y t := by
    rw [hy t, hCp, hCv, Matrix.zero_mulVec, zero_add, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [hsymK, hMv, dotProduct_sub, dotProduct_sub, hBu]; ring

/-- **Pointwise dissipation inequality**: `u ⬝ᵥ y - v ⬝ᵥ (D *ᵥ v) ≤ u ⬝ᵥ y`. -/
theorem deriv_storageEnergy_le_supply {n p : Type*} [Fintype n] [Fintype p]
    {sys : SecondOrderSystem n p p ℝ} (hpass : sys.SatisfiesRealPassivityCondition)
    (v : n → ℝ) (u y : p → ℝ) : u ⬝ᵥ y - v ⬝ᵥ (sys.D *ᵥ v) ≤ u ⬝ᵥ y := by
  have hD : 0 ≤ v ⬝ᵥ (sys.D *ᵥ v) := by
    have hDps := (satisfiesRealPassivityCondition_iff.mp hpass).2.1.posSemidef
    simpa using hDps.dotProduct_mulVec_nonneg v
  linarith

/-- **Integral time-domain passivity inequality**: for `t₀ ≤ T` and continuous input `u`,
`V(x T, v T) - V(x t₀, v t₀) ≤ ∫ t in t₀..T, u t ⬝ᵥ y t`. -/
theorem storageEnergy_sub_le_integral_supply {n p : Type*} [Fintype n] [Fintype p]
    {sys : SecondOrderSystem n p p ℝ} (hpass : sys.SatisfiesRealPassivityCondition)
    {x v v' : ℝ → n → ℝ} {u y : ℝ → p → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (v' t) t) (hu : Continuous u)
    (hdyn : ∀ t, sys.M *ᵥ v' t + sys.D *ᵥ v t + sys.K *ᵥ x t = sys.B *ᵥ u t)
    (hy : ∀ t, y t = sys.Cp *ᵥ x t + sys.Cv *ᵥ v t) {t₀ T : ℝ} (ht : t₀ ≤ T) :
    sys.storageEnergy (x T) (v T) - sys.storageEnergy (x t₀) (v t₀) ≤
      ∫ t in t₀..T, u t ⬝ᵥ y t := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun t ↦ (hv t).continuousAt
  have hy_cont : Continuous y := by
    rw [funext hy]
    exact ((LinearMap.toContinuousLinearMap sys.Cp.mulVecLin).continuous.comp hx_cont).add
      ((LinearMap.toContinuousLinearMap sys.Cv.mulVecLin).continuous.comp hv_cont)
  have hsup_cont : Continuous (fun t ↦ u t ⬝ᵥ y t) := hu.dotProduct hy_cont
  have hdiss_cont : Continuous (fun t ↦ v t ⬝ᵥ (sys.D *ᵥ v t)) :=
    hv_cont.dotProduct ((LinearMap.toContinuousLinearMap sys.D.mulVecLin).continuous.comp hv_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ sys.hasDerivAt_storageEnergy hpass hx hv hdyn hy t)
    ((hsup_cont.sub hdiss_cont).intervalIntegrable t₀ T)
  rw [← hftc]
  exact intervalIntegral.integral_mono_on ht
    ((hsup_cont.sub hdiss_cont).intervalIntegrable t₀ T) (hsup_cont.intervalIntegrable t₀ T)
    fun t _ ↦ sys.deriv_storageEnergy_le_supply hpass (v t) (u t) (y t)

private lemma transferFun_add_conjTranspose_factor {n p : Type*} [Fintype n] [DecidableEq n]
    {sys : SecondOrderSystem n p p ℂ} (hpass : sys.SatisfiesPassivityCondition)
    {s : ℂ} (hQ : IsUnit (Matrix.quadPencilEval sys.M sys.D sys.K s)) :
    let Q := Matrix.quadPencilEval sys.M sys.D sys.K s
    let W : Matrix n p ℂ := (Q⁻¹)ᴴ * sys.B
    sys.transferFun s + (sys.transferFun s)ᴴ =
      Wᴴ * (((2 * s.re * Complex.normSq s : ℝ) : ℂ) • sys.M +
        ((2 * Complex.normSq s : ℝ) : ℂ) • sys.D + ((2 * s.re : ℝ) : ℂ) • sys.K) * W := by
  intro Q W
  obtain ⟨hM, hD, hK, hCv, hCp⟩ := satisfiesPassivityCondition_iff.mp hpass
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hQHdet : IsUnit Qᴴ.det := by rw [Matrix.det_conjTranspose]; exact hQdet.star
  have hWH : Wᴴ = sys.Bᴴ * Q⁻¹ := by
    dsimp [W]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have htf : sys.transferFun s = s • (sys.Bᴴ * Q⁻¹ * sys.B) := by
    rw [transferFun_def, hCp, hCv, zero_add, Matrix.smul_mul, Matrix.smul_mul]
  have htfH : (sys.transferFun s)ᴴ = star s • (sys.Bᴴ * (Q⁻¹)ᴴ * sys.B) := by
    rw [htf, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hmid_inv : Q⁻¹ * (s • Qᴴ + star s • Q) * (Q⁻¹)ᴴ = s • Q⁻¹ + star s • (Q⁻¹)ᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc Q⁻¹ Qᴴ, Matrix.conjTranspose_nonsing_inv,
      Matrix.mul_nonsing_inv _ hQHdet, Matrix.mul_one, ← Matrix.conjTranspose_nonsing_inv,
      Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mul]
  have hQH : Qᴴ = (star s) ^ 2 • sys.M + star s • sys.D + sys.K := by
    dsimp only [Q]
    rw [Matrix.quadPencilEval_def, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hM.isHermitian, hD.isHermitian,
      hK.isHermitian, star_pow]
  have hcomb : s • Qᴴ + star s • Q =
      ((2 * s.re * Complex.normSq s : ℝ) : ℂ) • sys.M +
        ((2 * Complex.normSq s : ℝ) : ℂ) • sys.D + ((2 * s.re : ℝ) : ℂ) • sys.K := by
    have hQdef : Q = s ^ 2 • sys.M + s • sys.D + sys.K :=
      Matrix.quadPencilEval_def sys.M sys.D sys.K s
    rw [hQH, hQdef]
    have hc1 : s * (star s) ^ 2 + star s * s ^ 2 = ((2 * s.re * Complex.normSq s : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [sq, Complex.normSq_apply] <;> ring
    have hc2 : s * star s + star s * s = ((2 * Complex.normSq s : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
    have hc3 : s + star s = ((2 * s.re : ℝ) : ℂ) := by apply Complex.ext <;> simp; ring
    have hrear : s • ((star s) ^ 2 • sys.M + star s • sys.D + sys.K) +
        star s • (s ^ 2 • sys.M + s • sys.D + sys.K) =
        (s * (star s) ^ 2 + star s * s ^ 2) • sys.M +
          (s * star s + star s * s) • sys.D + (s + star s) • sys.K := by
      simp only [smul_add, add_smul, smul_smul]; abel
    rw [hrear, hc1, hc2, hc3]
  calc
    sys.transferFun s + (sys.transferFun s)ᴴ
        = s • (sys.Bᴴ * Q⁻¹ * sys.B) + star s • (sys.Bᴴ * (Q⁻¹)ᴴ * sys.B) := by rw [htfH]; congr 1
    _ = sys.Bᴴ * (s • Q⁻¹ + star s • (Q⁻¹)ᴴ) * sys.B := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul]
    _ = Wᴴ * (s • Qᴴ + star s • Q) * W := by
          rw [← hmid_inv, hWH]; dsimp [W]; simp only [Matrix.mul_assoc]
    _ = Wᴴ * (((2 * s.re * Complex.normSq s : ℝ) : ℂ) • sys.M +
          ((2 * Complex.normSq s : ℝ) : ℂ) • sys.D + ((2 * s.re : ℝ) : ℂ) • sys.K) * W := by
          rw [hcomb]

private lemma posSemidef_pencil_MD_part {n : Type*} {M D : Matrix n n ℂ}
    (hM : M.PosDef) (hD : D.PosDef) {s : ℂ} (hs : 0 ≤ s.re) :
    (((2 * s.re * Complex.normSq s : ℝ) : ℂ) • M +
      ((2 * Complex.normSq s : ℝ) : ℂ) • D).PosSemidef :=
  (Matrix.PosSemidef.smul hM.posSemidef
    (Complex.zero_le_real.mpr (mul_nonneg (by linarith) (Complex.normSq_nonneg s)))).add
  (Matrix.PosSemidef.smul hD.posSemidef
    (Complex.zero_le_real.mpr (mul_nonneg zero_le_two (Complex.normSq_nonneg s))))

/-- **Frequency-domain positive-realness**: under `SatisfiesPassivityCondition`, every `s : ℂ` with
`0 ≤ s.re` satisfies `s ∉ sys.poleSet` and `(sys.transferFun s + (sys.transferFun s)ᴴ).PosSemidef`.
-/
theorem SatisfiesPassivityCondition.posSemidef_transferFun_add_conjTranspose {n p : Type*}
    [Fintype n] [DecidableEq n] [Finite p]
    {sys : SecondOrderSystem n p p ℂ} (hpass : sys.SatisfiesPassivityCondition)
    {s : ℂ} (hs : 0 ≤ s.re) :
    s ∉ sys.poleSet ∧ (sys.transferFun s + (sys.transferFun s)ᴴ).PosSemidef := by
  have := Fintype.ofFinite p
  have hnot : s ∉ sys.poleSet := fun hmem ↦
    (isAsymptoticallyStable_iff.mp hpass.isAsymptoticallyStable s hmem).not_ge hs
  obtain ⟨hM, hD, hK, _, _⟩ := satisfiesPassivityCondition_iff.mp hpass
  refine ⟨hnot, ?_⟩
  rw [transferFun_add_conjTranspose_factor hpass (notMem_poleSet_iff_isUnit.mp hnot)]
  have h3 : (((2 * s.re : ℝ) : ℂ) • sys.K).PosSemidef :=
    Matrix.PosSemidef.smul hK.posSemidef (Complex.zero_le_real.mpr (by linarith))
  exact ((posSemidef_pencil_MD_part hM hD hs).add h3).conjTranspose_mul_mul_same _

/-- **Strict positive-realness on the open right half-plane**: if `0 < s.re` and
`Function.Injective sys.B.mulVec`, then `(sys.transferFun s + (sys.transferFun s)ᴴ).PosDef`. -/
theorem SatisfiesPassivityCondition.posDef_transferFun_add_conjTranspose {n p : Type*}
    [Fintype n] [DecidableEq n] [Fintype p]
    {sys : SecondOrderSystem n p p ℂ} (hpass : sys.SatisfiesPassivityCondition)
    (hB : Function.Injective sys.B.mulVec) {s : ℂ} (hs : 0 < s.re) :
    (sys.transferFun s + (sys.transferFun s)ᴴ).PosDef := by
  have hQ : IsUnit (Matrix.quadPencilEval sys.M sys.D sys.K s) :=
    notMem_poleSet_iff_isUnit.mp fun hmem ↦
      (isAsymptoticallyStable_iff.mp hpass.isAsymptoticallyStable s hmem).not_gt hs
  obtain ⟨hM, hD, hK, _, _⟩ := satisfiesPassivityCondition_iff.mp hpass
  rw [transferFun_add_conjTranspose_factor hpass hQ]
  have h3 : (((2 * s.re : ℝ) : ℂ) • sys.K).PosDef :=
    Matrix.PosDef.smul hK (Complex.zero_lt_real.mpr (by linarith))
  have hWinj :
      Function.Injective (((Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹)ᴴ * sys.B).mulVec :=
    fun _ _ huv ↦ hB (Matrix.mulVec_injective_of_isUnit
      (Matrix.isUnit_nonsing_inv_iff.mpr hQ).star
      (by rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]))
  exact (Matrix.PosDef.posSemidef_add (posSemidef_pencil_MD_part hM hD hs.le)
    h3).conjTranspose_mul_mul_same hWinj

/-- Real positive-realness corollary on `0 ≤ s.re`. -/
theorem SatisfiesRealPassivityCondition.posSemidef_transferFun_toComplex {n p : Type*}
    [Fintype n] [DecidableEq n] [Finite p]
    {sys : SecondOrderSystem n p p ℝ} (hpass : sys.SatisfiesRealPassivityCondition)
    {s : ℂ} (hs : 0 ≤ s.re) :
    s ∉ sys.toComplex.poleSet ∧
      (sys.toComplex.transferFun s + (sys.toComplex.transferFun s)ᴴ).PosSemidef :=
  (satisfiesPassivityCondition_toComplex_iff.mpr hpass).posSemidef_transferFun_add_conjTranspose hs

end PassivityTheory

/-! ### 5. Passivity Preservation (`\label{pro:pass}`) and Galerkin Reduction (Proposition 7) -/

section Proposition6And7

private lemma passcond1_K_eq {n p ν 𝕜 : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν] [CommRing 𝕜] [StarRing 𝕜]
    {sys : SecondOrderSystem n p p 𝕜} (hCv : sys.Cv = sys.Bᴴ)
    {S : Matrix ν ν 𝕜} {L : Matrix p ν 𝕜} {PiMat : Matrix n ν 𝕜}
    (hSylv : sys.IsRightSecondOrderSylvester S L PiMat)
    {F₂ F₁ : Matrix ν ν 𝕜} {G : Matrix ν p 𝕜} {H₁ : Matrix p ν 𝕜}
    (hH₁ : H₁ = sys.Cv * PiMat) (hG : G = H₁ᴴ) :
    G * L - F₂ * S ^ 2 - F₁ * S =
      (PiMatᴴ * sys.M * PiMat - F₂) * S ^ 2 +
        (PiMatᴴ * sys.D * PiMat - F₁) * S + PiMatᴴ * sys.K * PiMat := by
  rw [isRightSecondOrderSylvester_iff] at hSylv
  have hG_eq : G = PiMatᴴ * sys.B := by
    rw [hG, hH₁, hCv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hG_eq, Matrix.mul_assoc, ← hSylv]
  simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]; abel

private lemma passcond2_K_eq {n p ν 𝕜 : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν] [CommRing 𝕜] [StarRing 𝕜]
    {sys : SecondOrderSystem n p p 𝕜} (hCv : sys.Cv = sys.Bᴴ) (hCp : sys.Cp = 0)
    {Q : Matrix ν ν 𝕜} {R : Matrix ν p 𝕜} {UpsMat : Matrix ν n 𝕜}
    (hSylv : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    {F₂ F₁ : Matrix ν ν 𝕜} {H₀ H₁ : Matrix p ν 𝕜}
    (hH₀ : H₀ = 0) (hH₁ : H₁ = sys.Bᴴ * UpsMatᴴ) :
    R * H₀ + Q * R * H₁ - Q ^ 2 * F₂ - Q * F₁ =
      Q ^ 2 * (UpsMat * sys.M * UpsMatᴴ - F₂) +
        Q * (UpsMat * sys.D * UpsMatᴴ - F₁) + UpsMat * sys.K * UpsMatᴴ := by
  rw [isLeftSecondOrderSylvester_iff] at hSylv
  have hRHS : R * H₀ + Q * R * H₁ = (R * sys.Cp + Q * R * sys.Cv) * UpsMatᴴ := by
    rw [hH₀, hH₁, hCp, hCv, Matrix.mul_zero, zero_add, Matrix.mul_zero, zero_add]
    simp only [Matrix.mul_assoc]
  rw [hRHS, ← hSylv]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

/-- **Proposition 6 Part 1 (`\label{pro:pass}`, `\eqref{eq:passcond1}`)**: passivity preservation
for `Σ̂_G` over `ℂ`. -/
theorem satisfiesPassivityCondition_reducedFamilyG {n p ν : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p p ℂ} (hpass : sys.SatisfiesPassivityCondition)
    {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ}
    (hSylv : sys.IsRightSecondOrderSylvester S L PiMat)
    {F₂ F₁ : Matrix ν ν ℂ} {G : Matrix ν p ℂ} {H₁ : Matrix p ν ℂ}
    (hH₁ : H₁ = sys.Cv * PiMat) (hG : G = H₁ᴴ) (hF₂ : F₂.PosDef) (hF₁ : F₁.PosDef)
    (hcond : ((PiMatᴴ * sys.M * PiMat - F₂) * S ^ 2 +
      (PiMatᴴ * sys.D * PiMat - F₁) * S + PiMatᴴ * sys.K * PiMat).PosDef) :
    (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).SatisfiesPassivityCondition ∧
      (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).IsAsymptoticallyStable := by
  obtain ⟨_, _, _, hCv, hCp⟩ := satisfiesPassivityCondition_iff.mp hpass
  have hK_pos : (G * L - F₂ * S ^ 2 - F₁ * S).PosDef := by rwa [passcond1_K_eq hCv hSylv hH₁ hG]
  have hred : (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).SatisfiesPassivityCondition := by
    rw [satisfiesPassivityCondition_iff]
    exact ⟨by simpa using hF₂, by simpa using hF₁, by simpa using hK_pos,
      by simp [hG], by simp [hCp, hH₁]⟩
  exact ⟨hred, hred.isAsymptoticallyStable⟩

/-- **Proposition 6 Part 2 (`\label{pro:pass}`, `\eqref{eq:passcond2}`)**: passivity preservation
for `Σ̂_H` over `ℂ`. -/
theorem satisfiesPassivityCondition_reducedFamilyH {n p ν : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p p ℂ} (hpass : sys.SatisfiesPassivityCondition)
    {Q : Matrix ν ν ℂ} {R : Matrix ν p ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylv : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    {F₂ F₁ : Matrix ν ν ℂ} {H₀ H₁ : Matrix p ν ℂ}
    (hH₀ : H₀ = 0) (hH₁ : H₁ = sys.Bᴴ * UpsMatᴴ) (hF₂ : F₂.PosDef) (hF₁ : F₁.PosDef)
    (hcond : (Q ^ 2 * (UpsMat * sys.M * UpsMatᴴ - F₂) +
      Q * (UpsMat * sys.D * UpsMatᴴ - F₁) + UpsMat * sys.K * UpsMatᴴ).PosDef) :
    (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).SatisfiesPassivityCondition ∧
      (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).IsAsymptoticallyStable := by
  obtain ⟨_, _, _, hCv, hCp⟩ := satisfiesPassivityCondition_iff.mp hpass
  have hK_pos : (R * H₀ + Q * R * H₁ - Q ^ 2 * F₂ - Q * F₁).PosDef := by
    rwa [passcond2_K_eq hCv hCp hSylv hH₀ hH₁]
  have hred : (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).SatisfiesPassivityCondition := by
    rw [satisfiesPassivityCondition_iff]
    exact ⟨by simpa using hF₂, by simpa using hF₁, by simpa using hK_pos,
      by simp [hH₁, Matrix.conjTranspose_mul], by simp [hH₀]⟩
  exact ⟨hred, hred.isAsymptoticallyStable⟩

/-- Real passivity preservation for `Σ̂_G` (`\label{pro:pass}`, `\eqref{eq:passcond1}`). -/
theorem satisfiesRealPassivityCondition_reducedFamilyG {n p ν : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p p ℝ} (hpass : sys.SatisfiesRealPassivityCondition)
    {S : Matrix ν ν ℝ} {L : Matrix p ν ℝ} {PiMat : Matrix n ν ℝ}
    (hSylv : sys.IsRightSecondOrderSylvester S L PiMat)
    {F₂ F₁ : Matrix ν ν ℝ} {G : Matrix ν p ℝ} {H₁ : Matrix p ν ℝ}
    (hH₁ : H₁ = sys.Cv * PiMat) (hG : G = H₁ᵀ) (hF₂ : F₂.PosDef) (hF₁ : F₁.PosDef)
    (hcond : ((PiMatᵀ * sys.M * PiMat - F₂) * S ^ 2 +
      (PiMatᵀ * sys.D * PiMat - F₁) * S + PiMatᵀ * sys.K * PiMat).PosDef) :
    (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).SatisfiesRealPassivityCondition := by
  obtain ⟨_, _, _, hCv, hCp⟩ := satisfiesRealPassivityCondition_iff.mp hpass
  have hK_pos : (G * L - F₂ * S ^ 2 - F₁ * S).PosDef := by
    rw [passcond1_K_eq (by simpa using hCv) hSylv hH₁ (by simpa using hG)]; simpa using hcond
  rw [satisfiesRealPassivityCondition_iff]
  exact ⟨by simpa using hF₂, by simpa using hF₁, by simpa using hK_pos,
    by simp [hG], by simp [hCp, hH₁]⟩

/-- Real passivity preservation for `Σ̂_H` (`\label{pro:pass}`, `\eqref{eq:passcond2}`). -/
theorem satisfiesRealPassivityCondition_reducedFamilyH {n p ν : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p p ℝ} (hpass : sys.SatisfiesRealPassivityCondition)
    {Q : Matrix ν ν ℝ} {R : Matrix ν p ℝ} {UpsMat : Matrix ν n ℝ}
    (hSylv : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    {F₂ F₁ : Matrix ν ν ℝ} {H₀ H₁ : Matrix p ν ℝ}
    (hH₀ : H₀ = 0) (hH₁ : H₁ = sys.Bᵀ * UpsMatᵀ) (hF₂ : F₂.PosDef) (hF₁ : F₁.PosDef)
    (hcond : (Q ^ 2 * (UpsMat * sys.M * UpsMatᵀ - F₂) +
      Q * (UpsMat * sys.D * UpsMatᵀ - F₁) + UpsMat * sys.K * UpsMatᵀ).PosDef) :
    (sys.reducedFamilyH Q R UpsMat F₂ F₁ H₀ H₁).SatisfiesRealPassivityCondition := by
  obtain ⟨_, _, _, hCv, hCp⟩ := satisfiesRealPassivityCondition_iff.mp hpass
  have hK_pos : (R * H₀ + Q * R * H₁ - Q ^ 2 * F₂ - Q * F₁).PosDef := by
    rw [passcond2_K_eq (by simpa using hCv) hCp hSylv hH₀ (by simpa using hH₁)]; simpa using hcond
  rw [satisfiesRealPassivityCondition_iff]
  exact ⟨by simpa using hF₂, by simpa using hF₁, by simpa using hK_pos,
    by simp [hH₁, Matrix.transpose_mul], by simp [hH₀]⟩

/-- **Unconditional Galerkin identity for `Σ̂_G` (Proposition 7 algebraic core)**. -/
theorem reducedFamilyG_galerkin_K_and_Cp {n p ν 𝕜 : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν] [CommRing 𝕜] [StarRing 𝕜]
    (sys : SecondOrderSystem n p p 𝕜) (hCv : sys.Cv = sys.Bᴴ) (hCp : sys.Cp = 0)
    {S : Matrix ν ν 𝕜} {L : Matrix p ν 𝕜} {PiMat : Matrix n ν 𝕜}
    (hSylv : sys.IsRightSecondOrderSylvester S L PiMat) :
    let red := sys.reducedFamilyG S L PiMat
      (PiMatᴴ * sys.M * PiMat) (PiMatᴴ * sys.D * PiMat) (PiMatᴴ * sys.B) (sys.Bᴴ * PiMat)
    red.K = PiMatᴴ * sys.K * PiMat ∧ red.Cv = red.Bᴴ ∧ red.Cp = 0 := by
  intro red
  refine ⟨?_, by simp [red, Matrix.conjTranspose_mul], by simp [red, hCp, hCv]⟩
  dsimp [red]
  rw [reducedFamilyG_K, passcond1_K_eq hCv hSylv (H₁ := sys.Bᴴ * PiMat) (by rw [hCv])
    (by simp [Matrix.conjTranspose_mul])]
  simp

/-- **Unconditional Galerkin identity for `Σ̂_H` (Proposition 7 algebraic core)**. -/
theorem reducedFamilyH_galerkin_K_and_Cp {n p ν 𝕜 : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν] [CommRing 𝕜] [StarRing 𝕜]
    (sys : SecondOrderSystem n p p 𝕜) (hCv : sys.Cv = sys.Bᴴ) (hCp : sys.Cp = 0)
    {Q : Matrix ν ν 𝕜} {R : Matrix ν p 𝕜} {UpsMat : Matrix ν n 𝕜}
    (hSylv : sys.IsLeftSecondOrderSylvester Q R UpsMat) :
    let red := sys.reducedFamilyH Q R UpsMat
      (UpsMat * sys.M * UpsMatᴴ) (UpsMat * sys.D * UpsMatᴴ) 0 (sys.Bᴴ * UpsMatᴴ)
    red.K = UpsMat * sys.K * UpsMatᴴ ∧ red.Cv = red.Bᴴ ∧ red.Cp = 0 := by
  intro red
  refine ⟨?_, by simp [red, Matrix.conjTranspose_mul], by simp [red]⟩
  dsimp [red]; rw [reducedFamilyH_K, passcond2_K_eq hCv hCp hSylv rfl rfl]; simp

/-- **Sharp full-rank repair of Proposition 7 for `Σ̂_G`**: under `Function.Injective PiMat.mulVec`,
the Galerkin reduced model has positive-definite `(M, D, K)`, is passive, and is asymptotically
stable. -/
theorem isAsymptoticallyStable_and_passive_galerkinG {n p ν : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p p ℂ} (hpass : sys.SatisfiesPassivityCondition)
    {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ}
    (hSylv : sys.IsRightSecondOrderSylvester S L PiMat)
    (hinj : Function.Injective PiMat.mulVec) :
    let red := sys.reducedFamilyG S L PiMat
      (PiMatᴴ * sys.M * PiMat) (PiMatᴴ * sys.D * PiMat) (PiMatᴴ * sys.B) (sys.Bᴴ * PiMat)
    red.M.PosDef ∧ red.D.PosDef ∧ red.K.PosDef ∧
      red.SatisfiesPassivityCondition ∧ red.IsAsymptoticallyStable := by
  intro red
  obtain ⟨hM, hD, hK, hCv, _⟩ := satisfiesPassivityCondition_iff.mp hpass
  have hF₂ := hM.conjTranspose_mul_mul_same hinj
  have hF₁ := hD.conjTranspose_mul_mul_same hinj
  have hF₀ := hK.conjTranspose_mul_mul_same hinj
  obtain ⟨hred_pass, hred_stab⟩ :=
    sys.satisfiesPassivityCondition_reducedFamilyG hpass hSylv
      (H₁ := sys.Bᴴ * PiMat) (G := PiMatᴴ * sys.B)
      (by rw [hCv]) (by simp [Matrix.conjTranspose_mul]) hF₂ hF₁ (by simpa using hF₀)
  obtain ⟨hm, hd, hk, _, _⟩ := satisfiesPassivityCondition_iff.mp hred_pass
  exact ⟨hm, hd, hk, hred_pass, hred_stab⟩

private lemma vecMul_injective_of_conjTranspose_mulVec_injective {n ν 𝕜 : Type*}
    [Fintype ν] [CommRing 𝕜] [StarRing 𝕜] {UpsMat : Matrix ν n 𝕜}
    (hinj : Function.Injective UpsMatᴴ.mulVec) : Function.Injective UpsMat.vecMul := by
  intro u v huv
  have hstar : UpsMatᴴ *ᵥ star u = UpsMatᴴ *ᵥ star v := by
    have h1 := congrArg star huv
    rwa [Matrix.star_vecMul, Matrix.star_vecMul] at h1
  exact star_injective (hinj hstar)

/-- **Sharp full-rank repair of Proposition 7 for `Σ̂_H`**: under
`Function.Injective UpsMatᴴ.mulVec`, the Galerkin reduced model has positive-definite `(M, D, K)`,
satisfies `SatisfiesPassivityCondition`, and is asymptotically stable. -/
theorem isAsymptoticallyStable_and_passive_galerkinH {n p ν : Type*}
    [Fintype n] [Fintype p] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p p ℂ} (hpass : sys.SatisfiesPassivityCondition)
    {Q : Matrix ν ν ℂ} {R : Matrix ν p ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylv : sys.IsLeftSecondOrderSylvester Q R UpsMat)
    (hinj : Function.Injective UpsMatᴴ.mulVec) :
    let red := sys.reducedFamilyH Q R UpsMat
      (UpsMat * sys.M * UpsMatᴴ) (UpsMat * sys.D * UpsMatᴴ) 0 (sys.Bᴴ * UpsMatᴴ)
    red.M.PosDef ∧ red.D.PosDef ∧ red.K.PosDef ∧
      red.SatisfiesPassivityCondition ∧ red.IsAsymptoticallyStable := by
  intro red
  obtain ⟨hM, hD, hK, _, _⟩ := satisfiesPassivityCondition_iff.mp hpass
  have hvec := vecMul_injective_of_conjTranspose_mulVec_injective hinj
  have hF₂ := hM.mul_mul_conjTranspose_same hvec
  have hF₁ := hD.mul_mul_conjTranspose_same hvec
  have hF₀ := hK.mul_mul_conjTranspose_same hvec
  obtain ⟨hred_pass, hred_stab⟩ :=
    sys.satisfiesPassivityCondition_reducedFamilyH hpass hSylv rfl rfl hF₂ hF₁ (by simpa using hF₀)
  obtain ⟨hm, hd, hk, _, _⟩ := satisfiesPassivityCondition_iff.mp hred_pass
  exact ⟨hm, hd, hk, hred_pass, hred_stab⟩

end Proposition6And7

end SecondOrderSystem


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


/-- **Genuine-carrier rank-drop counterexample to Proposition 7 (`Σ̂_G`)**: on `Fin 2`,
`M = D = K = 1`, full-column-rank `B = [[1], [0]] ≠ 0`, `C_v = Bᴴ`, `C_p = 0`, `S = diag(-2, -3)`,
`L = [[1, 1]]` yields rank-`1` `PiMat = [[1/3, 1/7], [0, 0]]`, so `0` and `1` lie in `poleSet`,
refuting both `SatisfiesPassivityCondition` and `IsAsymptoticallyStable`. -/
theorem erratum_prop7_rank_drop_counterexample :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ)
      (S : Matrix (Fin 2) (Fin 2) ℂ) (L : Matrix (Fin 1) (Fin 2) ℂ)
      (PiMat : Matrix (Fin 2) (Fin 2) ℂ),
      let red := sys.reducedFamilyG S L PiMat
        (PiMatᴴ * sys.M * PiMat) (PiMatᴴ * sys.D * PiMat) (PiMatᴴ * sys.B) (sys.Bᴴ * PiMat)
      sys.IsAsymptoticallyStable ∧ sys.SatisfiesPassivityCondition ∧
      sys.B ≠ 0 ∧ Function.Injective sys.B.mulVec ∧
      Matrix.IsObservable S L ∧ Disjoint (matrixSpectrum S) sys.poleSet ∧
      sys.IsRightSecondOrderSylvester S L PiMat ∧ (0 : ℂ) ∈ red.poleSet ∧ (1 : ℂ) ∈ red.poleSet ∧
      ¬ red.SatisfiesPassivityCondition ∧ ¬ red.IsAsymptoticallyStable := by
  let sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := 1, K := 1, B := Matrix.of ![![1], ![0]], Cp := 0, Cv := Matrix.of ![![1, 0]] }
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(-2 : ℂ), (-3 : ℂ)]
  let L : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1]]
  let PiMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 / 3 : ℂ), (1 / 7 : ℂ)], ![0, 0]]
  have hCv : sys.Cv = sys.Bᴴ := by ext i j; rw [Fin.eq_zero i]; fin_cases j <;> simp [sys]
  have hpass := SecondOrderSystem.satisfiesPassivityCondition_iff.mpr ⟨.one, .one, .one, hCv, rfl⟩
  have hSylv : sys.IsRightSecondOrderSylvester S L PiMat := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [sys, S, L, PiMat, sq, Matrix.vecMul, dotProduct] <;> norm_num
  have hpole : ∀ s : ℂ, s ∈ (sys.reducedFamilyG S L PiMat (PiMatᴴ * sys.M * PiMat)
      (PiMatᴴ * sys.D * PiMat) (PiMatᴴ * sys.B) (sys.Bᴴ * PiMat)).poleSet := fun s ↦ by
    obtain ⟨hK_red, _, _⟩ := sys.reducedFamilyG_galerkin_K_and_Cp hCv rfl hSylv
    rw [SecondOrderSystem.mem_poleSet_iff, SecondOrderSystem.reducedFamilyG_M,
      SecondOrderSystem.reducedFamilyG_D, hK_red]
    have hQ : Matrix.quadPencilEval (PiMatᴴ * sys.M * PiMat) (PiMatᴴ * sys.D * PiMat)
        (PiMatᴴ * sys.K * PiMat) s = (s ^ 2 + s + 1) • (PiMatᴴ * PiMat) := by
      rw [Matrix.quadPencilEval_def]; dsimp [sys]; simp only [Matrix.mul_one, add_smul, one_smul]
    rw [hQ, Matrix.det_smul, Matrix.det_mul, Matrix.det_fin_two]; simp [PiMat]
  refine ⟨sys, S, L, PiMat, hpass.isAsymptoticallyStable, hpass,
    fun h ↦ by simpa [sys] using congrFun (congrFun h 0) 0,
    fun u v h ↦ by ext j; fin_cases j; simpa [sys, Matrix.mulVec, dotProduct] using congrFun h 0,
    isObservable_diagonal_fin2 (by norm_num) (by norm_num) (by norm_num), ?_, hSylv, hpole 0,
    hpole 1, fun h ↦ (SecondOrderSystem.isAsymptoticallyStable_iff.mp h.isAsymptoticallyStable 0
      (hpole 0)).false, fun h ↦ (SecondOrderSystem.isAsymptoticallyStable_iff.mp h 0
      (hpole 0)).false⟩
  rw [matrixSpectrum_diagonal, Set.disjoint_left]; rintro z ⟨i, rfl⟩; fin_cases i
  · simpa [sys] using not_real_mem_unit_pencil_poleSet sys.B sys.Cp sys.Cv (-2)
  · simpa [sys] using not_real_mem_unit_pencil_poleSet sys.B sys.Cp sys.Cv (-3)

/-- **Genuine-carrier rank-drop counterexample to Proposition 7 (`Σ̂_H`)**: for the same stable
passive system (`B = [[1], [0]] ≠ 0`, injective), controllable `Q = diag(-2, -3)`, `R = [[1], [1]]`
yields rank-`1` `UpsMat = [[-2/3, 0], [-3/7, 0]]`, so `0` and `1` lie in `poleSet`, refuting both
`SatisfiesPassivityCondition` and `IsAsymptoticallyStable`. -/
theorem erratum_prop7_part2_rank_drop_counterexample :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ)
      (Q : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 2) (Fin 1) ℂ)
      (UpsMat : Matrix (Fin 2) (Fin 2) ℂ),
      let red := sys.reducedFamilyH Q R UpsMat
        (UpsMat * sys.M * UpsMatᴴ) (UpsMat * sys.D * UpsMatᴴ) 0 (sys.Bᴴ * UpsMatᴴ)
      sys.IsAsymptoticallyStable ∧ sys.SatisfiesPassivityCondition ∧
      sys.B ≠ 0 ∧ Function.Injective sys.B.mulVec ∧
      Matrix.IsControllable Q R ∧ Disjoint (matrixSpectrum Q) sys.poleSet ∧
      sys.IsLeftSecondOrderSylvester Q R UpsMat ∧ (0 : ℂ) ∈ red.poleSet ∧ (1 : ℂ) ∈ red.poleSet ∧
      ¬ red.SatisfiesPassivityCondition ∧ ¬ red.IsAsymptoticallyStable := by
  let sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := 1, K := 1, B := Matrix.of ![![1], ![0]], Cp := 0, Cv := Matrix.of ![![1, 0]] }
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(-2 : ℂ), (-3 : ℂ)]
  let R : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![1]]
  let UpsMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(-2 / 3 : ℂ), 0], ![(-3 / 7 : ℂ), 0]]
  have hCv : sys.Cv = sys.Bᴴ := by ext i j; rw [Fin.eq_zero i]; fin_cases j <;> simp [sys]
  have hpass := SecondOrderSystem.satisfiesPassivityCondition_iff.mpr ⟨.one, .one, .one, hCv, rfl⟩
  have hSylv : sys.IsLeftSecondOrderSylvester Q R UpsMat := by
    rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [sys, Q, R, UpsMat, sq, Matrix.mul_apply] <;> norm_num
  have hpole : ∀ s : ℂ, s ∈ (sys.reducedFamilyH Q R UpsMat (UpsMat * sys.M * UpsMatᴴ)
      (UpsMat * sys.D * UpsMatᴴ) 0 (sys.Bᴴ * UpsMatᴴ)).poleSet := fun s ↦ by
    obtain ⟨hK_red, _, _⟩ := sys.reducedFamilyH_galerkin_K_and_Cp hCv rfl hSylv
    rw [SecondOrderSystem.mem_poleSet_iff, SecondOrderSystem.reducedFamilyH_M,
      SecondOrderSystem.reducedFamilyH_D, hK_red]
    have hQ : Matrix.quadPencilEval (UpsMat * sys.M * UpsMatᴴ) (UpsMat * sys.D * UpsMatᴴ)
        (UpsMat * sys.K * UpsMatᴴ) s = (s ^ 2 + s + 1) • (UpsMat * UpsMatᴴ) := by
      rw [Matrix.quadPencilEval_def]; dsimp [sys]; simp only [Matrix.mul_one, add_smul, one_smul]
    rw [hQ, Matrix.det_smul, Matrix.det_mul, Matrix.det_fin_two]; simp [UpsMat]
  refine ⟨sys, Q, R, UpsMat, hpass.isAsymptoticallyStable, hpass,
    fun h ↦ by simpa [sys] using congrFun (congrFun h 0) 0,
    fun u v h ↦ by ext j; fin_cases j; simpa [sys, Matrix.mulVec, dotProduct] using congrFun h 0,
    ?_, ?_, hSylv, hpole 0, hpole 1,
    fun h ↦ (SecondOrderSystem.isAsymptoticallyStable_iff.mp h.isAsymptoticallyStable 0
      (hpole 0)).false,
    fun h ↦ (SecondOrderSystem.isAsymptoticallyStable_iff.mp h 0 (hpole 0)).false⟩
  · rw [Matrix.isControllable_iff_isObservable_transpose_field]
    have hRT : Rᵀ = Matrix.of ![![(1 : ℂ), 1]] := by
      ext i j; rw [Fin.eq_zero i]; fin_cases j <;> simp [R]
    rw [show Qᵀ = Q by simp [Q], hRT]
    exact isObservable_diagonal_fin2 (by norm_num) (by norm_num) (by norm_num)
  · rw [matrixSpectrum_diagonal, Set.disjoint_left]; rintro z ⟨i, rfl⟩; fin_cases i
    · simpa [sys] using not_real_mem_unit_pencil_poleSet sys.B sys.Cp sys.Cv (-2)
    · simpa [sys] using not_real_mem_unit_pencil_poleSet sys.B sys.Cp sys.Cv (-3)

/-- Non-vacuity `Fin 2` witness for Proposition 6 (`satisfiesPassivityCondition_reducedFamilyG`). -/
theorem exists_prop6_fin2_witness :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 2) (Fin 2) ℂ)
      (S L PiMat F₂ F₁ G H₁ : Matrix (Fin 2) (Fin 2) ℂ),
      sys.SatisfiesPassivityCondition ∧ sys.IsRightSecondOrderSylvester S L PiMat ∧
      H₁ = sys.Cv * PiMat ∧ G = H₁ᴴ ∧ F₂.PosDef ∧ F₁.PosDef ∧ F₁ ≠ PiMatᴴ * sys.D * PiMat ∧
      (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).SatisfiesPassivityCondition ∧
      (sys.reducedFamilyG S L PiMat F₂ F₁ G H₁).IsAsymptoticallyStable := by
  let sys : SecondOrderSystem (Fin 2) (Fin 2) (Fin 2) ℂ := ⟨1, 1, 1, 1, 0, 1⟩
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(-1 : ℂ), (-2 : ℂ)]
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 3]
  have hp : sys.SatisfiesPassivityCondition :=
    SecondOrderSystem.satisfiesPassivityCondition_iff.mpr ⟨.one, .one, .one, by simp [sys], rfl⟩
  have hS : sys.IsRightSecondOrderSylvester S L 1 := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sys, S, L, sq] ; norm_num
  have hF₁ : ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr zero_lt_two)
  have hcond : (((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * sys.M * 1 - 1) * S ^ 2 +
      ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * sys.D * 1 - (2 : ℂ) • 1) * S +
        (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * sys.K * 1).PosDef := by
    have heq : ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * sys.M * 1 - 1) * S ^ 2 +
        ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * sys.D * 1 - (2 : ℂ) • 1) * S +
        (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * sys.K * 1 = Matrix.diagonal ![(2 : ℂ), 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sys, S, sq] ; norm_num
    rw [heq, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  obtain ⟨hrp, hrs⟩ := sys.satisfiesPassivityCondition_reducedFamilyG hp hS (G := 1) (H₁ := 1)
    (by simp [sys]) (by simp) .one hF₁ hcond
  exact ⟨sys, S, L, 1, 1, (2 : ℂ) • 1, 1, 1, hp, hS, by simp [sys], by simp, .one, hF₁,
    fun h ↦ by simpa [sys] using congrFun (congrFun h 0) 0, hrp, hrs⟩

/-- Non-vacuity `Fin 2` witness for Proposition 7 (`isAsymptoticallyStable_and_passive_galerkinG`).
-/
theorem exists_prop7_galerkin_fin2_witness :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 2) (Fin 2) ℂ) (S L PiMat : Matrix (Fin 2) (Fin 2) ℂ),
      sys.SatisfiesPassivityCondition ∧ sys.IsRightSecondOrderSylvester S L PiMat ∧
      Function.Injective PiMat.mulVec ∧
      let red := sys.reducedFamilyG S L PiMat (PiMatᴴ * sys.M * PiMat) (PiMatᴴ * sys.D * PiMat)
        (PiMatᴴ * sys.B) (sys.Bᴴ * PiMat)
      red.SatisfiesPassivityCondition ∧ red.IsAsymptoticallyStable := by
  let sys : SecondOrderSystem (Fin 2) (Fin 2) (Fin 2) ℂ := ⟨1, 1, 1, 1, 0, 1⟩
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(-1 : ℂ), (-2 : ℂ)]
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 3]
  have hp : sys.SatisfiesPassivityCondition :=
    SecondOrderSystem.satisfiesPassivityCondition_iff.mpr ⟨.one, .one, .one, by simp [sys], rfl⟩
  have hS : sys.IsRightSecondOrderSylvester S L 1 := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sys, S, L, sq] ; norm_num
  have hi : Function.Injective (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec :=
    fun u v h ↦ by simpa using h
  obtain ⟨_, _, _, hrp, hrs⟩ := sys.isAsymptoticallyStable_and_passive_galerkinG hp hS hi
  exact ⟨sys, S, L, 1, hp, hS, hi, hrp, hrs⟩

end Papers.arxiv_2305_01254
