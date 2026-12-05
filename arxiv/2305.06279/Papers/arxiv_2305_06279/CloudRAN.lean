module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Shi, Shuhao Xia, Yong Zhou, Yijie
   Mao, Chunxiao Jiang, Meixia Tao, "Vertical Federated Learning over Cloud-RAN: Convergence
   Analysis and System Optimization", arXiv:2305.06279 (v1), https://arxiv.org/abs/2305.06279.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2305_06279.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Analysis.Matrix.Fischer
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Over-the-Air Computation Cloud-RAN Communication Model

Formalizes Section II.B of Yuanming Shi, Shuhao Xia, Yong Zhou, Yijie Mao, Chunxiao Jiang, and
Meixia Tao, *Vertical Federated Learning over Cloud-RAN: Convergence Analysis and System
Optimization*, `arXiv:2305.06279v1` (`cran4vfl.tex:341–538`),
under standard Lean axioms. Covers RRH stacking, uplink and downlink AirComp models, exact
Gaussian noise laws and transmit powers, true Fischer capacity inequalities, and counterexamples
to `\eqref{eq: uplink capacity constraint}` and `\eqref{eq: downlink capacity constraint}`.
-/

public section

namespace Papers.arxiv_2305_06279

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder NNReal

/-! ### RRH Stacking, Euclidean Norms, and Shared Matrix/Gaussian Helpers -/

section Stacking

variable {M N : ℕ}

/-- Concatenates per-RRH vectors `v n : Fin M → R` into a stacked vector on `Fin M × Fin N`. -/
def stackVec {R : Type*} (v : Fin N → Fin M → R) : Fin M × Fin N → R := fun p ↦ v p.2 p.1
theorem stackVec_def {R : Type*} (v : Fin N → Fin M → R) :
    stackVec v = fun p ↦ v p.2 p.1 := by rfl
@[simp, grind =] theorem stackVec_apply {R : Type*} (v : Fin N → Fin M → R) (p : Fin M × Fin N) :
    stackVec v p = v p.2 p.1 := by rfl

/-- Extracts the `n`-th RRH block `Fin M → R` from a stacked vector on `Fin M × Fin N`. -/
def unstackVec {R : Type*} (x : Fin M × Fin N → R) (n : Fin N) (m : Fin M) : R := x (m, n)
theorem unstackVec_def {R : Type*} (x : Fin M × Fin N → R) :
    unstackVec x = fun n m ↦ x (m, n) := by rfl
@[simp, grind =] theorem unstackVec_apply {R : Type*} (x : Fin M × Fin N → R) (n : Fin N)
    (m : Fin M) : unstackVec x n m = x (m, n) := by rfl
@[simp] theorem unstackVec_stackVec {R : Type*} (v : Fin N → Fin M → R) :
    unstackVec (stackVec v) = v := by rfl
@[simp] theorem stackVec_unstackVec {R : Type*} (x : Fin M × Fin N → R) :
    stackVec (unstackVec x) = x := by rfl

/-- Complex Hermitian inner product of stacked vectors decomposes over the `N` RRHs. -/
theorem dotProduct_stackVec (u v : Fin N → Fin M → ℂ) :
    star (stackVec u) ⬝ᵥ stackVec v = ∑ n : Fin N, star (u n) ⬝ᵥ v n := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, stackVec_apply]
  exact Finset.sum_comm

/-- Block-diagonal quadratic form decomposes into the sum of per-RRH quadratic forms. -/
theorem dotProduct_blockDiagonal_mulVec (Q : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (u v : Fin N → Fin M → ℂ) : star (stackVec u) ⬝ᵥ Matrix.blockDiagonal Q *ᵥ stackVec v =
      ∑ n : Fin N, star (u n) ⬝ᵥ Q n *ᵥ v n := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, stackVec_apply,
    Matrix.blockDiagonal_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_; congr 1; simp

/-- Squared Euclidean norm `∑ i, ‖v i‖ ^ 2` of a complex vector. -/
noncomputable def vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i : ι, ‖v i‖ ^ 2
theorem vecNormSq_def {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = ∑ i : ι, ‖v i‖ ^ 2 := by rfl
theorem vecNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem vecNormSq_eq_re_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = (star v ⬝ᵥ v).re := by
  simp only [vecNormSq_def, dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
theorem vecNormSq_stackVec (v : Fin N → Fin M → ℂ) :
    vecNormSq (stackVec v) = ∑ n : Fin N, vecNormSq (v n) := by
  simp only [vecNormSq_def, Fintype.sum_prod_type, stackVec_apply]; exact Finset.sum_comm

/-- Total fronthaul capacity `∑ n, C_n` across the `N` edge servers. -/
def fronthaulCapacitySum (C_rrh : Fin N → ℝ) : ℝ := ∑ n : Fin N, C_rrh n
theorem fronthaulCapacitySum_def (C_rrh : Fin N → ℝ) :
    fronthaulCapacitySum C_rrh = ∑ n : Fin N, C_rrh n := by rfl

private theorem re_dotProduct_mulVec_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (x : ι → ℂ) : 0 ≤ (star x ⬝ᵥ A *ᵥ x).re := by
  simpa only [Complex.zero_re] using Complex.re_le_re (hA.dotProduct_mulVec_nonneg x)
private theorem sum_smul_vecMulVec_posSemidef {K : ℕ} {ι : Type*} [Finite ι] (w : Fin K → ℝ)
    (hw : ∀ k, 0 ≤ w k) (h : Fin K → ι → ℂ) :
    (∑ k : Fin K, (w k : ℂ) • vecMulVec (h k) (star (h k))).PosSemidef := by
  classical
  exact Matrix.posSemidef_sum Finset.univ fun k _ ↦
    (Matrix.posSemidef_vecMulVec_self_star (h k)).smul (Complex.zero_le_real.mpr (hw k))
private theorem sigmaZSq_one_posSemidef {ι : Type*} [DecidableEq ι] {sigmaZSq : ℝ}
    (hσ : 0 ≤ sigmaZSq) : ((sigmaZSq : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hσ)
private theorem re_det_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ}
    (hQ : Q.PosDef) : 0 < Q.det.re := (Complex.pos_iff.mp hQ.det_pos).1
private theorem isPosDiag_one_finOne : IsPosDiag (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  (isPosDiag_complex_iff 1).mpr
    ⟨fun _ ↦ by simp, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
private theorem inv_blockDiagonal_of_posDiag {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ}
    (hQ : ∀ n, IsPosDiag (Q_n n)) :
    (Matrix.blockDiagonal Q_n)⁻¹ = Matrix.blockDiagonal (fun n ↦ (Q_n n)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_; ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hn : n₁ = n₂
  · subst hn; simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun M ↦ M m₁ m₂)
      (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hQ n₁).posDef.isUnit))
  · simp [hn]
private theorem re_det_div_vecMulVec_add_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosDef) (v : ι → ℂ) :
    (vecMulVec v (star v) + Q).det.re / Q.det.re = 1 + (star v ⬝ᵥ (Q⁻¹ *ᵥ v)).re := by
  have hq : (Q.det.re : ℂ) = Q.det := by
    simpa [RCLike.re_eq_complex_re] using hQ.isHermitian.ofReal_re_det
  have hre := congrArg Complex.re (Matrix.det_add_vecMulVec hQ.isUnit v (star v))
  rw [add_comm Q, ← hq, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re] at hre
  rw [hre, mul_div_cancel_left₀ _ (re_det_pos_of_posDef hQ).ne']
private theorem log_prod_det_div_of_fischer {A : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hA : A.PosDef) {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ} (hQ : ∀ n, IsPosDiag (Q_n n)) :
    Real.log (A.det.re / (Matrix.blockDiagonal Q_n).det.re) ≤ ∑ n : Fin N, Real.log
      ((A.submatrix (fun m ↦ (m, n)) (fun m ↦ (m, n))).det.re / (Q_n n).det.re) := by
  have hQ_pos (n) : 0 < (Q_n n).det.re := re_det_pos_of_posDef (hQ n).posDef
  have hQdet : (Matrix.blockDiagonal Q_n).det.re = ∏ n : Fin N, (Q_n n).det.re := by
    rw [(IsPosDiag.blockDiagonal hQ).complex_det_re, Fintype.prod_prod_type, Finset.prod_comm]
    exact Finset.prod_congr rfl fun n _ ↦ by rw [(hQ n).complex_det_re]; simp
  have hf0 : A.det.re ≤ ∏ n : Fin N, (A.submatrix (fun x : {p : Fin M × Fin N // p.2 = n} ↦
      x.1) (fun x : {p : Fin M × Fin N // p.2 = n} ↦ x.1)).det.re := by
    simpa [RCLike.re_eq_complex_re] using hA.posSemidef.re_det_le_prod_re_submatrix Prod.snd
  have hf : A.det.re ≤ ∏ n : Fin N, (A.submatrix (·, n) (·, n)).det.re := by
    refine hf0.trans_eq (Finset.prod_congr rfl fun n _ ↦ ?_)
    let e : {p : Fin M × Fin N // p.2 = n} ≃ Fin M := ⟨(·.1.1), fun m ↦ ⟨(m, n), rfl⟩,
      fun ⟨⟨_, _⟩, hk⟩ ↦ Subtype.ext (Prod.ext rfl hk.symm), fun _ ↦ rfl⟩
    rw [show A.submatrix (fun x : {p : Fin M × Fin N // p.2 = n} ↦ x.1)
        (fun x : {p : Fin M × Fin N // p.2 = n} ↦ x.1) =
        (A.submatrix (·, n) (·, n)).submatrix e e by
      ext ⟨⟨_, _⟩, hk⟩ ⟨⟨_, _⟩, hl⟩; cases hk; cases hl; rfl, Matrix.det_submatrix_equiv_self]
  have hsub_pos (n) : 0 < (A.submatrix (fun m ↦ (m, n)) (fun m ↦ (m, n))).det.re :=
    re_det_pos_of_posDef (hA.submatrix fun _ _ hm ↦ congrArg Prod.fst hm)
  rw [← Real.log_prod fun n _ ↦ (div_pos (hsub_pos n) (hQ_pos n)).ne']
  refine Real.log_le_log (div_pos (re_det_pos_of_posDef hA)
    (re_det_pos_of_posDef (IsPosDiag.blockDiagonal hQ).posDef)) ?_
  rw [hQdet, Finset.prod_div_distrib]
  exact div_le_div_of_nonneg_right hf (Finset.prod_nonneg fun n _ ↦ (hQ_pos n).le)
private theorem det_finOneProdTwo (A : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) :
    A.det = A (0, 0) (0, 0) * A (0, 1) (0, 1) - A (0, 0) (0, 1) * A (0, 1) (0, 0) := by
  let e : Fin 1 × Fin 2 ≃ Fin 2 := ⟨fun p ↦ p.2, fun n ↦ (0, n),
    fun ⟨m, _⟩ ↦ Prod.ext (Subsingleton.elim 0 m) rfl, fun _ ↦ rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fin_two]; rfl
private theorem hasLaw_re_dotProduct_scaled {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 C) P) (c : ℝ)
    (q : ι → ℂ) : HasLaw (fun ω ↦ c * (star q ⬝ᵥ Z ω).re)
      (gaussianReal 0 (c ^ 2 * ((star q ⬝ᵥ C *ᵥ q).re / 2)).toNNReal) P := by
  have hl := gaussianReal_const_mul (hZ.re_dotProduct_properComplexGaussianMeasure hC q) c
  simp only [dotProduct_zero, Complex.zero_re, mul_zero] at hl
  have hq0 := div_nonneg (re_dotProduct_mulVec_nonneg hC q) zero_le_two
  rwa [show NNReal.mk (c ^ 2) (sq_nonneg c) * ((star q ⬝ᵥ C *ᵥ q).re / 2).toNNReal =
      (c ^ 2 * ((star q ⬝ᵥ C *ᵥ q).re / 2)).toNNReal from NNReal.coe_injective (by
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hq0,
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg c) hq0)])] at hl
private theorem hasLaw_add_re_dotProduct_properComplex {ι₁ ι₂ Ω : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ι₁ → ℂ} {Y : Ω → ι₂ → ℂ} {A : Matrix ι₁ ι₁ ℂ} {B : Matrix ι₂ ι₂ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hX : HasLaw X (TauCeti.Probability.properComplexGaussianMeasure 0 A) P)
    (hY : HasLaw Y (TauCeti.Probability.properComplexGaussianMeasure 0 B) P)
    (hXY : IndepFun X Y P) (c₁ c₂ : ℝ) (q₁ : ι₁ → ℂ) (q₂ : ι₂ → ℂ) :
    HasLaw (fun ω ↦ c₁ * (star q₁ ⬝ᵥ X ω).re + c₂ * (star q₂ ⬝ᵥ Y ω).re)
      (gaussianReal 0 (c₁ ^ 2 * ((star q₁ ⬝ᵥ A *ᵥ q₁).re / 2) +
        c₂ ^ 2 * ((star q₂ ⬝ᵥ B *ᵥ q₂).re / 2)).toNNReal) P := by
  have h1 := hasLaw_re_dotProduct_scaled hA hX c₁ q₁
  have h2 := hasLaw_re_dotProduct_scaled hB hY c₂ q₂
  have hm₁ : Measurable (fun v : ι₁ → ℂ ↦ c₁ * (star q₁ ⬝ᵥ v).re) := by fun_prop
  have hm₂ : Measurable (fun w : ι₂ → ℂ ↦ c₂ * (star q₂ ⬝ᵥ w).re) := by fun_prop
  have hsum := gaussianReal_add_gaussianReal_of_indepFun (hXY.comp hm₁ hm₂) h1 h2
  have hv1 : 0 ≤ c₁ ^ 2 * ((star q₁ ⬝ᵥ A *ᵥ q₁).re / 2) :=
    mul_nonneg (sq_nonneg c₁) (div_nonneg (re_dotProduct_mulVec_nonneg hA q₁) zero_le_two)
  have hv2 : 0 ≤ c₂ ^ 2 * ((star q₂ ⬝ᵥ B *ᵥ q₂).re / 2) :=
    mul_nonneg (sq_nonneg c₂) (div_nonneg (re_dotProduct_mulVec_nonneg hB q₂) zero_le_two)
  rw [zero_add, Real.toNNReal_add_toNNReal hv1 hv2] at hsum
  exact ⟨h1.aemeasurable.add h2.aemeasurable, hsum⟩
private theorem hasLaw_sum_of_iIndepFun_gaussianReal {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hIndep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gaussianReal (μ i) (v i)) P)
    (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal (∑ i ∈ s, μ i) (∑ i ∈ s, v i)) P := by
  classical
  have hpi : ∀ t : Finset ι,
      HasLaw (∑ i ∈ t, X i) (gaussianReal (∑ i ∈ t, μ i) (∑ i ∈ t, v i)) P := by
    intro t; induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, gaussianReal_zero_var]; exact ⟨aemeasurable_const, by
        rw [show (0 : Ω → ℝ) = fun _ ↦ 0 from rfl, Measure.map_const, measure_univ, one_smul]⟩
    | @insert a t ha ih => exact ⟨Finset.aemeasurable_sum _ fun i _ ↦ (hX i).aemeasurable, by
        simpa only [Finset.sum_insert ha, add_comm] using
          gaussianReal_add_gaussianReal_of_indepFun
            (hIndep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hX i).aemeasurable) ha) ih (hX a)⟩
  simpa only [show (fun ω ↦ ∑ i ∈ s, X i ω) = ∑ i ∈ s, X i by funext ω; simp] using hpi s
private theorem mean_zero_and_var_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v) (hX : HasLaw X (gaussianReal 0 v.toNNReal) P) :
    (∫ ω, X ω ∂P = 0) ∧ Var[X; P] = v :=
  ⟨by simpa only [id_eq, hX.map_eq, integral_id_gaussianReal] using
      (integral_map hX.aemeasurable measurable_id.aestronglyMeasurable).symm,
   by rw [← variance_id_map hX.aemeasurable, hX.map_eq, variance_id_gaussianReal,
        Real.coe_toNNReal _ hv]⟩
private theorem integral_sq_eq_one_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) : ∫ ω, (X ω) ^ 2 ∂P = 1 := by
  have hm := (integral_map hX.aemeasurable measurable_id.aestronglyMeasurable).symm
  simp only [id_eq, hX.map_eq, integral_id_gaussianReal] at hm
  have hve := variance_eq_integral hX.aemeasurable; simp only [hm, sub_zero] at hve
  rw [← hve, ← variance_id_map hX.aemeasurable, hX.map_eq, variance_id_gaussianReal]; simp

end Stacking

/-! ### Uplink Transmission Model (Section II.B.1) -/

section Uplink

variable {K N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Uplink MAC received signal `\eqref{eq: MAC channel}` at edge server `n`. -/
def uplinkReceivedSignal (h_UL : Fin K → Fin N → Fin M → ℂ) (b_UL : Fin K → ℂ) (s : Fin K → ℝ)
    (z_UL : Fin N → Fin M → ℂ) (n : Fin N) : Fin M → ℂ :=
  (∑ k : Fin K, (b_UL k * (s k : ℂ)) • h_UL k n) + z_UL n
theorem uplinkReceivedSignal_def (h_UL : Fin K → Fin N → Fin M → ℂ) (b_UL : Fin K → ℂ)
    (s : Fin K → ℝ) (z_UL : Fin N → Fin M → ℂ) : uplinkReceivedSignal h_UL b_UL s z_UL =
      fun n ↦ (∑ k : Fin K, (b_UL k * (s k : ℂ)) • h_UL k n) + z_UL n := by rfl
@[simp, grind =] theorem uplinkReceivedSignal_apply (h_UL : Fin K → Fin N → Fin M → ℂ)
    (b_UL : Fin K → ℂ) (s : Fin K → ℝ) (z_UL : Fin N → Fin M → ℂ) (n : Fin N) :
    uplinkReceivedSignal h_UL b_UL s z_UL n =
      (∑ k : Fin K, (b_UL k * (s k : ℂ)) • h_UL k n) + z_UL n := by rfl

/-- Expected uplink transmit power `E[|b * s|^2]`. -/
noncomputable def uplinkTransmitPower (P : Measure Ω) (b : ℂ) (s : Ω → ℝ) : ℝ :=
  ∫ ω, ‖b * (s ω : ℂ)‖ ^ 2 ∂P
theorem uplinkTransmitPower_def (P : Measure Ω) (b : ℂ) (s : Ω → ℝ) :
    uplinkTransmitPower P b s = ∫ ω, ‖b * (s ω : ℂ)‖ ^ 2 ∂P := by rfl

/-- Uplink power factorization `\eqref{eq: uplink power constraint}`. -/
theorem uplinkTransmitPower_eq (P : Measure Ω) (b : ℂ) (s : Ω → ℝ) :
    uplinkTransmitPower P b s = ‖b‖ ^ 2 * ∫ ω, (s ω) ^ 2 ∂P := by
  rw [uplinkTransmitPower_def, ← integral_const_mul]
  congr 1 with ω; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- For `s ~ N(0, 1)`, the uplink transmit power equals `|b|^2`. -/
theorem uplinkTransmitPower_eq_norm_sq_of_hasLaw_gaussianReal {P : Measure Ω} (b : ℂ)
    {s : Ω → ℝ} (hs : HasLaw s (gaussianReal 0 1) P) : uplinkTransmitPower P b s = ‖b‖ ^ 2 := by
  rw [uplinkTransmitPower_eq, integral_sq_eq_one_of_gaussianReal hs, mul_one]

/-- Uplink power constraint `\eqref{eq: uplink power constraint}`. -/
theorem uplinkTransmitPower_le (P : Measure Ω) {b : ℂ} {s : Ω → ℝ} {P_UL : ℝ}
    (hs_le : ∫ ω, (s ω) ^ 2 ∂P ≤ 1) (hb : ‖b‖ ^ 2 ≤ P_UL) :
    uplinkTransmitPower P b s ≤ ‖b‖ ^ 2 ∧ uplinkTransmitPower P b s ≤ P_UL :=
  have h1 : uplinkTransmitPower P b s ≤ ‖b‖ ^ 2 := by
    rw [uplinkTransmitPower_eq]
    exact (mul_le_mul_of_nonneg_left hs_le (sq_nonneg _)).trans_eq (mul_one _)
  ⟨h1, h1.trans hb⟩

/-- Quantized uplink signal `\eqref{eq: gaussian test}`: `y_tilde_{UL} = y_{UL} + q_{UL}`. -/
def uplinkQuantizedSignal (y_UL q_UL : Fin N → Fin M → ℂ) (n : Fin N) : Fin M → ℂ :=
  y_UL n + q_UL n
theorem uplinkQuantizedSignal_def (y_UL q_UL : Fin N → Fin M → ℂ) :
    uplinkQuantizedSignal y_UL q_UL = fun n ↦ y_UL n + q_UL n := by rfl
@[simp, grind =] theorem uplinkQuantizedSignal_apply (y_UL q_UL : Fin N → Fin M → ℂ)
    (n : Fin N) : uplinkQuantizedSignal y_UL q_UL n = y_UL n + q_UL n := by rfl

/-- Concatenating all `N` quantized RRH signals yields the stacked MAC expression. -/
theorem stackVec_uplinkQuantizedSignal (h_UL : Fin K → Fin N → Fin M → ℂ) (b_UL : Fin K → ℂ)
    (s : Fin K → ℝ) (z_UL q_UL : Fin N → Fin M → ℂ) :
    stackVec (uplinkQuantizedSignal (uplinkReceivedSignal h_UL b_UL s z_UL) q_UL) =
      (∑ k : Fin K, (b_UL k * (s k : ℂ)) • stackVec (h_UL k)) +
        stackVec z_UL + stackVec q_UL := by
  ext ⟨m, n⟩; simp [Finset.sum_apply, add_assoc]

/-- Central-server beamformed real estimate `\eqref{eq: estimate}`. -/
noncomputable def uplinkEstimate (m : Fin M × Fin N → ℂ) (eta : ℝ)
    (y_tilde : Fin M × Fin N → ℂ) : ℝ := (Real.sqrt eta)⁻¹ * (star m ⬝ᵥ y_tilde).re
theorem uplinkEstimate_def (m : Fin M × Fin N → ℂ) (eta : ℝ) :
    uplinkEstimate m eta = fun y_tilde ↦ (Real.sqrt eta)⁻¹ * (star m ⬝ᵥ y_tilde).re := by rfl
@[simp, grind =] theorem uplinkEstimate_apply (m : Fin M × Fin N → ℂ) (eta : ℝ)
    (y_tilde : Fin M × Fin N → ℂ) :
    uplinkEstimate m eta y_tilde = (Real.sqrt eta)⁻¹ * (star m ⬝ᵥ y_tilde).re := by rfl

/-- Effective uplink noise `\eqref{eq: estimate}`: `n_UL = η^(-1/2) * Re(m^H (z + q))`. -/
noncomputable def effectiveUplinkNoise (m : Fin M × Fin N → ℂ) (eta : ℝ)
    (z q : Fin M × Fin N → ℂ) : ℝ := (Real.sqrt eta)⁻¹ * (star m ⬝ᵥ (z + q)).re
theorem effectiveUplinkNoise_def (m : Fin M × Fin N → ℂ) (eta : ℝ) :
    effectiveUplinkNoise m eta = fun z q ↦ (Real.sqrt eta)⁻¹ * (star m ⬝ᵥ (z + q)).re := by rfl
@[simp, grind =] theorem effectiveUplinkNoise_apply (m : Fin M × Fin N → ℂ) (eta : ℝ)
    (z q : Fin M × Fin N → ℂ) :
    effectiveUplinkNoise m eta z q = (Real.sqrt eta)⁻¹ * (star m ⬝ᵥ (z + q)).re := by rfl

/-- Effective uplink noise variance `\eqref{eq: uplink noise}`. -/
noncomputable def uplinkNoiseVar (sigmaZSq : ℝ)
    (Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (m : Fin M × Fin N → ℂ) (eta : ℝ) : ℝ :=
  (2 * eta)⁻¹ * (star m ⬝ᵥ ((sigmaZSq : ℂ) • 1 + Q_UL) *ᵥ m).re
theorem uplinkNoiseVar_def (sigmaZSq : ℝ) (Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (m : Fin M × Fin N → ℂ) (eta : ℝ) : uplinkNoiseVar sigmaZSq Q_UL m eta =
      (2 * eta)⁻¹ * (star m ⬝ᵥ ((sigmaZSq : ℂ) • 1 + Q_UL) *ᵥ m).re := by rfl
theorem uplinkNoiseVar_nonneg {sigmaZSq eta : ℝ} (hσ : 0 ≤ sigmaZSq) (heta : 0 ≤ eta)
    {Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hQ : Q_UL.PosSemidef)
    (m : Fin M × Fin N → ℂ) : 0 ≤ uplinkNoiseVar sigmaZSq Q_UL m eta :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two heta))
    (re_dotProduct_mulVec_nonneg ((sigmaZSq_one_posSemidef hσ).add hQ) m)

/-- Signal-plus-noise decomposition `\eqref{eq: estimate}` of the central-server estimate. -/
theorem uplinkEstimate_eq_signal_add_noise (m : Fin M × Fin N → ℂ) (eta : ℝ)
    (h_UL : Fin K → Fin N → Fin M → ℂ) (b_UL : Fin K → ℂ) (s : Fin K → ℝ)
    (z_UL q_UL : Fin N → Fin M → ℂ) : uplinkEstimate m eta
      (stackVec (uplinkQuantizedSignal (uplinkReceivedSignal h_UL b_UL s z_UL) q_UL)) =
      (Real.sqrt eta)⁻¹ * (star m ⬝ᵥ ∑ k : Fin K, (b_UL k * (s k : ℂ)) •
        stackVec (h_UL k)).re + effectiveUplinkNoise m eta (stackVec z_UL) (stackVec q_UL) := by
  rw [stackVec_uplinkQuantizedSignal, uplinkEstimate_apply, effectiveUplinkNoise_apply,
    add_assoc, dotProduct_add, Complex.add_re, mul_add]

private theorem sq_inv_sqrt_eq_inv {eta : ℝ} (heta : 0 ≤ eta) : (Real.sqrt eta)⁻¹ ^ 2 = eta⁻¹ := by
  by_cases h0 : eta = 0 <;> simp [h0, inv_pow, Real.sq_sqrt heta]

/-- Exact Gaussian law of `effectiveUplinkNoise` when stacked AWGN `z ~ CN(0, σ_z^2 I)` and
quantization noise `q ~ CN(0, Q_UL)` are independent proper complex Gaussians. -/
theorem hasLaw_effectiveUplinkNoise {P : Measure Ω} {sigmaZSq eta : ℝ}
    (hσ : 0 ≤ sigmaZSq) (heta : 0 ≤ eta) {Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hQ : Q_UL.PosSemidef) {z q : Ω → Fin M × Fin N → ℂ} (hz : HasLaw z
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((sigmaZSq : ℂ) • 1)) P)
    (hq : HasLaw q (TauCeti.Probability.properComplexGaussianMeasure 0 Q_UL) P)
    (hzq : IndepFun z q P) (m : Fin M × Fin N → ℂ) :
    HasLaw (fun ω ↦ effectiveUplinkNoise m eta (z ω) (q ω))
      (gaussianReal 0 (uplinkNoiseVar sigmaZSq Q_UL m eta).toNNReal) P := by
  have hsum := hasLaw_add_re_dotProduct_properComplex (sigmaZSq_one_posSemidef hσ) hQ hz hq hzq
    (Real.sqrt eta)⁻¹ (Real.sqrt eta)⁻¹ m m
  rwa [show (fun ω ↦ (Real.sqrt eta)⁻¹ * (star m ⬝ᵥ z ω).re + (Real.sqrt eta)⁻¹ *
      (star m ⬝ᵥ q ω).re) = fun ω ↦ effectiveUplinkNoise m eta (z ω) (q ω) by
    funext ω; simp [effectiveUplinkNoise_apply, dotProduct_add, Complex.add_re, mul_add],
    show (Real.sqrt eta)⁻¹ ^ 2 * ((star m ⬝ᵥ ((sigmaZSq : ℂ) • 1) *ᵥ m).re / 2) +
      (Real.sqrt eta)⁻¹ ^ 2 * ((star m ⬝ᵥ Q_UL *ᵥ m).re / 2) =
      uplinkNoiseVar sigmaZSq Q_UL m eta by
    rw [sq_inv_sqrt_eq_inv heta, uplinkNoiseVar_def, Matrix.add_mulVec, dotProduct_add,
      Complex.add_re]; ring] at hsum

/-- Mean zero and exact variance `\eqref{eq: uplink noise}` of `effectiveUplinkNoise`. -/
theorem variance_effectiveUplinkNoise {P : Measure Ω} {sigmaZSq eta : ℝ}
    (hσ : 0 ≤ sigmaZSq) (heta : 0 ≤ eta) {Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hQ : Q_UL.PosSemidef) {z q : Ω → Fin M × Fin N → ℂ} (hz : HasLaw z
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((sigmaZSq : ℂ) • 1)) P)
    (hq : HasLaw q (TauCeti.Probability.properComplexGaussianMeasure 0 Q_UL) P)
    (hzq : IndepFun z q P) (m : Fin M × Fin N → ℂ) : (∫ ω, effectiveUplinkNoise m eta (z ω)
      (q ω) ∂P = 0) ∧ Var[fun ω ↦ effectiveUplinkNoise m eta (z ω) (q ω); P] =
      uplinkNoiseVar sigmaZSq Q_UL m eta :=
  mean_zero_and_var_of_gaussianReal (uplinkNoiseVar_nonneg hσ heta hQ m)
    (hasLaw_effectiveUplinkNoise hσ heta hQ hz hq hzq m)

/-- Per-RRH independent noise derivation of the effective uplink noise law
`\eqref{eq: uplink noise}` from `2 * N` independent RRH noise vectors. -/
theorem hasLaw_effectiveUplinkNoise_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {sigmaZSq eta : ℝ} (hσ : 0 ≤ sigmaZSq) (heta : 0 ≤ eta)
    {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ} (hQ : ∀ n, IsPosDiag (Q_n n))
    {z_rrh q_rrh : Fin N → Ω → Fin M → ℂ} (hz : ∀ n, HasLaw (z_rrh n)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((sigmaZSq : ℂ) • 1)) P)
    (hq : ∀ n, HasLaw (q_rrh n) (TauCeti.Probability.properComplexGaussianMeasure 0 (Q_n n)) P)
    (hind : iIndepFun (Sum.elim z_rrh q_rrh) P) (m : Fin M × Fin N → ℂ) :
    HasLaw (fun ω ↦ effectiveUplinkNoise m eta
        (stackVec (fun n ↦ z_rrh n ω)) (stackVec (fun n ↦ q_rrh n ω)))
      (gaussianReal 0 (uplinkNoiseVar sigmaZSq (Matrix.blockDiagonal Q_n) m eta).toNNReal) P := by
  let idx : Fin N ⊕ Fin N → Fin N := Sum.elim id id
  let proj : Fin N ⊕ Fin N → (Fin M → ℂ) → ℝ :=
    fun s v ↦ (Real.sqrt eta)⁻¹ * (star (unstackVec m (idx s)) ⬝ᵥ v).re
  let X : Fin N ⊕ Fin N → Ω → ℝ := fun s ω ↦ proj s (Sum.elim z_rrh q_rrh s ω)
  let C : Fin N ⊕ Fin N → Matrix (Fin M) (Fin M) ℂ :=
    Sum.elim (fun _ ↦ (sigmaZSq : ℂ) • 1) Q_n
  have hC (s) : (C s).PosSemidef := by
    cases s with | inl _ => exact sigmaZSq_one_posSemidef hσ | inr n => exact (hQ n).posSemidef
  let v : Fin N ⊕ Fin N → ℝ≥0 := fun s ↦ ((Real.sqrt eta)⁻¹ ^ 2 *
    ((star (unstackVec m (idx s)) ⬝ᵥ C s *ᵥ unstackVec m (idx s)).re / 2)).toNNReal
  have hX_law : ∀ s, HasLaw (X s) (gaussianReal 0 (v s)) P := fun s ↦ by cases s with
    | inl n => exact hasLaw_re_dotProduct_scaled (sigmaZSq_one_posSemidef hσ) (hz n) _ _
    | inr n => exact hasLaw_re_dotProduct_scaled (hQ n).posSemidef (hq n) _ _
  have hsum := hasLaw_sum_of_iIndepFun_gaussianReal
    (hind.comp proj fun _ ↦ by dsimp [proj]; fun_prop) hX_law Finset.univ
  have heq_fun : (fun ω ↦ ∑ s : Fin N ⊕ Fin N, X s ω) = (fun ω ↦ effectiveUplinkNoise m eta
      (stackVec (fun n ↦ z_rrh n ω)) (stackVec (fun n ↦ q_rrh n ω))) := by
    funext ω; rw [Fintype.sum_sum_type, effectiveUplinkNoise_apply]
    conv_rhs => rw [← stackVec_unstackVec m, dotProduct_add, dotProduct_stackVec,
      dotProduct_stackVec, Complex.add_re, Complex.re_sum, Complex.re_sum, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    simp [X, proj, idx]
  have heq_var : ∑ s : Fin N ⊕ Fin N, v s =
      (uplinkNoiseVar sigmaZSq (Matrix.blockDiagonal Q_n) m eta).toNNReal := by
    apply NNReal.coe_injective; rw [NNReal.coe_sum, Fintype.sum_sum_type]
    have hv_eq (s) : (v s : ℝ) = eta⁻¹ * ((star (unstackVec m (idx s)) ⬝ᵥ
        C s *ᵥ unstackVec m (idx s)).re / 2) := by
      rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (div_nonneg
        (re_dotProduct_mulVec_nonneg (hC s) _) zero_le_two)), sq_inv_sqrt_eq_inv heta]
    have hsm : ((sigmaZSq : ℂ) • (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)) =
        Matrix.blockDiagonal (fun _ : Fin N ↦ (sigmaZSq : ℂ) • 1) := by
      ext ⟨_, n₁⟩ ⟨_, n₂⟩; by_cases hn : n₁ = n₂ <;> simp [Matrix.blockDiagonal_apply,
        Matrix.one_apply, hn]
    have hdot (g : Fin N → Matrix (Fin M) (Fin M) ℂ) :
        (star m ⬝ᵥ Matrix.blockDiagonal g *ᵥ m).re =
          ∑ n : Fin N, (star (unstackVec m n) ⬝ᵥ g n *ᵥ unstackVec m n).re := by
      conv_lhs => rw [← stackVec_unstackVec m, dotProduct_blockDiagonal_mulVec, Complex.re_sum]
    simp only [hv_eq, C, idx, Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [Real.coe_toNNReal _ (uplinkNoiseVar_nonneg hσ heta
      (IsPosDiag.blockDiagonal hQ).posSemidef m), uplinkNoiseVar_def, Matrix.add_mulVec,
      dotProduct_add, Complex.add_re, hdot Q_n, hsm, hdot (fun _ ↦ (sigmaZSq : ℂ) • 1)]
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  rw [Finset.sum_const_zero] at hsum
  change HasLaw (fun ω ↦ ∑ s : Fin N ⊕ Fin N, X s ω) _ P at hsum
  rwa [heq_fun, heq_var] at hsum

/-! ### Uplink Fronthaul Capacity & Eq. (9) Fischer Reversal -/

/-- Per-RRH uplink fronthaul mutual information sum in `\eqref{eq: uplink capacity constraint}`. -/
noncomputable def uplinkPerServerCapSum (h_UL : Fin K → Fin N → Fin M → ℂ) (b_UL : Fin K → ℂ)
    (sigmaZSq : ℝ) (Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ) : ℝ := ∑ n : Fin N, Real.log
  (((∑ k : Fin K, (‖b_UL k‖ ^ 2 : ℂ) • vecMulVec (h_UL k n) (star (h_UL k n))) +
    (sigmaZSq : ℂ) • 1 + Q_n n).det.re / (Q_n n).det.re)
theorem uplinkPerServerCapSum_def (h_UL : Fin K → Fin N → Fin M → ℂ) (b_UL : Fin K → ℂ)
    (sigmaZSq : ℝ) (Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    uplinkPerServerCapSum h_UL b_UL sigmaZSq Q_n = ∑ n : Fin N, Real.log (((∑ k : Fin K,
      (‖b_UL k‖ ^ 2 : ℂ) • vecMulVec (h_UL k n) (star (h_UL k n))) +
      (sigmaZSq : ℂ) • 1 + Q_n n).det.re / (Q_n n).det.re) := by rfl

/-- Sum of per-RRH uplink fronthaul capacities evaluated at max transmit power `P_UL`. -/
noncomputable def uplinkPerServerMaxCapSum (h_UL : Fin K → Fin N → Fin M → ℂ)
    (P_UL sigmaZSq : ℝ) (Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ) : ℝ := ∑ n : Fin N, Real.log
  ((((P_UL : ℂ) • ∑ k : Fin K, vecMulVec (h_UL k n) (star (h_UL k n))) +
    (sigmaZSq : ℂ) • 1 + Q_n n).det.re / (Q_n n).det.re)
theorem uplinkPerServerMaxCapSum_def (h_UL : Fin K → Fin N → Fin M → ℂ) (P_UL sigmaZSq : ℝ)
    (Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ) : uplinkPerServerMaxCapSum h_UL P_UL sigmaZSq Q_n =
      ∑ n : Fin N, Real.log ((((P_UL : ℂ) • ∑ k : Fin K, vecMulVec (h_UL k n) (star (h_UL k n)))
        + (sigmaZSq : ℂ) • 1 + Q_n n).det.re / (Q_n n).det.re) := by rfl

/-- Joint stacked uplink log-det bound at `P_UL` in `\eqref{eq: uplink capacity constraint}`. -/
noncomputable def uplinkJointCap (h_UL : Fin K → Fin N → Fin M → ℂ) (P_UL sigmaZSq : ℝ)
    (Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ) : ℝ := Real.log ((((P_UL : ℂ) • ∑ k : Fin K,
  vecMulVec (stackVec (h_UL k)) (star (stackVec (h_UL k)))) + (sigmaZSq : ℂ) • 1 +
  Matrix.blockDiagonal Q_n).det.re / (Matrix.blockDiagonal Q_n).det.re)
theorem uplinkJointCap_def (h_UL : Fin K → Fin N → Fin M → ℂ) (P_UL sigmaZSq : ℝ)
    (Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ) : uplinkJointCap h_UL P_UL sigmaZSq Q_n =
      Real.log ((((P_UL : ℂ) • ∑ k : Fin K, vecMulVec (stackVec (h_UL k))
        (star (stackVec (h_UL k)))) + (sigmaZSq : ℂ) • 1 + Matrix.blockDiagonal Q_n).det.re /
        (Matrix.blockDiagonal Q_n).det.re) := by rfl

private theorem log_det_div_mono_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Fin K → ι → ℂ) {w₁ w₂ : Fin K → ℝ} (hw1 : ∀ k, 0 ≤ w₁ k) (hw : ∀ k, w₁ k ≤ w₂ k)
    {sigmaZSq : ℝ} (hσ : 0 ≤ sigmaZSq) {Q : Matrix ι ι ℂ} (hQ : Q.PosDef) :
    Real.log (((∑ k : Fin K, (w₁ k : ℂ) • vecMulVec (h k) (star (h k))) +
        (sigmaZSq : ℂ) • 1 + Q).det.re / Q.det.re) ≤
      Real.log (((∑ k : Fin K, (w₂ k : ℂ) • vecMulVec (h k) (star (h k))) +
        (sigmaZSq : ℂ) • 1 + Q).det.re / Q.det.re) := by
  let A := (∑ k : Fin K, (w₁ k : ℂ) • vecMulVec (h k) (star (h k))) + (sigmaZSq : ℂ) • 1 + Q
  have hS1 := (sum_smul_vecMulVec_posSemidef w₁ hw1 h).add (sigmaZSq_one_posSemidef hσ)
  have hA_pd : A.PosDef := by have hpd := hQ.add_posSemidef hS1; rwa [add_comm] at hpd
  have hdet := Complex.re_le_re ((hS1.add hQ.posSemidef).det_le_det_add
    (sum_smul_vecMulVec_posSemidef _ (fun k ↦ sub_nonneg.mpr (hw k)) h))
  rw [show A + ∑ k : Fin K, ((w₂ k - w₁ k : ℝ) : ℂ) • vecMulVec (h k) (star (h k)) =
      (∑ k : Fin K, (w₂ k : ℂ) • vecMulVec (h k) (star (h k))) + (sigmaZSq : ℂ) • 1 + Q by
    dsimp only [A]; rw [add_right_comm _ Q, add_right_comm _ ((sigmaZSq : ℂ) • 1),
      ← Finset.sum_add_distrib]
    congr 2; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← add_smul, ← Complex.ofReal_add, add_sub_cancel]] at hdet
  exact Real.log_le_log (div_pos (re_det_pos_of_posDef hA_pd) (re_det_pos_of_posDef hQ))
    (div_le_div_of_nonneg_right hdet (re_det_pos_of_posDef hQ).le)

/-- True first step of `\eqref{eq: uplink capacity constraint}`: `|b_k|^2 ≤ P_UL`. -/
theorem uplinkPerServerCapSum_le_max (h_UL : Fin K → Fin N → Fin M → ℂ) (b_UL : Fin K → ℂ)
    {P_UL sigmaZSq : ℝ} (hb : ∀ k, ‖b_UL k‖ ^ 2 ≤ P_UL) (hσ : 0 ≤ sigmaZSq)
    {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ} (hQ : ∀ n, IsPosDiag (Q_n n)) :
    uplinkPerServerCapSum h_UL b_UL sigmaZSq Q_n ≤
      uplinkPerServerMaxCapSum h_UL P_UL sigmaZSq Q_n := by
  simp only [uplinkPerServerCapSum_def, uplinkPerServerMaxCapSum_def, Finset.smul_sum]
  exact Finset.sum_le_sum fun n _ ↦ by
    simpa [Complex.ofReal_pow] using log_det_div_mono_weights (fun k ↦ h_UL k n)
      (fun _ ↦ sq_nonneg _) hb hσ (hQ n).posDef

/-- True Fischer inequality for uplink capacity: `uplinkJointCap ≤ uplinkPerServerMaxCapSum`. -/
theorem uplinkJointCap_le_perServerMaxCapSum (h_UL : Fin K → Fin N → Fin M → ℂ)
    {P_UL sigmaZSq : ℝ} (hP : 0 ≤ P_UL) (hσ : 0 ≤ sigmaZSq)
    {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ} (hQ : ∀ n, IsPosDiag (Q_n n)) :
    uplinkJointCap h_UL P_UL sigmaZSq Q_n ≤ uplinkPerServerMaxCapSum h_UL P_UL sigmaZSq Q_n := by
  let A := ((P_UL : ℂ) • ∑ k : Fin K, vecMulVec (stackVec (h_UL k)) (star (stackVec (h_UL k)))) +
    (sigmaZSq : ℂ) • 1 + Matrix.blockDiagonal Q_n
  have hA_pd : A.PosDef := by
    have hpd := (IsPosDiag.blockDiagonal hQ).posDef.add_posSemidef
      (((Matrix.posSemidef_sum Finset.univ fun k _ ↦ Matrix.posSemidef_vecMulVec_self_star
        (stackVec (h_UL k))).smul (Complex.zero_le_real.mpr hP)).add (sigmaZSq_one_posSemidef hσ))
    rwa [add_comm] at hpd
  have hsub (n) : A.submatrix (·, n) (·, n) = ((P_UL : ℂ) • ∑ k : Fin K,
      vecMulVec (h_UL k n) (star (h_UL k n))) + (sigmaZSq : ℂ) • 1 + Q_n n := by
    ext m₁ m₂
    simp [A, Finset.smul_sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.blockDiagonal_apply,
      Matrix.one_apply, Prod.mk.injEq, Matrix.vecMulVec_apply]
  simpa only [uplinkJointCap_def, uplinkPerServerMaxCapSum_def, hsub] using
    log_prod_det_div_of_fischer hA_pd hQ

/-- **Counterexample to `\eqref{eq: uplink capacity constraint}` (`cran4vfl.tex:434–437`)**:
for `K = 1, N = 2, M = 1`, `h_UL = 1`, `b_UL = 1`, `P_UL = 1`, `σ_z^2 = 1`, and `Q_n = I_1`,
`uplinkJointCap = log 8 < log 9 = uplinkPerServerCapSum`. -/
theorem exists_counterexample_uplink_capacity_ineq :
    ∃ (h_UL : Fin 1 → Fin 2 → Fin 1 → ℂ) (b_UL : Fin 1 → ℂ) (P_UL sigmaZSq : ℝ)
      (Q_n : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ), 0 < P_UL ∧ 0 < sigmaZSq ∧
      (∀ k, ‖b_UL k‖ ^ 2 ≤ P_UL) ∧ (∀ n, IsPosDiag (Q_n n)) ∧
      uplinkJointCap h_UL P_UL sigmaZSq Q_n = Real.log 8 ∧
      uplinkPerServerCapSum h_UL b_UL sigmaZSq Q_n = Real.log 9 ∧
      ¬ (uplinkPerServerCapSum h_UL b_UL sigmaZSq Q_n ≤
        uplinkJointCap h_UL P_UL sigmaZSq Q_n) := by
  let h_UL : Fin 1 → Fin 2 → Fin 1 → ℂ := fun _ _ _ ↦ 1
  let b_UL : Fin 1 → ℂ := fun _ ↦ 1; let Q_n : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  have hjoint : uplinkJointCap h_UL 1 1 Q_n = Real.log 8 := by
    rw [uplinkJointCap_def, det_finOneProdTwo, Matrix.det_blockDiagonal]
    simp [h_UL, Q_n, Matrix.blockDiagonal_apply, Matrix.vecMulVec_apply]; norm_num
  have hsum : uplinkPerServerCapSum h_UL b_UL 1 Q_n = Real.log 9 := by
    rw [uplinkPerServerCapSum_def, Fin.sum_univ_two]
    have h1 (n : Fin 2) : (((∑ k : Fin 1, (‖b_UL k‖ ^ 2 : ℂ) • vecMulVec (h_UL k n)
        (star (h_UL k n))) + (1 : ℂ) • 1 + Q_n n).det.re / (Q_n n).det.re) = 3 := by
      simp [b_UL, h_UL, Q_n, Matrix.det_unique, Matrix.vecMulVec_apply]; norm_num
    simp only [Complex.ofReal_one, h1]; rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  refine ⟨h_UL, b_UL, 1, 1, Q_n, zero_lt_one, zero_lt_one, fun _ ↦ by simp [b_UL],
    fun _ ↦ isPosDiag_one_finOne, hjoint, hsum, ?_⟩
  rw [hjoint, hsum, not_le]; exact Real.log_lt_log (by norm_num) (by norm_num)

end Uplink

/-! ### Downlink Transmission Model (Section II.B.2) -/

section Downlink

variable {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Beamformed downlink signal `r_tilde_{DL,n} = G • u_n` sent to edge server `n`. -/
def downlinkBeamformed (u_n : Fin M → ℂ) (G_val : ℝ) : Fin M → ℂ := (G_val : ℂ) • u_n
theorem downlinkBeamformed_def (u_n : Fin M → ℂ) (G_val : ℝ) :
    downlinkBeamformed u_n G_val = (G_val : ℂ) • u_n := by rfl
@[simp, grind =] theorem downlinkBeamformed_apply (u_n : Fin M → ℂ) (G_val : ℝ) (m : Fin M) :
    downlinkBeamformed u_n G_val m = (G_val : ℂ) * u_n m := by rfl

/-- Reconstructed downlink signal `r_{DL,n} = G • u_n + q_{DL,n}`. -/
def downlinkReconstructed (u : Fin N → Fin M → ℂ) (G_val : ℝ) (q_DL : Fin N → Fin M → ℂ)
    (n : Fin N) : Fin M → ℂ := downlinkBeamformed (u n) G_val + q_DL n
theorem downlinkReconstructed_def (u : Fin N → Fin M → ℂ) (G_val : ℝ)
    (q_DL : Fin N → Fin M → ℂ) : downlinkReconstructed u G_val q_DL =
      fun n ↦ downlinkBeamformed (u n) G_val + q_DL n := by rfl
@[simp, grind =] theorem downlinkReconstructed_apply (u : Fin N → Fin M → ℂ) (G_val : ℝ)
    (q_DL : Fin N → Fin M → ℂ) (n : Fin N) :
    downlinkReconstructed u G_val q_DL n = downlinkBeamformed (u n) G_val + q_DL n := by rfl

/-- Downlink signal received at device `k` (`cran4vfl.tex:508–510`). -/
def downlinkReceivedSignal (h_DL r_DL : Fin N → Fin M → ℂ) (z_DL : ℂ) : ℂ :=
  (∑ n : Fin N, star (h_DL n) ⬝ᵥ r_DL n) + z_DL
theorem downlinkReceivedSignal_def (h_DL r_DL : Fin N → Fin M → ℂ) (z_DL : ℂ) :
    downlinkReceivedSignal h_DL r_DL z_DL = (∑ n : Fin N, star (h_DL n) ⬝ᵥ r_DL n) + z_DL := by
  rfl

/-- Stacked expression (`cran4vfl.tex:510`) for the downlink received signal at device `k`. -/
theorem downlinkReceivedSignal_eq_stacked (h_DL u : Fin N → Fin M → ℂ) (G_val : ℝ)
    (q_DL : Fin N → Fin M → ℂ) (z_DL : ℂ) :
    downlinkReceivedSignal h_DL (downlinkReconstructed u G_val q_DL) z_DL =
      (G_val : ℂ) * (star (stackVec h_DL) ⬝ᵥ stackVec u) +
        star (stackVec h_DL) ⬝ᵥ stackVec q_DL + z_DL := by
  rw [downlinkReceivedSignal_def, dotProduct_stackVec, dotProduct_stackVec, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [downlinkBeamformed_def, dotProduct_add, dotProduct_smul]

/-- Total expected downlink transmit power `∑ n, E[‖r_{DL,n}‖^2]` across all `N` servers. -/
noncomputable def downlinkTransmitPower (P : Measure Ω) (u : Fin N → Fin M → ℂ) (G : Ω → ℝ)
    (q_DL : Ω → Fin N → Fin M → ℂ) : ℝ :=
  ∑ n : Fin N, ∫ ω, vecNormSq (downlinkReconstructed u (G ω) (q_DL ω) n) ∂P
theorem downlinkTransmitPower_def (P : Measure Ω) (u : Fin N → Fin M → ℂ) (G : Ω → ℝ)
    (q_DL : Ω → Fin N → Fin M → ℂ) : downlinkTransmitPower P u G q_DL =
      ∑ n : Fin N, ∫ ω, vecNormSq (downlinkReconstructed u (G ω) (q_DL ω) n) ∂P := by rfl

private theorem integral_zero_and_norm_sq_of_properComplex {P : Measure Ω}
    {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ}
    (hQ : ∀ n, IsPosDiag (Q_n n)) {q_DL : Ω → Fin N → Fin M → ℂ} (hq : HasLaw
      (fun ω ↦ stackVec (q_DL ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (Matrix.blockDiagonal Q_n)) P)
    (n : Fin N) (m : Fin M) : Integrable (fun ω ↦ q_DL ω n m) P ∧
      (∫ ω, q_DL ω n m ∂P = 0) ∧ Integrable (fun ω ↦ ‖q_DL ω n m‖ ^ 2) P ∧
      (∫ ω, ‖q_DL ω n m‖ ^ 2 ∂P = (Q_n n m m).re) := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ)
    (Matrix.blockDiagonal Q_n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0
      (Matrix.blockDiagonal Q_n) (m, n) 1 (by simp)).integrable le_rfl
    rw [← hq.map_eq] at h; exact h.comp_aemeasurable hq.aemeasurable
  · have h1 := integral_map hq.aemeasurable (continuous_apply (m, n)).aestronglyMeasurable
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M × Fin N ↦ ℂ)
      (m, n)).integral_comp_id_comm (IsGaussian.integrable_id (μ := μ))
    rw [TauCeti.Probability.integral_id_properComplexGaussianMeasure] at h2
    dsimp only [ContinuousLinearMap.proj_apply, Pi.zero_apply, μ] at h2
    rw [hq.map_eq] at h1; simpa [Function.comp_def] using h1.symm.trans h2
  · have h := TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin M × Fin N → ℂ) (Matrix.blockDiagonal Q_n) (m, n)
    rw [← hq.map_eq] at h; simpa [Function.comp_def] using h.comp_aemeasurable hq.aemeasurable
  · have h1 := integral_map hq.aemeasurable
      ((continuous_apply (m, n)).norm.pow 2).aestronglyMeasurable
    have h2 := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin M × Fin N → ℂ) (IsPosDiag.blockDiagonal hQ).posSemidef (m, n)
    rw [hq.map_eq] at h1; simp only [Pi.zero_apply, sub_zero, Matrix.blockDiagonal_apply,
      ↓reduceIte] at h2; simpa [Function.comp_def] using h1.symm.trans h2

/-- Exact downlink transmit power identity `\eqref{eq: downlink power constraint}`:
`∑ n, E[‖u_n G + q_{DL,n}‖^2] = ‖u‖^2 * E[G^2] + Tr(Q_{DL})`. -/
theorem downlinkTransmitPower_eq {P : Measure Ω} (u : Fin N → Fin M → ℂ)
    {G : Ω → ℝ} (hG1 : Integrable G P) (hG2 : Integrable (fun ω ↦ (G ω) ^ 2) P)
    {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ} (hQ : ∀ n, IsPosDiag (Q_n n))
    {q_DL : Ω → Fin N → Fin M → ℂ} (hq : HasLaw (fun ω ↦ stackVec (q_DL ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (Matrix.blockDiagonal Q_n)) P)
    (hind : IndepFun G (fun ω ↦ stackVec (q_DL ω)) P) :
    downlinkTransmitPower P u G q_DL =
      vecNormSq (stackVec u) * (∫ ω, (G ω) ^ 2 ∂P) + (Matrix.blockDiagonal Q_n).trace.re := by
  have hcoord (n : Fin N) (m : Fin M) :
      Integrable (fun ω ↦ ‖downlinkReconstructed u (G ω) (q_DL ω) n m‖ ^ 2) P ∧
        ∫ ω, ‖downlinkReconstructed u (G ω) (q_DL ω) n m‖ ^ 2 ∂P =
          ‖u n m‖ ^ 2 * (∫ ω, (G ω) ^ 2 ∂P) + (Q_n n m m).re := by
    obtain ⟨hq1, hqm, hq2, hqn⟩ := integral_zero_and_norm_sq_of_properComplex hQ hq n m
    let L : ℂ →L[ℝ] ℝ := (u n m).re • Complex.reCLM + (u n m).im • Complex.imCLM
    have hL (z : ℂ) : L z = (u n m * star z).re := by
      simp only [L, add_apply, smul_apply, smul_eq_mul, Complex.reCLM_apply,
        Complex.imCLM_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hm_q : Measurable (fun z : Fin M × Fin N → ℂ ↦ (u n m * star (z (m, n))).re) := by
      fun_prop
    have hcomp : IndepFun G (fun ω ↦ (u n m * star (q_DL ω n m)).re) P :=
      hind.comp measurable_id hm_q
    have hq_re : Integrable (fun ω ↦ (u n m * star (q_DL ω n m)).re) P := by
      simpa only [hL] using L.integrable_comp hq1
    have hc_int : Integrable (fun ω ↦ 2 * (G ω * (u n m * star (q_DL ω n m)).re)) P :=
      (IndepFun.integrable_mul hcomp hG1 hq_re).const_mul 2
    have hc0 : ∫ ω, 2 * (G ω * (u n m * star (q_DL ω n m)).re) ∂P = 0 := by
      rw [integral_const_mul, IndepFun.integral_fun_mul_eq_mul_integral hcomp
        hG1.aestronglyMeasurable hq_re.aestronglyMeasurable,
        show ∫ ω, (u n m * star (q_DL ω n m)).re ∂P = 0 by
          simpa only [hL] using (L.integral_comp_comm hq1).trans (by rw [hqm, map_zero]),
        mul_zero, mul_zero]
    have hfg : (fun ω ↦ ‖(G ω : ℂ) * u n m‖ ^ 2) = fun ω ↦ ‖u n m‖ ^ 2 * (G ω) ^ 2 := by
      funext ω; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
    have hsq1 : Integrable (fun ω ↦ ‖(G ω : ℂ) * u n m‖ ^ 2) P := by
      rw [hfg]; exact hG2.const_mul _
    have hexp (ω : Ω) : ‖downlinkReconstructed u (G ω) (q_DL ω) n m‖ ^ 2 =
        ‖(G ω : ℂ) * u n m‖ ^ 2 + ‖q_DL ω n m‖ ^ 2 +
          2 * (G ω * (u n m * star (q_DL ω n m)).re) := by
      have hre : ((G ω : ℂ) * u n m * (starRingEnd ℂ) (q_DL ω n m)).re =
          G ω * (u n m * star (q_DL ω n m)).re := by
        rw [mul_assoc, Complex.re_ofReal_mul, Complex.star_def]
      simpa only [Complex.normSq_eq_norm_sq, downlinkReconstructed_apply,
        downlinkBeamformed_apply, Pi.add_apply, hre] using
        Complex.normSq_add ((G ω : ℂ) * u n m) (q_DL ω n m)
    have hi1 := integral_add (hsq1.add hq2) hc_int; have hi2 := integral_add hsq1 hq2
    simp only [Pi.add_apply] at hi1 hi2
    refine ⟨by simp_rw [hexp]; exact (hsq1.add hq2).add hc_int, ?_⟩
    simp_rw [hexp]; rw [hi1, hi2, hc0, add_zero, hqn, hfg, integral_const_mul]
  rw [downlinkTransmitPower_def]
  have hsum (n : Fin N) : ∫ ω, vecNormSq (downlinkReconstructed u (G ω) (q_DL ω) n) ∂P =
      vecNormSq (u n) * (∫ ω, (G ω) ^ 2 ∂P) + (Q_n n).trace.re := by
    simp only [vecNormSq_def]; rw [MeasureTheory.integral_finsetSum _ fun m _ ↦ (hcoord n m).1]
    simp_rw [(hcoord n _).2, Finset.sum_add_distrib, ← Finset.sum_mul, ← (hQ n).complex_trace_re]
  simp_rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, ← vecNormSq_stackVec,
    Matrix.trace_blockDiagonal, Complex.re_sum]

/-- Specialization of `downlinkTransmitPower_eq` to `G ~ N(0, 1)`. -/
theorem downlinkTransmitPower_eq_of_hasLaw_gaussianReal {P : Measure Ω} [IsProbabilityMeasure P]
    (u : Fin N → Fin M → ℂ) {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) P)
    {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ} (hQ : ∀ n, IsPosDiag (Q_n n))
    {q_DL : Ω → Fin N → Fin M → ℂ} (hq : HasLaw (fun ω ↦ stackVec (q_DL ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (Matrix.blockDiagonal Q_n)) P)
    (hind : IndepFun G (fun ω ↦ stackVec (q_DL ω)) P) :
    downlinkTransmitPower P u G q_DL =
      vecNormSq (stackVec u) + (Matrix.blockDiagonal Q_n).trace.re := by
  have hmem2 := hG.memLp (memLp_id_gaussianReal' 2 (by simp))
  rw [downlinkTransmitPower_eq u (hmem2.integrable one_le_two) hmem2.integrable_sq hQ hq hind,
    integral_sq_eq_one_of_gaussianReal hG, mul_one]

/-- Device-`k` scalar estimate `\eqref{eq: estimate G}`:
`G_hat_{i,k} = Re(b_{DL,k} * y_{DL,k})`. -/
def downlinkEstimate (b_DL y_DL : ℂ) : ℝ := (b_DL * y_DL).re
theorem downlinkEstimate_def (b_DL y_DL : ℂ) :
    downlinkEstimate b_DL y_DL = (b_DL * y_DL).re := by rfl

/-- Effective downlink noise (`cran4vfl.tex:525`). -/
def effectiveDownlinkNoise (b_DL : ℂ) (h_DL_stk q_DL_stk : Fin M × Fin N → ℂ) (z_DL : ℂ) : ℝ :=
  (b_DL * (star h_DL_stk ⬝ᵥ q_DL_stk + z_DL)).re
theorem effectiveDownlinkNoise_def (b_DL : ℂ) (h_DL_stk q_DL_stk : Fin M × Fin N → ℂ)
    (z_DL : ℂ) : effectiveDownlinkNoise b_DL h_DL_stk q_DL_stk z_DL =
      (b_DL * (star h_DL_stk ⬝ᵥ q_DL_stk + z_DL)).re := by rfl

/-- Effective downlink noise variance `\eqref{eq: downlink noise}`. -/
noncomputable def downlinkNoiseVar (b_DL : ℂ) (sigmaZSq : ℝ) (h_DL_stk : Fin M × Fin N → ℂ)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) : ℝ :=
  (‖b_DL‖ ^ 2 / 2) * (sigmaZSq + (star h_DL_stk ⬝ᵥ Q_DL *ᵥ h_DL_stk).re)
theorem downlinkNoiseVar_def (b_DL : ℂ) (sigmaZSq : ℝ) (h_DL_stk : Fin M × Fin N → ℂ)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    downlinkNoiseVar b_DL sigmaZSq h_DL_stk Q_DL =
      (‖b_DL‖ ^ 2 / 2) * (sigmaZSq + (star h_DL_stk ⬝ᵥ Q_DL *ᵥ h_DL_stk).re) := by rfl
theorem downlinkNoiseVar_nonneg (b_DL : ℂ) {sigmaZSq : ℝ} (hσ : 0 ≤ sigmaZSq)
    (h_DL_stk : Fin M × Fin N → ℂ) {Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hQ : Q_DL.PosSemidef) : 0 ≤ downlinkNoiseVar b_DL sigmaZSq h_DL_stk Q_DL :=
  mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two)
    (add_nonneg hσ (re_dotProduct_mulVec_nonneg hQ h_DL_stk))

/-- Signal-plus-noise decomposition `\eqref{eq: estimate G}` of the device downlink estimate. -/
theorem downlinkEstimate_eq_signal_add_noise (b_DL : ℂ) (G_val : ℝ)
    (h_DL u q_DL : Fin N → Fin M → ℂ) (z_DL : ℂ) :
    downlinkEstimate b_DL
        (downlinkReceivedSignal h_DL (downlinkReconstructed u G_val q_DL) z_DL) =
      (b_DL * (G_val : ℂ) * (star (stackVec h_DL) ⬝ᵥ stackVec u)).re +
        effectiveDownlinkNoise b_DL (stackVec h_DL) (stackVec q_DL) z_DL := by
  rw [downlinkReceivedSignal_eq_stacked, downlinkEstimate_def, effectiveDownlinkNoise_def,
    add_assoc, mul_add, Complex.add_re, mul_assoc]

/-- Exact Gaussian law of `effectiveDownlinkNoise` for independent proper complex Gaussians
`q_DL ~ CN(0, Q_DL)` and `z_DL ~ CN(0, σ_z^2)`. -/
theorem hasLaw_effectiveDownlinkNoise {P : Measure Ω} (b_DL : ℂ)
    {sigmaZSq : ℝ} (hσ : 0 ≤ sigmaZSq) (h_DL_stk : Fin M × Fin N → ℂ)
    {Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hQ : Q_DL.PosSemidef)
    {q_DL_stk : Ω → Fin M × Fin N → ℂ} {z_DL : Ω → ℂ}
    (hq : HasLaw q_DL_stk (TauCeti.Probability.properComplexGaussianMeasure 0 Q_DL) P)
    (hz : HasLaw (fun ω (_ : Fin 1) ↦ z_DL ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((sigmaZSq : ℂ) • 1)) P)
    (hqz : IndepFun q_DL_stk z_DL P) :
    HasLaw (fun ω ↦ effectiveDownlinkNoise b_DL h_DL_stk (q_DL_stk ω) (z_DL ω))
      (gaussianReal 0 (downlinkNoiseVar b_DL sigmaZSq h_DL_stk Q_DL).toNNReal) P := by
  let q_dir : Fin M × Fin N → ℂ := star b_DL • h_DL_stk
  let z_dir : Fin 1 → ℂ := fun _ ↦ star b_DL
  have hsum := hasLaw_add_re_dotProduct_properComplex hQ (sigmaZSq_one_posSemidef hσ) hq hz
    (hqz.comp measurable_id (Measurable.of_eval fun _ ↦ measurable_id)) 1 1 q_dir z_dir
  have hnorm : b_DL * star b_DL = ((‖b_DL‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hq_quad : (star q_dir ⬝ᵥ Q_DL *ᵥ q_dir).re =
      ‖b_DL‖ ^ 2 * (star h_DL_stk ⬝ᵥ Q_DL *ᵥ h_DL_stk).re := by
    rw [show star q_dir ⬝ᵥ Q_DL *ᵥ q_dir = ((‖b_DL‖ ^ 2 : ℝ) : ℂ) *
        (star h_DL_stk ⬝ᵥ Q_DL *ᵥ h_DL_stk) by
      rw [← hnorm]; simp only [q_dir, dotProduct, mulVec, Pi.star_apply, Pi.smul_apply,
        smul_eq_mul, star_mul', star_star]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
      Complex.re_ofReal_mul]
  have hz_quad : (star z_dir ⬝ᵥ ((sigmaZSq : ℂ) • 1) *ᵥ z_dir).re = ‖b_DL‖ ^ 2 * sigmaZSq := by
    simp only [z_dir, dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Pi.star_apply, star_star]
    rw [mul_left_comm, hnorm, mul_comm, Complex.re_ofReal_mul, Complex.ofReal_re]
  rwa [show (fun ω ↦ 1 * (star q_dir ⬝ᵥ q_DL_stk ω).re +
      1 * (star z_dir ⬝ᵥ (fun _ : Fin 1 ↦ z_DL ω)).re) =
      fun ω ↦ effectiveDownlinkNoise b_DL h_DL_stk (q_DL_stk ω) (z_DL ω) by
    funext ω; simp [q_dir, z_dir, dotProduct, mul_assoc, Finset.mul_sum,
      effectiveDownlinkNoise_def, mul_add],
    show 1 ^ 2 * ((star q_dir ⬝ᵥ Q_DL *ᵥ q_dir).re / 2) +
      1 ^ 2 * ((star z_dir ⬝ᵥ ((sigmaZSq : ℂ) • 1) *ᵥ z_dir).re / 2) =
      downlinkNoiseVar b_DL sigmaZSq h_DL_stk Q_DL by
    rw [hq_quad, hz_quad, downlinkNoiseVar_def]; ring] at hsum

/-- Mean zero and exact variance `\eqref{eq: downlink noise}` of `effectiveDownlinkNoise`. -/
theorem variance_effectiveDownlinkNoise {P : Measure Ω} (b_DL : ℂ)
    {sigmaZSq : ℝ} (hσ : 0 ≤ sigmaZSq) (h_DL_stk : Fin M × Fin N → ℂ)
    {Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hQ : Q_DL.PosSemidef)
    {q_DL_stk : Ω → Fin M × Fin N → ℂ} {z_DL : Ω → ℂ}
    (hq : HasLaw q_DL_stk (TauCeti.Probability.properComplexGaussianMeasure 0 Q_DL) P)
    (hz : HasLaw (fun ω (_ : Fin 1) ↦ z_DL ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((sigmaZSq : ℂ) • 1)) P)
    (hqz : IndepFun q_DL_stk z_DL P) : (∫ ω, effectiveDownlinkNoise b_DL h_DL_stk (q_DL_stk ω)
      (z_DL ω) ∂P = 0) ∧ Var[fun ω ↦ effectiveDownlinkNoise b_DL h_DL_stk (q_DL_stk ω)
      (z_DL ω); P] = downlinkNoiseVar b_DL sigmaZSq h_DL_stk Q_DL :=
  mean_zero_and_var_of_gaussianReal (downlinkNoiseVar_nonneg b_DL hσ h_DL_stk hQ)
    (hasLaw_effectiveDownlinkNoise b_DL hσ h_DL_stk hQ hq hz hqz)

/-! ### Downlink Fronthaul Capacity & Eq. (14) Discrepancy -/

/-- Sum of per-RRH downlink mutual-information compression capacities
`∑ n, log (|u_n u_n^H + Q_{DL,n}| / |Q_{DL,n}|)`. -/
noncomputable def downlinkPerServerCapSum (u : Fin N → Fin M → ℂ)
    (Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∑ n : Fin N, Real.log ((vecMulVec (u n) (star (u n)) + Q_n n).det.re / (Q_n n).det.re)
theorem downlinkPerServerCapSum_def (u : Fin N → Fin M → ℂ)
    (Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ) : downlinkPerServerCapSum u Q_n =
      ∑ n : Fin N, Real.log ((vecMulVec (u n) (star (u n)) + Q_n n).det.re / (Q_n n).det.re) :=
  by rfl

/-- Joint stacked rank-one log-determinant expression `log (|u u^H + Q_{DL}| / |Q_{DL}|)`
written in `\eqref{eq: downlink capacity constraint}`. -/
noncomputable def downlinkJointCap (u : Fin N → Fin M → ℂ)
    (Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Real.log ((vecMulVec (stackVec u) (star (stackVec u)) + Matrix.blockDiagonal Q_n).det.re /
    (Matrix.blockDiagonal Q_n).det.re)
theorem downlinkJointCap_def (u : Fin N → Fin M → ℂ)
    (Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ) : downlinkJointCap u Q_n =
      Real.log ((vecMulVec (stackVec u) (star (stackVec u)) + Matrix.blockDiagonal Q_n).det.re /
        (Matrix.blockDiagonal Q_n).det.re) := by rfl

/-- Exact rank-1 evaluation of the per-RRH downlink capacity sum. -/
theorem downlinkPerServerCapSum_eq_log_one_add (u : Fin N → Fin M → ℂ)
    {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ} (hQ : ∀ n, IsPosDiag (Q_n n)) :
    downlinkPerServerCapSum u Q_n =
      ∑ n : Fin N, Real.log (1 + (star (u n) ⬝ᵥ (Q_n n)⁻¹ *ᵥ (u n)).re) := by
  rw [downlinkPerServerCapSum_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [re_det_div_vecMulVec_add_posDef (hQ n).posDef (u n)]

/-- Exact rank-1 evaluation of the stacked downlink capacity expression. -/
theorem downlinkJointCap_eq_log_one_add (u : Fin N → Fin M → ℂ)
    {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ} (hQ : ∀ n, IsPosDiag (Q_n n)) :
    downlinkJointCap u Q_n =
      Real.log (1 + ∑ n : Fin N, (star (u n) ⬝ᵥ (Q_n n)⁻¹ *ᵥ (u n)).re) := by
  rw [downlinkJointCap_def, re_det_div_vecMulVec_add_posDef (IsPosDiag.blockDiagonal hQ).posDef,
    inv_blockDiagonal_of_posDiag hQ, dotProduct_blockDiagonal_mulVec, Complex.re_sum]

/-- **Fischer's inequality for downlink capacity**: `downlinkJointCap ≤ downlinkPerServerCapSum`.
-/
theorem downlinkJointCap_le_perServerCapSum (u : Fin N → Fin M → ℂ)
    {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ} (hQ : ∀ n, IsPosDiag (Q_n n)) :
    downlinkJointCap u Q_n ≤ downlinkPerServerCapSum u Q_n := by
  let A := vecMulVec (stackVec u) (star (stackVec u)) + Matrix.blockDiagonal Q_n
  have hA_pd : A.PosDef := by
    have hpd := (IsPosDiag.blockDiagonal hQ).posDef.add_posSemidef
      (Matrix.posSemidef_vecMulVec_self_star (stackVec u)); rwa [add_comm] at hpd
  have hsub (n) : A.submatrix (fun m ↦ (m, n)) (fun m ↦ (m, n)) =
      vecMulVec (u n) (star (u n)) + Q_n n := by
    ext m₁ m₂; simp only [A, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.blockDiagonal_apply, ↓reduceIte, Matrix.vecMulVec_apply, Pi.star_apply,
      stackVec_apply]
  simpa only [downlinkJointCap_def, downlinkPerServerCapSum_def, hsub] using
    log_prod_det_div_of_fischer hA_pd hQ

private theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) : 1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have ha0 := hx a (Finset.mem_insert_self a s); have hs0 := Finset.sum_nonneg hxs
    have hm : (1 + x a) * (1 + ∑ i ∈ s, x i) ≤ (1 + x a) * ∏ i ∈ s, (1 + x i) :=
      mul_le_mul_of_nonneg_left (ih hxs) (by linarith)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]; nlinarith

/-- **Strict separation in `\eqref{eq: downlink capacity constraint}`**: whenever two distinct
edge servers have nonzero beamformers `u n₁ ≠ 0` and `u n₂ ≠ 0`,
`downlinkJointCap u Q_n < downlinkPerServerCapSum u Q_n`. -/
theorem downlinkJointCap_lt_perServerCapSum (u : Fin N → Fin M → ℂ)
    {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ} (hQ : ∀ n, IsPosDiag (Q_n n))
    {n₁ n₂ : Fin N} (hne : n₁ ≠ n₂) (hu₁ : u n₁ ≠ 0) (hu₂ : u n₂ ≠ 0) :
    downlinkJointCap u Q_n < downlinkPerServerCapSum u Q_n := by
  classical
  let x : Fin N → ℝ := fun n ↦ (star (u n) ⬝ᵥ (Q_n n)⁻¹ *ᵥ (u n)).re
  have hx_nn (n) : 0 ≤ x n := re_dotProduct_mulVec_nonneg (hQ n).posDef.inv.posSemidef (u n)
  have hx₁ : 0 < x n₁ := (Complex.pos_iff.mp ((hQ n₁).posDef.inv.dotProduct_mulVec_pos hu₁)).1
  have hx₂ : 0 < x n₂ := (Complex.pos_iff.mp ((hQ n₂).posDef.inv.dotProduct_mulVec_pos hu₂)).1
  let s := ((Finset.univ : Finset (Fin N)).erase n₁).erase n₂
  have hn₂ : n₂ ∈ (Finset.univ : Finset (Fin N)).erase n₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ n₂⟩
  have hs0 : 0 ≤ ∑ n ∈ s, x n := Finset.sum_nonneg fun n _ ↦ hx_nn n
  have hmul : (1 + x n₁) * ((1 + x n₂) * (1 + ∑ n ∈ s, x n)) ≤
      (1 + x n₁) * ((1 + x n₂) * ∏ n ∈ s, (1 + x n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (one_add_sum_le_prod_one_add s fun n _ ↦ hx_nn n) (by linarith)) (by linarith)
  have hlt : 1 + (x n₁ + (x n₂ + ∑ n ∈ s, x n)) <
      (1 + x n₁) * ((1 + x n₂) * (1 + ∑ n ∈ s, x n)) := by
    nlinarith [mul_pos hx₁ hx₂, mul_nonneg (add_nonneg hx₁.le hx₂.le) hs0,
      mul_nonneg (mul_pos hx₁ hx₂).le hs0]
  have hstrict : 1 + ∑ n : Fin N, x n < ∏ n : Fin N, (1 + x n) := by
    rw [← Finset.add_sum_erase _ x (Finset.mem_univ n₁), ← Finset.add_sum_erase _ x hn₂,
      ← Finset.mul_prod_erase _ (fun n ↦ 1 + x n) (Finset.mem_univ n₁),
      ← Finset.mul_prod_erase _ (fun n ↦ 1 + x n) hn₂]
    exact hlt.trans_le hmul
  have hxsum : 0 ≤ ∑ n : Fin N, x n := Finset.sum_nonneg fun n _ ↦ hx_nn n
  have hlog := Real.log_lt_log (by linarith) hstrict
  rw [Real.log_prod fun n _ ↦ by linarith [hx_nn n]] at hlog
  rwa [downlinkJointCap_eq_log_one_add u hQ, downlinkPerServerCapSum_eq_log_one_add u hQ]

/-- **Counterexample to the equality in `\eqref{eq: downlink capacity constraint}`
(`cran4vfl.tex:502–503`)**: for `N = 2, M = 1`, `u = 1`, and `Q_n = I_1`,
`downlinkJointCap = log 3` while `downlinkPerServerCapSum = log 4`. -/
theorem exists_counterexample_downlink_capacity_eq :
    ∃ (u : Fin 2 → Fin 1 → ℂ) (Q_n : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ),
      (∀ n, IsPosDiag (Q_n n)) ∧ downlinkJointCap u Q_n = Real.log 3 ∧
      downlinkPerServerCapSum u Q_n = Real.log 4 ∧
      downlinkPerServerCapSum u Q_n ≠ downlinkJointCap u Q_n := by
  let u : Fin 2 → Fin 1 → ℂ := fun _ _ ↦ 1
  let Q_n : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  have hjoint : downlinkJointCap u Q_n = Real.log 3 := by
    have hdet :
        (vecMulVec (stackVec u) (star (stackVec u)) + Matrix.blockDiagonal Q_n).det = 3 := by
      rw [det_finOneProdTwo]; simp [u, Q_n, Matrix.blockDiagonal_apply,
        Matrix.vecMulVec_apply]; norm_num
    rw [downlinkJointCap_def, hdet, Matrix.det_blockDiagonal]; simp [Q_n]
  have hsum : downlinkPerServerCapSum u Q_n = Real.log 4 := by
    rw [downlinkPerServerCapSum_def, Fin.sum_univ_two]
    have h1 (n : Fin 2) : (vecMulVec (u n) (star (u n)) + Q_n n).det.re / (Q_n n).det.re = 2 := by
      simp [u, Q_n, Matrix.det_unique, Matrix.vecMulVec_apply]; norm_num
    simp only [h1]; rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  refine ⟨u, Q_n, fun n ↦ (isPosDiag_complex_iff (Q_n n)).mpr ⟨fun _ ↦ by simp [Q_n],
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩, hjoint, hsum, ?_⟩
  rw [hjoint, hsum]; exact (Real.log_lt_log (by norm_num) (by norm_num)).ne'

end Downlink

end Papers.arxiv_2305_06279
