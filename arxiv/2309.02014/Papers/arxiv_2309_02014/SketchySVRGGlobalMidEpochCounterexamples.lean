module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02014.SketchySVRGGlobal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Mid-Epoch Preconditioner Update Counterexamples (`¬ hU`, `U = Set.univ`)

Compiled-source counterexamples showing that intra-epoch preconditioner constancy (`hU`) is
mathematically necessary for `lem:sksvrg_out_contract`, `thm:conv_SketchySVRG`, and the fast
ridge regression corollary in `theory.tex` (`arXiv:2309.02014`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `svrgOutContract_midEpochUpdate_counterexample`
* `thmConvSketchySVRG_midEpochUpdate_counterexample`
* `convSketchySVRGQuadratic_midEpochUpdate_counterexample`
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

section MidEpochUpdateCounterexamples

private lemma mid_innerSeq_zero {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (m s : ℕ) (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (wHat : EuclideanSpace ℝ (Fin p)) (B : Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) :
    sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ 0 =
      { w := wHat, precond := P₀, η := η₀ } := rfl

private lemma mid_innerSeq_succ {n p : ℕ} (U : Set ℕ)
    (updP : ℕ → EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (getLR : ℕ → Matrix (Fin p) (Fin p) ℝ → ℝ)
    (gF : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (m s : ℕ) (gFull : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (wHat : EuclideanSpace ℝ (Fin p)) (B : Fin m → Finset (Fin n))
    (P₀ : Matrix (Fin p) (Fin p) ℝ) (η₀ : ℝ) (k : ℕ) :
    sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ (k + 1) =
      let prev := sketchySVRGInnerStateSeq U updP getLR gF m s gFull wHat B P₀ η₀ k
      if hk : k < m then
        let P' := @ite _ (m * s + k ∈ U) (Classical.propDecidable _)
          (updP (m * s + k) prev.w) prev.precond
        let η' := @ite _ (m * s + k ∈ U) (Classical.propDecidable _)
          (getLR (m * s + k) P') prev.η
        { w := prev.w - η' • P'⁻¹.toEuclideanLin
            (svrgGradEst gF (fun _ ↦ gFull wHat) (B ⟨k, hk⟩) prev.w wHat),
          precond := P', η := η' }
      else prev := rfl

private lemma mid_ridge_comp_eq_quad {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (ν : ℝ) (i : Fin n) (w : EuclideanSpace ℝ (Fin p)) :
    (1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2 =
      quadraticObj (vecMulVec (A i) (A i) + ν • (1 : Matrix (Fin p) (Fin p) ℝ))
        (-(y i) • WithLp.toLp 2 (A i)) ((1 / 2 : ℝ) * y i ^ 2) w := by
  have h1 : quadNormSq (vecMulVec (A i) (A i)) w = ((A *ᵥ w.ofLp) i) ^ 2 := by
    rw [quadNormSq_eq_dotProduct]
    have hmul : vecMulVec (A i) (A i) *ᵥ w.ofLp = (A i ⬝ᵥ w.ofLp) • A i := by
      ext j
      simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm w.ofLp (A i), ← sq]; rfl
  have h2 : ⟪-(y i) • WithLp.toLp 2 (A i), w⟫_ℝ = -(y i * (A *ᵥ w.ofLp) i) := by
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
    simp [mulVec, dotProduct, mul_comm]
  rw [quadraticObj_def, ← quadNormSq_def, quadNormSq_add_left, quadNormSq_smul_left,
    quadNormSq_one, h1, h2]; ring

private lemma mid_ridge_full_eq_quad {n p : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (ν : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ((1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2) =
      quadraticObj ((n : ℝ)⁻¹ • (Aᵀ * A) + ν • (1 : Matrix (Fin p) (Fin p) ℝ))
        (-(n : ℝ)⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ y)) ((2 * (n : ℝ))⁻¹ * (y ⬝ᵥ y)) w := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : quadNormSq (Aᵀ * A) w = ∑ i : Fin n, ((A *ᵥ w.ofLp) i) ^ 2 := by
    rw [quadNormSq_eq_dotProduct, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [dotProduct, mulVec, sq]
  have h2 : ⟪-(n : ℝ)⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ y), w⟫_ℝ =
      -(n : ℝ)⁻¹ * ∑ i : Fin n, y i * (A *ᵥ w.ofLp) i := by
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct_mulVec, vecMul_transpose, neg_mul]
    simp [dotProduct, mulVec, mul_comm]
  rw [quadraticObj_def, ← quadNormSq_def, quadNormSq_add_left, quadNormSq_smul_left,
    quadNormSq_smul_left, quadNormSq_one, h1, h2]
  simp only [sub_sq, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, dotProduct]
  have h2sum : ∑ i : Fin n, 2 * (A *ᵥ w.ofLp) i * y i =
      2 * ∑ i : Fin n, y i * (A *ᵥ w.ofLp) i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hysq : ∑ i : Fin n, y i * y i = ∑ i : Fin n, y i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (y i)).symm
  rw [h2sum, hysq]; field_simp [hn_ne]; ring

private lemma mid_isUniformFintype_pi {ι α Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [MeasurableSpace Ω] {π : Ω → α} {μ : Measure Ω}
    (hπ : IsUniformFintype π μ) :
    IsUniformFintype (fun (ωs : ι → Ω) (i : ι) ↦ π (ωs i)) (Measure.pi fun _ : ι ↦ μ) := by
  have : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  refine isUniformFintype_iff.mpr ⟨fun f ↦ ?_, fun f ↦ ?_⟩ <;>
    have hpre : (fun (ωs : ι → Ω) i ↦ π (ωs i)) ⁻¹' {f} =
        Set.univ.pi fun i : ι ↦ π ⁻¹' {f i} := by ext ωs; simp [funext_iff]
  · rw [hpre]; exact MeasurableSet.univ_pi fun i ↦ hπ.measurable_preimage_singleton (f i)
  · rw [hpre, Measure.pi_pi]
    simp_rw [hπ.measure_preimage_singleton, Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, ← ENNReal.inv_pow, Nat.cast_pow]

private def rotPrecond (ζ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  if w = 0 then Matrix.diagonal ![2 / (1 - ζ), 2 / (1 + ζ)]
  else
    let u0 := w.ofLp 0 / ‖w‖
    let u1 := w.ofLp 1 / ‖w‖
    let c := 2 / (1 - ζ)
    let s := 2 / (1 + ζ)
    !![c * u0 ^ 2 + s * u1 ^ 2, (c - s) * u0 * u1;
       (c - s) * u0 * u1, c * u1 ^ 2 + s * u0 ^ 2]

private def rotPrecondInv (ζ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  if w = 0 then Matrix.diagonal ![(1 - ζ) / 2, (1 + ζ) / 2]
  else
    let u0 := w.ofLp 0 / ‖w‖
    let u1 := w.ofLp 1 / ‖w‖
    let a := (1 - ζ) / 2
    let b := (1 + ζ) / 2
    !![a * u0 ^ 2 + b * u1 ^ 2, (a - b) * u0 * u1;
       (a - b) * u0 * u1, a * u1 ^ 2 + b * u0 ^ 2]

private lemma rotPrecond_unit (w : EuclideanSpace ℝ (Fin 2)) :
    let u0 := if w = 0 then (1 : ℝ) else w.ofLp 0 / ‖w‖
    let u1 := if w = 0 then (0 : ℝ) else w.ofLp 1 / ‖w‖
    u0 ^ 2 + u1 ^ 2 = 1 := by
  by_cases hw : w = 0
  · simp [hw]
  · simp only [hw, ↓reduceIte]
    have hnorm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hsq : ‖w‖ ^ 2 = w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hnorm_ne)]

private lemma rotPrecond_eq_of_unit {ζ : ℝ} (w : EuclideanSpace ℝ (Fin 2)) :
    let u0 := if w = 0 then (1 : ℝ) else w.ofLp 0 / ‖w‖
    let u1 := if w = 0 then (0 : ℝ) else w.ofLp 1 / ‖w‖
    let c := 2 / (1 - ζ)
    let s := 2 / (1 + ζ)
    let a := (1 - ζ) / 2
    let b := (1 + ζ) / 2
    rotPrecond ζ w = !![c * u0 ^ 2 + s * u1 ^ 2, (c - s) * u0 * u1;
      (c - s) * u0 * u1, c * u1 ^ 2 + s * u0 ^ 2] ∧
    rotPrecondInv ζ w = !![a * u0 ^ 2 + b * u1 ^ 2, (a - b) * u0 * u1;
      (a - b) * u0 * u1, a * u1 ^ 2 + b * u0 ^ 2] := by
  by_cases hw : w = 0
  · constructor
    · rw [rotPrecond, ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hw]
    · rw [rotPrecondInv, ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hw]
  · constructor
    · rw [rotPrecond, ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      simp only [hw, ↓reduceIte]
    · rw [rotPrecondInv, ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      simp only [hw, ↓reduceIte]

private lemma rotPrecond_inv_eq {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (rotPrecond ζ w)⁻¹ = rotPrecondInv ζ w := by
  have h1m : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.ne'
  have h1p : 1 + ζ ≠ 0 := by linarith [hζ0]
  obtain ⟨hP, hQ⟩ := rotPrecond_eq_of_unit (ζ := ζ) w
  have hu : (if w = 0 then (1 : ℝ) else w.ofLp 0 / ‖w‖) ^ 2 +
      (if w = 0 then (0 : ℝ) else w.ofLp 1 / ‖w‖) ^ 2 = 1 := rotPrecond_unit w
  dsimp only at hP hQ
  set u0 : ℝ := if w = 0 then (1 : ℝ) else w.ofLp 0 / ‖w‖
  set u1 : ℝ := if w = 0 then (0 : ℝ) else w.ofLp 1 / ‖w‖
  have hu' : u0 ^ 2 + u1 ^ 2 = 1 := hu
  set c : ℝ := 2 / (1 - ζ)
  set s : ℝ := 2 / (1 + ζ)
  set a : ℝ := (1 - ζ) / 2
  set b : ℝ := (1 + ζ) / 2
  have hca : c * a = 1 := by dsimp only [c, a]; field_simp [h1m]
  have hsb : s * b = 1 := by dsimp only [s, b]; field_simp [h1p]
  apply Matrix.inv_eq_right_inv
  rw [hP, hQ]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq]
    calc (c * u0 ^ 2 + s * u1 ^ 2) * (a * u0 ^ 2 + b * u1 ^ 2) +
          (c - s) * u0 * u1 * ((a - b) * u0 * u1)
        = (c * a) * u0 ^ 2 * (u0 ^ 2 + u1 ^ 2) + (s * b) * u1 ^ 2 * (u0 ^ 2 + u1 ^ 2) := by ring
      _ = 1 * u0 ^ 2 * 1 + 1 * u1 ^ 2 * 1 := by rw [hca, hsb, hu']
      _ = 1 := by simpa using hu'
  · change _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    calc (c * u0 ^ 2 + s * u1 ^ 2) * ((a - b) * u0 * u1) +
          (c - s) * u0 * u1 * (a * u1 ^ 2 + b * u0 ^ 2)
        = (c * a - s * b) * u0 * u1 * (u0 ^ 2 + u1 ^ 2) := by ring
      _ = 0 := by rw [hca, hsb]; ring
  · change _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    calc (c - s) * u0 * u1 * (a * u0 ^ 2 + b * u1 ^ 2) +
          (c * u1 ^ 2 + s * u0 ^ 2) * ((a - b) * u0 * u1)
        = (c * a - s * b) * u0 * u1 * (u0 ^ 2 + u1 ^ 2) := by ring
      _ = 0 := by rw [hca, hsb]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq]
    calc (c - s) * u0 * u1 * ((a - b) * u0 * u1) +
          (c * u1 ^ 2 + s * u0 ^ 2) * (a * u1 ^ 2 + b * u0 ^ 2)
        = (c * a) * u1 ^ 2 * (u0 ^ 2 + u1 ^ 2) + (s * b) * u0 ^ 2 * (u0 ^ 2 + u1 ^ 2) := by ring
      _ = 1 * u1 ^ 2 * 1 + 1 * u0 ^ 2 * 1 := by rw [hca, hsb, hu']
      _ = 1 := by simpa [add_comm] using hu'

private lemma rotPrecond_props {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (rotPrecond ζ w).PosDef ∧
      IsSpectralApprox ζ (rotPrecond ζ w) ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (rotPrecond ζ w)⁻¹.toEuclideanLin ((2 : ℝ) • w) = (1 - ζ) • w ∧
      (∀ d : EuclideanSpace ℝ (Fin 2),
        ‖(rotPrecond ζ w)⁻¹.toEuclideanLin
          (WithLp.toLp 2 (![d.ofLp 0, -d.ofLp 1] : Fin 2 → ℝ))‖ ^ 2 +
        ‖(rotPrecond ζ w)⁻¹.toEuclideanLin
          (WithLp.toLp 2 (![d.ofLp 1, d.ofLp 0] : Fin 2 → ℝ))‖ ^ 2 =
        ((1 + ζ ^ 2) / 2) * ‖d‖ ^ 2) := by
  have h1m : 0 < 1 - ζ := sub_pos.mpr hζ1
  have h1p : 0 < 1 + ζ := by linarith
  obtain ⟨hP, hQ⟩ := rotPrecond_eq_of_unit (ζ := ζ) w
  have hu := rotPrecond_unit w
  dsimp only at hP hQ hu
  set u0 : ℝ := if w = 0 then (1 : ℝ) else w.ofLp 0 / ‖w‖
  set u1 : ℝ := if w = 0 then (0 : ℝ) else w.ofLp 1 / ‖w‖
  set c : ℝ := 2 / (1 - ζ)
  set s : ℝ := 2 / (1 + ζ)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hP_sym : (rotPrecond ζ w).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hP]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP_pd : (rotPrecond ζ w).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hP_sym fun x hx ↦ ?_
    have hx_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
    have hquad : x ⬝ᵥ rotPrecond ζ w *ᵥ x =
        c * (u0 * x 0 + u1 * x 1) ^ 2 + s * (-u1 * x 0 + u0 * x 1) ^ 2 := by
      rw [hP, dotProduct, Fin.sum_univ_two]
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hsum_sq : (u0 * x 0 + u1 * x 1) ^ 2 + (-u1 * x 0 + u0 * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      calc (u0 * x 0 + u1 * x 1) ^ 2 + (-u1 * x 0 + u0 * x 1) ^ 2
          = (u0 ^ 2 + u1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = x 0 ^ 2 + x 1 ^ 2 := by rw [hu, one_mul]
    rw [star_trivial, hquad]
    have hlow : min c s * (x 0 ^ 2 + x 1 ^ 2) ≤
        c * (u0 * x 0 + u1 * x 1) ^ 2 + s * (-u1 * x 0 + u0 * x 1) ^ 2 := by
      rw [← hsum_sq, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    exact lt_of_lt_of_le (mul_pos (lt_min hc_pos hs_pos) hx_pos) hlow
  have happrox :
      IsSpectralApprox ζ (rotPrecond ζ w) ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [isSpectralApprox_iff]
    refine ⟨hζ0, hζ1, Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
          transpose_smul, transpose_smul, transpose_one, hP]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      · have hq : x ⬝ᵥ
            ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 - ζ) • rotPrecond ζ w) *ᵥ x =
            (2 - (1 - ζ) * c) * (u0 * x 0 + u1 * x 1) ^ 2 +
              (2 - (1 - ζ) * s) * (-u1 * x 0 + u0 * x 1) ^ 2 := by
          rw [sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, hP, dotProduct_sub,
            dotProduct_smul, dotProduct_smul, dotProduct, Fin.sum_univ_two]
          simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
          have hsq : u0 ^ 2 * x 0 ^ 2 + u1 ^ 2 * x 0 ^ 2 = x 0 ^ 2 := by
            calc u0 ^ 2 * x 0 ^ 2 + u1 ^ 2 * x 0 ^ 2 = (u0 ^ 2 + u1 ^ 2) * x 0 ^ 2 := by ring
              _ = x 0 ^ 2 := by rw [hu, one_mul]
          have hsq1 : u0 ^ 2 * x 1 ^ 2 + u1 ^ 2 * x 1 ^ 2 = x 1 ^ 2 := by
            calc u0 ^ 2 * x 1 ^ 2 + u1 ^ 2 * x 1 ^ 2 = (u0 ^ 2 + u1 ^ 2) * x 1 ^ 2 := by ring
              _ = x 1 ^ 2 := by rw [hu, one_mul]
          linarith
        have h1 : 2 - (1 - ζ) * c = 0 := by dsimp only [c]; field_simp [h1m.ne']; ring
        have h2 : 0 ≤ 2 - (1 - ζ) * s := by
          dsimp only [s]; rw [sub_nonneg, mul_div_assoc', div_le_iff₀ h1p]; nlinarith
        rw [star_trivial, hq, h1, zero_mul, zero_add]
        exact mul_nonneg h2 (sq_nonneg _)
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
          transpose_smul, transpose_smul, transpose_one, hP]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      · have hq : x ⬝ᵥ
            ((1 + ζ) • rotPrecond ζ w - (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x =
            ((1 + ζ) * c - 2) * (u0 * x 0 + u1 * x 1) ^ 2 +
              ((1 + ζ) * s - 2) * (-u1 * x 0 + u0 * x 1) ^ 2 := by
          rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hP, dotProduct_sub,
            dotProduct_smul, dotProduct_smul, dotProduct, Fin.sum_univ_two]
          simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
          have hsq : u0 ^ 2 * x 0 ^ 2 + u1 ^ 2 * x 0 ^ 2 = x 0 ^ 2 := by
            calc u0 ^ 2 * x 0 ^ 2 + u1 ^ 2 * x 0 ^ 2 = (u0 ^ 2 + u1 ^ 2) * x 0 ^ 2 := by ring
              _ = x 0 ^ 2 := by rw [hu, one_mul]
          have hsq1 : u0 ^ 2 * x 1 ^ 2 + u1 ^ 2 * x 1 ^ 2 = x 1 ^ 2 := by
            calc u0 ^ 2 * x 1 ^ 2 + u1 ^ 2 * x 1 ^ 2 = (u0 ^ 2 + u1 ^ 2) * x 1 ^ 2 := by ring
              _ = x 1 ^ 2 := by rw [hu, one_mul]
          linarith
        have h1 : 0 ≤ (1 + ζ) * c - 2 := by
          dsimp only [c]; rw [sub_nonneg, mul_div_assoc', le_div_iff₀ h1m]; nlinarith
        have h2 : (1 + ζ) * s - 2 = 0 := by dsimp only [s]; field_simp [h1p.ne']; ring
        rw [star_trivial, hq, h2, zero_mul, add_zero]
        exact mul_nonneg h1 (sq_nonneg _)
  have hinv := rotPrecond_inv_eq hζ0 hζ1 w
  have hQ_w : (rotPrecond ζ w)⁻¹.toEuclideanLin ((2 : ℝ) • w) = (1 - ζ) • w := by
    rw [hinv, hQ]
    by_cases hw : w = 0
    · simp [hw]
    · ext j
      have hu0 : u0 = w.ofLp 0 / ‖w‖ := ite_eq_right_iff.mpr fun h ↦ (hw h).elim
      have hu1 : u1 = w.ofLp 1 / ‖w‖ := ite_eq_right_iff.mpr fun h ↦ (hw h).elim
      have hw0 : u0 * w.ofLp 1 = u1 * w.ofLp 0 := by rw [hu0, hu1]; ring
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul,
        mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      fin_cases j
      · simp only [Fin.mk_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        calc ((1 - ζ) / 2 * u0 ^ 2 + (1 + ζ) / 2 * u1 ^ 2) * (2 * w.ofLp 0) +
              ((1 - ζ) / 2 - (1 + ζ) / 2) * u0 * u1 * (2 * w.ofLp 1)
            = (1 - ζ) * (u0 ^ 2 + u1 ^ 2) * w.ofLp 0 +
              2 * ζ * u1 * (u1 * w.ofLp 0 - u0 * w.ofLp 1) := by ring
          _ = (1 - ζ) * w.ofLp 0 := by rw [hu, hw0, sub_self]; ring
      · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        calc ((1 - ζ) / 2 - (1 + ζ) / 2) * u0 * u1 * (2 * w.ofLp 0) +
              ((1 - ζ) / 2 * u1 ^ 2 + (1 + ζ) / 2 * u0 ^ 2) * (2 * w.ofLp 1)
            = (1 - ζ) * (u0 ^ 2 + u1 ^ 2) * w.ofLp 1 +
              2 * ζ * u0 * (u0 * w.ofLp 1 - u1 * w.ofLp 0) := by ring
          _ = (1 - ζ) * w.ofLp 1 := by rw [hu, hw0, sub_self]; ring
  have hQ_frob : ∀ d : EuclideanSpace ℝ (Fin 2),
      ‖(rotPrecond ζ w)⁻¹.toEuclideanLin
        (WithLp.toLp 2 (![d.ofLp 0, -d.ofLp 1] : Fin 2 → ℝ))‖ ^ 2 +
      ‖(rotPrecond ζ w)⁻¹.toEuclideanLin
        (WithLp.toLp 2 (![d.ofLp 1, d.ofLp 0] : Fin 2 → ℝ))‖ ^ 2 =
      ((1 + ζ ^ 2) / 2) * ‖d‖ ^ 2 := by
    intro d
    rw [hinv, hQ, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    set q00 := (1 - ζ) / 2 * u0 ^ 2 + (1 + ζ) / 2 * u1 ^ 2
    set q01 := ((1 - ζ) / 2 - (1 + ζ) / 2) * u0 * u1
    set q11 := (1 - ζ) / 2 * u1 ^ 2 + (1 + ζ) / 2 * u0 ^ 2
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hfro : q00 ^ 2 + 2 * q01 ^ 2 + q11 ^ 2 = (1 + ζ ^ 2) / 2 := by
      dsimp only [q00, q01, q11]
      have hsq2 : (u0 ^ 2 + u1 ^ 2) ^ 2 = 1 := by rw [hu, one_pow]
      nlinarith [sq_nonneg u0, sq_nonneg u1]
    have hexp :
        ((q00 * d.ofLp 0 + q01 * (-d.ofLp 1)) ^ 2 + (q01 * d.ofLp 0 + q11 * (-d.ofLp 1)) ^ 2) +
        ((q00 * d.ofLp 1 + q01 * d.ofLp 0) ^ 2 + (q01 * d.ofLp 1 + q11 * d.ofLp 0) ^ 2) =
        (q00 ^ 2 + 2 * q01 ^ 2 + q11 ^ 2) * (d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2) := by ring
    rw [hexp, hfro]
  exact ⟨hP_pd, happrox, hQ_w, hQ_frob⟩

private noncomputable def fourSampleA : Matrix (Fin 4) (Fin 2) ℝ :=
  ![![Real.sqrt 2, 0], ![0, Real.sqrt 2], ![1, 1], ![1, -1]]

private noncomputable def fourSampleComp (i : Fin 4) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((fourSampleA *ᵥ w.ofLp) i - 0) ^ 2 + (1 / 2 : ℝ) * ‖w‖ ^ 2

private noncomputable def fourSampleObj (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 : ℝ)⁻¹ * ∑ i : Fin 4, fourSampleComp i w

private noncomputable def fourSampleCompGrad (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := gradient (fourSampleComp i) x

private noncomputable def fourSampleObjGrad (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := gradient fourSampleObj x

private noncomputable def fourSampleUpdP (ζ : ℝ) (_ : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ := rotPrecond ζ w

private def fourSampleEmb : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide)

private noncomputable def fourSampleEta (ζ : ℝ) : ℝ :=
  1 / (8 * precondSmoothConst 4 2 1 1 2 ζ)

private noncomputable def fourSampleGetLR (ζ : ℝ) (_ : ℕ) (_ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  fourSampleEta ζ

private noncomputable def fourSampleP0 : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1

private lemma exists_fourSample_uniform {m : ℕ} (hm : 0 < m) :
    ∃ (_ : MeasurableSpace (EpochSample 4 m)) (μ : Measure (EpochSample 4 m)),
      IsUniformFintype id μ := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let mSpace : MeasurableSpace (EpochSample 4 m) := ⊤
  let _ : MeasurableSingletonClass (EpochSample 4 m) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ, _, hπ⟩ := @exists_isUniformFintype _ _ _ mSpace ‹_›
  exact ⟨mSpace, μ, hπ⟩

private lemma fourSampleA_props :
    (fourSampleAᵀ * fourSampleA = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ i : Fin 4, ridgeLeverageScore fourSampleA 1 i = 1 / 4) ∧
    (effectiveDim fourSampleA 1 = 1) ∧
    (ridgeLeverageCoherence fourSampleA 1 = 1) ∧
    (hessianDissim fourSampleComp Set.univ ≤ 2) := by
  have hAtA : fourSampleAᵀ * fourSampleA = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext j k
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases j <;> fin_cases k <;> simp [fourSampleA] <;>
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hM : fourSampleAᵀ * fourSampleA + (((4 : ℕ) : ℝ) * 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hAtA, ← add_smul]; norm_num
  have hMinv : (fourSampleAᵀ * fourSampleA +
      (((4 : ℕ) : ℝ) * 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hM, inv_smul_posDef_real (PosDef.one (n := Fin 2) (R := ℝ)) (by norm_num), inv_one]
    norm_num
  have hrow (i : Fin 4) : ridgeLeverageScore fourSampleA 1 i = 1 / 4 := by
    rw [ridgeLeverageScore_eq_inv (by decide) one_pos i, hMinv, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct (fourSampleA i) (fourSampleA i) = 2 := by
      rw [dotProduct, Fin.sum_univ_two]
      fin_cases i <;> simp [fourSampleA] <;>
        nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hdot]; norm_num
  have heff : effectiveDim fourSampleA 1 = 1 := by
    rw [effectiveDim_def, Fin.sum_univ_four]; simp only [hrow]; norm_num
  have hmax : maxRidgeLeverageScore fourSampleA 1 = 1 / 4 :=
    le_antisymm ((maxRidgeLeverageScore_le_iff (by decide)).mpr fun i ↦ (hrow i).le)
      ((hrow 0).symm.trans_le (ridgeLeverageScore_le_maxRidgeLeverageScore fourSampleA 1 0))
  have hco : ridgeLeverageCoherence fourSampleA 1 = 1 := by
    rw [ridgeLeverageCoherence_def, heff, hmax]; norm_num
  have hdiss : hessianDissim fourSampleComp Set.univ ≤ 2 := by
    have hdiff (i : Fin 4) : Differentiable ℝ (fourSampleComp i) := fun w ↦ by
      rw [show fourSampleComp i =
          quadraticObj (vecMulVec (fourSampleA i) (fourSampleA i) + 1) 0 0 from
        funext fun x ↦ by simpa [fourSampleComp] using mid_ridge_comp_eq_quad fourSampleA 0 1 i x]
      exact (hasFDerivAt_quadraticObj (by
        rw [Matrix.IsSymm, transpose_add, Matrix.transpose_vecMulVec, transpose_one]) 0 0 w
        ).differentiableAt
    have hgdiff (i : Fin 4) (w : EuclideanSpace ℝ (Fin 2)) :
        DifferentiableAt ℝ (gradient (fourSampleComp i)) w := by
      have hQ : (vecMulVec (fourSampleA i) (fourSampleA i) +
          (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
        rw [Matrix.IsSymm, transpose_add, Matrix.transpose_vecMulVec, transpose_one]
      rw [show fourSampleComp i =
          quadraticObj (vecMulVec (fourSampleA i) (fourSampleA i) + 1) 0 0 from
        funext fun x ↦ by simpa [fourSampleComp] using mid_ridge_comp_eq_quad fourSampleA 0 1 i x]
      have hfn : gradient (quadraticObj (vecMulVec (fourSampleA i) (fourSampleA i) + 1) 0 0) =
          fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
            (vecMulVec (fourSampleA i) (fourSampleA i) + 1) x :=
        funext fun x ↦ by simp [gradient_quadraticObj hQ]
      rw [hfn]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) _).differentiableAt
    have hH (i : Fin 4) (w : EuclideanSpace ℝ (Fin 2)) :
        Optimization.hessianMatrix (fourSampleComp i) w =
          vecMulVec (fourSampleA i) (fourSampleA i) + 1 := by
      rw [show fourSampleComp i =
          quadraticObj (vecMulVec (fourSampleA i) (fourSampleA i) + 1) 0 0 from
        funext fun x ↦ by simpa [fourSampleComp] using mid_ridge_comp_eq_quad fourSampleA 0 1 i x]
      exact hessianMatrix_quadraticObj (by
        rw [Matrix.IsSymm, transpose_add, Matrix.transpose_vecMulVec, transpose_one]) 0 0 w
    rw [hessianDissim_def]
    refine csSup_le (Set.Nonempty.image _ Set.univ_nonempty) ?_
    rintro _ ⟨w, _, rfl⟩
    rw [hessianDissimAt_eq_matrixDissim fourSampleComp hdiff (fun i ↦ hgdiff i w)]
    have havg : ((4 : ℝ)⁻¹ • ∑ i : Fin 4, Optimization.hessianMatrix (fourSampleComp i) w) =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp_rw [hH]
      have hsum : ∑ i : Fin 4, vecMulVec (fourSampleA i) (fourSampleA i) =
          fourSampleAᵀ * fourSampleA := by
        ext j k; simp [Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_four]
      rw [Finset.sum_add_distrib, hsum, hAtA, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul, smul_smul]
      norm_num
    have hle3 (i : Fin 4) :
        Optimization.hessianMatrix (fourSampleComp i) w ≤
          (1 + 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hH, Matrix.le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
          transpose_smul, transpose_one, transpose_add, Matrix.transpose_vecMulVec, transpose_one]
      · have hdot : fourSampleA i ⬝ᵥ fourSampleA i = 2 := by
          rw [dotProduct, Fin.sum_univ_two]
          fin_cases i <;> simp [fourSampleA] <;>
            nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hcs : (fourSampleA i ⬝ᵥ x) ^ 2 ≤ 2 * (x ⬝ᵥ x) := by
          rw [← hdot]; simp only [dotProduct, Fin.sum_univ_two]
          nlinarith [sq_nonneg (fourSampleA i 0 * x 1 - fourSampleA i 1 * x 0)]
        have hvm : vecMulVec (fourSampleA i) (fourSampleA i) *ᵥ x =
            (fourSampleA i ⬝ᵥ x) • fourSampleA i := by
          ext j; simp [mulVec, vecMulVec_apply, dotProduct, Fin.sum_univ_two]; ring
        rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, add_mulVec, one_mulVec,
          dotProduct_sub, dotProduct_smul, dotProduct_add, hvm, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, dotProduct_comm x (fourSampleA i)]
        nlinarith [hcs]
    have h1 := matrixDissim_le_one_add_div (n := 4) (p := 2)
      (H_comp := fun i ↦ Optimization.hessianMatrix (fourSampleComp i) w) (ν := 2) (L_max := 1)
      (by decide) (by norm_num) (by norm_num)
      (fun i ↦ by
        rw [hH, Matrix.IsSymm, transpose_add, Matrix.transpose_vecMulVec, transpose_one])
      havg.ge hle3
    linarith
  exact ⟨hAtA, hrow, heff, hco, hdiss⟩

private noncomputable def momentExcess (ρ β : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (ρ ^ 2 + β) * momentExcess ρ β j + β * (1 - ρ ^ j) ^ 2

private lemma fourSampleObj_eq_quadraticObj :
    fourSampleObj = quadraticObj ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := by
  have h1 := funext (mid_ridge_full_eq_quad (by decide) fourSampleA 0 1)
  have hQ : ((4 : ℕ) : ℝ)⁻¹ • (fourSampleAᵀ * fourSampleA) +
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [fourSampleA_props.1, smul_smul, ← add_smul]; norm_num
  have hb : -((4 : ℕ) : ℝ)⁻¹ • WithLp.toLp 2 (fourSampleAᵀ *ᵥ (0 : Fin 4 → ℝ)) = 0 := by
    ext i; simp
  have hc : (2 * ((4 : ℕ) : ℝ))⁻¹ * ((0 : Fin 4 → ℝ) ⬝ᵥ 0) = 0 := by simp
  have hF_eq : fourSampleObj = fun x ↦ ((4 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 4,
      ((1 / 2 : ℝ) * ((fourSampleA *ᵥ x.ofLp) i - (0 : Fin 4 → ℝ) i) ^ 2 +
        (1 / 2 : ℝ) * ‖x‖ ^ 2) := by ext x; simp [fourSampleObj, fourSampleComp]
  rw [hF_eq, h1, hQ, hb, hc]

private lemma fourSample_inner_step_moments {ζ η : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (e : Fin 2 ↪ Fin 4) (s m : ℕ) (wHat : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (η₀ : ℝ) (hk : k ≤ m) :
    let g := fun i x ↦ gradient (fourSampleComp i) x
    let g_full := fun x ↦ gradient fourSampleObj x
    let updP : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ w ↦ rotPrecond ζ w
    let getLR : ℕ → Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun _ _ ↦ η
    let ρ : ℝ := 1 - η * (1 - ζ)
    let β : ℝ := η ^ 2 * ((1 + ζ ^ 2) / 12)
    let seq := fun π : Fin m → Equiv.Perm (Fin 4) ↦
      (sketchySVRGInnerStateSeq Set.univ updP getLR g m s g_full wHat
        (fun j ↦ permBatch e (π j)) P₀ η₀ k).w
    (Fintype.card (Fin m → Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
        ∑ π : Fin m → Equiv.Perm (Fin 4), ⟪seq π, wHat⟫_ℝ = ρ ^ k * ‖wHat‖ ^ 2 ∧
    (Fintype.card (Fin m → Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
        ∑ π : Fin m → Equiv.Perm (Fin 4), ‖seq π‖ ^ 2 =
      (ρ ^ (2 * k) + momentExcess ρ β k) * ‖wHat‖ ^ 2 := by
  intro g g_full updP getLR ρ β
  have hF_quad : fourSampleObj = quadraticObj ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 :=
    fourSampleObj_eq_quadraticObj
  have hg_full_eq (w : EuclideanSpace ℝ (Fin 2)) : g_full w = (2 : ℝ) • w := by
    dsimp only [g_full]
    rw [hF_quad, gradient_quadraticObj (Matrix.isSymm_one.smul 2), add_zero]
    ext j; simp [Matrix.toEuclideanLin]
  have hg_comp_eq (i : Fin 4) (w : EuclideanSpace ℝ (Fin 2)) :
      g i w = (vecMulVec (fourSampleA i) (fourSampleA i) + 1).toEuclideanLin w := by
    have hcomp : fourSampleComp i =
        quadraticObj (vecMulVec (fourSampleA i) (fourSampleA i) + 1) 0 0 :=
      funext fun x ↦ by simpa [fourSampleComp] using mid_ridge_comp_eq_quad fourSampleA 0 1 i x
    dsimp only [g]
    rw [hcomp, gradient_quadraticObj (by
      rw [Matrix.IsSymm, transpose_add, Matrix.transpose_vecMulVec, transpose_one]), add_zero]
  have hg_diff_form (i : Fin 4) (w u : EuclideanSpace ℝ (Fin 2)) :
      (g i w - g i u) - (g_full w - g_full u) =
        WithLp.toLp 2 (match i with
          | 0 => ![(w - u).ofLp 0, -(w - u).ofLp 1]
          | 1 => ![-(w - u).ofLp 0, (w - u).ofLp 1]
          | 2 => ![(w - u).ofLp 1, (w - u).ofLp 0]
          | 3 => ![-(w - u).ofLp 1, -(w - u).ofLp 0]) := by
    rw [hg_comp_eq, hg_comp_eq, hg_full_eq, hg_full_eq]
    ext j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two, vecMulVec_apply, Matrix.add_apply,
      Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [fourSampleA] <;>
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hg_avg_zero (w u : EuclideanSpace ℝ (Fin 2)) :
      ((4 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 4, ((g i w - g i u) - (g_full w - g_full u)) = 0 := by
    have hsum : ∑ i : Fin 4, ((g i w - g i u) - (g_full w - g_full u)) = 0 := by
      ext j
      simp only [Fin.sum_univ_four, hg_diff_form, PiLp.add_apply, PiLp.zero_apply]
      fin_cases j <;> simp
    rw [hsum, smul_zero]
  have hstep_single (w : EuclideanSpace ℝ (Fin 2)) :
      let Q := (rotPrecond ζ w)⁻¹.toEuclideanLin
      let f := fun σ : Equiv.Perm (Fin 4) ↦
        w - η • Q (svrgGradEst g (fun _ ↦ g_full wHat) (permBatch e σ) w wHat)
      (Fintype.card (Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin 4), ⟪f σ, wHat⟫_ℝ = ρ * ⟪w, wHat⟫_ℝ ∧
      (Fintype.card (Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin 4), ‖f σ‖ ^ 2 =
        ρ ^ 2 * ‖w‖ ^ 2 + β * (‖w‖ ^ 2 - 2 * ⟪w, wHat⟫_ℝ + ‖wHat‖ ^ 2) := by
    intro Q f
    obtain ⟨_, _, hQ_w, hQ_frob⟩ := rotPrecond_props hζ0 hζ1 w
    let x_diff : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ (g i w - g i wHat) - (g_full w - g_full wHat)
    have hcardP : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Equiv.Perm (Fin 4)))
    have hf_decomp (σ : Equiv.Perm (Fin 4)) :
        f σ = ρ • w - η • Q (miniBatchAvg x_diff (permBatch e σ)) := by
      have hB : (permBatch e σ).Nonempty := ⟨σ (e 0), mem_permBatch_iff.mpr ⟨0, rfl⟩⟩
      have hsv : svrgGradEst g (fun _ ↦ g_full wHat) (permBatch e σ) w wHat =
          g_full w + miniBatchAvg x_diff (permBatch e σ) := by
        rw [svrgGradEst_def, minibatchGrad_def, minibatchGrad_def]
        have hsub : miniBatchAvg (fun i ↦ g i w) (permBatch e σ) -
            miniBatchAvg (fun i ↦ g i wHat) (permBatch e σ) =
            miniBatchAvg (fun i ↦ g i w - g i wHat) (permBatch e σ) :=
          (miniBatchAvg_sub _ _ _).symm
        have hsub2 : miniBatchAvg (fun i ↦ g i w - g i wHat) (permBatch e σ) -
            (g_full w - g_full wHat) = miniBatchAvg x_diff (permBatch e σ) := by
          rw [← miniBatchAvg_const hB (g_full w - g_full wHat), ← miniBatchAvg_sub]
        rw [hsub]
        calc miniBatchAvg (fun i ↦ g i w - g i wHat) (permBatch e σ) + g_full wHat
            = g_full w + (miniBatchAvg (fun i ↦ g i w - g i wHat) (permBatch e σ) -
                (g_full w - g_full wHat)) := by abel
          _ = g_full w + miniBatchAvg x_diff (permBatch e σ) := by rw [hsub2]
      dsimp only [f]
      rw [hsv, map_add, smul_add, hg_full_eq]
      have hQw : Q ((2 : ℝ) • w) = (1 - ζ) • w := hQ_w
      rw [hQw, smul_smul]
      calc w - ((η * (1 - ζ)) • w + η • Q (miniBatchAvg x_diff (permBatch e σ)))
          = (1 : ℝ) • w - (η * (1 - ζ)) • w - η • Q (miniBatchAvg x_diff (permBatch e σ)) := by
            rw [one_smul]; abel
        _ = ρ • w - η • Q (miniBatchAvg x_diff (permBatch e σ)) := by rw [← sub_smul]
    have hmean_zero : ∑ σ : Equiv.Perm (Fin 4), Q (miniBatchAvg x_diff (permBatch e σ)) = 0 := by
      have h1 : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ)⁻¹ •
          ∑ σ : Equiv.Perm (Fin 4), miniBatchAvg x_diff (permBatch e σ) = 0 := by
        rw [avg_permBatch_eq_avg_powersetCard e (miniBatchAvg x_diff)]
        have hS : (#(Finset.univ : Finset (Fin 4))) = 4 := by simp
        have hm := miniBatchAvg_powersetCard_eq (S := (Finset.univ : Finset (Fin 4)))
          (by decide : 1 ≤ 2) (by decide : 2 ≤ #(Finset.univ : Finset (Fin 4))) x_diff
        rw [hS, miniBatchAvg_def, Finset.card_univ, Fintype.card_fin] at hm
        change (Nat.choose 4 2 : ℝ)⁻¹ • ∑ B ∈ Finset.univ.powersetCard 2, miniBatchAvg x_diff B = _
        rw [hm]
        exact hg_avg_zero w wHat
      have hsum_zero : ∑ σ : Equiv.Perm (Fin 4), miniBatchAvg x_diff (permBatch e σ) = 0 := by
        have := congrArg ((Fintype.card (Equiv.Perm (Fin 4)) : ℝ) • ·) h1
        rwa [smul_inv_smul₀ hcardP, smul_zero] at this
      rw [← map_sum, hsum_zero, map_zero]
    refine ⟨?_, ?_⟩
    · have hinner_sum : ∑ σ : Equiv.Perm (Fin 4), ⟪f σ, wHat⟫_ℝ =
          (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) * (ρ * ⟪w, wHat⟫_ℝ) := by
        have hpt (σ : Equiv.Perm (Fin 4)) : ⟪f σ, wHat⟫_ℝ =
            ρ * ⟪w, wHat⟫_ℝ - η * ⟪Q (miniBatchAvg x_diff (permBatch e σ)), wHat⟫_ℝ := by
          rw [hf_decomp σ, inner_sub_left, inner_smul_left, inner_smul_left,
            RCLike.conj_to_real, RCLike.conj_to_real]
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← sum_inner, hmean_zero,
          inner_zero_left, mul_zero, sub_zero]
        ring
      rw [hinner_sum, ← mul_assoc, inv_mul_cancel₀ hcardP, one_mul]
    · have h2mom : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin 4), ‖Q (miniBatchAvg x_diff (permBatch e σ))‖ ^ 2 =
          ((1 + ζ ^ 2) / 12) * ‖w - wHat‖ ^ 2 := by
        have hrew (σ : Equiv.Perm (Fin 4)) :
            Q (miniBatchAvg x_diff (permBatch e σ)) =
              miniBatchAvg (fun i ↦ Q (x_diff i)) (permBatch e σ) :=
          map_miniBatchAvg Q x_diff (permBatch e σ)
        simp_rw [hrew]
        rw [show (Fintype.card (Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin 4), ‖miniBatchAvg (fun i ↦ Q (x_diff i)) (permBatch e σ)‖ ^ 2 =
            (Fintype.card (Equiv.Perm (Fin 4)) : ℝ)⁻¹ •
              ∑ σ : Equiv.Perm (Fin 4), ‖miniBatchAvg (fun i ↦ Q (x_diff i)) (permBatch e σ)‖ ^ 2
            from rfl,
          avg_permBatch_eq_avg_powersetCard e (fun B ↦ ‖miniBatchAvg (fun i ↦ Q (x_diff i)) B‖ ^ 2),
          smul_eq_mul, miniBatchAvg_norm_sq_avg_eq (by decide) (by decide) (by decide)]
        have hpop : ((4 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 4, Q (x_diff i) = 0 := by
          rw [← map_sum, ← map_smul]; exact congrArg Q (hg_avg_zero w wHat) |>.trans (map_zero Q)
        rw [hpop, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
        have hsum4 : ∑ i : Fin 4, ‖Q (x_diff i)‖ ^ 2 = (1 + ζ ^ 2) * ‖w - wHat‖ ^ 2 := by
          rw [Fin.sum_univ_four]
          have h0 : x_diff 0 = WithLp.toLp 2 (![(w - wHat).ofLp 0, -(w - wHat).ofLp 1]) :=
            hg_diff_form 0 w wHat
          have h1 : x_diff 1 = -WithLp.toLp 2 (![(w - wHat).ofLp 0, -(w - wHat).ofLp 1]) := by
            change (g 1 w - g 1 wHat) - (g_full w - g_full wHat) = _
            rw [hg_diff_form 1 w wHat]; ext j; fin_cases j <;> simp
          have h2 : x_diff 2 = WithLp.toLp 2 (![(w - wHat).ofLp 1, (w - wHat).ofLp 0]) :=
            hg_diff_form 2 w wHat
          have h3 : x_diff 3 = -WithLp.toLp 2 (![(w - wHat).ofLp 1, (w - wHat).ofLp 0]) := by
            change (g 3 w - g 3 wHat) - (g_full w - g_full wHat) = _
            rw [hg_diff_form 3 w wHat]; ext j; fin_cases j <;> simp
          rw [h0, h1, h2, h3, map_neg, map_neg, norm_neg, norm_neg]
          linarith [hQ_frob (w - wHat)]
        rw [hsum4]
        ring
      have hsq_pt (σ : Equiv.Perm (Fin 4)) :
          ‖f σ‖ ^ 2 = ρ ^ 2 * ‖w‖ ^ 2 - 2 * ρ * η * ⟪w, Q (miniBatchAvg x_diff (permBatch e σ))⟫_ℝ +
            η ^ 2 * ‖Q (miniBatchAvg x_diff (permBatch e σ))‖ ^ 2 := by
        rw [hf_decomp σ, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real]
        ring
      have hcross : ∑ σ : Equiv.Perm (Fin 4),
          ⟪w, Q (miniBatchAvg x_diff (permBatch e σ))⟫_ℝ = 0 := by
        rw [← inner_sum, hmean_zero, inner_zero_right]
      have hsum_sq : ∑ σ : Equiv.Perm (Fin 4), ‖f σ‖ ^ 2 =
          (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) * (ρ ^ 2 * ‖w‖ ^ 2) +
            η ^ 2 * ∑ σ : Equiv.Perm (Fin 4), ‖Q (miniBatchAvg x_diff (permBatch e σ))‖ ^ 2 := by
        simp_rw [hsq_pt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross,
          mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      rw [hsum_sq, mul_add, ← mul_assoc, inv_mul_cancel₀ hcardP, one_mul, mul_left_comm, h2mom,
        norm_sub_sq_real]
      dsimp only [β]; ring
  induction k with
  | zero =>
    have hcM : (Fintype.card (Fin m → Equiv.Perm (Fin 4)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Fin m → Equiv.Perm (Fin 4)))
    simp only [mid_innerSeq_zero, pow_zero, one_mul, momentExcess, add_zero,
      real_inner_self_eq_norm_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcM, mul_zero]
    exact ⟨trivial, trivial⟩
  | succ k ih =>
    have hkm : k < m := hk
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨ih_in, ih_sq⟩ := ih (Nat.le_of_succ_le hk)
    let ek := Fin.insertNthEquiv (fun _ : Fin (m' + 1) ↦ Equiv.Perm (Fin 4)) ⟨k, hkm⟩
    let w_k : (Fin m' → Equiv.Perm (Fin 4)) → EuclideanSpace ℝ (Fin 2) := fun πr ↦
      (sketchySVRGInnerStateSeq Set.univ updP getLR g (m' + 1) s g_full wHat
        (fun j ↦ permBatch e (ek (1, πr) j)) P₀ η₀ k).w
    have hw_ind (σ : Equiv.Perm (Fin 4)) (πr : Fin m' → Equiv.Perm (Fin 4)) :
        (sketchySVRGInnerStateSeq Set.univ updP getLR g (m' + 1) s g_full wHat
          (fun j ↦ permBatch e (ek (σ, πr) j)) P₀ η₀ k).w = w_k πr := by
      refine congrArg SketchySVRGState.w (sketchySVRGInnerStateSeq_congr_lt Set.univ updP getLR g
        (m' + 1) s g_full wHat P₀ η₀ fun j hj ↦ ?_)
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (fun h : j = ⟨k, hkm⟩ ↦ by simp [h] at hj)
      simp only [ek, ← hi, Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
    have hnext (σ : Equiv.Perm (Fin 4)) (πr : Fin m' → Equiv.Perm (Fin 4)) :
        (sketchySVRGInnerStateSeq Set.univ updP getLR g (m' + 1) s g_full wHat
          (fun j ↦ permBatch e (ek (σ, πr) j)) P₀ η₀ (k + 1)).w =
          w_k πr - η • (rotPrecond ζ (w_k πr))⁻¹.toEuclideanLin
            (svrgGradEst g (fun _ ↦ g_full wHat) (permBatch e σ) (w_k πr) wHat) := by
      rw [mid_innerSeq_succ]
      simp only [hkm, ↓reduceDIte, Set.mem_univ, ↓reduceIte]
      have hsame : ek (σ, πr) ⟨k, hkm⟩ = σ := by
        dsimp only [ek]; rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
      have hwk : (sketchySVRGInnerStateSeq Set.univ updP getLR g (m' + 1) s g_full wHat
          (fun j ↦ permBatch e (ek (σ, πr) j)) P₀ η₀ k).w = w_k πr := hw_ind σ πr
      dsimp only [updP, getLR]
      rw [hwk, hsame]
    have hcard_eq : (Fintype.card (Fin (m' + 1) → Equiv.Perm (Fin 4)) : ℝ) =
        (Fintype.card (Fin m' → Equiv.Perm (Fin 4)) : ℝ) *
          (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) := by
      rw [← Fintype.card_congr ek, Fintype.card_prod, Nat.cast_mul, mul_comm]
    have havg_eq (φ : (Fin (m' + 1) → Equiv.Perm (Fin 4)) → ℝ) :
        (Fintype.card (Fin (m' + 1) → Equiv.Perm (Fin 4)) : ℝ)⁻¹ * ∑ π, φ π =
          (Fintype.card (Fin m' → Equiv.Perm (Fin 4)) : ℝ)⁻¹ * ∑ πr,
            ((Fintype.card (Equiv.Perm (Fin 4)) : ℝ)⁻¹ * ∑ σ, φ (ek (σ, πr))) := by
      rw [(Fintype.sum_equiv ek (fun p ↦ φ (ek p)) φ (fun _ ↦ rfl)).symm, Fintype.sum_prod_type,
        Finset.sum_comm, hcard_eq, _root_.mul_inv_rev,
        mul_comm (Fintype.card (Equiv.Perm (Fin 4)) : ℝ)⁻¹, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun πr _ ↦ by ring
    have hcPerm : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Equiv.Perm (Fin 4)))
    have hcMr : (Fintype.card (Fin m' → Equiv.Perm (Fin 4)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Fin m' → Equiv.Perm (Fin 4)))
    have hconst_avg (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
        (Fintype.card (Fin (m' + 1) → Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
            ∑ π : Fin (m' + 1) → Equiv.Perm (Fin 4),
              ψ (sketchySVRGInnerStateSeq Set.univ updP getLR g (m' + 1) s g_full wHat
                (fun j ↦ permBatch e (π j)) P₀ η₀ k).w =
          (Fintype.card (Fin m' → Equiv.Perm (Fin 4)) : ℝ)⁻¹ * ∑ πr, ψ (w_k πr) := by
      rw [havg_eq]; refine congrArg _ (Finset.sum_congr rfl fun πr _ ↦ ?_)
      simp_rw [hw_ind _ πr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hcPerm, one_mul]
    have ih_in' : (Fintype.card (Fin m' → Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
        ∑ πr, ⟪w_k πr, wHat⟫_ℝ = ρ ^ k * ‖wHat‖ ^ 2 := by
      rw [← hconst_avg fun w ↦ ⟪w, wHat⟫_ℝ]; exact ih_in
    have ih_sq' : (Fintype.card (Fin m' → Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
        ∑ πr, ‖w_k πr‖ ^ 2 = (ρ ^ (2 * k) + momentExcess ρ β k) * ‖wHat‖ ^ 2 := by
      rw [← hconst_avg fun w ↦ ‖w‖ ^ 2]; exact ih_sq
    constructor
    · rw [havg_eq]
      have hsub : ∀ πr : Fin m' → Equiv.Perm (Fin 4),
          (Fintype.card (Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
            ∑ σ, ⟪(sketchySVRGInnerStateSeq Set.univ updP getLR g (m' + 1) s g_full wHat
              (fun j ↦ permBatch e (ek (σ, πr) j)) P₀ η₀ (k + 1)).w, wHat⟫_ℝ =
            ρ * ⟪w_k πr, wHat⟫_ℝ := fun πr ↦ by
        simp_rw [hnext _ πr]; exact (hstep_single (w_k πr)).1
      simp_rw [hsub, ← Finset.mul_sum, mul_left_comm, ih_in', pow_succ']; ring
    · rw [havg_eq]
      have hsub : ∀ πr : Fin m' → Equiv.Perm (Fin 4),
          (Fintype.card (Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
            ∑ σ, ‖(sketchySVRGInnerStateSeq Set.univ updP getLR g (m' + 1) s g_full wHat
              (fun j ↦ permBatch e (ek (σ, πr) j)) P₀ η₀ (k + 1)).w‖ ^ 2 =
            ρ ^ 2 * ‖w_k πr‖ ^ 2 + β * (‖w_k πr‖ ^ 2 - 2 * ⟪w_k πr, wHat⟫_ℝ + ‖wHat‖ ^ 2) :=
        fun πr ↦ by simp_rw [hnext _ πr]; exact (hstep_single (w_k πr)).2
      have hsum_eq : ∑ πr : Fin m' → Equiv.Perm (Fin 4),
            (Fintype.card (Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
              ∑ σ, ‖(sketchySVRGInnerStateSeq Set.univ updP getLR g (m' + 1) s g_full wHat
                (fun j ↦ permBatch e (ek (σ, πr) j)) P₀ η₀ (k + 1)).w‖ ^ 2 =
          (ρ ^ 2 + β) * ∑ x, ‖w_k x‖ ^ 2 - 2 * β * ∑ x, ⟪w_k x, wHat⟫_ℝ +
            β * (↑(Fintype.card (Fin m' → Equiv.Perm (Fin 4))) * ‖wHat‖ ^ 2) := by
        simp only [hsub, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      rw [hsum_eq]
      calc (Fintype.card (Fin m' → Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
            ((ρ ^ 2 + β) * ∑ x, ‖w_k x‖ ^ 2 - 2 * β * ∑ x, ⟪w_k x, wHat⟫_ℝ +
              β * (↑(Fintype.card (Fin m' → Equiv.Perm (Fin 4))) * ‖wHat‖ ^ 2))
          = (ρ ^ 2 + β) * ((Fintype.card (Fin m' → Equiv.Perm (Fin 4)) : ℝ)⁻¹ * ∑ x, ‖w_k x‖ ^ 2) -
              2 * β * ((Fintype.card (Fin m' → Equiv.Perm (Fin 4)) : ℝ)⁻¹ * ∑ x, ⟪w_k x, wHat⟫_ℝ) +
              β * ((Fintype.card (Fin m' → Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
                (↑(Fintype.card (Fin m' → Equiv.Perm (Fin 4))) * ‖wHat‖ ^ 2)) := by ring
        _ = (ρ ^ 2 + β) * ((ρ ^ (2 * k) + momentExcess ρ β k) * ‖wHat‖ ^ 2) -
              2 * β * (ρ ^ k * ‖wHat‖ ^ 2) + β * ‖wHat‖ ^ 2 := by
              rw [ih_sq', ih_in', inv_mul_cancel_left₀ hcMr]
        _ = (ρ ^ (2 * (k + 1)) + momentExcess ρ β (k + 1)) * ‖wHat‖ ^ 2 := by
              rw [momentExcess, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring

private lemma momentExcess_nonneg {ρ β : ℝ} (hβ : 0 ≤ β) :
    ∀ j : ℕ, 0 ≤ momentExcess ρ β j
  | 0 => le_rfl
  | j + 1 => by
      rw [momentExcess]
      exact add_nonneg (mul_nonneg (add_nonneg (sq_nonneg ρ) hβ) (momentExcess_nonneg hβ j))
        (mul_nonneg hβ (sq_nonneg _))

private lemma bernoulli_upper_of_sub {ρ δ c : ℝ} {N : ℕ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hρ : ρ = 1 - δ) (hc0 : 0 < c)
    (hc : c ≤ 1 + (N : ℝ) * δ) :
    ρ ^ N ≤ 1 / c := by
  have hbern : 1 + (N : ℝ) * δ ≤ (1 + δ) ^ N := one_add_mul_le_pow (by linarith only [hδ0]) N
  have hmul1 : (1 + δ) ^ N * (1 - δ) ^ N ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith only [hδ0, hδ1]) (by nlinarith only [hδ0, hδ1])
  have h1 : 1 ≤ (1 + δ) ^ N / c := (one_le_div hc0).mpr (hc.trans hbern)
  rw [hρ]
  calc (1 - δ) ^ N
      ≤ (1 - δ) ^ N * ((1 + δ) ^ N / c) :=
        le_mul_of_one_le_right (pow_nonneg (sub_nonneg.mpr hδ1) N) h1
    _ = ((1 + δ) ^ N * (1 - δ) ^ N) / c := by rw [mul_div_assoc', mul_comm ((1 - δ) ^ N)]
    _ ≤ 1 / c := div_le_div_of_nonneg_right hmul1 hc0.le

private lemma momentExcess_tail_acc {ρ β c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hβ : 0 ≤ β) (hK1 : 1 ≤ ρ ^ 2 + β) {N0 : ℕ} (hc0 : 0 ≤ c) (hc : c ≤ 1 - ρ ^ N0) :
    ∀ t : ℕ, (t : ℝ) * (β * c ^ 2) ≤ momentExcess ρ β (N0 + t)
  | 0 => by simpa using momentExcess_nonneg hβ N0
  | t + 1 => by
      have ih := momentExcess_tail_acc hρ0 hρ1 hβ hK1 hc0 hc t
      rw [← add_assoc, momentExcess]
      have hpow : ρ ^ (N0 + t) ≤ ρ ^ N0 := pow_le_pow_of_le_one hρ0 hρ1 (Nat.le_add_right N0 t)
      have hsq : β * c ^ 2 ≤ β * (1 - ρ ^ (N0 + t)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 (by linarith only [hc, hpow]) 2) hβ
      have h1 : (t : ℝ) * (β * c ^ 2) ≤ (ρ ^ 2 + β) * momentExcess ρ β (N0 + t) :=
        ih.trans (le_mul_of_one_le_left (momentExcess_nonneg hβ _) hK1)
      push_cast; linarith only [h1, hsq]

private lemma bernoulli_pow_ge {K d c : ℝ} {N : ℕ} (hK1 : 1 ≤ K) (hd : d ≤ K - 1)
    (hc : c ≤ 1 + (N : ℝ) * d) :
    c ≤ K ^ N := by
  have h1 : 1 + (N : ℝ) * d ≤ 1 + (N : ℝ) * (K - 1) := by gcongr
  have h2 := one_add_mul_le_pow (by linarith only [hK1] : (-2 : ℝ) ≤ K - 1) N
  rw [add_sub_cancel] at h2
  exact hc.trans (h1.trans h2)

private lemma fourSample_coeff_bounds {ρ β : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ 1) (hδ_lb : (46 / 1000000 : ℝ) ≤ 1 - ρ)
    (hδ_ub : 1 - ρ ≤ 1 / 1000) (hβ_lb : (36 / 100000 : ℝ) ≤ β)
    (hK_lb : 1 + (1 / 3700 : ℝ) ≤ ρ ^ 2 + β) :
    ∀ k : ℕ, 46000 ≤ k → (50 : ℝ) ≤ momentExcess ρ β k := by
  set K : ℝ := ρ ^ 2 + β
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num only) hβ_lb
  have hK_ge1 : 1 ≤ K := by linarith only [hK_lb]
  have hmom_mono : ∀ j : ℕ, K * momentExcess ρ β j ≤ momentExcess ρ β (j + 1) := fun j ↦ by
    rw [momentExcess]
    exact le_add_of_nonneg_right (mul_nonneg hβ_pos.le (sq_nonneg _))
  have hmom_grow : ∀ a b : ℕ, a ≤ b →
      K ^ (b - a) * momentExcess ρ β a ≤ momentExcess ρ β b := by
    intro a b hab
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    clear hab
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← add_assoc, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith only [hK_ge1])).trans (hmom_mono (a + t))
  have hρ_5000 : ρ ^ 5000 ≤ 100 / 123 := by
    have h1 := bernoulli_upper_of_sub (N := 5000) (ρ := ρ) (δ := 1 - ρ) (c := 123 / 100)
      (sub_nonneg.mpr hρ_le1) (hδ_ub.trans (by norm_num only)) (by ring) (by norm_num only)
      (by push_cast; linarith only [hδ_lb])
    have h2 : (1 : ℝ) / (123 / 100 : ℝ) = 100 / 123 := by norm_num only
    rwa [h2] at h1
  have h5000_9000 : (4000 : ℝ) * (β * (23 / 123 : ℝ) ^ 2) ≤ momentExcess ρ β 9000 := by
    have h1 := momentExcess_tail_acc hρ_pos.le hρ_le1 hβ_pos.le hK_ge1 (N0 := 5000) (c := 23 / 123)
      (by norm_num only) (by linarith only [hρ_5000]) 4000
    have hN : (5000 : ℕ) + 4000 = 9000 := by decide
    have hC : ((4000 : ℕ) : ℝ) = 4000 := by norm_num only
    rwa [hN, hC] at h1
  have hd_9000 : (144 / 100 : ℝ) * (529 / 15129 : ℝ) ≤ momentExcess ρ β 9000 := by
    have h1 : (144 / 100 : ℝ) * (529 / 15129 : ℝ) ≤ (4000 : ℝ) * (β * (23 / 123 : ℝ) ^ 2) := by
      nlinarith only [hβ_lb]
    exact h1.trans h5000_9000
  have hK_37000 : (1024 : ℝ) ≤ K ^ 37000 := by
    have h1 : (2 : ℝ) ≤ K ^ 3700 :=
      bernoulli_pow_ge (N := 3700) hK_ge1 (by linarith only [hK_lb] : (1 / 3700 : ℝ) ≤ K - 1)
        (by norm_num only)
    calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num only
      _ ≤ (K ^ 3700) ^ 10 := pow_le_pow_left₀ (by norm_num only) h1 10
      _ = K ^ 37000 := by rw [← pow_mul]
  intro k hk
  have h1 : K ^ (k - 9000) * momentExcess ρ β 9000 ≤ momentExcess ρ β k :=
    hmom_grow 9000 k (by omega)
  have h2 : (1024 : ℝ) ≤ K ^ (k - 9000) :=
    hK_37000.trans (pow_le_pow_right₀ hK_ge1 (by omega))
  have h3 : (1024 : ℝ) * ((144 / 100 : ℝ) * (529 / 15129 : ℝ)) ≤
      K ^ (k - 9000) * momentExcess ρ β 9000 :=
    mul_le_mul h2 hd_9000 (by norm_num only) (by positivity)
  linarith only [h1, h3]

private lemma fourSample_one_epoch_growth {m : ℕ} (hm : 50642 ≤ m)
    (e : Fin 2 ↪ Fin 4) (s : ℕ) (wHat : EuclideanSpace ℝ (Fin 2))
    (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (η₀ : ℝ)
    (ep : EpochSample 4 m → EpochSample 4 m)
    {mSpace : MeasurableSpace (EpochSample 4 m)} {μ_ep : Measure (EpochSample 4 m)}
    (hep : IsUniformFintype ep μ_ep) :
    let ζ : ℝ := 999 / 1000
    let g := fun i x ↦ gradient (fourSampleComp i) x
    let g_full := fun x ↦ gradient fourSampleObj x
    let L_P : ℝ := precondSmoothConst 4 2 1 1 2 ζ
    let η : ℝ := 1 / (8 * L_P)
    let updP : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ w ↦ rotPrecond ζ w
    let getLR : ℕ → Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun _ _ ↦ η
    4 * fourSampleObj wHat ≤ ∫ ω, fourSampleObj ((sketchySVRGOneEpochOptionII Set.univ updP getLR
      g m s g_full e { w := wHat, precond := P₀, η := η₀ } (ep ω)).w) ∂μ_ep := by
  intro ζ g g_full L_P η updP getLR
  set ρ : ℝ := 1 - η * (1 - ζ)
  set β : ℝ := η ^ 2 * ((1 + ζ ^ 2) / 12)
  have hζ0 : (0 : ℝ) < ζ := by norm_num [ζ]
  have hζ1 : ζ < 1 := by norm_num [ζ]
  have hL_val : L_P = 1999 / 750 := by norm_num [L_P, precondSmoothConst_def, ζ]
  have hη_val : η = 375 / 7996 := by dsimp only [η]; rw [hL_val]; norm_num
  have hρ_val : ρ = 1 - 375 / 7996000 := by dsimp only [ρ, ζ]; rw [hη_val]; norm_num
  have hδ_lb : (46 / 1000000 : ℝ) ≤ 1 - ρ := by rw [hρ_val]; norm_num
  have hδ_ub : 1 - ρ ≤ 1 / 1000 := by rw [hρ_val]; norm_num
  have hρ_pos : 0 < ρ := by rw [hρ_val]; norm_num
  have hρ_le1 : ρ ≤ 1 := by rw [hρ_val]; norm_num
  have hβ_lb : (36 / 100000 : ℝ) ≤ β := by dsimp only [β, ζ]; rw [hη_val]; norm_num
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) hβ_lb
  set K : ℝ := ρ ^ 2 + β
  have hK_lb : 1 + (1 / 3700 : ℝ) ≤ K := by
    dsimp only [K]; rw [hρ_val, show β = η ^ 2 * ((1 + ζ ^ 2) / 12) from rfl, hη_val]; norm_num [ζ]
  have hd_ge_46000 : ∀ k : ℕ, 46000 ≤ k → (50 : ℝ) ≤ momentExcess ρ β k :=
    fourSample_coeff_bounds hρ_pos hρ_le1 hδ_lb hδ_ub hβ_lb hK_lb
  have hm_pos : 0 < m := by omega
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  have hF_eval : ∀ w : EuclideanSpace ℝ (Fin 2), fourSampleObj w = ‖w‖ ^ 2 := fun w ↦ by
    have h1 := mid_ridge_full_eq_quad (by decide) fourSampleA 0 1 w
    have hQ : ((4 : ℕ) : ℝ)⁻¹ • (fourSampleAᵀ * fourSampleA) +
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (2 : ℝ) • 1 := by
      rw [fourSampleA_props.1, smul_smul, ← add_smul]; norm_num
    have hb : -((4 : ℕ) : ℝ)⁻¹ • WithLp.toLp 2 (fourSampleAᵀ *ᵥ (0 : Fin 4 → ℝ)) = 0 := by
      ext i; simp
    have hF_eq : fourSampleObj w = ((4 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 4,
        ((1 / 2 : ℝ) * ((fourSampleA *ᵥ w.ofLp) i - (0 : Fin 4 → ℝ) i) ^ 2 +
          (1 / 2 : ℝ) * ‖w‖ ^ 2) := by simp [fourSampleObj, fourSampleComp]
    rw [hF_eq, h1, hQ, hb, quadraticObj_def, ← quadNormSq_def, quadNormSq_smul_left, quadNormSq_one]
    simp
  rw [hep.integral_comp (fun s_ep : EpochSample 4 m ↦
    fourSampleObj (sketchySVRGOneEpochOptionII Set.univ updP getLR g m s g_full e
      { w := wHat, precond := P₀, η := η₀ } s_ep).w), smul_eq_mul]
  have hcard_ep : (Fintype.card (EpochSample 4 m) : ℝ) =
      (m : ℝ) * (Fintype.card (Fin m → Equiv.Perm (Fin 4)) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_comm]
  have hsum_ep : ∑ s_ep : EpochSample 4 m,
      fourSampleObj (sketchySVRGOneEpochOptionII Set.univ updP getLR g m s g_full e
        { w := wHat, precond := P₀, η := η₀ } s_ep).w =
      ∑ k : Fin m, ∑ π : Fin m → Equiv.Perm (Fin 4),
        ‖(sketchySVRGInnerStateSeq Set.univ updP getLR g m s g_full wHat
          (fun j ↦ permBatch e (π j)) P₀ η₀ k.val).w‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun π _ ↦ ?_
    rw [sketchySVRGOneEpochOptionII_w, hF_eval]
  have hk_term (k : Fin m) :
      (Fintype.card (Fin m → Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
        ∑ π : Fin m → Equiv.Perm (Fin 4),
          ‖(sketchySVRGInnerStateSeq Set.univ updP getLR g m s g_full wHat
            (fun j ↦ permBatch e (π j)) P₀ η₀ k.val).w‖ ^ 2 =
        (ρ ^ (2 * k.val) + momentExcess ρ β k.val) * ‖wHat‖ ^ 2 :=
    (fourSample_inner_step_moments hζ0 hζ1 e s m wHat k.val P₀ η₀ k.isLt.le).2
  have havg_formula : (Fintype.card (EpochSample 4 m) : ℝ)⁻¹ *
      ∑ s_ep : EpochSample 4 m,
        fourSampleObj (sketchySVRGOneEpochOptionII Set.univ updP getLR g m s g_full e
          { w := wHat, precond := P₀, η := η₀ } s_ep).w =
      ((m : ℝ)⁻¹ * ∑ k : Fin m, (ρ ^ (2 * k.val) + momentExcess ρ β k.val)) * ‖wHat‖ ^ 2 := by
    rw [hsum_ep, hcard_ep, _root_.mul_inv_rev, mul_assoc, Finset.mul_sum]
    have h2 : (Fintype.card (Fin m → Equiv.Perm (Fin 4)) : ℝ)⁻¹ * ∑ i : Fin m, (m : ℝ)⁻¹ *
        ∑ π : Fin m → Equiv.Perm (Fin 4),
          ‖(sketchySVRGInnerStateSeq Set.univ updP getLR g m s g_full wHat
            (fun j ↦ permBatch e (π j)) P₀ η₀ i.val).w‖ ^ 2 =
        (m : ℝ)⁻¹ * ∑ k : Fin m, (Fintype.card (Fin m → Equiv.Perm (Fin 4)) : ℝ)⁻¹ *
          ∑ π : Fin m → Equiv.Perm (Fin 4),
            ‖(sketchySVRGInnerStateSeq Set.univ updP getLR g m s g_full wHat
              (fun j ↦ permBatch e (π j)) P₀ η₀ k.val).w‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    rw [h2]; simp_rw [hk_term, ← Finset.sum_mul]; rw [← mul_assoc]
  rw [havg_formula, hF_eval]
  have hsum_lb : (4 : ℝ) * (m : ℝ) ≤ ∑ k : Fin m, (ρ ^ (2 * k.val) + momentExcess ρ β k.val) := by
    let tail : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ 46000 ≤ k.val
    have hsub : tail ⊆ Finset.univ := Finset.filter_subset _ _
    have hpart : ∑ k ∈ tail, (ρ ^ (2 * k.val) + momentExcess ρ β k.val) ≤
        ∑ k : Fin m, (ρ ^ (2 * k.val) + momentExcess ρ β k.val) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun (k : Fin m) _ _ ↦
        add_nonneg (pow_nonneg hρ_pos.le _) (momentExcess_nonneg hβ_pos.le _)
    have htail_lb : (tail.card : ℝ) * 50 ≤
        ∑ k ∈ tail, (ρ ^ (2 * k.val) + momentExcess ρ β k.val) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      linarith [hd_ge_46000 k.val (Finset.mem_filter.mp hk).2, pow_nonneg hρ_pos.le (2 * k.val)]
    have hcard_tail : m - 46000 ≤ tail.card := by
      have hsub' : Finset.univ \ tail ⊆ Finset.univ.filter fun k : Fin m ↦ k.val < 46000 := by
        intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_le,
          tail] at hk ⊢
        exact hk
      have hlt_card : (Finset.univ.filter fun k : Fin m ↦ k.val < 46000).card ≤ 46000 := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        refine (Finset.card_le_card (t := Finset.range 46000) fun x hx ↦ ?_).trans
          (Finset.card_range 46000).le
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      have hsub_compl := (Finset.card_le_card hsub').trans hlt_card
      have hs := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hs; omega
    have hm_r : (50642 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h46_r : (m : ℝ) - 46000 ≤ (tail.card : ℝ) := by
      have : ((m - 46000 : ℕ) : ℝ) ≤ (tail.card : ℝ) := Nat.cast_le.mpr hcard_tail
      rwa [Nat.cast_sub (by omega)] at this
    have h1 : (4 : ℝ) * (m : ℝ) ≤ (tail.card : ℝ) * 50 := by linarith only [hm_r, h46_r]
    exact h1.trans (htail_lb.trans hpart)
  have hcoeff_lb :
      (4 : ℝ) ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, (ρ ^ (2 * k.val) + momentExcess ρ β k.val) := by
    rw [mul_comm (m : ℝ)⁻¹, le_mul_inv_iff₀ ((Nat.cast_pos (α := ℝ)).mpr hm_pos)]
    linarith [hsum_lb]
  exact mul_le_mul_of_nonneg_right hcoeff_lb (sq_nonneg _)

private lemma fourSample_obj_facts {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    let g := fun i x ↦ gradient (fourSampleComp i) x
    let g_full := fun x ↦ gradient fourSampleObj x
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    (∀ w, fourSampleObj w = ‖w‖ ^ 2) ∧ (∀ i, ConvexOn ℝ Set.univ (fourSampleComp i)) ∧
    (∀ i x, HasFDerivAt (fourSampleComp i) (innerSL ℝ (g i x)) x) ∧
    (∀ x, HasFDerivAt fourSampleObj (innerSL ℝ (g_full x)) x) ∧
    (∀ u i, DifferentiableAt ℝ (gradient (fourSampleComp i)) u) ∧
    (∀ u i, (Optimization.hessianMatrix (fourSampleComp i) u).PosSemidef) ∧
    (∀ u, (Optimization.hessianMatrix fourSampleObj u).PosDef) ∧
    IsMinOn fourSampleObj Set.univ 0 ∧ IsQuadRegular fourSampleObj Set.univ 1 1 ∧
    (∀ i, IsUpperQuadRegular (fourSampleComp i) Set.univ 1) ∧
    (∃ w_a, IsSpectralApprox ζ P₀ (Optimization.hessianMatrix fourSampleObj w_a)) ∧
    (∀ _ : ℕ, ∀ w, ∃ w_a,
      IsSpectralApprox ζ (rotPrecond ζ w)
        (Optimization.hessianMatrix fourSampleObj w_a)) := by
  intro g g_full P₀
  have hF_quad : fourSampleObj = quadraticObj ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 :=
    fourSampleObj_eq_quadraticObj
  have hF_eval (w : EuclideanSpace ℝ (Fin 2)) : fourSampleObj w = ‖w‖ ^ 2 := by
    rw [hF_quad, quadraticObj_def, inner_zero_left, add_zero, add_zero,
      ← quadNormSq_def, quadNormSq_smul_left, quadNormSq_one]; ring
  have hH_full (w : EuclideanSpace ℝ (Fin 2)) :
      Optimization.hessianMatrix fourSampleObj w = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hF_quad]; exact hessianMatrix_quadraticObj (Matrix.isSymm_one.smul 2) 0 0 w
  let Q_c (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec (fourSampleA i) (fourSampleA i) + 1
  have hQ_c_sym (i : Fin 4) : (Q_c i).IsSymm := by
    rw [Matrix.IsSymm, transpose_add, Matrix.transpose_vecMulVec, transpose_one]
  have hQ_c_pd (i : Fin 4) : (Q_c i).PosDef := by
    have hpsd : (vecMulVec (fourSampleA i) (fourSampleA i)).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · ext j k; simp [vecMulVec_apply, mul_comm]
      · have hvm : vecMulVec (fourSampleA i) (fourSampleA i) *ᵥ x =
            (fourSampleA i ⬝ᵥ x) • fourSampleA i := by
          ext j; simp [mulVec, vecMulVec_apply, dotProduct, Fin.sum_univ_two]; ring
        rw [hvm, dotProduct_smul, smul_eq_mul, star_trivial, dotProduct_comm]
        exact mul_self_nonneg _
    rw [show Q_c i = 1 + vecMulVec (fourSampleA i) (fourSampleA i) from add_comm _ _]
    exact (PosDef.one (n := Fin 2) (R := ℝ)).add_posSemidef hpsd
  have hcomp_quad (i : Fin 4) : fourSampleComp i = quadraticObj (Q_c i) 0 0 :=
    funext fun x ↦ by simpa [fourSampleComp, Q_c] using mid_ridge_comp_eq_quad fourSampleA 0 1 i x
  have hP0_approx : IsSpectralApprox ζ P₀ (Optimization.hessianMatrix fourSampleObj 0) := by
    rw [hH_full, isSpectralApprox_iff]; refine ⟨hζ0, hζ1, ?_, ?_⟩ <;> rw [Matrix.le_iff]
    · rw [show P₀ - (1 - ζ) • P₀ = ζ • P₀ by rw [sub_smul, one_smul]; abel]
      exact ((PosDef.one (n := Fin 2) (R := ℝ)).smul two_pos).posSemidef.smul hζ0.le
    · rw [show (1 + ζ) • P₀ - P₀ = ζ • P₀ by rw [add_smul, one_smul]; abel]
      exact ((PosDef.one (n := Fin 2) (R := ℝ)).smul two_pos).posSemidef.smul hζ0.le
  refine ⟨hF_eval, fun i ↦ (hcomp_quad i) ▸ convexOn_quadraticObj (hQ_c_pd i).posSemidef 0 0,
    fun i x ↦ ?_, fun x ↦ ?_, fun u i ↦ ?_, fun u i ↦ ?_, fun u ↦ ?_, fun x _ ↦ ?_,
    hF_quad ▸ (isQuadRegular_quadratic ((PosDef.one (n := Fin 2) (R := ℝ)).smul two_pos) 0 0).1,
    fun i ↦ (hcomp_quad i ▸ (isQuadRegular_quadratic (hQ_c_pd i) 0 0).1).2, ⟨0, hP0_approx⟩,
    fun _ w ↦ ⟨0, by rw [hH_full]; exact (rotPrecond_props hζ0 hζ1 w).2.1⟩⟩
  · dsimp only [g]; rw [hcomp_quad i, gradient_quadraticObj (hQ_c_sym i)]
    exact hasFDerivAt_quadraticObj (hQ_c_sym i) 0 0 x
  · dsimp only [g_full]; rw [hF_quad, gradient_quadraticObj (Matrix.isSymm_one.smul 2)]
    exact hasFDerivAt_quadraticObj (Matrix.isSymm_one.smul 2) 0 0 x
  · rw [hcomp_quad i]
    have hfn : gradient (quadraticObj (Q_c i) 0 0) =
        fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Q_c i) x :=
      funext fun x ↦ by simp [gradient_quadraticObj (hQ_c_sym i)]
    rw [hfn]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q_c i)).differentiableAt
  · rw [hcomp_quad i, hessianMatrix_quadraticObj (hQ_c_sym i)]; exact (hQ_c_pd i).posSemidef
  · rw [hH_full]; exact (PosDef.one (n := Fin 2) (R := ℝ)).smul two_pos
  · change fourSampleObj 0 ≤ fourSampleObj x
    rw [hF_eval, hF_eval, norm_zero]; norm_num only; exact sq_nonneg _

/-- **Compiled-source counterexample to intra-epoch update omission in `lem:sksvrg_out_contract`**
(`theory.tex:844-849`, compiled `\preprintfalse` revision of `arXiv:2309.02014`):
all hypotheses of `svrg_out_contract` EXCEPT intra-epoch preconditioner constancy (`hU`) hold on
a `4`-sample `2`-dimensional ridge problem (`ζ = 999 / 1000`, `U = Set.univ`, `m = 50642`,
`η = 1 / (8 * L_P)`), yet the one-epoch expected suboptimality grows to at least
`4 * (F w₀ - F wStar)`, strictly exceeding `(9 / 10) * (F w₀ - F wStar)`. -/
theorem svrgOutContract_midEpochUpdate_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (π : Ω → EpochSample 4 50642)
      (e : Fin 2 ↪ Fin 4) (updP : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (getLR : ℕ → Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (F_comp : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w₀ wStar : EuclideanSpace ℝ (Fin 2)) (P₀ : Matrix (Fin 2) (Fin 2) ℝ),
      IsUniformFintype π μ ∧
        (∀ x, F x = (4 : ℝ)⁻¹ * ∑ i : Fin 4, F_comp i x) ∧
        (∀ i, ConvexOn ℝ Set.univ (F_comp i)) ∧
        (∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x) ∧
        (∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x) ∧
        (∀ u i, DifferentiableAt ℝ (gradient (F_comp i)) u) ∧
        (∀ u i, (Optimization.hessianMatrix (F_comp i) u).PosSemidef) ∧
        (∀ u, (Optimization.hessianMatrix F u).PosDef) ∧
        IsMinOn F Set.univ wStar ∧ IsQuadRegular F Set.univ 1 1 ∧
        (∀ i, IsUpperQuadRegular (F_comp i) Set.univ 1) ∧ hessianDissim F_comp Set.univ ≤ 2 ∧
        (∃ w_a, IsSpectralApprox (999 / 1000) P₀ (Optimization.hessianMatrix F w_a)) ∧
        (∀ j ∈ (Set.univ : Set ℕ), ∀ w,
          ∃ w_a, IsSpectralApprox (999 / 1000) (updP j w) (Optimization.hessianMatrix F w_a)) ∧
        let L_P := precondSmoothConst 4 2 1 1 2 (999 / 1000)
        let η := 1 / (8 * L_P)
        let st₀ : SketchySVRGState 2 := { w := w₀, precond := P₀, η := η }
        (∀ j P', getLR j P' = η) ∧ 0 < η ∧ 2 * η * L_P < 1 ∧
        (1 / ((1 - (999 / 1000 : ℝ)) * 1 * η * (1 - 2 * η * L_P) * (50642 : ℝ)) +
          (2 * η * L_P) / (1 - 2 * η * L_P)) * (F st₀.w - F wStar) <
          ∫ ω, F (sketchySVRGOneEpochOptionII Set.univ updP getLR g 50642 0 g_full e st₀
            (π ω)).w ∂μ - F wStar := by
  obtain ⟨mSpace, μ, hπ⟩ := exists_fourSample_uniform (m := 50642) (by decide)
  let ζ : ℝ := 999 / 1000
  let L_P : ℝ := precondSmoothConst 4 2 1 1 2 ζ
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hL_val : L_P = 1999 / 750 := by norm_num [L_P, precondSmoothConst_def, ζ]
  have hη_val : fourSampleEta ζ = 375 / 7996 := by
    norm_num [fourSampleEta, precondSmoothConst_def, ζ]
  have hη_pos : 0 < fourSampleEta ζ := by rw [hη_val]; norm_num
  have h2ηL : 2 * fourSampleEta ζ * L_P < 1 := by rw [hη_val, hL_val]; norm_num
  obtain ⟨hF_eval, hconv, hd_comp, hd_full, hg_diff, hH_comp, hH_full, hmin, hF_qr, hC_qr,
    hP0_app, hupd_app⟩ := fourSample_obj_facts (by norm_num : (0 : ℝ) < ζ) (by norm_num : ζ < 1)
  have hgrow := fourSample_one_epoch_growth (m := 50642) le_rfl fourSampleEmb 0 w₀
    fourSampleP0 (fourSampleEta ζ) id hπ
  dsimp only at hgrow
  have hF_w0 : fourSampleObj w₀ = 1 := by rw [hF_eval w₀]; simp [w₀]
  have hF_0 : fourSampleObj 0 = 0 := by rw [hF_eval 0, norm_zero, zero_pow two_ne_zero]
  have hcoeff_lt : (1 / ((1 - ζ) * 1 * fourSampleEta ζ * (1 - 2 * fourSampleEta ζ * L_P) *
      (50642 : ℝ)) + (2 * fourSampleEta ζ * L_P) / (1 - 2 * fourSampleEta ζ * L_P)) *
      (fourSampleObj w₀ - fourSampleObj 0) < 4 := by
    rw [hF_w0, hF_0, hη_val, hL_val]; norm_num [ζ]
  refine ⟨EpochSample 4 50642, mSpace, μ, id, fourSampleEmb, fourSampleUpdP ζ, fourSampleGetLR ζ,
    fourSampleComp, fourSampleObj, fourSampleCompGrad, fourSampleObjGrad, w₀, 0, fourSampleP0,
    hπ, fun _ ↦ rfl, hconv, hd_comp, hd_full, hg_diff, hH_comp, hH_full, hmin, hF_qr, hC_qr,
    fourSampleA_props.2.2.2.2, hP0_app, fun _ _ ↦ hupd_app 0, fun _ _ ↦ rfl, hη_pos, h2ηL, ?_⟩
  have hgrow' : 4 * fourSampleObj w₀ ≤ ∫ ω, fourSampleObj (sketchySVRGOneEpochOptionII Set.univ
      (fourSampleUpdP ζ) (fourSampleGetLR ζ) fourSampleCompGrad 50642 0 fourSampleObjGrad
      fourSampleEmb { w := w₀, precond := fourSampleP0, η := fourSampleEta ζ } (id ω)).w ∂μ :=
    hgrow
  have h4_le : 4 ≤ ∫ ω, fourSampleObj (sketchySVRGOneEpochOptionII Set.univ (fourSampleUpdP ζ)
      (fourSampleGetLR ζ) fourSampleCompGrad 50642 0 fourSampleObjGrad fourSampleEmb
      { w := w₀, precond := fourSampleP0, η := fourSampleEta ζ } (id ω)).w ∂μ -
      fourSampleObj 0 := by
    rw [hF_0, sub_zero]; linarith only [hgrow', hF_w0]
  exact hcoeff_lt.trans_le h4_le

private lemma fourSample_multiEpoch_lb {m S : ℕ} (hm : 50642 ≤ m)
    (e : Fin 2 ↪ Fin 4) (w₀ : EuclideanSpace ℝ (Fin 2)) (P₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hFw0 : ‖w₀‖ ^ 2 = 2 * ε)
    {mSpace : MeasurableSpace (EpochSample 4 m)} (μ : Measure (EpochSample 4 m))
    (hπ : IsUniformFintype id μ) :
    let ζ : ℝ := 999 / 1000
    let g := fun i x ↦ gradient (fourSampleComp i) x
    let g_full := fun x ↦ gradient fourSampleObj x
    let updP : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ w ↦ rotPrecond ζ w
    let L_P : ℝ := precondSmoothConst 4 2 1 1 2 ζ
    let η : ℝ := 1 / (8 * L_P)
    let getLR : ℕ → Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun _ _ ↦ η
    let μ_S : Measure (Fin S → EpochSample 4 m) := Measure.pi fun _ ↦ μ
    ε < ∫ ωs, fourSampleObj ((sketchySVRGMultiEpochOptionII Set.univ updP getLR g m g_full
      e { w := w₀, precond := P₀, η := η } S (fun s ↦ ωs s)).w) ∂μ_S - fourSampleObj 0 := by
  intro ζ g g_full updP L_P η getLR μ_S
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  have hF_eval := (fourSample_obj_facts (by norm_num : (0 : ℝ) < ζ) (by norm_num : ζ < 1)).1
  have hF0 : fourSampleObj 0 = 0 := by rw [hF_eval 0, norm_zero, zero_pow two_ne_zero]
  have havg_pow : ∀ k : ℕ, (4 : ℝ) ^ k * fourSampleObj w₀ ≤
      (Fintype.card (Fin k → EpochSample 4 m) : ℝ)⁻¹ * ∑ traj : Fin k → EpochSample 4 m,
        fourSampleObj (sketchySVRGMultiEpochOptionII Set.univ updP getLR g m g_full e
          { w := w₀, precond := P₀, η := η } k traj).w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      let ek := Fin.snocEquiv (fun _ : Fin (k + 1) ↦ EpochSample 4 m)
      have hcard_eq : (Fintype.card (Fin (k + 1) → EpochSample 4 m) : ℝ) =
          (Fintype.card (Fin k → EpochSample 4 m) : ℝ) * (Fintype.card (EpochSample 4 m) : ℝ) := by
        rw [← Fintype.card_congr ek, Fintype.card_prod, Nat.cast_mul, mul_comm]
      have hsplit : (Fintype.card (Fin (k + 1) → EpochSample 4 m) : ℝ)⁻¹ *
          ∑ traj' : Fin (k + 1) → EpochSample 4 m,
            fourSampleObj (sketchySVRGMultiEpochOptionII Set.univ updP getLR g m g_full e
              { w := w₀, precond := P₀, η := η } (k + 1) traj').w =
          (Fintype.card (Fin k → EpochSample 4 m) : ℝ)⁻¹ *
            ∑ traj : Fin k → EpochSample 4 m,
              ((Fintype.card (EpochSample 4 m) : ℝ)⁻¹ * ∑ ep_s : EpochSample 4 m,
                fourSampleObj (sketchySVRGOneEpochOptionII Set.univ updP getLR g m k g_full e
                  (sketchySVRGMultiEpochOptionII Set.univ updP getLR g m g_full e
                    { w := w₀, precond := P₀, η := η } k traj) ep_s).w) := by
        rw [(Fintype.sum_equiv ek (fun p ↦ fourSampleObj (sketchySVRGMultiEpochOptionII Set.univ
            updP getLR g m g_full e { w := w₀, precond := P₀, η := η } (k + 1) (ek p)).w) _
            (fun _ ↦ rfl)).symm, Fintype.sum_prod_type, Finset.sum_comm, hcard_eq,
          _root_.mul_inv_rev, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun traj _ ↦ ?_
        rw [mul_comm (Fintype.card (EpochSample 4 m) : ℝ)⁻¹, mul_assoc]
        refine congrArg (fun z ↦ (Fintype.card (Fin k → EpochSample 4 m) : ℝ)⁻¹ *
          ((Fintype.card (EpochSample 4 m) : ℝ)⁻¹ * z))
          (Finset.sum_congr rfl fun ep_s _ ↦ ?_)
        simp only [ek, Fin.snocEquiv_apply, sketchySVRGMultiEpochOptionII_snoc]
      have hone (traj : Fin k → EpochSample 4 m) :
          4 * fourSampleObj (sketchySVRGMultiEpochOptionII Set.univ updP getLR g m g_full e
            { w := w₀, precond := P₀, η := η } k traj).w ≤
          (Fintype.card (EpochSample 4 m) : ℝ)⁻¹ * ∑ ep_s : EpochSample 4 m,
            fourSampleObj (sketchySVRGOneEpochOptionII Set.univ updP getLR g m k g_full e
              (sketchySVRGMultiEpochOptionII Set.univ updP getLR g m g_full e
                { w := w₀, precond := P₀, η := η } k traj) ep_s).w := by
        set stk := sketchySVRGMultiEpochOptionII Set.univ updP getLR g m g_full e
          { w := w₀, precond := P₀, η := η } k traj
        have h1 := fourSample_one_epoch_growth hm e k stk.w stk.precond stk.η id hπ
        dsimp only at h1
        rw [hπ.integral_comp (fun s_ep ↦ fourSampleObj (sketchySVRGOneEpochOptionII Set.univ updP
          getLR g m k g_full e { w := stk.w, precond := stk.precond, η := stk.η } s_ep).w),
          smul_eq_mul] at h1
        exact h1
      rw [hsplit]
      have hsum_le : (Fintype.card (Fin k → EpochSample 4 m) : ℝ)⁻¹ *
          ∑ traj : Fin k → EpochSample 4 m,
            4 * fourSampleObj (sketchySVRGMultiEpochOptionII Set.univ updP getLR g m g_full e
              { w := w₀, precond := P₀, η := η } k traj).w ≤
          (Fintype.card (Fin k → EpochSample 4 m) : ℝ)⁻¹ *
            ∑ traj : Fin k → EpochSample 4 m,
              ((Fintype.card (EpochSample 4 m) : ℝ)⁻¹ * ∑ ep_s : EpochSample 4 m,
                fourSampleObj (sketchySVRGOneEpochOptionII Set.univ updP getLR g m k g_full e
                  (sketchySVRGMultiEpochOptionII Set.univ updP getLR g m g_full e
                    { w := w₀, precond := P₀, η := η } k traj) ep_s).w) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun traj _ ↦ hone traj)
          (inv_nonneg.2 (Nat.cast_nonneg _))
      rw [← Finset.mul_sum, mul_left_comm] at hsum_le
      calc (4 : ℝ) ^ (k + 1) * fourSampleObj w₀ = 4 * ((4 : ℝ) ^ k * fourSampleObj w₀) := by
            rw [pow_succ']; ring
        _ ≤ 4 * ((Fintype.card (Fin k → EpochSample 4 m) : ℝ)⁻¹ *
              ∑ traj : Fin k → EpochSample 4 m,
                fourSampleObj (sketchySVRGMultiEpochOptionII Set.univ updP getLR g m g_full e
                  { w := w₀, precond := P₀, η := η } k traj).w) := by gcongr
        _ ≤ _ := hsum_le
  have : IsProbabilityMeasure μ := hπ.isProbabilityMeasure
  have hpi_S := mid_isUniformFintype_pi (ι := Fin S) hπ
  have h_eq : (fun ωs : Fin S → EpochSample 4 m ↦ fourSampleObj (sketchySVRGMultiEpochOptionII
      Set.univ updP getLR g m g_full e { w := w₀, precond := P₀, η := η } S
      (fun s ↦ ωs s)).w) = fun ωs ↦ fourSampleObj (sketchySVRGMultiEpochOptionII Set.univ updP
        getLR g m g_full e { w := w₀, precond := P₀, η := η } S (fun s ↦ id (ωs s))).w := rfl
  rw [h_eq, hpi_S.integral_comp (fun traj ↦ fourSampleObj (sketchySVRGMultiEpochOptionII Set.univ
    updP getLR g m g_full e { w := w₀, precond := P₀, η := η } S traj).w), smul_eq_mul, hF0,
    sub_zero]
  have h4S : (1 : ℝ) ≤ (4 : ℝ) ^ S := one_le_pow₀ (by norm_num)
  have h1 := havg_pow S; have hFw0' : fourSampleObj w₀ = 2 * ε := (hF_eval w₀).trans hFw0
  rw [hFw0'] at h1; nlinarith [h4S, h1]

/-- **Compiled-source counterexample to intra-epoch update omission in `thm:conv_SketchySVRG`**
(`theory.tex:595-604`, compiled `\preprintfalse` revision of `arXiv:2309.02014`):
even WITH the repaired `m` and `S` formulas, dropping intra-epoch preconditioner constancy
(`U = Set.univ`, updating `P` at every inner step via `rotPrecond`) allows expected
suboptimality to grow exponentially across outer epochs so `ε < E[F(w_out) - F(wStar)]`
for every `ε ∈ (0, 1)`. -/
theorem thmConvSketchySVRG_midEpochUpdate_counterexample :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (π : Ω → EpochSample 4 50642)
        (e : Fin 2 ↪ Fin 4) (updP : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
        (getLR : ℕ → Matrix (Fin 2) (Fin 2) ℝ → ℝ)
        (F_comp : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
        (g : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (w₀ wStar : EuclideanSpace ℝ (Fin 2)) (P₀ : Matrix (Fin 2) (Fin 2) ℝ),
        let ζ : ℝ := 999 / 1000
        let L_P : ℝ := precondSmoothConst 4 2 1 1 2 ζ
        let η : ℝ := 1 / (8 * L_P)
        let S : ℕ := Nat.ceil (10 * Real.log ((F w₀ - F wStar) / ε))
        let μ_S : Measure (Fin S → Ω) := Measure.pi fun _ ↦ μ
        IsUniformFintype π μ ∧
          (∀ x, F x = (4 : ℝ)⁻¹ * ∑ i : Fin 4, F_comp i x) ∧
          (∀ i, ConvexOn ℝ Set.univ (F_comp i)) ∧
          (∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x) ∧
          (∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x) ∧
          (∀ u i, DifferentiableAt ℝ (gradient (F_comp i)) u) ∧
          (∀ u i, (Optimization.hessianMatrix (F_comp i) u).PosSemidef) ∧
          (∀ u, (Optimization.hessianMatrix F u).PosDef) ∧
          IsMinOn F Set.univ wStar ∧ IsQuadRegular F Set.univ 1 1 ∧
          (∀ i, IsUpperQuadRegular (F_comp i) Set.univ 1) ∧ hessianDissim F_comp Set.univ ≤ 2 ∧
          (∃ w_a, IsSpectralApprox ζ P₀ (Optimization.hessianMatrix F w_a)) ∧
          (∀ j ∈ (Set.univ : Set ℕ), ∀ w,
            ∃ w_a, IsSpectralApprox ζ (updP j w) (Optimization.hessianMatrix F w_a)) ∧
          (∀ j P', getLR j P' = η) ∧
          Nat.ceil ((19 : ℝ) / (1 - ζ) * weightedQuadRegRatio 4 2 1 1 1 2 ζ) ≤ 50642 ∧ 1 ≤ S ∧
          ε < ∫ ωs, F ((sketchySVRGMultiEpochOptionII Set.univ updP getLR g 50642 g_full
            e { w := w₀, precond := P₀, η := η } S (fun s ↦ π (ωs s))).w) ∂μ_S - F wStar := by
  intro ε hε0 _
  obtain ⟨mSpace, μ, hπ⟩ := exists_fourSample_uniform (m := 50642) (by decide)
  let ζ : ℝ := 999 / 1000
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (Real.sqrt (2 * ε))
  let S : ℕ := Nat.ceil (10 * Real.log ((fourSampleObj w₀ - fourSampleObj 0) / ε))
  obtain ⟨hF_eval, hconv, hd_comp, hd_full, hg_diff, hH_comp, hH_full, hmin, hF_qr, hC_qr,
    hP0_app, hupd_app⟩ := fourSample_obj_facts (by norm_num : (0 : ℝ) < ζ) (by norm_num : ζ < 1)
  have hm_le : Nat.ceil ((19 : ℝ) / (1 - ζ) * weightedQuadRegRatio 4 2 1 1 1 2 ζ) ≤ 50642 := by
    have hval : (19 : ℝ) / (1 - ζ) * weightedQuadRegRatio 4 2 1 1 1 2 ζ ≤ (50642 : ℕ) := by
      rw [weightedQuadRegRatio_def, precondSmoothConst_def]; norm_num [ζ]
    exact Nat.ceil_le.mpr hval
  have hw0_sq : ‖w₀‖ ^ 2 = 2 * ε := by
    simp only [w₀, PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (by positivity : 0 ≤ 2 * ε)
  have hS_pos : 1 ≤ S := by
    dsimp only [S]
    rw [hF_eval w₀, hF_eval 0, norm_zero, zero_pow two_ne_zero, sub_zero, hw0_sq,
      mul_div_cancel_right₀ _ hε0.ne']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos (by norm_num)
      (Real.log_pos (by norm_num)))).ne'
  have hfinal := fourSample_multiEpoch_lb (m := 50642) (S := S) le_rfl fourSampleEmb w₀
    fourSampleP0 hε0 hw0_sq μ hπ
  exact ⟨EpochSample 4 50642, mSpace, μ, id, fourSampleEmb, fourSampleUpdP ζ, fourSampleGetLR ζ,
    fourSampleComp, fourSampleObj, fourSampleCompGrad, fourSampleObjGrad, w₀, 0, fourSampleP0,
    hπ, fun _ ↦ rfl, hconv, hd_comp, hd_full, hg_diff, hH_comp, hH_full, hmin, hF_qr, hC_qr,
    fourSampleA_props.2.2.2.2, hP0_app, fun _ _ ↦ hupd_app 0, fun _ _ ↦ rfl, hm_le, hS_pos,
    hfinal⟩

/-- **Compiled-source counterexample to intra-epoch update omission in the fast ridge regression
corollary** (`theory.tex:635-643`, compiled `\preprintfalse` revision of `arXiv:2309.02014`):
even WITH the repaired `m` and `S` formulas, dropping intra-epoch preconditioner constancy
(`U = Set.univ`, updating `P` at every inner step via `rotPrecond`) allows expected
suboptimality to grow exponentially so `ε < E[F(w_out) - F(wStar)]` for every `ε ∈ (0, 1)`. -/
theorem convSketchySVRGQuadratic_midEpochUpdate_counterexample :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (π : Ω → EpochSample 4 95952)
        (e : Fin 2 ↪ Fin 4) (updP : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
        (getLR : ℕ → Matrix (Fin 2) (Fin 2) ℝ → ℝ)
        (g : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (w₀ : EuclideanSpace ℝ (Fin 2)) (P₀ : Matrix (Fin 2) (Fin 2) ℝ),
        let A : Matrix (Fin 4) (Fin 2) ℝ :=
          ![![Real.sqrt 2, 0], ![0, Real.sqrt 2], ![1, 1], ![1, -1]]
        let y : Fin 4 → ℝ := 0
        let ν : ℝ := 1
        let ζ : ℝ := 999 / 1000
        let F_comp : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i w ↦
          (1 / 2 : ℝ) * ((A *ᵥ w.ofLp) i - y i) ^ 2 + (ν / 2) * ‖w‖ ^ 2
        let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (4 : ℝ)⁻¹ * ∑ i : Fin 4, F_comp i w
        let τ_star : ℝ := 1 + ridgeLeverageCoherence A ν * effectiveDim A ν
        let L_P : ℝ := precondSmoothConst 4 2 1 1 τ_star ζ
        let η : ℝ := 1 / (8 * L_P)
        let S : ℕ := Nat.ceil (10 * Real.log ((F w₀ - F 0) / ε))
        let μ_S : Measure (Fin S → Ω) := Measure.pi fun _ ↦ μ
        IsUniformFintype π μ ∧
          (∀ i x, g i x = gradient (F_comp i) x) ∧ (∀ x, g_full x = gradient F x) ∧
          IsMinOn F Set.univ 0 ∧ 2 = min 4 (Nat.ceil τ_star) ∧
          95952 = Nat.ceil (48 * (1 + ζ) / (1 - ζ)) ∧
          (∃ w_a, IsSpectralApprox ζ P₀ (Optimization.hessianMatrix F w_a)) ∧
          (∀ j ∈ (Set.univ : Set ℕ), ∀ w,
            ∃ w_a, IsSpectralApprox ζ (updP j w) (Optimization.hessianMatrix F w_a)) ∧
          (∀ j P', getLR j P' = η) ∧ 1 ≤ S ∧
          ε < ∫ ωs, F ((sketchySVRGMultiEpochOptionII Set.univ updP getLR g 95952 g_full
            e { w := w₀, precond := P₀, η := η } S (fun s ↦ π (ωs s))).w) ∂μ_S - F 0 := by
  intro ε hε0 _
  obtain ⟨mSpace, μ, hπ⟩ := exists_fourSample_uniform (m := 95952) (by decide)
  let ζ : ℝ := 999 / 1000
  let τ_star : ℝ := 1 + ridgeLeverageCoherence fourSampleA 1 * effectiveDim fourSampleA 1
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (Real.sqrt (2 * ε))
  let S : ℕ := Nat.ceil (10 * Real.log ((fourSampleObj w₀ - fourSampleObj 0) / ε))
  have hτ_eq : τ_star = 2 := by
    dsimp only [τ_star]; rw [fourSampleA_props.2.2.2.1, fourSampleA_props.2.2.1]; norm_num
  have hb_eq : 2 = min 4 (Nat.ceil τ_star) := by
    rw [hτ_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]; decide
  have hm_eq : 95952 = Nat.ceil (48 * (1 + ζ) / (1 - ζ)) := by
    have hval : 48 * (1 + ζ) / (1 - ζ) = (95952 : ℕ) := by norm_num [ζ]
    rw [hval, Nat.ceil_natCast]
  obtain ⟨hF_eval, _, _, _, _, _, _, hmin, _, _, hP0_app, hupd_app⟩ :=
    fourSample_obj_facts (by norm_num : (0 : ℝ) < ζ) (by norm_num : ζ < 1)
  have hw0_sq : ‖w₀‖ ^ 2 = 2 * ε := by
    simp only [w₀, PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (by positivity : 0 ≤ 2 * ε)
  have hS_pos : 1 ≤ S := by
    dsimp only [S]
    rw [hF_eval w₀, hF_eval 0, norm_zero, zero_pow two_ne_zero, sub_zero, hw0_sq,
      mul_div_cancel_right₀ _ hε0.ne']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos (by norm_num)
      (Real.log_pos (by norm_num)))).ne'
  have hfinal := fourSample_multiEpoch_lb (m := 95952) (S := S) (by omega) fourSampleEmb w₀
    fourSampleP0 hε0 hw0_sq μ hπ
  have hη_eq : 1 / (8 * precondSmoothConst 4 2 1 1 τ_star ζ) = fourSampleEta ζ := by
    rw [hτ_eq, fourSampleEta]
  refine ⟨EpochSample 4 95952, mSpace, μ, id, fourSampleEmb, fourSampleUpdP ζ,
    fun _ _ ↦ 1 / (8 * precondSmoothConst 4 2 1 1 τ_star ζ), fourSampleCompGrad,
    fourSampleObjGrad, w₀, fourSampleP0, hπ, fun _ _ ↦ rfl, fun _ ↦ rfl, hmin, hb_eq, hm_eq,
    hP0_app, fun _ _ w ↦ hupd_app 0 w, fun _ _ ↦ rfl, hS_pos, ?_⟩
  change ε < ∫ ωs, fourSampleObj ((sketchySVRGMultiEpochOptionII Set.univ (fourSampleUpdP ζ)
    (fun _ _ ↦ 1 / (8 * precondSmoothConst 4 2 1 1 τ_star ζ)) fourSampleCompGrad 95952
    fourSampleObjGrad fourSampleEmb
    { w := w₀, precond := fourSampleP0, η := 1 / (8 * precondSmoothConst 4 2 1 1 τ_star ζ) }
    S (fun s ↦ id (ωs s))).w) ∂(Measure.pi fun _ ↦ μ) - fourSampleObj 0
  have hgetLR_is : (fun (_ : ℕ) (_ : Matrix (Fin 2) (Fin 2) ℝ) ↦
      1 / (8 * precondSmoothConst 4 2 1 1 τ_star ζ)) = fourSampleGetLR ζ := by
    ext; exact hη_eq
  rw [hgetLR_is, hη_eq]
  exact hfinal

end MidEpochUpdateCounterexamples

end Papers.arxiv_2309_02014

end
