module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puneesh Deora, Rouzbeh Ghaderi, Hossein
   Taheri, Christos Thrampoulidis, "On the Optimization and Generalization of Multi-head
   Attention", arXiv:2310.12680 (v2), https://arxiv.org/abs/2310.12680v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12680.TrainingAnalysis
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Generalization and Algorithmic Stability Analysis for Multi-Head Attention

Measurability and uniform boundedness of full-sample and leave-one-out gradient-descent
trajectories, direct leave-one-out on-average stability (`lem:on-average`), gradient-descent
expansiveness (`eq:stab1`), on-average model stability (`lem:gen_stab`), and population
generalization bounds (`thm:gen`, `thm:gen appendix`, `coro:gen interpol`) under standard Lean
axioms.

## Main declarations

* `measurable_coord_gdIterate`, `measurable_coord_looGdIterate`,
  `measurable_norm_gdIterate_sub_loo`, `measurable_empiricalRisk_gdIterate`,
  `measurable_sampleLoss_pair`, `measurable_testLoss_gdIterate`: Measurability of GD and LOO
  trajectories, losses, and norms.
* `looGdIterate_update_eq`, `abs_multiHeadAttn_le_of_bounded`, `sampleLoss_le_of_bounded`,
  `ae_isBoundedSampleSet_pi`: LOO invariance under single-sample resampling, uniform model and loss
  bounds, and a.s. boundedness of i.i.d. datasets.
* `measurePreserving_swap_update_prod_pi`, `lem_on_average`, `lem_on_average_gd`: Direct proof of
  the leave-one-out on-average stability lemma.
* `gd_expansiveness`, `norm_gdIterate_sub_loo_le_of_bound`, `lem_gen_stab_of_bound`,
  `lem_gen_stab`: GD expansiveness and on-average model stability bounds.
* `thm_gen_of_bound`, `thm_gen`, `coro_gen_interpol`: Main generalization gap bounds and
  realizability specialization.

## Source correspondence

* `proof_sketch.tex`: Section `Generalization analysis`.
* `general_train_gen_results.tex`: Theorem `thm:gen`.
* `generalization_analysis.tex`: Lemma `lem:on-average`, Eq.
  (`eq:stab1`), Lemma `lem:gen_stab`, Theorem `thm:gen appendix`, and Corollary
  `coro:gen interpol`.
-/

public section

namespace Papers.arxiv_2310_12680

open scoped BigOperators InnerProductSpace Matrix NNReal
open MeasureTheory

/-! ### 1. Measurability, LOO Invariance, and Uniform Trajectory Bounds -/

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_sum_finset s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma measurable_matrix_entry {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (i : Fin m) (j : Fin n) :
    Measurable (fun ω ↦ A ω i j) :=
  hA.eval_matrix

private lemma measurable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ ∑ i ∈ s, f i ω) :=
  Finset.measurable_sum s hf

private lemma measurable_matMul {Ω : Type*} [MeasurableSpace Ω] {m k n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin k) ℝ} {B : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hA : ∀ i j, Measurable (fun ω ↦ A ω i j)) (hB : ∀ i j, Measurable (fun ω ↦ B ω i j))
    (i : Fin m) (j : Fin n) : Measurable (fun ω ↦ (A ω * B ω) i j) := by
  simp only [Matrix.mul_apply]
  exact measurable_finset_sum_real Finset.univ fun l _ ↦ (hA i l).mul (hB l j)

private lemma measurable_softmaxVec {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {v : Ω → Fin T → ℝ} (hv : ∀ t, Measurable (fun ω ↦ v ω t)) (t : Fin T) :
    Measurable (fun ω ↦ softmaxVec (v ω) t) := by
  simp_rw [softmaxVec_apply]
  exact (hv t).exp.div (measurable_finset_sum_real Finset.univ fun τ _ ↦ (hv τ).exp)

private lemma measurable_softmaxJac {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {v : Ω → Fin T → ℝ} (hv : ∀ t, Measurable (fun ω ↦ v ω t)) (t τ : Fin T) :
    Measurable (fun ω ↦ softmaxJac (v ω) t τ) := by
  simp_rw [softmaxJac_apply]
  by_cases h : t = τ
  · simp only [h, ↓reduceIte]
    exact (measurable_softmaxVec hv τ).sub
      ((measurable_softmaxVec hv τ).mul (measurable_softmaxVec hv τ))
  · simp only [h, ↓reduceIte]
    exact measurable_const.sub ((measurable_softmaxVec hv t).mul (measurable_softmaxVec hv τ))

private lemma measurable_rowSoftmax {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {G : Ω → Matrix (Fin T) (Fin T) ℝ} (hG : ∀ t τ, Measurable (fun ω ↦ G ω t τ))
    (t τ : Fin T) : Measurable (fun ω ↦ rowSoftmax (G ω) t τ) := by
  simp_rw [rowSoftmax_apply]
  exact measurable_softmaxVec (fun k ↦ hG t k) τ

private lemma measurable_matFrobInner {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A B : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, Measurable (fun ω ↦ A ω i j))
    (hB : ∀ i j, Measurable (fun ω ↦ B ω i j)) :
    Measurable (fun ω ↦ matFrobInner (A ω) (B ω)) := by
  simp_rw [matFrobInner_def]
  exact measurable_finset_sum_real Finset.univ fun i _ ↦
    measurable_finset_sum_real Finset.univ fun j _ ↦ (hA i j).mul (hB i j)

private lemma measurable_attnMatrix {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ}
    {X : Ω → Matrix (Fin T) (Fin d) ℝ} {W : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ t j, Measurable (fun ω ↦ X ω t j)) (hW : ∀ i j, Measurable (fun ω ↦ W ω i j))
    (t j : Fin T) : Measurable (fun ω ↦ rowSoftmax (X ω * W ω * (X ω)ᵀ) t j) := by
  have hXW : ∀ a b, Measurable (fun ω ↦ (X ω * W ω) a b) := measurable_matMul hX hW
  have hXt : ∀ a b, Measurable (fun ω ↦ (X ω)ᵀ a b) := fun a b ↦ hX b a
  exact measurable_rowSoftmax (measurable_matMul hXW hXt) t j

/-- Coordinatewise measurability implies measurability of `singleHeadAttn`. -/
theorem measurable_singleHeadAttn_of_coord {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ}
    {X : Ω → Matrix (Fin T) (Fin d) ℝ} {ψ : Ω → SingleHeadSpace T d}
    (hX : ∀ t j, Measurable (fun ω ↦ X ω t j))
    (hψ : ∀ idx : SingleHeadIdx T d, Measurable (fun ω ↦ (ψ ω).ofLp idx)) :
    Measurable (fun ω ↦ singleHeadAttn (X ω) (ψ ω)) := by
  simp_rw [singleHeadAttn_def]
  have hU : ∀ t j, Measurable (fun ω ↦ projU (ψ ω) t j) := fun t j ↦ by
    simpa [projU_apply] using hψ (Sum.inl (t, j))
  have hW : ∀ i j, Measurable (fun ω ↦ projW (ψ ω) i j) := fun i j ↦ by
    simpa [projW_apply] using hψ (Sum.inr (i, j))
  exact measurable_matFrobInner hU (measurable_matMul (measurable_attnMatrix hX hW) hX)

private lemma measurable_coord_gradient_singleHeadAttn {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ}
    {X : Ω → Matrix (Fin T) (Fin d) ℝ} {ψ : Ω → SingleHeadSpace T d}
    (hX : ∀ t j, Measurable (fun ω ↦ X ω t j))
    (hψ : ∀ idx : SingleHeadIdx T d, Measurable (fun ω ↦ (ψ ω).ofLp idx))
    (idx : SingleHeadIdx T d) :
    Measurable (fun ω ↦ (gradient (singleHeadAttn (X ω)) (ψ ω)).ofLp idx) := by
  simp_rw [gradient_singleHeadAttn]
  have hW : ∀ i j, Measurable (fun ω ↦ projW (ψ ω) i j) := fun i j ↦ by
    simpa [projW_apply] using hψ (Sum.inr (i, j))
  rcases idx with ⟨t, j⟩ | ⟨i, j⟩
  · simp only [mkHeadParam_apply_inl]
    exact measurable_matMul (measurable_attnMatrix hX hW) hX t j
  · simp only [mkHeadParam_apply_inr, Matrix.sum_apply, Matrix.vecMulVec_apply]
    refine measurable_finset_sum_real Finset.univ fun t _ ↦ (hX t i).mul ?_
    have hgt : ∀ τ, Measurable (fun ω ↦ ((X ω * (projW (ψ ω))ᵀ).mulVec (X ω t)) τ) := fun τ ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact measurable_finset_sum_real Finset.univ fun k _ ↦
        (measurable_matMul hX (fun a b ↦ hW b a) τ k).mul (hX t k)
    have hM : ∀ a b, Measurable
        (fun ω ↦ ((X ω)ᵀ * softmaxJac ((X ω * (projW (ψ ω))ᵀ).mulVec (X ω t)) * X ω) a b) :=
      fun a b ↦ measurable_matMul (measurable_matMul (fun p q ↦ hX q p)
        (measurable_softmaxJac hgt)) hX a b
    simp only [Matrix.mulVec, dotProduct]
    refine measurable_finset_sum_real Finset.univ fun l _ ↦ (hM j l).mul ?_
    simpa [projU_apply] using hψ (Sum.inl (t, l))

/-- Coordinatewise measurability implies measurability of `multiHeadAttn`. -/
theorem measurable_multiHeadAttn_of_coord {Ω : Type*} [MeasurableSpace Ω] {H T d : ℕ}
    {X : Ω → Matrix (Fin T) (Fin d) ℝ} {θ : Ω → MultiHeadSpace H T d}
    (hX : ∀ t j, Measurable (fun ω ↦ X ω t j))
    (hθ : ∀ idx : MultiHeadIdx H T d, Measurable (fun ω ↦ (θ ω).ofLp idx)) :
    Measurable (fun ω ↦ multiHeadAttn (X ω) (θ ω)) := by
  simp_rw [multiHeadAttn_def]
  refine measurable_const.mul (measurable_finset_sum_real Finset.univ fun h _ ↦ ?_)
  exact measurable_singleHeadAttn_of_coord hX fun idx ↦ by
    simpa [headSlice_apply] using hθ (h, idx)

private lemma measurable_coord_gradient_multiHeadAttn {Ω : Type*} [MeasurableSpace Ω] {H T d : ℕ}
    {X : Ω → Matrix (Fin T) (Fin d) ℝ} {θ : Ω → MultiHeadSpace H T d}
    (hX : ∀ t j, Measurable (fun ω ↦ X ω t j))
    (hθ : ∀ idx : MultiHeadIdx H T d, Measurable (fun ω ↦ (θ ω).ofLp idx))
    (idx : MultiHeadIdx H T d) :
    Measurable (fun ω ↦ (gradient (multiHeadAttn (X ω)) (θ ω)).ofLp idx) := by
  rcases idx with ⟨h, sidx⟩
  have heq : ∀ ω, (gradient (multiHeadAttn (X ω)) (θ ω)).ofLp (h, sidx) =
      (Real.sqrt H)⁻¹ * (gradient (singleHeadAttn (X ω)) (headSlice (θ ω) h)).ofLp sidx := by
    intro ω
    rw [← headSlice_apply, headSlice_gradient_multiHeadAttn, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
  simp_rw [heq]
  refine measurable_const.mul (measurable_coord_gradient_singleHeadAttn hX (fun s ↦ ?_) sidx)
  simpa [headSlice_apply] using hθ (h, s)

/-- Coordinatewise measurability implies measurability of `sampleLoss`. -/
theorem measurable_sampleLoss_of_coord {Ω : Type*} [MeasurableSpace Ω] {H T d : ℕ}
    {X : Ω → Matrix (Fin T) (Fin d) ℝ} {y : Ω → ℝ} {θ : Ω → MultiHeadSpace H T d}
    (hX : ∀ t j, Measurable (fun ω ↦ X ω t j)) (hy : Measurable y)
    (hθ : ∀ idx : MultiHeadIdx H T d, Measurable (fun ω ↦ (θ ω).ofLp idx)) :
    Measurable (fun ω ↦ sampleLoss (X ω) (y ω) (θ ω)) := by
  simp_rw [sampleLoss_def, logisticLoss_def]
  exact ((hy.mul (measurable_multiHeadAttn_of_coord hX hθ)).neg.exp.const_add 1).log

private lemma measurable_coord_gradient_sampleLoss {Ω : Type*} [MeasurableSpace Ω] {H T d : ℕ}
    {X : Ω → Matrix (Fin T) (Fin d) ℝ} {y : Ω → ℝ} {θ : Ω → MultiHeadSpace H T d}
    (hX : ∀ t j, Measurable (fun ω ↦ X ω t j)) (hy : Measurable y)
    (hθ : ∀ idx : MultiHeadIdx H T d, Measurable (fun ω ↦ (θ ω).ofLp idx))
    (idx : MultiHeadIdx H T d) :
    Measurable (fun ω ↦ (gradient (sampleLoss (X ω) (y ω)) (θ ω)).ofLp idx) := by
  simp_rw [gradient_sampleLoss, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, deriv_logisticLoss]
  have hz : Measurable (fun ω ↦ y ω * multiHeadAttn (X ω) (θ ω)) :=
    hy.mul (measurable_multiHeadAttn_of_coord hX hθ)
  have hder : Measurable (fun ω ↦ -Real.exp (-(y ω * multiHeadAttn (X ω) (θ ω))) /
      (1 + Real.exp (-(y ω * multiHeadAttn (X ω) (θ ω))))) :=
    (hz.neg.exp.neg).div (hz.neg.exp.const_add 1)
  exact (hder.mul hy).mul (measurable_coord_gradient_multiHeadAttn hX hθ idx)

/-- Coordinatewise measurability implies measurability of `empiricalRisk`. -/
theorem measurable_empiricalRisk_of_coord {n H T d : ℕ}
    {θ : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) → MultiHeadSpace H T d}
    (hθ : ∀ idx : MultiHeadIdx H T d, Measurable (fun S ↦ (θ S).ofLp idx)) :
    Measurable (fun S ↦ empiricalRisk S (θ S)) := by
  simp_rw [empiricalRisk_def]
  refine measurable_const.mul (measurable_finset_sum_real Finset.univ fun i _ ↦ ?_)
  exact measurable_sampleLoss_of_coord
    (fun t j ↦ measurable_matrix_entry (measurable_fst.comp (measurable_pi_apply i)) t j)
    (measurable_snd.comp (measurable_pi_apply i)) hθ

/-- Coordinatewise measurability of two parameter maps implies measurability of `‖θ₁ - θ₂‖`. -/
theorem measurable_norm_sub_of_coord {Ω : Type*} [MeasurableSpace Ω] {H T d : ℕ}
    {θ₁ θ₂ : Ω → MultiHeadSpace H T d}
    (h₁ : ∀ idx : MultiHeadIdx H T d, Measurable (fun ω ↦ (θ₁ ω).ofLp idx))
    (h₂ : ∀ idx : MultiHeadIdx H T d, Measurable (fun ω ↦ (θ₂ ω).ofLp idx)) :
    Measurable (fun ω ↦ ‖θ₁ ω - θ₂ ω‖) := by
  have hsq : ∀ ω, ‖θ₁ ω - θ₂ ω‖ =
      Real.sqrt (∑ idx : MultiHeadIdx H T d, ((θ₁ ω).ofLp idx - (θ₂ ω).ofLp idx) ^ 2) := by
    intro ω
    rw [← Real.sqrt_sq (norm_nonneg (θ₁ ω - θ₂ ω)), EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hsq]
  exact (measurable_finset_sum_real Finset.univ fun idx _ ↦
    ((h₁ idx).sub (h₂ idx)).pow_const 2).sqrt

/-- Each coordinate of `gdIterate S η θ₀ k` is measurable in the dataset `S`. -/
theorem measurable_coord_gdIterate {n H T d : ℕ} (η : ℝ) (θ₀ : MultiHeadSpace H T d) (k : ℕ)
    (idx : MultiHeadIdx H T d) :
    Measurable (fun S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ ↦
      (gdIterate S η θ₀ k).ofLp idx) := by
  induction k generalizing idx with
  | zero => simp [gdIterate_zero]
  | succ k ih =>
      have heq : ∀ S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ,
          (gdIterate S η θ₀ (k + 1)).ofLp idx =
            (gdIterate S η θ₀ k).ofLp idx - η * ((n : ℝ)⁻¹ * ∑ i : Fin n,
              (gradient (sampleLoss (S i).1 (S i).2) (gdIterate S η θ₀ k)).ofLp idx) := by
        intro S
        rw [gdIterate_succ, gradient_empiricalRisk]
        simp [WithLp.ofLp_sum, smul_eq_mul]
      simp_rw [heq]
      refine (ih idx).sub (measurable_const.mul (measurable_const.mul ?_))
      refine measurable_finset_sum_real Finset.univ fun i _ ↦ ?_
      exact measurable_coord_gradient_sampleLoss
        (fun t j ↦ measurable_matrix_entry (measurable_fst.comp (measurable_pi_apply i)) t j)
        (measurable_snd.comp (measurable_pi_apply i)) ih idx

/-- Each coordinate of `looGdIterate S i η θ₀ k` is measurable in the dataset `S`. -/
theorem measurable_coord_looGdIterate {n H T d : ℕ} (i : Fin n) (η : ℝ)
    (θ₀ : MultiHeadSpace H T d) (k : ℕ) (idx : MultiHeadIdx H T d) :
    Measurable (fun S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ ↦
      (looGdIterate S i η θ₀ k).ofLp idx) := by
  induction k generalizing idx with
  | zero => simp [looGdIterate_zero]
  | succ k ih =>
      have heq : ∀ S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ,
          (looGdIterate S i η θ₀ (k + 1)).ofLp idx =
            (looGdIterate S i η θ₀ k).ofLp idx - η * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
              (gradient (sampleLoss (S j).1 (S j).2) (looGdIterate S i η θ₀ k)).ofLp idx) := by
        intro S
        rw [looGdIterate_succ, gradient_looEmpiricalRisk]
        simp [WithLp.ofLp_sum, smul_eq_mul]
      simp_rw [heq]
      refine (ih idx).sub (measurable_const.mul (measurable_const.mul ?_))
      refine measurable_finset_sum_real (Finset.univ.erase i) fun j _ ↦ ?_
      exact measurable_coord_gradient_sampleLoss
        (fun t j' ↦ measurable_matrix_entry (measurable_fst.comp (measurable_pi_apply j)) t j')
        (measurable_snd.comp (measurable_pi_apply j)) ih idx

/-- The stability distance `‖gdIterate S η θ₀ k - looGdIterate S i η θ₀ k‖` is measurable. -/
theorem measurable_norm_gdIterate_sub_loo {n H T d : ℕ} (i : Fin n) (η : ℝ)
    (θ₀ : MultiHeadSpace H T d) (k : ℕ) :
    Measurable (fun S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ ↦
      ‖gdIterate S η θ₀ k - looGdIterate S i η θ₀ k‖) :=
  measurable_norm_sub_of_coord (measurable_coord_gdIterate η θ₀ k)
    (measurable_coord_looGdIterate i η θ₀ k)

/-- The empirical risk along `gdIterate` is measurable in `S`. -/
theorem measurable_empiricalRisk_gdIterate {n H T d : ℕ} (η : ℝ) (θ₀ : MultiHeadSpace H T d)
    (k : ℕ) :
    Measurable (fun S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ ↦
      empiricalRisk S (gdIterate S η θ₀ k)) :=
  measurable_empiricalRisk_of_coord (measurable_coord_gdIterate η θ₀ k)

/-- Joint measurability of `sampleLoss z.1 z.2 (A S)` on dataset-sample pairs `(S, z)`. -/
theorem measurable_sampleLoss_pair {n H T d : ℕ}
    {A : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) → MultiHeadSpace H T d}
    (hA : ∀ idx : MultiHeadIdx H T d, Measurable (fun S ↦ (A S).ofLp idx)) :
    Measurable (fun q : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) ×
        (Matrix (Fin T) (Fin d) ℝ × ℝ) ↦ sampleLoss q.2.1 q.2.2 (A q.1)) :=
  measurable_sampleLoss_of_coord
    (fun t j ↦ measurable_matrix_entry (measurable_fst.comp measurable_snd) t j)
    (measurable_snd.comp measurable_snd)
    (fun idx ↦ (hA idx).comp measurable_fst)

/-- Joint measurability of `sampleLoss z.1 z.2 (gdIterate S η θ₀ k)` on `(S, z)`. -/
theorem measurable_sampleLoss_gdIterate_pair {n H T d : ℕ} (η : ℝ) (θ₀ : MultiHeadSpace H T d)
    (k : ℕ) :
    Measurable (fun q : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) ×
        (Matrix (Fin T) (Fin d) ℝ × ℝ) ↦ sampleLoss q.2.1 q.2.2 (gdIterate q.1 η θ₀ k)) :=
  measurable_sampleLoss_pair (measurable_coord_gdIterate η θ₀ k)

/-- Measurability of `S ↦ testLoss D (A S)` for coordinatewise measurable `A`. -/
theorem measurable_testLoss_of_coord {n H T d : ℕ}
    (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) [SFinite D]
    {A : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) → MultiHeadSpace H T d}
    (hA : ∀ idx : MultiHeadIdx H T d, Measurable (fun S ↦ (A S).ofLp idx)) :
    Measurable (fun S ↦ testLoss D (A S)) := by
  simp_rw [testLoss_def]
  exact (measurable_sampleLoss_pair hA).stronglyMeasurable.integral_prod_right.measurable

/-- Measurability of `S ↦ testLoss D (gdIterate S η θ₀ k)`. -/
theorem measurable_testLoss_gdIterate {n H T d : ℕ}
    (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) [SFinite D]
    (η : ℝ) (θ₀ : MultiHeadSpace H T d) (k : ℕ) :
    Measurable (fun S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ ↦
      testLoss D (gdIterate S η θ₀ k)) :=
  measurable_testLoss_of_coord D (measurable_coord_gdIterate η θ₀ k)

/-- Replacing the `i`-th sample leaves the `i`-th leave-one-out empirical risk unchanged. -/
theorem looEmpiricalRisk_update_eq {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (i : Fin n)
    (z : Matrix (Fin T) (Fin d) ℝ × ℝ) (θ : MultiHeadSpace H T d) :
    looEmpiricalRisk (Function.update S i z) i θ = looEmpiricalRisk S i θ := by
  rw [looEmpiricalRisk_def, looEmpiricalRisk_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Replacing the `i`-th sample leaves the `i`-th leave-one-out gradient unchanged. -/
theorem gradient_looEmpiricalRisk_update_eq {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (i : Fin n)
    (z : Matrix (Fin T) (Fin d) ℝ × ℝ) (θ : MultiHeadSpace H T d) :
    gradient (looEmpiricalRisk (Function.update S i z) i) θ =
      gradient (looEmpiricalRisk S i) θ := by
  rw [gradient_looEmpiricalRisk, gradient_looEmpiricalRisk]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Replacing the `i`-th sample leaves the `i`-th leave-one-out GD trajectory unchanged. -/
theorem looGdIterate_update_eq {n H T d : ℕ}
    (S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) (i : Fin n)
    (z : Matrix (Fin T) (Fin d) ℝ × ℝ) (η : ℝ) (θ₀ : MultiHeadSpace H T d) (k : ℕ) :
    looGdIterate (Function.update S i z) i η θ₀ k = looGdIterate S i η θ₀ k := by
  induction k with
  | zero => simp [looGdIterate_zero]
  | succ k ih =>
      rw [looGdIterate_succ, looGdIterate_succ, ih, gradient_looEmpiricalRisk_update_eq]

private lemma rowSoftmax_mul_tokenRow_norm_le {T d : ℕ} {R : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hX : ∀ t : Fin T, ‖tokenRow X t‖ ≤ R)
    (G : Matrix (Fin T) (Fin T) ℝ) (t : Fin T) :
    ‖tokenRow (rowSoftmax G * X) t‖ ≤ R := by
  have hrow : tokenRow (rowSoftmax G * X) t = ∑ τ : Fin T, softmaxVec (G t) τ • tokenRow X τ := by
    ext j
    simp [tokenRow_apply, Matrix.mul_apply, rowSoftmax_apply]
  rw [hrow]
  refine le_trans (norm_sum_le _ _) ?_
  have h1 : ∑ τ : Fin T, ‖softmaxVec (G t) τ • tokenRow X τ‖ ≤
      ∑ τ : Fin T, softmaxVec (G t) τ * R := by
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    have hsm : 0 ≤ softmaxVec (G t) τ := by rw [softmaxVec_def]; exact Finset.softmax_nonneg _ _ _
    rw [norm_smul, Real.norm_of_nonneg hsm]
    exact mul_le_mul_of_nonneg_left (hX τ) hsm
  rw [← Finset.sum_mul] at h1
  have hsum1 : ∑ τ : Fin T, softmaxVec (G t) τ = 1 := by
    rw [softmaxVec_def]; exact Finset.sum_softmax ⟨t, Finset.mem_univ t⟩ (G t)
  rwa [hsum1, one_mul] at h1

private lemma sum_norm_tokenRow_projU_le {T d : ℕ} (ψ : SingleHeadSpace T d) :
    ∑ t : Fin T, ‖tokenRow (projU ψ) t‖ ≤ Real.sqrt T * ‖ψ‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T))
    (fun _ ↦ (1 : ℝ)) fun t ↦ ‖tokenRow (projU ψ) t‖
  have hsq_sum : ∑ t : Fin T, ‖tokenRow (projU ψ) t‖ ^ 2 = matFrobNorm (projU ψ) ^ 2 := by
    rw [matFrobNorm_sq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [tokenRow_apply, Real.norm_eq_abs, sq_abs]
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hsq_sum] at hcs
  have hsq : (∑ t : Fin T, ‖tokenRow (projU ψ) t‖) ^ 2 ≤ (Real.sqrt T * ‖ψ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
    have hU := pow_le_pow_left₀ (matFrobNorm_nonneg (projU ψ)) (matFrobNorm_projU_le_norm ψ) 2
    exact le_trans hcs (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg T))
  have hsum_nn : 0 ≤ ∑ t : Fin T, ‖tokenRow (projU ψ) t‖ :=
    Finset.sum_nonneg fun t _ ↦ norm_nonneg (tokenRow (projU ψ) t)
  nlinarith [hsum_nn, mul_nonneg (Real.sqrt_nonneg T) (norm_nonneg ψ)]

/-- Single-head attention output bound under bounded token rows. -/
theorem abs_singleHeadAttn_le_of_bounded {T d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {X : Matrix (Fin T) (Fin d) ℝ} (hX : ∀ t : Fin T, ‖tokenRow X t‖ ≤ R)
    (ψ : SingleHeadSpace T d) :
    |singleHeadAttn X ψ| ≤ ‖ψ‖ * Real.sqrt T * R := by
  rw [singleHeadAttn_def, matFrobInner_def]
  have heq : ∑ t : Fin T, ∑ j : Fin d,
        projU ψ t j * (rowSoftmax (X * projW ψ * Xᵀ) * X) t j =
      ∑ t : Fin T, ⟪tokenRow (projU ψ) t, tokenRow (rowSoftmax (X * projW ψ * Xᵀ) * X) t⟫_ℝ := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, tokenRow_apply]
  rw [heq]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∑ t : Fin T,
        |⟪tokenRow (projU ψ) t, tokenRow (rowSoftmax (X * projW ψ * Xᵀ) * X) t⟫_ℝ| ≤
      R * ∑ t : Fin T, ‖tokenRow (projU ψ) t‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hcs := abs_real_inner_le_norm (tokenRow (projU ψ) t)
      (tokenRow (rowSoftmax (X * projW ψ * Xᵀ) * X) t)
    have hrow := rowSoftmax_mul_tokenRow_norm_le hX (X * projW ψ * Xᵀ) t
    linarith [mul_le_mul_of_nonneg_left hrow (norm_nonneg (tokenRow (projU ψ) t))]
  have hsum := mul_le_mul_of_nonneg_left (sum_norm_tokenRow_projU_le ψ) hR
  linarith

/-- Multi-head attention output bound under `IsBoundedTokenPair` and `maxHeadNorm θ ≤ M`. -/
theorem abs_multiHeadAttn_le_of_bounded {H T d : ℕ} {R y M : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    {θ : MultiHeadSpace H T d} (hM : maxHeadNorm θ ≤ M) :
    |multiHeadAttn X θ| ≤ Real.sqrt H * M * Real.sqrt T * R := by
  have hXY' := isBoundedTokenPair_iff.mp hXY
  have hR0 : 0 ≤ R := by linarith [hXY'.2.1]
  have hM0 : 0 ≤ M := le_trans (maxHeadNorm_nonneg θ) hM
  by_cases hH : H = 0
  · subst hH
    have heq : multiHeadAttn (H := 0) X θ = 0 := by simp [multiHeadAttn_def]
    rw [heq, abs_zero]
    positivity
  · have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH)
    rw [multiHeadAttn_def, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt H)⁻¹)]
    have hsum : |∑ h : Fin H, singleHeadAttn X (headSlice θ h)| ≤
        ∑ _h : Fin H, M * Real.sqrt T * R := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun h _ ↦ ?_)
      have hs := abs_singleHeadAttn_le_of_bounded hR0 hXY'.2.2 (headSlice θ h)
      have hm : ‖headSlice θ h‖ ≤ M := le_trans (norm_headSlice_le_maxHeadNorm θ h) hM
      exact le_trans hs (by gcongr)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (Real.sqrt H)⁻¹)
    have hsqrt : (Real.sqrt H)⁻¹ * ((H : ℝ) * (M * Real.sqrt T * R)) =
        Real.sqrt H * M * Real.sqrt T * R := by
      have hsq : (H : ℝ) = Real.sqrt H * Real.sqrt H := (Real.mul_self_sqrt hHpos.le).symm
      have hsqne : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hHpos).ne'
      calc (Real.sqrt H)⁻¹ * ((H : ℝ) * (M * Real.sqrt T * R))
          = (Real.sqrt H)⁻¹ * ((Real.sqrt H * Real.sqrt H) * (M * Real.sqrt T * R)) := by
            rw [← hsq]
        _ = ((Real.sqrt H)⁻¹ * Real.sqrt H) * (Real.sqrt H * M * Real.sqrt T * R) := by ring
        _ = Real.sqrt H * M * Real.sqrt T * R := by rw [inv_mul_cancel₀ hsqne, one_mul]
    linarith

/-- Uniform sample loss bound under `IsBoundedTokenPair` and `maxHeadNorm θ ≤ M`. -/
theorem sampleLoss_le_of_bounded {H T d : ℕ} {R y M : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    {θ : MultiHeadSpace H T d} (hM : maxHeadNorm θ ≤ M) :
    0 ≤ sampleLoss X y θ ∧
      sampleLoss X y θ ≤ Real.log (1 + Real.exp (Real.sqrt H * M * Real.sqrt T * R)) := by
  refine ⟨sampleLoss_nonneg X y θ, ?_⟩
  rw [sampleLoss_def]
  refine le_trans (logisticLoss_le_log_add_exp_abs _) ?_
  have hXY' := isBoundedTokenPair_iff.mp hXY
  have habs_y : |y| = 1 := by rcases hXY'.1 with rfl | rfl <;> norm_num
  have harg : |y * multiHeadAttn X θ| ≤ Real.sqrt H * M * Real.sqrt T * R := by
    rw [abs_mul, habs_y, one_mul]
    exact abs_multiHeadAttn_le_of_bounded hXY hM
  exact Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.mpr harg])

/-- Euclidean norm is bounded by `√H * maxHeadNorm θ`. -/
theorem norm_le_sqrt_mul_maxHeadNorm {H T d : ℕ} (θ : MultiHeadSpace H T d) :
    ‖θ‖ ≤ Real.sqrt H * maxHeadNorm θ := by
  have hsq : ‖θ‖ ^ 2 ≤ (Real.sqrt H * maxHeadNorm θ) ^ 2 := by
    rw [norm_sq_multiHead_eq_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg H)]
    have hsum : ∑ h : Fin H, ‖headSlice θ h‖ ^ 2 ≤ ∑ _h : Fin H, maxHeadNorm θ ^ 2 :=
      Finset.sum_le_sum fun h _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_headSlice_le_maxHeadNorm θ h) 2
    simpa using hsum
  nlinarith [norm_nonneg θ, mul_nonneg (Real.sqrt_nonneg H) (maxHeadNorm_nonneg θ)]

/-- An i.i.d. product sample from a bounded distribution is a.s. a bounded sample set. -/
theorem ae_isBoundedSampleSet_pi {n T d : ℕ} {R : ℝ}
    (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoundedDistribution R D) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D), IsBoundedSampleSet R S := by
  rw [isBoundedDistribution_iff] at hD
  have hcoord : ∀ i : Fin n,
      ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D), IsBoundedTokenPair R (S i).1 (S i).2 := by
    intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ D) i).quasiMeasurePreserving.ae hD.2
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with S hS
  exact isBoundedSampleSet_iff.mpr ⟨hD.1, hS⟩

/-! ### 2. Leave-One-Out On-Average Stability (`lem:on-average`) -/

private def swapUpdateEquiv {α : Type*} [MeasurableSpace α] (n : ℕ) (i : Fin n) :
    ((Fin n → α) × α) ≃ᵐ ((Fin n → α) × α) where
  toFun q := (Function.update q.1 i q.2, q.1 i)
  invFun q := (Function.update q.1 i q.2, q.1 i)
  left_inv q := Prod.ext (funext fun j ↦ by by_cases hj : j = i <;> simp [hj]) (by simp)
  right_inv q := Prod.ext (funext fun j ↦ by by_cases hj : j = i <;> simp [hj]) (by simp)
  measurable_toFun := measurable_update'.prodMk ((measurable_pi_apply i).comp measurable_fst)
  measurable_invFun := measurable_update'.prodMk ((measurable_pi_apply i).comp measurable_fst)

/-- Swapping the `i`-th coordinate of a product sample with an independent fresh sample preserves
the product measure `(Measure.pi fun _ ↦ D).prod D`. -/
theorem measurePreserving_swap_update_prod_pi {α : Type*} [MeasurableSpace α]
    (D : Measure α) [IsProbabilityMeasure D] (n : ℕ) (i : Fin n) :
    MeasurePreserving (fun q : (Fin n → α) × α ↦ (Function.update q.1 i q.2, q.1 i))
      ((Measure.pi fun _ : Fin n ↦ D).prod D) ((Measure.pi fun _ : Fin n ↦ D).prod D) := by
  let P : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ D
  have hswap : MeasurePreserving
      (Prod.swap ∘ fun q : (Fin n → α) × α ↦ (Function.update q.1 i q.2, q.1 i))
      (P.prod D) (D.prod P) := by
    have hm : Measurable
        (Prod.swap ∘ fun q : (Fin n → α) × α ↦ (Function.update q.1 i q.2, q.1 i)) :=
      measurable_swap.comp (swapUpdateEquiv n i).measurable
    refine ⟨hm, ?_⟩
    refine (Measure.ext_prod_pi fun A hA s hs ↦ ?_).symm
    rw [Measure.map_apply hm (hA.prod (MeasurableSet.univ_pi hs))]
    have hpre : (Prod.swap ∘ fun q : (Fin n → α) × α ↦ (Function.update q.1 i q.2, q.1 i)) ⁻¹'
          (A ×ˢ Set.univ.pi s) =
        (Set.univ.pi (Function.update s i A)) ×ˢ s i := by
      ext ⟨S, z⟩
      simp only [Function.comp_apply, Prod.swap_prod_mk, Set.mem_preimage, Set.mem_prod,
        Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · rintro ⟨hA', hs'⟩
        refine ⟨fun j ↦ ?_, by simpa using hs' i⟩
        by_cases hj : j = i
        · subst hj; simpa using hA'
        · simpa [Function.update_of_ne hj] using hs' j
      · rintro ⟨hs', hsi⟩
        refine ⟨by simpa using hs' i, fun j ↦ ?_⟩
        by_cases hj : j = i
        · subst hj; simpa using hsi
        · simpa [Function.update_of_ne hj] using hs' j
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ D (Function.update s i A j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ D (s j)) (Finset.mem_univ i)]
    have hprod : ∏ j ∈ Finset.univ.erase i, D (Function.update s i A j) =
        ∏ j ∈ Finset.univ.erase i, D (s j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod]
    simp [mul_comm, mul_left_comm]
  have hcomp := (Measure.measurePreserving_swap (μ := D) (ν := P)).comp hswap
  have heq : (fun q : (Fin n → α) × α ↦ (Function.update q.1 i q.2, q.1 i)) =
      Prod.swap ∘ (Prod.swap ∘
        fun q : (Fin n → α) × α ↦ (Function.update q.1 i q.2, q.1 i)) := by
    funext q; simp
  rw [← heq] at hcomp
  exact hcomp

private lemma measurePreserving_swapUpdateEquiv {α : Type*} [MeasurableSpace α]
    (D : Measure α) [IsProbabilityMeasure D] (n : ℕ) (i : Fin n) :
    MeasurePreserving (swapUpdateEquiv n i)
      ((Measure.pi fun _ : Fin n ↦ D).prod D) ((Measure.pi fun _ : Fin n ↦ D).prod D) :=
  measurePreserving_swap_update_prod_pi D n i

/-- Leave-one-out on-average stability lemma (`lem:on-average`, Lei & Ying 2020 Thm. 2) proved
directly from i.i.d. symmetrization under standard Lean axioms. -/
theorem lem_on_average {n H T d : ℕ} (hn : 0 < n) {R M : ℝ}
    (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoundedDistribution R D)
    (A : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) → MultiHeadSpace H T d)
    (Aloo : Fin n → (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) → MultiHeadSpace H T d)
    (hA_meas : ∀ idx : MultiHeadIdx H T d, Measurable (fun S ↦ (A S).ofLp idx))
    (hAloo_meas : ∀ i idx, Measurable (fun S ↦ (Aloo i S).ofLp idx))
    (hAloo_upd : ∀ i S z, Aloo i (Function.update S i z) = Aloo i S)
    (hM : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D),
      maxHeadNorm (A S) ≤ M ∧ ∀ i : Fin n, maxHeadNorm (Aloo i S) ≤ M) :
    ∫ S, (testLoss D (A S) - empiricalRisk S (A S)) ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      2 * (Real.sqrt T * R * (2 * R ^ 2 * M + 1)) *
        ∫ S, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖A S - Aloo i S‖)
          ∂(Measure.pi fun _ : Fin n ↦ D) := by
  let P : Measure (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) := Measure.pi fun _ : Fin n ↦ D
  have hD' := isBoundedDistribution_iff.mp hD
  have hR1 : 1 ≤ R := hD'.1
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨S₀, hS₀⟩ := hM.exists
  have hM0 : 0 ≤ M := le_trans (maxHeadNorm_nonneg (A S₀)) hS₀.1
  let G : ℝ := Real.sqrt T * R * (2 * R ^ 2 * M + 1)
  have hG0 : 0 ≤ G := by positivity
  let C_loss : ℝ := Real.log (1 + Real.exp (Real.sqrt H * M * Real.sqrt T * R))
  have hS_bnd : ∀ᵐ S ∂P, IsBoundedSampleSet R S := ae_isBoundedSampleSet_pi D hD
  have hF_meas : Measurable (fun q : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) ×
      (Matrix (Fin T) (Fin d) ℝ × ℝ) ↦ sampleLoss q.2.1 q.2.2 (A q.1)) :=
    measurable_sampleLoss_pair hA_meas
  have hF_ae_fst : ∀ᵐ q ∂(P.prod D), maxHeadNorm (A q.1) ≤ M := by
    have hm : MeasurePreserving Prod.fst (P.prod D) P := ⟨measurable_fst, Measure.fst_prod⟩
    exact hm.quasiMeasurePreserving.ae (hM.mono fun _ h ↦ h.1)
  have hF_ae_snd : ∀ᵐ q ∂(P.prod D), IsBoundedTokenPair R q.2.1 q.2.2 := by
    have hm : MeasurePreserving Prod.snd (P.prod D) D := ⟨measurable_snd, Measure.snd_prod⟩
    exact hm.quasiMeasurePreserving.ae hD'.2
  have hF_int : Integrable (fun q : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) ×
      (Matrix (Fin T) (Fin d) ℝ × ℝ) ↦ sampleLoss q.2.1 q.2.2 (A q.1)) (P.prod D) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable C_loss ?_
    filter_upwards [hF_ae_fst, hF_ae_snd] with q hq1 hq2
    obtain ⟨hlo, hhi⟩ := sampleLoss_le_of_bounded hq2 hq1
    rw [Real.norm_of_nonneg hlo]
    exact hhi
  have htest_int : Integrable (fun S ↦ testLoss D (A S)) P := by
    simpa [testLoss_def] using hF_int.integral_prod_left
  have hcoord_int : ∀ i : Fin n, Integrable (fun S ↦ sampleLoss (S i).1 (S i).2 (A S)) P := by
    intro i
    have hm : Measurable (fun S ↦ sampleLoss (S i).1 (S i).2 (A S)) :=
      measurable_sampleLoss_of_coord
        (fun t j ↦ measurable_matrix_entry (measurable_fst.comp (measurable_pi_apply i)) t j)
        (measurable_snd.comp (measurable_pi_apply i)) hA_meas
    refine Integrable.of_bound hm.aestronglyMeasurable C_loss ?_
    filter_upwards [hS_bnd, hM] with S hSb hSM
    obtain ⟨hlo, hhi⟩ := sampleLoss_le_of_bounded ((isBoundedSampleSet_iff.mp hSb).2 i) hSM.1
    rw [Real.norm_of_nonneg hlo]
    exact hhi
  have hemp_int : Integrable (fun S ↦ empiricalRisk S (A S)) P := by
    simp_rw [empiricalRisk_def]
    exact (integrable_sum_finset Finset.univ fun i _ ↦ hcoord_int i).const_mul (n : ℝ)⁻¹
  have hdiff_int : ∀ i : Fin n, Integrable (fun S ↦ ‖A S - Aloo i S‖) P := by
    intro i
    have hm := measurable_norm_sub_of_coord hA_meas (hAloo_meas i)
    refine Integrable.of_bound hm.aestronglyMeasurable (2 * Real.sqrt H * M) ?_
    filter_upwards [hM] with S hSM
    have h1 := le_trans (norm_le_sqrt_mul_maxHeadNorm (A S))
      (mul_le_mul_of_nonneg_left hSM.1 (Real.sqrt_nonneg H))
    have h2 := le_trans (norm_le_sqrt_mul_maxHeadNorm (Aloo i S))
      (mul_le_mul_of_nonneg_left (hSM.2 i) (Real.sqrt_nonneg H))
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact le_trans (norm_sub_le _ _) (by linarith)
  have hterm_le : ∀ i : Fin n,
      ∫ S, testLoss D (A S) ∂P - ∫ S, sampleLoss (S i).1 (S i).2 (A S) ∂P ≤
        2 * G * ∫ S, ‖A S - Aloo i S‖ ∂P := by
    intro i
    have htest_eq : ∫ S, testLoss D (A S) ∂P =
        ∫ q : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) ×
          (Matrix (Fin T) (Fin d) ℝ × ℝ), sampleLoss q.2.1 q.2.2 (A q.1) ∂(P.prod D) := by
      simp_rw [testLoss_def]
      exact (integral_prod _ hF_int).symm
    have hswap_eq : ∫ q : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) ×
          (Matrix (Fin T) (Fin d) ℝ × ℝ), sampleLoss q.2.1 q.2.2 (A q.1) ∂(P.prod D) =
        ∫ q : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) ×
          (Matrix (Fin T) (Fin d) ℝ × ℝ),
          sampleLoss (q.1 i).1 (q.1 i).2 (A (Function.update q.1 i q.2)) ∂(P.prod D) :=
      ((measurePreserving_swapUpdateEquiv D n i).integral_comp'
        (fun q ↦ sampleLoss q.2.1 q.2.2 (A q.1))).symm
    have hL_int : Integrable (fun q : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) ×
          (Matrix (Fin T) (Fin d) ℝ × ℝ) ↦
          sampleLoss (q.1 i).1 (q.1 i).2 (A (Function.update q.1 i q.2))) (P.prod D) :=
      ((measurePreserving_swapUpdateEquiv D n i).integrable_comp
        hF_int.aestronglyMeasurable).mpr hF_int
    have hR_int : Integrable (fun q : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) ×
          (Matrix (Fin T) (Fin d) ℝ × ℝ) ↦
          sampleLoss (q.1 i).1 (q.1 i).2 (A q.1)) (P.prod D) := by
      have hm : Measurable (fun q : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) ×
            (Matrix (Fin T) (Fin d) ℝ × ℝ) ↦ sampleLoss (q.1 i).1 (q.1 i).2 (A q.1)) :=
        measurable_sampleLoss_of_coord
          (fun t j ↦ measurable_matrix_entry
            (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)) t j)
          (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
          (fun idx ↦ (hA_meas idx).comp measurable_fst)
      refine Integrable.of_bound hm.aestronglyMeasurable C_loss ?_
      have hfst : MeasurePreserving Prod.fst (P.prod D) P := ⟨measurable_fst, Measure.fst_prod⟩
      filter_upwards [hfst.quasiMeasurePreserving.ae hS_bnd,
        hfst.quasiMeasurePreserving.ae hM] with q hqS hqM
      obtain ⟨hlo, hhi⟩ := sampleLoss_le_of_bounded
        ((isBoundedSampleSet_iff.mp hqS).2 i) hqM.1
      rw [Real.norm_of_nonneg hlo]
      exact hhi
    have hfst_eq' : ∫ S, sampleLoss (S i).1 (S i).2 (A S) ∂P =
        ∫ q : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) ×
          (Matrix (Fin T) (Fin d) ℝ × ℝ),
          sampleLoss (q.1 i).1 (q.1 i).2 (A q.1) ∂(P.prod D) := by
      have hi_prod : ∫ q : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) ×
            (Matrix (Fin T) (Fin d) ℝ × ℝ),
            sampleLoss (q.1 i).1 (q.1 i).2 (A q.1) ∂(P.prod D) =
          ∫ S, ∫ _z : Matrix (Fin T) (Fin d) ℝ × ℝ,
            sampleLoss (S i).1 (S i).2 (A S) ∂D ∂P :=
        integral_prod _ hR_int
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hi_prod
      exact hi_prod.symm
    rw [htest_eq, hswap_eq, hfst_eq', ← integral_sub hL_int hR_int]
    let B₁ : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) × (Matrix (Fin T) (Fin d) ℝ × ℝ) → ℝ :=
      fun q ↦ G * ‖A (Function.update q.1 i q.2) - Aloo i (Function.update q.1 i q.2)‖
    let B₂ : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) × (Matrix (Fin T) (Fin d) ℝ × ℝ) → ℝ :=
      fun q ↦ G * ‖A q.1 - Aloo i q.1‖
    have hB₂_int : Integrable B₂ (P.prod D) := by
      have hm : Measurable B₂ := measurable_const.mul
        ((measurable_norm_sub_of_coord hA_meas (hAloo_meas i)).comp measurable_fst)
      refine Integrable.of_bound hm.aestronglyMeasurable (G * (2 * Real.sqrt H * M)) ?_
      have hfst : MeasurePreserving Prod.fst (P.prod D) P := ⟨measurable_fst, Measure.fst_prod⟩
      filter_upwards [hfst.quasiMeasurePreserving.ae hM] with q hqM
      have h1 := le_trans (norm_le_sqrt_mul_maxHeadNorm (A q.1))
        (mul_le_mul_of_nonneg_left hqM.1 (Real.sqrt_nonneg H))
      have h2 := le_trans (norm_le_sqrt_mul_maxHeadNorm (Aloo i q.1))
        (mul_le_mul_of_nonneg_left (hqM.2 i) (Real.sqrt_nonneg H))
      rw [Real.norm_of_nonneg (mul_nonneg hG0 (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (le_trans (norm_sub_le _ _) (by linarith)) hG0
    have hB₁_int : Integrable B₁ (P.prod D) :=
      ((measurePreserving_swapUpdateEquiv D n i).integrable_comp
        hB₂_int.aestronglyMeasurable).mpr hB₂_int
    have hae_pw : ∀ᵐ q ∂(P.prod D),
        sampleLoss (q.1 i).1 (q.1 i).2 (A (Function.update q.1 i q.2)) -
          sampleLoss (q.1 i).1 (q.1 i).2 (A q.1) ≤ B₁ q + B₂ q := by
      have hfst : MeasurePreserving Prod.fst (P.prod D) P := ⟨measurable_fst, Measure.fst_prod⟩
      have hsw := measurePreserving_swapUpdateEquiv D n i
      have hM_i : ∀ᵐ S ∂P, maxHeadNorm (A S) ≤ M ∧ maxHeadNorm (Aloo i S) ≤ M :=
        hM.mono fun _ h ↦ ⟨h.1, h.2 i⟩
      have hq1_bnd : ∀ᵐ q ∂(P.prod D), IsBoundedSampleSet R q.1 :=
        hfst.quasiMeasurePreserving.ae hS_bnd
      have hq1_M : ∀ᵐ q ∂(P.prod D), maxHeadNorm (A q.1) ≤ M ∧ maxHeadNorm (Aloo i q.1) ≤ M :=
        hfst.quasiMeasurePreserving.ae hM_i
      have hsw_M : ∀ᵐ q ∂(P.prod D),
          maxHeadNorm (A (Function.update q.1 i q.2)) ≤ M ∧
            maxHeadNorm (Aloo i (Function.update q.1 i q.2)) ≤ M :=
        hsw.quasiMeasurePreserving.ae hq1_M
      filter_upwards [hq1_bnd, hq1_M, hsw_M] with q hqS hqM hswM
      have hxy : IsBoundedTokenPair R (q.1 i).1 (q.1 i).2 :=
        (isBoundedSampleSet_iff.mp hqS).2 i
      have hterm1 : sampleLoss (q.1 i).1 (q.1 i).2 (A (Function.update q.1 i q.2)) -
            sampleLoss (q.1 i).1 (q.1 i).2 (Aloo i (Function.update q.1 i q.2)) ≤ B₁ q :=
        le_trans (le_abs_self _)
          (abs_sampleLoss_sub_le_of_maxHeadNorm_le hxy hswM.1 hswM.2)
      have hterm2 : sampleLoss (q.1 i).1 (q.1 i).2 (Aloo i q.1) -
            sampleLoss (q.1 i).1 (q.1 i).2 (A q.1) ≤ B₂ q := by
        have hle := le_trans (le_abs_self _)
          (abs_sampleLoss_sub_le_of_maxHeadNorm_le hxy hqM.2 hqM.1)
        rwa [norm_sub_rev] at hle
      have hupd : Aloo i (Function.update q.1 i q.2) = Aloo i q.1 := hAloo_upd i q.1 q.2
      linarith [congrArg (sampleLoss (q.1 i).1 (q.1 i).2) hupd]
    have hint_le : ∫ q, (sampleLoss (q.1 i).1 (q.1 i).2 (A (Function.update q.1 i q.2)) -
          sampleLoss (q.1 i).1 (q.1 i).2 (A q.1)) ∂(P.prod D) ≤
        ∫ q, (B₁ q + B₂ q) ∂(P.prod D) :=
      integral_mono_ae (hL_int.sub hR_int) (hB₁_int.add hB₂_int) hae_pw
    have hB_add : ∫ q, (B₁ q + B₂ q) ∂(P.prod D) =
        ∫ q, B₁ q ∂(P.prod D) + ∫ q, B₂ q ∂(P.prod D) := integral_add hB₁_int hB₂_int
    have hB₁_eq : ∫ q, B₁ q ∂(P.prod D) = ∫ q, B₂ q ∂(P.prod D) :=
      (measurePreserving_swapUpdateEquiv D n i).integral_comp' B₂
    have hB₂_eq : ∫ q, B₂ q ∂(P.prod D) = G * ∫ S, ‖A S - Aloo i S‖ ∂P := by
      have hi_prod : ∫ q, B₂ q ∂(P.prod D) =
          ∫ S, ∫ _z : Matrix (Fin T) (Fin d) ℝ × ℝ, B₂ (S, _z) ∂D ∂P :=
        integral_prod _ hB₂_int
      simp only [B₂, integral_const, probReal_univ, smul_eq_mul, one_mul] at hi_prod
      rw [hi_prod, integral_const_mul]
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_emp : ∫ S, empiricalRisk S (A S) ∂P =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ S, sampleLoss (S i).1 (S i).2 (A S) ∂P := by
    simp only [empiricalRisk_def, integral_const_mul]
    rw [integral_sum_finset Finset.univ fun i _ ↦ hcoord_int i]
  have hsum_diff : ∫ S, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖A S - Aloo i S‖) ∂P =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ S, ‖A S - Aloo i S‖ ∂P := by
    rw [integral_const_mul, integral_sum_finset Finset.univ fun i _ ↦ hdiff_int i]
  calc ∫ S, (testLoss D (A S) - empiricalRisk S (A S)) ∂P
      = ∫ S, testLoss D (A S) ∂P - ∫ S, empiricalRisk S (A S) ∂P :=
        integral_sub htest_int hemp_int
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n,
          (∫ S, testLoss D (A S) ∂P - ∫ S, sampleLoss (S i).1 (S i).2 (A S) ∂P) := by
        rw [hsum_emp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]
        field_simp [hn_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * G * ∫ S, ‖A S - Aloo i S‖ ∂P) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i) (by positivity)
    _ = 2 * G * ∫ S, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖A S - Aloo i S‖) ∂P := by
        rw [← Finset.mul_sum, hsum_diff]
        ring

/-- Leave-one-out on-average stability lemma specialized to `gdIterate` and `looGdIterate`. -/
theorem lem_on_average_gd {n H T d : ℕ} (hn : 0 < n) {R M : ℝ}
    (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoundedDistribution R D) (η : ℝ) (θ₀ : MultiHeadSpace H T d) (K : ℕ)
    (hM : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D),
      maxHeadNorm (gdIterate S η θ₀ K) ≤ M ∧
        ∀ i : Fin n, maxHeadNorm (looGdIterate S i η θ₀ K) ≤ M) :
    ∫ S, (testLoss D (gdIterate S η θ₀ K) - empiricalRisk S (gdIterate S η θ₀ K))
        ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      2 * (Real.sqrt T * R * (2 * R ^ 2 * M + 1)) *
        ∫ S, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖)
          ∂(Measure.pi fun _ : Fin n ↦ D) :=
  lem_on_average hn D hD (fun S ↦ gdIterate S η θ₀ K) (fun i S ↦ looGdIterate S i η θ₀ K)
    (measurable_coord_gdIterate η θ₀ K) (fun i ↦ measurable_coord_looGdIterate i η θ₀ K)
    (fun i S z ↦ looGdIterate_update_eq S i z η θ₀ K) hM

/-! ### 3. GD Expansiveness (`eq:stab1`) and On-Average Model Stability (`lem:gen_stab`) -/

/-- Gradient-descent expansiveness inequality (`eq:stab1`) for any $C^2$ function on a
finite-dimensional real Hilbert space. -/
theorem gd_expansiveness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (θ θ' : E) {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hbound : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      max (1 + η * (-minHessianEigenval f (θ' + α • (θ - θ'))))
        (η * ‖TauCeti.hessianOperator f (θ' + α • (θ - θ'))‖) ≤ C) :
    ‖(θ - η • gradient f θ) - (θ' - η • gradient f θ')‖ ≤ C * ‖θ - θ'‖ := by
  let γ : ℝ → E := fun α ↦ θ' + α • (θ - θ')
  let g : ℝ → E := fun α ↦ γ α - η • gradient f (γ α)
  have hg_deriv : ∀ α : ℝ, HasDerivAt g
      ((ContinuousLinearMap.id ℝ E - η • TauCeti.hessianOperator f (γ α)) (θ - θ')) α := by
    intro α
    have hγ : HasDerivAt γ (θ - θ') α := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id α).smul_const (θ - θ')).const_add θ'
    have hstep : HasFDerivAt (fun ψ : E ↦ ψ - η • gradient f ψ)
        (ContinuousLinearMap.id ℝ E - η • TauCeti.hessianOperator f (γ α)) (γ α) :=
      (hasFDerivAt_id (γ α)).sub ((hf.contDiffAt.hasFDerivAt_gradient).const_smul η)
    exact hstep.comp_hasDerivAt α hγ
  have hg_diff : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) 1) :=
    fun α _ ↦ (hg_deriv α).differentiableAt.differentiableWithinAt
  have hg_bound : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ g (Set.Icc (0 : ℝ) 1) α‖ ≤ C * ‖θ - θ'‖ := by
    intro α hα
    rw [(hg_deriv α).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc zero_lt_one α hα), ContinuousLinearMap.norm_toSpanSingleton]
    set A := TauCeti.hessianOperator f (γ α)
    have hSA_A : IsSelfAdjoint A := hf.contDiffAt.isSelfAdjoint_hessianOperator (x := γ α)
    have hSA_op : IsSelfAdjoint (ContinuousLinearMap.id ℝ E - η • A) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u v
      have hsymA := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSA_A) u v
      simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.coe_id, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [hsymA]
    have hmax := hbound α hα
    have hmin_le : 1 + η * (-minHessianEigenval f (γ α)) ≤ C := le_trans (le_max_left _ _) hmax
    have hnorm_le : η * ‖A‖ ≤ C := le_trans (le_max_right _ _) hmax
    have hop : ‖ContinuousLinearMap.id ℝ E - η • A‖ ≤ C := by
      refine opNorm_le_of_isSelfAdjoint hSA_op hC fun v ↦ ?_
      simp only [sub_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply, inner_sub_left,
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hmin_v : minHessianEigenval f (γ α) * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ := by
        rw [minHessianEigenval_def, real_inner_comm]
        exact ContinuousLinearMap.subspaceMinEigenvalue_mul_norm_sq_le A ⊤ Submodule.mem_top
      have hup_v : ⟪A v, v⟫_ℝ ≤ ‖A‖ * ‖v‖ ^ 2 := by
        have h0 := le_trans (real_inner_le_norm (A v) v)
          (mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg v))
        exact h0.trans_eq (by ring)
      have h1 : ‖v‖ ^ 2 - η * ⟪A v, v⟫_ℝ ≤ C * ‖v‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hmin_v hη
        have hc := mul_le_mul_of_nonneg_right hmin_le (sq_nonneg ‖v‖)
        linarith
      have h2 : -C * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 - η * ⟪A v, v⟫_ℝ := by
        have hm := mul_le_mul_of_nonneg_left hup_v hη
        have hc := mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg ‖v‖)
        nlinarith [sq_nonneg ‖v‖]
      exact abs_le.mpr ⟨by linarith, h1⟩
    exact le_trans ((ContinuousLinearMap.id ℝ E - η • A).le_opNorm (θ - θ'))
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_fderivWithin_le hg_diff hg_bound
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = θ - η • gradient f θ := by simp [g, γ]
  have hg0 : g 0 = θ' - η • gradient f θ' := by simp [g, γ]
  rw [hg1, hg0, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

private lemma exp_one_tenth_le_two : Real.exp (1 / 10 : ℝ) ≤ 2 := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (1 / 10 : ℝ) := Real.exp_pos _
  have hle : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
    rw [← one_div_le_one_div (by positivity) hpos]
    simpa [one_div] using h1
  linarith

private lemma head_cond_36_of_256 {d T H : ℕ} {R B G : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hG : 0 ≤ G)
    (hH : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H) :
    36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H := by
  have hnn : 0 ≤ (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 := by positivity
  linarith

/-- Per-sample leave-one-out stability bound along `gdIterate` (`lem_gen_stab_of_bound` part 1). -/
theorem norm_gdIterate_sub_loo_le_of_bound {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d)
    {R B G : ℝ} {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} {K : ℕ} (hK : 0 < K)
    (hB : ‖θ - θ₀‖ ≤ B) (hG : maxHeadNorm θ ≤ G)
    (hH : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η) (hη1 : η ≤ 1)
    (hη_rho : η * rhoFactor H T d R (3 * B + G) ≤ 1)
    (hη_loss : η * (K : ℝ) * empiricalRisk S θ ≤ B ^ 2)
    (hη_init : η * empiricalRisk S θ₀ ≤ B ^ 2) (i : Fin n) :
    ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖ ≤
      2 * η * (Real.sqrt T * R * (2 * R ^ 2 * (3 * B + G) + 1)) / (n : ℝ) *
        ∑ k ∈ Finset.range K, sampleLoss (S i).1 (S i).2 (gdIterate S η θ₀ k) := by
  have hS' := isBoundedSampleSet_iff.mp hS
  have hR1 : 1 ≤ R := hS'.1
  have hR0 : 0 ≤ R := by linarith
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hB
  have hG0 : 0 ≤ G := le_trans (maxHeadNorm_nonneg θ) hG
  let b1M : ℝ := Real.sqrt T * R * (2 * R ^ 2 * (3 * B + G) + 1)
  have hb1M0 : 0 ≤ b1M := by positivity
  let b3M : ℝ := 2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
    (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1)
  have hb3M0 : 0 ≤ b3M := by positivity
  by_cases hHz : H = 0
  · subst hHz
    have heq : gdIterate S η θ₀ K = looGdIterate S i η θ₀ K := Subsingleton.elim _ _
    rw [heq, sub_self, norm_zero]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, sampleLoss (S i).1 (S i).2 (gdIterate S η θ₀ k) :=
      Finset.sum_nonneg fun k _ ↦ sampleLoss_nonneg _ _ _
    positivity
  · have hHpos : 0 < Real.sqrt H := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hHz))
    have hH36 := head_cond_36_of_256 hR0 hB0 hG0 hH
    have hη_loo_loss : η * (K : ℝ) * looEmpiricalRisk S i θ ≤ B ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (looEmpiricalRisk_le_empiricalRisk S i θ)
        (mul_nonneg hη_pos.le (Nat.cast_nonneg K))
      exact le_trans (by simpa [mul_assoc] using hm) hη_loss
    have hη_loo_init : η * looEmpiricalRisk S i θ₀ ≤ B ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left (looEmpiricalRisk_le_empiricalRisk S i θ₀) hη_pos.le)
        hη_init
    have htrain := thm_train_of_bound hT hd hS hK hB hG hH36 hη_pos hη1 hη_rho hη_loss hη_init
    have htrain_loo := thm_train_loo_of_bound hT hd hS i hK hB hG hH36 hη_pos hη1 hη_rho
      hη_loo_loss hη_loo_init
    let αseq : ℕ → ℝ := fun k ↦ (4 * η * b3M / (3 * Real.sqrt H)) *
      (looEmpiricalRisk S i (gdIterate S η θ₀ k) + looEmpiricalRisk S i (looGdIterate S i η θ₀ k))
    have hα_nn : ∀ k, 0 ≤ αseq k := fun k ↦ mul_nonneg (by positivity)
      (add_nonneg (looEmpiricalRisk_nonneg _ _ _) (looEmpiricalRisk_nonneg _ _ _))
    let βseq : ℕ → ℝ := fun k ↦
      (η * b1M / (n : ℝ)) * sampleLoss (S i).1 (S i).2 (gdIterate S η θ₀ k)
    have hβ_nn : ∀ k, 0 ≤ βseq k := fun k ↦
      mul_nonneg (by positivity) (sampleLoss_nonneg _ _ _)
    have hstep : ∀ k < K,
        ‖gdIterate S η θ₀ (k + 1) - looGdIterate S i η θ₀ (k + 1)‖ ≤
          (1 + αseq k) * ‖gdIterate S η θ₀ k - looGdIterate S i η θ₀ k‖ + βseq k := by
      intro k hk
      set θk := gdIterate S η θ₀ k
      set θk' := looGdIterate S i η θ₀ k
      have hdecomp : gdIterate S η θ₀ (k + 1) - looGdIterate S i η θ₀ (k + 1) =
          ((θk - η • gradient (looEmpiricalRisk S i) θk) -
            (θk' - η • gradient (looEmpiricalRisk S i) θk')) -
          (η * (n : ℝ)⁻¹) • gradient (sampleLoss (S i).1 (S i).2) θk := by
        rw [gdIterate_succ, looGdIterate_succ, gradient_empiricalRisk_eq_loo_add S i θk]
        simp only [smul_add, smul_smul]
        abel
      rw [hdecomp]
      have htri := norm_sub_le
        ((θk - η • gradient (looEmpiricalRisk S i) θk) -
          (θk' - η • gradient (looEmpiricalRisk S i) θk'))
        ((η * (n : ℝ)⁻¹) • gradient (sampleLoss (S i).1 (S i).2) θk)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at htri
      have hsample_grad : η * (n : ℝ)⁻¹ * ‖gradient (sampleLoss (S i).1 (S i).2) θk‖ ≤ βseq k := by
        have hg := norm_gradient_sampleLoss_le_beta1 (hS'.2 i) θk
        have hb1_le : beta1 R θk ≤ b1M := by
          rw [beta1_def]; dsimp only [b1M]; gcongr; exact htrain.2.2.2.1 k hk.le
        have hsl := sampleLoss_nonneg (S i).1 (S i).2 θk
        have h1 : ‖gradient (sampleLoss (S i).1 (S i).2) θk‖ ≤
            b1M * sampleLoss (S i).1 (S i).2 θk := le_trans hg (by gcongr)
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η * (n : ℝ)⁻¹)
        exact hm.trans_eq (by dsimp only [βseq]; ring)
      have hglqc_cond : 2 * max (beta3 R θk) (beta3 R θk') * ‖θk - θk'‖ ^ 2 ≤ Real.sqrt H := by
        have hb3_k : beta3 R θk ≤ b3M := by
          rw [beta3_def]; dsimp only [b3M]; gcongr; exact htrain.2.2.2.1 k hk.le
        have hb3_k' : beta3 R θk' ≤ b3M := by
          rw [beta3_def]; dsimp only [b3M]; gcongr; exact htrain_loo.2.2.2.1 k hk.le
        have hmax_b3 : max (beta3 R θk) (beta3 R θk') ≤ b3M := max_le hb3_k hb3_k'
        have hdist_diff : ‖θk - θk'‖ ≤ 8 * B := by
          have htri' : ‖θk - θk'‖ ≤ ‖θk - θ₀‖ + ‖θk' - θ₀‖ := by
            simpa [sub_sub_sub_cancel_right] using norm_sub_le (θk - θ₀) (θk' - θ₀)
          linarith [htrain.2.2.1 k hk.le, htrain_loo.2.2.1 k hk.le]
        have hsq_diff : ‖θk - θk'‖ ^ 2 ≤ 64 * B ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) hdist_diff 2).trans_eq (by ring)
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hmax_b3 zero_le_two) hsq_diff
          (sq_nonneg _) (by positivity)
        have hid : 2 * b3M * (64 * B ^ 2) = 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) *
            R ^ 3 * (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 := by
          dsimp only [b3M]; ring
        linarith
      have hexp : ‖(θk - η • gradient (looEmpiricalRisk S i) θk) -
            (θk' - η • gradient (looEmpiricalRisk S i) θk')‖ ≤
          (1 + αseq k) * ‖θk - θk'‖ := by
        refine gd_expansiveness (contDiff_looEmpiricalRisk S i) θk θk' hη_pos.le
          (add_nonneg zero_le_one (hα_nn k)) fun α hα ↦ ?_
        set ψ := θk' + α • (θk - θk')
        have hψ_eq : ψ = α • θk + (1 - α) • θk' := by dsimp only [ψ]; module
        have hm_ψ : maxHeadNorm ψ ≤ 3 * B + G := by
          rw [hψ_eq]
          exact le_trans (maxHeadNorm_convex_combo_le' θk θk' hα.1 hα.2)
            (max_le (htrain.2.2.2.1 k hk.le) (htrain_loo.2.2.2.1 k hk.le))
        have hb3_ψ : beta3 R ψ ≤ b3M := by rw [beta3_def]; dsimp only [b3M]; gcongr
        have hb2_ψ : beta2 R ψ ≤ rhoFactor H T d R (3 * B + G) := by
          refine beta2_le_rhoFactor_of_le hT hd hR1 (by positivity) ?_
          have h1 : 3 * B + G ≤ (2 * Real.sqrt T * R ^ 3 + 1) * (3 * B + G) :=
            le_mul_of_one_le_left (by positivity)
              (by linarith [show 0 ≤ 2 * Real.sqrt T * R ^ 3 by positivity])
          linarith [show 0 ≤ Real.sqrt T * R by positivity]
        have hpart2 : η * ‖TauCeti.hessianOperator (looEmpiricalRisk S i) ψ‖ ≤ 1 + αseq k := by
          have hhess := norm_hessianOperator_looEmpiricalRisk_le_beta2 hS i ψ
          have hle1 : η * ‖TauCeti.hessianOperator (looEmpiricalRisk S i) ψ‖ ≤ 1 :=
            le_trans (mul_le_mul_of_nonneg_left (le_trans hhess hb2_ψ) hη_pos.le) hη_rho
          linarith [hα_nn k]
        have hglqc := prop_glqc_looEmpiricalRisk' hS i hglqc_cond α hα
        rw [← hψ_eq] at hglqc
        have hL_sum : looEmpiricalRisk S i ψ ≤
            (4 / 3 : ℝ) * (looEmpiricalRisk S i θk + looEmpiricalRisk S i θk') :=
          le_trans hglqc (mul_le_mul_of_nonneg_left
            (max_le (by linarith [looEmpiricalRisk_nonneg S i θk'])
              (by linarith [looEmpiricalRisk_nonneg S i θk])) (by norm_num))
        have hmin := minHessianEigenval_looEmpiricalRisk_ge_beta3 hS i ψ
        have hneg_min : -minHessianEigenval (looEmpiricalRisk S i) ψ ≤
            (Real.sqrt H)⁻¹ * b3M * looEmpiricalRisk S i ψ := by
          have hL0 := looEmpiricalRisk_nonneg S i ψ
          have hmul : (Real.sqrt H)⁻¹ * beta3 R ψ * looEmpiricalRisk S i ψ ≤
              (Real.sqrt H)⁻¹ * b3M * looEmpiricalRisk S i ψ := by gcongr
          linarith
        have hpart1 : 1 + η * (-minHessianEigenval (looEmpiricalRisk S i) ψ) ≤ 1 + αseq k := by
          have h1 : η * (-minHessianEigenval (looEmpiricalRisk S i) ψ) ≤
              η * ((Real.sqrt H)⁻¹ * b3M * looEmpiricalRisk S i ψ) :=
            mul_le_mul_of_nonneg_left hneg_min hη_pos.le
          have h2 : η * ((Real.sqrt H)⁻¹ * b3M * looEmpiricalRisk S i ψ) ≤ αseq k := by
            have hmul := mul_le_mul_of_nonneg_left hL_sum
              (by positivity : 0 ≤ η * ((Real.sqrt H)⁻¹ * b3M))
            simpa [αseq, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
          linarith
        exact max_le hpart1 hpart2
      linarith
    have hunroll : ∀ k ≤ K,
        ‖gdIterate S η θ₀ k - looGdIterate S i η θ₀ k‖ ≤
          (∏ l ∈ Finset.range k, (1 + αseq l)) * ∑ j ∈ Finset.range k, βseq j := by
      intro k hk
      induction k with
      | zero => simp [gdIterate_zero, looGdIterate_zero]
      | succ k ih =>
          have hkK : k < K := hk
          have hih := ih (Nat.le_of_lt hkK)
          have hs := hstep k hkK
          have hprod_ge1 : 1 ≤ ∏ l ∈ Finset.range (k + 1), (1 + αseq l) :=
            Finset.one_le_prod₀ fun l _ ↦ by linarith [hα_nn l]
          have hprod_eq : (1 + αseq k) * ∏ l ∈ Finset.range k, (1 + αseq l) =
              ∏ l ∈ Finset.range (k + 1), (1 + αseq l) := by
            rw [Finset.prod_range_succ, mul_comm]
          have h1 : (1 + αseq k) * ‖gdIterate S η θ₀ k - looGdIterate S i η θ₀ k‖ ≤
              (∏ l ∈ Finset.range (k + 1), (1 + αseq l)) * ∑ j ∈ Finset.range k, βseq j := by
            have hm := mul_le_mul_of_nonneg_left hih (by linarith [hα_nn k] : 0 ≤ 1 + αseq k)
            linarith [show (1 + αseq k) * ((∏ l ∈ Finset.range k, (1 + αseq l)) *
                ∑ j ∈ Finset.range k, βseq j) =
              (∏ l ∈ Finset.range (k + 1), (1 + αseq l)) * ∑ j ∈ Finset.range k, βseq j by
                rw [← mul_assoc, hprod_eq]]
          have h2 : βseq k ≤ (∏ l ∈ Finset.range (k + 1), (1 + αseq l)) * βseq k :=
            le_mul_of_one_le_left (hβ_nn k) hprod_ge1
          rw [Finset.sum_range_succ, mul_add]
          linarith
    have hsum_α : ∑ l ∈ Finset.range K, αseq l ≤ 1 / 10 := by
      have hsum_emp := (sum_empiricalRisk_range_le hT hd hS hK hB hG hH36 hη_pos hη1 hη_rho
        hη_loss hη_init).2
      have hsum_loo := (sum_looEmpiricalRisk_range_le hT hd hS i hK hB hG hH36 hη_pos hη1 hη_rho
        hη_loo_loss hη_loo_init).2
      have hloo_le : ∑ l ∈ Finset.range K, looEmpiricalRisk S i (gdIterate S η θ₀ l) ≤
          ∑ l ∈ Finset.range K, empiricalRisk S (gdIterate S η θ₀ l) :=
        Finset.sum_le_sum fun l _ ↦ looEmpiricalRisk_le_empiricalRisk S i _
      have hloo_theta : looEmpiricalRisk S i θ ≤ empiricalRisk S θ :=
        looEmpiricalRisk_le_empiricalRisk S i θ
      have hsum_both : ∑ l ∈ Finset.range K,
            (looEmpiricalRisk S i (gdIterate S η θ₀ l) +
              looEmpiricalRisk S i (looGdIterate S i η θ₀ l)) ≤
          4 * (K : ℝ) * empiricalRisk S θ + 9 * B ^ 2 / (2 * η) := by
        rw [Finset.sum_add_distrib]
        have h1 : 2 * (K : ℝ) * looEmpiricalRisk S i θ ≤ 2 * (K : ℝ) * empiricalRisk S θ := by
          gcongr
        have hid : 9 * B ^ 2 / (4 * η) + 9 * B ^ 2 / (4 * η) = 9 * B ^ 2 / (2 * η) := by ring
        linarith
      have hη_both : η * ∑ l ∈ Finset.range K,
            (looEmpiricalRisk S i (gdIterate S η θ₀ l) +
              looEmpiricalRisk S i (looGdIterate S i η θ₀ l)) ≤ (17 / 2 : ℝ) * B ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hsum_both hη_pos.le
        have hid : η * (4 * (K : ℝ) * empiricalRisk S θ + 9 * B ^ 2 / (2 * η)) =
            4 * (η * (K : ℝ) * empiricalRisk S θ) + (9 / 2 : ℝ) * B ^ 2 := by
          field_simp [hη_pos.ne']
        linarith
      have hsum_α_eq : ∑ l ∈ Finset.range K, αseq l =
          (4 * b3M / (3 * Real.sqrt H)) * (η * ∑ l ∈ Finset.range K,
            (looEmpiricalRisk S i (gdIterate S η θ₀ l) +
              looEmpiricalRisk S i (looGdIterate S i η θ₀ l))) := by
        dsimp only [αseq]
        rw [← Finset.mul_sum]
        ring
      rw [hsum_α_eq]
      have hle_b3 : (4 * b3M / (3 * Real.sqrt H)) * ((17 / 2 : ℝ) * B ^ 2) ≤ 1 / 10 := by
        have h256 : 128 * b3M * B ^ 2 ≤ Real.sqrt H := by
          have hid : 128 * b3M * B ^ 2 = 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
              (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 := by
            dsimp only [b3M]; ring
          linarith
        have hdiv : b3M * B ^ 2 / Real.sqrt H ≤ 1 / 128 := by
          rw [div_le_iff₀ hHpos]
          linarith
        have hid2 : (4 * b3M / (3 * Real.sqrt H)) * ((17 / 2 : ℝ) * B ^ 2) =
            (34 / 3 : ℝ) * (b3M * B ^ 2 / Real.sqrt H) := by ring
        rw [hid2]
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left hη_both (by positivity)) hle_b3
    have hprod_le2 : ∏ l ∈ Finset.range K, (1 + αseq l) ≤ 2 := by
      have h1 : ∏ l ∈ Finset.range K, (1 + αseq l) ≤ ∏ l ∈ Finset.range K, Real.exp (αseq l) :=
        Finset.prod_le_prod₀ (fun l _ ↦ by linarith [hα_nn l]) fun l _ ↦ by
          linarith [Real.add_one_le_exp (αseq l)]
      have h2 : ∏ l ∈ Finset.range K, Real.exp (αseq l) =
          Real.exp (∑ l ∈ Finset.range K, αseq l) := (Real.exp_sum _ _).symm
      exact le_trans h1 (le_trans (h2 ▸ Real.exp_le_exp.mpr hsum_α) exp_one_tenth_le_two)
    have hK_unroll := hunroll K le_rfl
    have hsum_β_nn : 0 ≤ ∑ j ∈ Finset.range K, βseq j := Finset.sum_nonneg fun j _ ↦ hβ_nn j
    have hmul2 := mul_le_mul_of_nonneg_right hprod_le2 hsum_β_nn
    have hrhs_eq : 2 * ∑ j ∈ Finset.range K, βseq j =
        2 * η * b1M / (n : ℝ) *
          ∑ k ∈ Finset.range K, sampleLoss (S i).1 (S i).2 (gdIterate S η θ₀ k) := by
      dsimp only [βseq]
      rw [← Finset.mul_sum]
      ring
    linarith

/-- Radius-parameterized on-average model stability (`lem_gen_stab_of_bound`). -/
theorem lem_gen_stab_of_bound {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d)
    {R B G : ℝ} {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} {K : ℕ} (hK : 0 < K)
    (hB : ‖θ - θ₀‖ ≤ B) (hG : maxHeadNorm θ ≤ G)
    (hH : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η) (hη1 : η ≤ 1)
    (hη_rho : η * rhoFactor H T d R (3 * B + G) ≤ 1)
    (hη_loss : η * (K : ℝ) * empiricalRisk S θ ≤ B ^ 2)
    (hη_init : η * empiricalRisk S θ₀ ≤ B ^ 2) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖ ≤
      (2 * η * (Real.sqrt T * R * (2 * R ^ 2 * (3 * B + G) + 1)) / (n : ℝ)) *
        (2 * (K : ℝ) * empiricalRisk S θ + 9 * B ^ 2 / (4 * η)) := by
  have hS' := isBoundedSampleSet_iff.mp hS
  have hR0 : 0 ≤ R := by linarith [hS'.1]
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hB
  have hG0 : 0 ≤ G := le_trans (maxHeadNorm_nonneg θ) hG
  let c : ℝ := 2 * η * (Real.sqrt T * R * (2 * R ^ 2 * (3 * B + G) + 1)) / (n : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hsum_i : ∑ i : Fin n, ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖ ≤
      c * ∑ i : Fin n, ∑ k ∈ Finset.range K, sampleLoss (S i).1 (S i).2 (gdIterate S η θ₀ k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      norm_gdIterate_sub_loo_le_of_bound hn hT hd hS hK hB hG hH hη_pos hη1 hη_rho hη_loss
        hη_init i
  have havg_sum : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖ ≤
      c * ∑ k ∈ Finset.range K, empiricalRisk S (gdIterate S η θ₀ k) := by
    have hm := mul_le_mul_of_nonneg_left hsum_i (by positivity : 0 ≤ (n : ℝ)⁻¹)
    have hid : (n : ℝ)⁻¹ * (c * ∑ i : Fin n, ∑ k ∈ Finset.range K,
          sampleLoss (S i).1 (S i).2 (gdIterate S η θ₀ k)) =
        c * ∑ k ∈ Finset.range K, empiricalRisk S (gdIterate S η θ₀ k) := by
      rw [Finset.sum_comm]
      simp only [empiricalRisk_def, ← Finset.mul_sum]
      ring
    linarith
  have hsum_emp := (sum_empiricalRisk_range_le hT hd hS hK hB hG
    (head_cond_36_of_256 hR0 hB0 hG0 hH) hη_pos hη1 hη_rho hη_loss hη_init).2
  exact le_trans havg_sum (mul_le_mul_of_nonneg_left hsum_emp hc0)

/-- On-average model stability (`lem:gen_stab`) in terms of `tildeBeta1 R θ₀ θ`. -/
theorem lem_gen_stab {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d) {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} {K : ℕ} (hK : 0 < K)
    (hH : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1) * ‖θ - θ₀‖ ^ 2 ≤
      Real.sqrt H)
    (hη_pos : 0 < η)
    (hη : η ≤ min 1 (min (rhoSmooth R θ₀ θ)⁻¹
      (min (‖θ - θ₀‖ ^ 2 / ((K : ℝ) * empiricalRisk S θ))
        (‖θ - θ₀‖ ^ 2 / empiricalRisk S θ₀)))) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖ ≤
      (2 * η * tildeBeta1 R θ₀ θ / (n : ℝ)) *
        (2 * (K : ℝ) * empiricalRisk S θ + 9 * ‖θ - θ₀‖ ^ 2 / (4 * η)) := by
  have hR1 : 1 ≤ R := (isBoundedSampleSet_iff.mp hS).1
  have hrho_pos : 0 < rhoSmooth R θ₀ θ := by
    rw [rhoSmooth_def]
    exact rhoFactor_pos H hT hd hR1 (by linarith [norm_nonneg (θ - θ₀), maxHeadNorm_nonneg θ])
  have hη1 : η ≤ 1 := le_trans hη (min_le_left _ _)
  have hη_rest := le_trans hη (min_le_right _ _)
  have hη_rho : η * rhoFactor H T d R (3 * ‖θ - θ₀‖ + maxHeadNorm θ) ≤ 1 := by
    have hle : η ≤ 1 / rhoSmooth R θ₀ θ := by
      rw [one_div]; exact le_trans hη_rest (min_le_left _ _)
    rw [← rhoSmooth_def]; exact (le_div_iff₀ hrho_pos).mp hle
  have hη_rest2 := le_trans hη_rest (min_le_right _ _)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hη_loss : η * (K : ℝ) * empiricalRisk S θ ≤ ‖θ - θ₀‖ ^ 2 := by
    rw [mul_assoc]
    exact (le_div_iff₀ (mul_pos hKpos (empiricalRisk_pos hn S θ))).mp
      (le_trans hη_rest2 (min_le_left _ _))
  have hη_init : η * empiricalRisk S θ₀ ≤ ‖θ - θ₀‖ ^ 2 :=
    (le_div_iff₀ (empiricalRisk_pos hn S θ₀)).mp (le_trans hη_rest2 (min_le_right _ _))
  simpa [tildeBeta1_def] using lem_gen_stab_of_bound hn hT hd hS hK le_rfl le_rfl hH hη_pos hη1
    hη_rho hη_loss hη_init

/-! ### 4. Main Generalization Theorems (`thm:gen`, `thm:gen appendix`, `coro:gen interpol`) -/

private lemma gen_gap_of_ae_stab_bound {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d)
    {R M : ℝ} (hM0 : 0 ≤ M) (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoundedDistribution R D) {θ₀ : MultiHeadSpace H T d} {η : ℝ} {K : ℕ}
    (hη_pos : 0 < η) (hη_rho : η * rhoFactor H T d R M ≤ 1)
    {Φ : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) → ℝ}
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin n ↦ D))
    (hM_ae : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D),
      maxHeadNorm (gdIterate S η θ₀ K) ≤ M ∧
        ∀ i : Fin n, maxHeadNorm (looGdIterate S i η θ₀ K) ≤ M)
    (hstab_ae : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖ ≤
        (2 * η * (Real.sqrt T * R * (2 * R ^ 2 * M + 1)) / (n : ℝ)) * Φ S) :
    ∫ S, (testLoss D (gdIterate S η θ₀ K) - empiricalRisk S (gdIterate S η θ₀ K))
        ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      (4 / (n : ℝ)) * ∫ S, Φ S ∂(Measure.pi fun _ : Fin n ↦ D) := by
  let P : Measure (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) := Measure.pi fun _ : Fin n ↦ D
  have hR1 : 1 ≤ R := (isBoundedDistribution_iff.mp hD).1
  have hR0 : 0 ≤ R := by linarith
  let b1M : ℝ := Real.sqrt T * R * (2 * R ^ 2 * M + 1)
  have hb1M0 : 0 ≤ b1M := by positivity
  have hon := lem_on_average_gd hn D hD η θ₀ K hM_ae
  have hdiff_int : ∀ i : Fin n, Integrable
      (fun S ↦ ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖) P := by
    intro i
    refine Integrable.of_bound (measurable_norm_gdIterate_sub_loo i η θ₀ K).aestronglyMeasurable
      (2 * Real.sqrt H * M) ?_
    filter_upwards [hM_ae] with S hSM
    have h1 := le_trans (norm_le_sqrt_mul_maxHeadNorm (gdIterate S η θ₀ K))
      (mul_le_mul_of_nonneg_left hSM.1 (Real.sqrt_nonneg H))
    have h2 := le_trans (norm_le_sqrt_mul_maxHeadNorm (looGdIterate S i η θ₀ K))
      (mul_le_mul_of_nonneg_left (hSM.2 i) (Real.sqrt_nonneg H))
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact le_trans (norm_sub_le _ _) (by linarith)
  have hstab_int : Integrable (fun S ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖) P :=
    (integrable_sum_finset Finset.univ fun i _ ↦ hdiff_int i).const_mul (n : ℝ)⁻¹
  have hint_mono :=
    integral_mono_ae hstab_int (hΦ_int.const_mul (2 * η * b1M / (n : ℝ))) hstab_ae
  have hint_rhs : ∫ S, (2 * η * b1M / (n : ℝ)) * Φ S ∂P =
      (2 * η * b1M / (n : ℝ)) * ∫ S, Φ S ∂P := integral_const_mul _ _
  have hcomb : ∫ S, (testLoss D (gdIterate S η θ₀ K) - empiricalRisk S (gdIterate S η θ₀ K)) ∂P ≤
      (4 / (n : ℝ)) * (η * b1M ^ 2) * ∫ S, Φ S ∂P := by
    have hm := mul_le_mul_of_nonneg_left (hint_mono.trans_eq hint_rhs) (by positivity : 0 ≤ 2 * b1M)
    have hid : 2 * b1M * ((2 * η * b1M / (n : ℝ)) * ∫ S, Φ S ∂P) =
        (4 / (n : ℝ)) * (η * b1M ^ 2) * ∫ S, Φ S ∂P := by ring
    linarith
  have hηb1 : η * b1M ^ 2 ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (tildeBeta1_sq_le_rhoFactor hT hd hR1 hM0) hη_pos.le)
      hη_rho
  have hI0 : 0 ≤ ∫ S, Φ S ∂P := by
    have hPhi_ae : ∀ᵐ S ∂P, 0 ≤ Φ S := by
      have hsqT : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
      have hRpos : 0 < R := by linarith
      have hcoef_pos : 0 < 2 * η * b1M / (n : ℝ) := by dsimp only [b1M]; positivity
      filter_upwards [hstab_ae] with S hS
      have hLHS : 0 ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖ :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
      by_contra hlt
      have hneg : (2 * η * b1M / (n : ℝ)) * Φ S < 0 :=
        mul_neg_of_pos_of_neg hcoef_pos (not_le.mp hlt)
      linarith
    exact integral_nonneg_of_ae hPhi_ae
  have h4n0 : 0 ≤ (4 / (n : ℝ)) * ∫ S, Φ S ∂P := by positivity
  calc ∫ S, (testLoss D (gdIterate S η θ₀ K) - empiricalRisk S (gdIterate S η θ₀ K)) ∂P
      ≤ (4 / (n : ℝ)) * (η * b1M ^ 2) * ∫ S, Φ S ∂P := hcomb
    _ = (η * b1M ^ 2) * ((4 / (n : ℝ)) * ∫ S, Φ S ∂P) := by ring
    _ ≤ 1 * ((4 / (n : ℝ)) * ∫ S, Φ S ∂P) := mul_le_mul_of_nonneg_right hηb1 h4n0
    _ = (4 / (n : ℝ)) * ∫ S, Φ S ∂P := one_mul _

/-- Generalization gap bound (`thm:gen appendix`) for a measurable sample-dependent witness `θ S`
with uniform bounds `‖θ S - θ₀‖ ≤ B` and `maxHeadNorm (θ S) ≤ G`. -/
theorem thm_gen_of_bound {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d) {R B G : ℝ}
    (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoundedDistribution R D)
    (θ : (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) → MultiHeadSpace H T d)
    (hθ_meas : AEStronglyMeasurable (fun S ↦ empiricalRisk S (θ S))
      (Measure.pi fun _ : Fin n ↦ D))
    (θ₀ : MultiHeadSpace H T d) {η : ℝ} {K : ℕ} (hK : 0 < K)
    (hBG_ae : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D),
      ‖θ S - θ₀‖ ≤ B ∧ maxHeadNorm (θ S) ≤ G)
    (hH : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η) (hη1 : η ≤ 1)
    (hη_rho : η * rhoFactor H T d R (3 * B + G) ≤ 1)
    (hη_loss : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D),
      η * (K : ℝ) * empiricalRisk S (θ S) ≤ B ^ 2 ∧ η * empiricalRisk S θ₀ ≤ B ^ 2) :
    ∫ S, (testLoss D (gdIterate S η θ₀ K) - empiricalRisk S (gdIterate S η θ₀ K))
        ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      (4 / (n : ℝ)) * ∫ S, (2 * (K : ℝ) * empiricalRisk S (θ S) + 9 * B ^ 2 / (4 * η))
        ∂(Measure.pi fun _ : Fin n ↦ D) := by
  let P : Measure (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) := Measure.pi fun _ : Fin n ↦ D
  have hS_bnd : ∀ᵐ S ∂P, IsBoundedSampleSet R S := ae_isBoundedSampleSet_pi D hD
  obtain ⟨S₀, hS₀⟩ := hBG_ae.exists
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hS₀.1
  have hG0 : 0 ≤ G := le_trans (maxHeadNorm_nonneg (θ S₀)) hS₀.2
  have hM0 : 0 ≤ 3 * B + G := by positivity
  have hR0 : 0 ≤ R := by linarith [(isBoundedDistribution_iff.mp hD).1]
  have hH36 := head_cond_36_of_256 hR0 hB0 hG0 hH
  have hM_ae : ∀ᵐ S ∂P,
      maxHeadNorm (gdIterate S η θ₀ K) ≤ 3 * B + G ∧
        ∀ i : Fin n, maxHeadNorm (looGdIterate S i η θ₀ K) ≤ 3 * B + G := by
    filter_upwards [hS_bnd, hBG_ae, hη_loss] with S hSb hBG hL
    refine ⟨(thm_train_of_bound hT hd hSb hK hBG.1 hBG.2 hH36 hη_pos hη1 hη_rho hL.1 hL.2).2.2.2.1
      K le_rfl, fun i ↦ ?_⟩
    have hL1 : η * (K : ℝ) * looEmpiricalRisk S i (θ S) ≤ B ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (looEmpiricalRisk_le_empiricalRisk S i (θ S))
        (mul_nonneg hη_pos.le (Nat.cast_nonneg K))
      exact le_trans (by simpa [mul_assoc] using hm) hL.1
    have hL2 : η * looEmpiricalRisk S i θ₀ ≤ B ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left (looEmpiricalRisk_le_empiricalRisk S i θ₀) hη_pos.le)
        hL.2
    exact (thm_train_loo_of_bound hT hd hSb i hK hBG.1 hBG.2 hH36 hη_pos hη1 hη_rho
      hL1 hL2).2.2.2.1 K le_rfl
  have hstab_ae : ∀ᵐ S ∂P,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖ ≤
        (2 * η * (Real.sqrt T * R * (2 * R ^ 2 * (3 * B + G) + 1)) / (n : ℝ)) *
          (2 * (K : ℝ) * empiricalRisk S (θ S) + 9 * B ^ 2 / (4 * η)) := by
    filter_upwards [hS_bnd, hBG_ae, hη_loss] with S hSb hBG hL
    exact lem_gen_stab_of_bound hn hT hd hSb hK hBG.1 hBG.2 hH hη_pos hη1 hη_rho hL.1 hL.2
  let C_loss : ℝ := Real.log (1 + Real.exp (Real.sqrt H * G * Real.sqrt T * R))
  have hemp_int : Integrable (fun S ↦ empiricalRisk S (θ S)) P := by
    refine Integrable.of_bound hθ_meas C_loss ?_
    filter_upwards [hS_bnd, hBG_ae] with S hSb hBG
    have hnonneg := empiricalRisk_nonneg S (θ S)
    rw [Real.norm_of_nonneg hnonneg, empiricalRisk_def]
    have hsum : ∑ i : Fin n, sampleLoss (S i).1 (S i).2 (θ S) ≤ ∑ _i : Fin n, C_loss :=
      Finset.sum_le_sum fun i _ ↦
        (sampleLoss_le_of_bounded ((isBoundedSampleSet_iff.mp hSb).2 i) hBG.2).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, sampleLoss (S i).1 (S i).2 (θ S)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * C_loss) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C_loss := by field_simp [hn_pos.ne']
  have hΦ_int : Integrable
      (fun S ↦ 2 * (K : ℝ) * empiricalRisk S (θ S) + 9 * B ^ 2 / (4 * η)) P :=
    (hemp_int.const_mul (2 * (K : ℝ))).add (integrable_const _)
  exact gen_gap_of_ae_stab_bound hn hT hd hM0 D hD hη_pos hη_rho hΦ_int hM_ae hstab_ae

/-- Main expected generalization gap theorem (`thm:gen` / `thm:gen appendix`). -/
theorem thm_gen {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d) {R : ℝ}
    (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoundedDistribution R D) (θ θ₀ : MultiHeadSpace H T d) {η : ℝ} {K : ℕ}
    (hK : 0 < K)
    (hH : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1) * ‖θ - θ₀‖ ^ 2 ≤
      Real.sqrt H)
    (hη_pos : 0 < η) (hη : η ≤ min 1 (rhoSmooth R θ₀ θ)⁻¹)
    (hη_loss : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D),
      η * (K : ℝ) * empiricalRisk S θ ≤ ‖θ - θ₀‖ ^ 2 ∧
        η * empiricalRisk S θ₀ ≤ ‖θ - θ₀‖ ^ 2) :
    ∫ S, (testLoss D (gdIterate S η θ₀ K) - empiricalRisk S (gdIterate S η θ₀ K))
        ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      (4 / (n : ℝ)) * ∫ S, (2 * (K : ℝ) * empiricalRisk S θ + 9 * ‖θ - θ₀‖ ^ 2 / (4 * η))
        ∂(Measure.pi fun _ : Fin n ↦ D) := by
  have hR1 : 1 ≤ R := (isBoundedDistribution_iff.mp hD).1
  have hrho_pos : 0 < rhoSmooth R θ₀ θ := by
    rw [rhoSmooth_def]
    exact rhoFactor_pos H hT hd hR1 (by linarith [norm_nonneg (θ - θ₀), maxHeadNorm_nonneg θ])
  have hη1 : η ≤ 1 := le_trans hη (min_le_left _ _)
  have hη_rho : η * rhoFactor H T d R (3 * ‖θ - θ₀‖ + maxHeadNorm θ) ≤ 1 := by
    have hle : η ≤ 1 / rhoSmooth R θ₀ θ := by
      rw [one_div]; exact le_trans hη (min_le_right _ _)
    rw [← rhoSmooth_def]; exact (le_div_iff₀ hrho_pos).mp hle
  have hmeas : AEStronglyMeasurable (fun S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ ↦
      empiricalRisk S θ) (Measure.pi fun _ : Fin n ↦ D) :=
    (measurable_empiricalRisk_of_coord (θ := fun _ ↦ θ)
      fun _ ↦ measurable_const).aestronglyMeasurable
  exact thm_gen_of_bound hn hT hd D hD (fun _ ↦ θ) hmeas θ₀ hK
    (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩) hH hη_pos hη1 hη_rho hη_loss

/-- Expected generalization gap bound under near-initialization realizability
(`coro:gen interpol`). -/
theorem coro_gen_interpol {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d) {R : ℝ}
    (D : Measure (Matrix (Fin T) (Fin d) ℝ × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoundedDistribution R D) {θ₀ : MultiHeadSpace H T d} {g₀ g : ℝ → ℝ}
    (hNNR : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D), IsNearInitRealizable S θ₀ g₀ g)
    {η : ℝ} {K : ℕ} (hK : 0 < K)
    (hH : 256 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * g₀ (1 / (K : ℝ)) + g (1 / (K : ℝ))) + 1) *
        g₀ (1 / (K : ℝ)) ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η)
    (hη : η ≤ min 1 (min (rhoFactor H T d R (3 * g₀ (1 / (K : ℝ)) + g (1 / (K : ℝ))))⁻¹
      (g₀ 1 ^ 2)))
    (hη_init : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D), η * empiricalRisk S θ₀ ≤ g₀ 1 ^ 2) :
    ∫ S, (testLoss D (gdIterate S η θ₀ K) - empiricalRisk S (gdIterate S η θ₀ K))
        ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      17 * g₀ (1 / (K : ℝ)) ^ 2 / (η * (n : ℝ)) := by
  let P : Measure (Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ) := Measure.pi fun _ : Fin n ↦ D
  let B : ℝ := g₀ (1 / (K : ℝ))
  let G : ℝ := g (1 / (K : ℝ))
  have hR1 : 1 ≤ R := (isBoundedDistribution_iff.mp hD).1
  have hR0 : 0 ≤ R := by linarith
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have heps_pos : 0 < 1 / (K : ℝ) := by positivity
  have heps_le : 1 / (K : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hK) hKpos.le
  obtain ⟨S₀, hS₀_nnr⟩ := hNNR.exists
  have hS₀' := isNearInitRealizable_iff.mp hS₀_nnr
  have hB0 : 0 ≤ B := (hS₀'.2.2.1 (1 / (K : ℝ)) heps_pos).1
  have hG0 : 0 ≤ G := (hS₀'.2.2.1 (1 / (K : ℝ)) heps_pos).2
  have hg1_0 : 0 ≤ g₀ 1 := (hS₀'.2.2.1 1 zero_lt_one).1
  have hM0 : 0 ≤ 3 * B + G := by positivity
  have hg₀_sq : g₀ 1 ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ hg1_0 (hS₀'.1 heps_pos zero_lt_one heps_le) 2
  have hη1 : η ≤ 1 := le_trans hη (min_le_left _ _)
  have hη_rest := le_trans hη (min_le_right _ _)
  have hrho_pos : 0 < rhoFactor H T d R (3 * B + G) := rhoFactor_pos H hT hd hR1 hM0
  have hη_rho : η * rhoFactor H T d R (3 * B + G) ≤ 1 := by
    have hle : η ≤ 1 / rhoFactor H T d R (3 * B + G) := by
      rw [one_div]; exact le_trans hη_rest (min_le_left _ _)
    exact (le_div_iff₀ hrho_pos).mp hle
  have hη_B2 : η ≤ B ^ 2 := le_trans (le_trans hη_rest (min_le_right _ _)) hg₀_sq
  have hH36 := head_cond_36_of_256 hR0 hB0 hG0 hH
  have hS_bnd : ∀ᵐ S ∂P, IsBoundedSampleSet R S := ae_isBoundedSampleSet_pi D hD
  let C_const : ℝ := 17 * B ^ 2 / (4 * η)
  have hboth : ∀ᵐ S ∂P,
      (maxHeadNorm (gdIterate S η θ₀ K) ≤ 3 * B + G ∧
        ∀ i : Fin n, maxHeadNorm (looGdIterate S i η θ₀ K) ≤ 3 * B + G) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gdIterate S η θ₀ K - looGdIterate S i η θ₀ K‖ ≤
        (2 * η * (Real.sqrt T * R * (2 * R ^ 2 * (3 * B + G) + 1)) / (n : ℝ)) * C_const := by
    filter_upwards [hS_bnd, hNNR, hη_init] with S hSb hSnnr hSinit
    rcases (isNearInitRealizable_iff.mp hSnnr).2.2.2 (1 / (K : ℝ)) heps_pos with
      ⟨θ, hθ_loss, hθ_dist, hθ_head⟩
    have hη_loss : η * (K : ℝ) * empiricalRisk S θ ≤ B ^ 2 := by
      have hK_loss : (K : ℝ) * empiricalRisk S θ ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left hθ_loss hKpos.le
        rwa [mul_one_div_cancel hKpos.ne'] at hm
      calc η * (K : ℝ) * empiricalRisk S θ = η * ((K : ℝ) * empiricalRisk S θ) := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left hK_loss hη_pos.le
        _ = η := mul_one _
        _ ≤ B ^ 2 := hη_B2
    have hη_init' : η * empiricalRisk S θ₀ ≤ B ^ 2 := le_trans hSinit hg₀_sq
    refine ⟨⟨(thm_train_of_bound hT hd hSb hK hθ_dist hθ_head hH36 hη_pos hη1 hη_rho
      hη_loss hη_init').2.2.2.1 K le_rfl, fun i ↦ ?_⟩, ?_⟩
    · have hL1 : η * (K : ℝ) * looEmpiricalRisk S i θ ≤ B ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left (looEmpiricalRisk_le_empiricalRisk S i θ)
          (mul_nonneg hη_pos.le (Nat.cast_nonneg K))
        exact le_trans (by simpa [mul_assoc] using hm) hη_loss
      have hL2 : η * looEmpiricalRisk S i θ₀ ≤ B ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_left (looEmpiricalRisk_le_empiricalRisk S i θ₀) hη_pos.le)
          hη_init'
      exact (thm_train_loo_of_bound hT hd hSb i hK hθ_dist hθ_head hH36 hη_pos hη1 hη_rho
        hL1 hL2).2.2.2.1 K le_rfl
    · have hstab := lem_gen_stab_of_bound hn hT hd hSb hK hθ_dist hθ_head hH hη_pos hη1 hη_rho
        hη_loss hη_init'
      have hKemp : (K : ℝ) * empiricalRisk S θ ≤ B ^ 2 / η := (le_div_iff₀ hη_pos).mpr (by linarith)
      have hloss_le : 2 * (K : ℝ) * empiricalRisk S θ + 9 * B ^ 2 / (4 * η) ≤ C_const := by
        have hid : 2 * (B ^ 2 / η) + 9 * B ^ 2 / (4 * η) = C_const := by
          dsimp only [C_const]; field_simp [hη_pos.ne']; ring
        linarith
      exact le_trans hstab (mul_le_mul_of_nonneg_left hloss_le (by positivity))
  have hgen := gen_gap_of_ae_stab_bound hn hT hd hM0 D hD hη_pos hη_rho
    (integrable_const C_const) (hboth.mono fun _ h ↦ h.1) (hboth.mono fun _ h ↦ h.2)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, C_const] at hgen
  have hrhs : (4 / (n : ℝ)) * (17 * B ^ 2 / (4 * η)) = 17 * B ^ 2 / (η * (n : ℝ)) := by
    field_simp [hη_pos.ne', (Nat.cast_pos.mpr hn).ne']
  linarith

end Papers.arxiv_2310_12680
