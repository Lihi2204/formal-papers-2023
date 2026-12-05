/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richeek Das, Aaron Jerry Ninan, Adithya Bhaskar, Ajit Rajwade (source paper);
  The Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richeek Das, Aaron Jerry Ninan, Adithya
   Bhaskar, Ajit Rajwade, "Performance Bounds for LASSO under Multiplicative Noise: Applications
   to Pooled RT-PCR Testing", arXiv:2305.17429v1 (staged May 27, 2023 source),
   https://arxiv.org/abs/2305.17429v1, DOI: https://doi.org/10.1016/j.sigpro.2023.109233. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17429.Recovery

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Compressive and Deterministic Intended-Domain Witnesses for `arXiv:2305.17429v1`

Concrete intended-domain witnesses verifying that all hypotheses of the main results in
Das–Ninan–Bhaskar–Rajwade (`arXiv:2305.17429v1`) are jointly satisfiable on genuine compressive
Bernoulli-design and centered-Gaussian-noise probability spaces (`n < p`, `σ > 0`, nontrivial
sparse nonnegative signals `x* ≠ 0`) as well as deterministic `{0, 1}` Hadamard surrogate designs:

1. **Compressive dual-feasibility witness (`n = 100 < p = 128`, `σ = 1 / 100 > 0`)**:
   `Papers.arxiv_2305_17429.rtPcrDualGradientBound_compressive_witness` jointly instantiates
   `rtPcrLassoWeight_dualGradientBound_tail` and `rtPcrWLassoWeights_dualGradientBound_tail`,
   proving both high-probability bounds hold and admit simultaneous realizations.
2. **Compressive unweighted Lasso recovery witness (`n = 5 * 10¹¹ < p = 10¹²`, `σ = 10⁻¹⁶ > 0`)**:
   `Papers.arxiv_2305_17429.rtPcr_surrogate_lasso_compressive_witness` jointly instantiates all
   hypotheses of `rtPcr_surrogate_lasso_recovery_tail` on a sparse compressive instance (`s = 1`)
   and obtains a positive-probability event (`> 99 / 100`) on which Lasso minimizers exist and
   satisfy the `ℓ₂` recovery bound.
3. **Compressive weighted Lasso recovery witness (`n = 5 * 10¹¹ < p = 10¹²`, `σ = 10⁻¹⁶ > 0`)**:
   `Papers.arxiv_2305_17429.rtPcr_surrogate_wlasso_compressive_witness` jointly instantiates
   `rtPcr_surrogate_wlasso_recovery_tail` and exhibits a positive-probability event (`> 9 / 10`) on
   which the observable data-dependent weight condition `κ₁ ρ_γ ‖β_S‖₂ ≤ β_min (1/4 - ε)` holds
   unconditionally, yielding existence of WLasso minimizers and the `ℓ₂` recovery guarantee.
4. **Deterministic `4 × 4` Hadamard surrogate witness**:
   `Papers.arxiv_2305_17429.rtPcr_prop3_deterministic_witness` instantiates
   `rtPcr_prop3_deterministic` with non-constant weights `β = ![2, 2, 4, 4]`, scalar `βScalar = 2`,
   nontrivial signal `xStar = ![10, 0, 0, 0]`, noisy observation
   `ytilde = Atilde *ᵥ ![11, 1, 0, 0]`, and explicit minimizers `xHatWL = xHatL = ![7, 0, 0, 0]`.

## Main declarations

* `Papers.arxiv_2305_17429.rtPcrDualGradientBound_compressive_witness`
* `Papers.arxiv_2305_17429.rtPcr_surrogate_lasso_compressive_witness`
* `Papers.arxiv_2305_17429.rtPcr_surrogate_wlasso_compressive_witness`
* `Papers.arxiv_2305_17429.rtPcr_prop3_deterministic_witness`

## Source correspondence

Intended-domain non-vacuity verification for `main_paper.tex`:
* `\label{prop1}`, `\label{prop2}`:
  `Papers.arxiv_2305_17429.rtPcrDualGradientBound_compressive_witness`.
* `\label{lemma1}` + `\label{prop1}` + `\label{prop3}`:
  `Papers.arxiv_2305_17429.rtPcr_surrogate_lasso_compressive_witness`.
* `\label{lemma1}` + `\label{prop2}` + `\label{prop3}`:
  `Papers.arxiv_2305_17429.rtPcr_surrogate_wlasso_compressive_witness`.
* `\label{prop3}`: `Papers.arxiv_2305_17429.rtPcr_prop3_deterministic_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17429

open MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal ProbabilityTheory

section CompressiveWitnesses

private lemma iIndepFun_prod_eval_pi {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ν₁ : ι₁ → Measure ℝ) (ν₂ : ι₂ → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν₁ p)] [∀ i, IsProbabilityMeasure (ν₂ i)] :
    iIndepFun (Sum.elim (fun p (ω : (ι₁ → ℝ) × (ι₂ → ℝ)) ↦ ω.1 p)
      (fun i (ω : (ι₁ → ℝ) × (ι₂ → ℝ)) ↦ ω.2 i)) ((Measure.pi ν₁).prod (Measure.pi ν₂)) := by
  classical
  let μ₁ : Measure (ι₁ → ℝ) := Measure.pi ν₁
  let μ₂ : Measure (ι₂ → ℝ) := Measure.pi ν₂
  let μ : Measure ((ι₁ → ℝ) × (ι₂ → ℝ)) := μ₁.prod μ₂
  let f : ι₁ ⊕ ι₂ → ((ι₁ → ℝ) × (ι₂ → ℝ)) → ℝ :=
    Sum.elim (fun p ω ↦ ω.1 p) (fun i ω ↦ ω.2 i)
  have h1 : iIndepFun (fun p (x : ι₁ → ℝ) ↦ x p) μ₁ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have h2 : iIndepFun (fun i (y : ι₂ → ℝ) ↦ y i) μ₂ := iIndepFun_pi fun _ ↦ aemeasurable_id
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S₁ : Finset ι₁ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset ι₂ := S.preimage Sum.inr Sum.inr_injective.injOn
  let e₁ : ι₁ ↪ ι₁ ⊕ ι₂ := ⟨Sum.inl, Sum.inl_injective⟩
  let e₂ : ι₂ ↪ ι₁ ⊕ ι₂ := ⟨Sum.inr, Sum.inr_injective⟩
  have hS_eq : S = S₁.map e₁ ∪ S₂.map e₂ := by
    ext idx
    cases idx with
    | inl p => simp [S₁, e₁]
    | inr i => simp [S₂, e₂]
  have hdisj : Disjoint (S₁.map e₁) (S₂.map e₂) :=
    Finset.disjoint_left.mpr fun idx h1m h2m ↦ by
      rcases Finset.mem_map.mp h1m with ⟨p, _, hp1⟩
      rcases Finset.mem_map.mp h2m with ⟨i, _, hp2⟩
      exact Sum.inl_ne_inr (hp1.trans hp2.symm)
  let U : Set (ι₁ → ℝ) := ⋂ p ∈ S₁, (fun x : ι₁ → ℝ ↦ x p) ⁻¹' sets (Sum.inl p)
  let V : Set (ι₂ → ℝ) := ⋂ i ∈ S₂, (fun y : ι₂ → ℝ ↦ y i) ⁻¹' sets (Sum.inr i)
  have hinter : (⋂ idx ∈ S, f idx ⁻¹' sets idx) = U ×ˢ V := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, U, V]
    constructor
    · intro h
      exact ⟨fun p hp ↦ h (Sum.inl p) (Finset.mem_preimage.mp hp),
        fun i hi ↦ h (Sum.inr i) (Finset.mem_preimage.mp hi)⟩
    · rintro ⟨hU, hV⟩ idx hidx
      cases idx with
      | inl p => exact hU p (Finset.mem_preimage.mpr hidx)
      | inr i => exact hV i (Finset.mem_preimage.mpr hidx)
  have hU_meas : μ₁ U = ∏ p ∈ S₁, μ₁ ((fun x : ι₁ → ℝ ↦ x p) ⁻¹' sets (Sum.inl p)) :=
    h1.measure_inter_preimage_eq_mul S₁ fun p hp ↦ hsets _ (Finset.mem_preimage.mp hp)
  have hV_meas : μ₂ V = ∏ i ∈ S₂, μ₂ ((fun y : ι₂ → ℝ ↦ y i) ⁻¹' sets (Sum.inr i)) :=
    h2.measure_inter_preimage_eq_mul S₂ fun i hi ↦ hsets _ (Finset.mem_preimage.mp hi)
  have hfst : ∀ p ∈ S₁,
      μ (f (Sum.inl p) ⁻¹' sets (Sum.inl p)) =
        μ₁ ((fun x : ι₁ → ℝ ↦ x p) ⁻¹' sets (Sum.inl p)) := fun p hp ↦ by
    have hm : MeasurableSet (sets (Sum.inl p)) := hsets _ (Finset.mem_preimage.mp hp)
    change μ (Prod.fst ⁻¹' ((fun x : ι₁ → ℝ ↦ x p) ⁻¹' sets (Sum.inl p))) = _
    exact (measurePreserving_fst (μ := μ₁) (ν := μ₂)).measure_preimage
      ((measurable_pi_apply p hm).nullMeasurableSet)
  have hsnd : ∀ i ∈ S₂,
      μ (f (Sum.inr i) ⁻¹' sets (Sum.inr i)) =
        μ₂ ((fun y : ι₂ → ℝ ↦ y i) ⁻¹' sets (Sum.inr i)) := fun i hi ↦ by
    have hm : MeasurableSet (sets (Sum.inr i)) := hsets _ (Finset.mem_preimage.mp hi)
    change μ (Prod.snd ⁻¹' ((fun y : ι₂ → ℝ ↦ y i) ⁻¹' sets (Sum.inr i))) = _
    exact (measurePreserving_snd (μ := μ₁) (ν := μ₂)).measure_preimage
      ((measurable_pi_apply i hm).nullMeasurableSet)
  rw [hinter, Measure.prod_prod, hU_meas, hV_meas]
  conv_rhs => rw [hS_eq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  congr 1
  · exact (Finset.prod_congr rfl hfst).symm
  · exact (Finset.prod_congr rfl hsnd).symm

private lemma log_ten_lt_three : Real.log 10 < 3 := by
  have h1 : Real.log 10 = Real.log 2 + Real.log 5 := Real.log_ten_eq
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hy : ∀ i, 0 ≤ y i) : ∑ i : ι, y i ^ 2 ≤ (∑ i : ι, y i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hy j) (Finset.mem_univ i))
    (hy i)

private lemma abs_surrogateNoiseMatrix_le_eight_div {m J : Type*} [Fintype m]
    (hm : 2 ≤ Fintype.card m) {A : Matrix m J ℝ} (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (l : m) (k : J) :
    |surrogateNoiseMatrix A (1 / 2) l k| ≤ 8 / (Fintype.card m : ℝ) := by
  let n : ℝ := (Fintype.card m : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hm
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hn_half : n / 2 ≤ n - 1 := by linarith
  have hA_b : ∀ i, 0 ≤ A i k ∧ A i k ≤ 1 := fun i ↦ by
    rcases hA i k with h | h <;> simp [h]
  have hsum0 : 0 ≤ ∑ i : m, A i k := Finset.sum_nonneg fun i _ ↦ (hA_b i).1
  have hsum1 : ∑ i : m, A i k ≤ n := by
    simpa [n] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hA_b i).2
  have hl0 : 0 ≤ n * A l k := mul_nonneg hn_pos.le (hA_b l).1
  have hl1 : n * A l k ≤ n := mul_le_of_le_one_right hn_pos.le (hA_b l).2
  have hnum : |n * A l k - ∑ i : m, A i k| ≤ n := abs_le.mpr ⟨by linarith, by linarith⟩
  have hden_pos : 0 < n * (n - 1) * (1 / 2 : ℝ) * (1 - 1 / 2) := by positivity
  have hden_ge : n ^ 2 / 8 ≤ n * (n - 1) * (1 / 2 : ℝ) * (1 - 1 / 2) := by nlinarith
  rw [surrogateNoiseMatrix_apply, abs_div, abs_of_pos hden_pos]
  calc |n * A l k - ∑ i : m, A i k| / (n * (n - 1) * (1 / 2 : ℝ) * (1 - 1 / 2))
      ≤ n / (n ^ 2 / 8) := div_le_div₀ hn_pos.le hnum (by positivity) hden_ge
    _ = 8 / n := by field_simp [hn_pos.ne']

private lemma sqrt_sum_surrogateNoiseSq_mul_sq_le {m J : Type*} [Fintype m]
    (hm : 2 ≤ Fintype.card m) {A : Matrix m J ℝ} (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    {y : m → ℝ} (hy : ∀ i, 0 ≤ y i) (k : J) :
    Real.sqrt (∑ l : m, surrogateNoiseSqMatrix A (1 / 2) l k * y l ^ 2) ≤
      (8 / (Fintype.card m : ℝ)) * ∑ l : m, y l := by
  let n : ℝ := (Fintype.card m : ℝ)
  have hn_pos : 0 < n := by
    dsimp [n]; exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hm
  have hsum_nn : 0 ≤ ∑ l : m, y l := Finset.sum_nonneg fun l _ ↦ hy l
  have hR2 : ∀ l : m, surrogateNoiseSqMatrix A (1 / 2) l k ≤ (8 / n) ^ 2 := fun l ↦ by
    rw [surrogateNoiseSqMatrix_apply, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_surrogateNoiseMatrix_le_eight_div hm hA l k) 2
  have hrad : ∑ l : m, surrogateNoiseSqMatrix A (1 / 2) l k * y l ^ 2 ≤
      ((8 / n) * ∑ l : m, y l) ^ 2 := by
    calc ∑ l : m, surrogateNoiseSqMatrix A (1 / 2) l k * y l ^ 2
        ≤ ∑ l : m, (8 / n) ^ 2 * y l ^ 2 :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hR2 l) (sq_nonneg _)
      _ = (8 / n) ^ 2 * ∑ l : m, y l ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (8 / n) ^ 2 * (∑ l : m, y l) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg hy) (sq_nonneg _)
      _ = ((8 / n) * ∑ l : m, y l) ^ 2 := by ring
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (div_nonneg (by norm_num) hn_pos.le) hsum_nn, hrad⟩

private lemma two_div_card_mul_sum_le_rtPcrSignalL1Est {m : Type*} [Fintype m]
    {y : m → ℝ} (hy : ∀ l, 0 ≤ y l) {κ θ : ℝ} (hκ : 0 ≤ κ) (hθ : 0 < θ)
    (hqθ : 4 * max (1 / 2 : ℝ) (1 - 1 / 2) * θ ≤ (Fintype.card m : ℝ) * (1 / 2))
    (hA3 : κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1) :
    (2 / (Fintype.card m : ℝ)) * ∑ l : m, y l ≤ rtPcrSignalL1Est y (1 / 2) κ θ := by
  let n : ℝ := (Fintype.card m : ℝ)
  have hdenom_pos : 0 < n * (1 / 2 : ℝ) - bernoulliQuantileSlack (Fintype.card m) (1 / 2) θ :=
    mul_sub_bernoulliQuantileSlack_pos_of_four_le (Fintype.card m) hθ hqθ
  have hslack_nn : 0 ≤ bernoulliQuantileSlack (Fintype.card m) (1 / 2) θ :=
    bernoulliQuantileSlack_nonneg (Fintype.card m) (1 / 2) hθ.le
  have hdenom_le : n * (1 / 2 : ℝ) - bernoulliQuantileSlack (Fintype.card m) (1 / 2) θ ≤
      n * (1 / 2 : ℝ) := by linarith
  have hsum_nn : 0 ≤ ∑ l : m, y l := Finset.sum_nonneg fun l _ ↦ hy l
  have hnum_ge : ∑ l : m, y l ≤ ∑ l : m, y l + Real.sqrt (∑ l : m, y l ^ 2) *
      (κ * Real.sqrt (2 * θ) /
        (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))) :=
    le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (mul_nonneg hκ (Real.sqrt_nonneg _)) (sub_pos.mpr hA3).le))
  rw [rtPcrSignalL1Est_def]
  calc (2 / n) * ∑ l : m, y l
      = (∑ l : m, y l) / (n * (1 / 2 : ℝ)) := by ring
    _ ≤ (∑ l : m, y l) /
          (n * (1 / 2 : ℝ) - bernoulliQuantileSlack (Fintype.card m) (1 / 2) θ) :=
        div_le_div_of_nonneg_left hsum_nn hdenom_pos hdenom_le
    _ ≤ (∑ l : m, y l + Real.sqrt (∑ l : m, y l ^ 2) *
          (κ * Real.sqrt (2 * θ) /
            (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)))) /
          (n * (1 / 2 : ℝ) - bernoulliQuantileSlack (Fintype.card m) (1 / 2) θ) :=
        div_le_div_of_nonneg_right hnum_ge hdenom_pos.le

private lemma nullMeasurableSet_dualBound {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    (xStar : J → ℝ) (q : unitInterval) (qA : ℝ) {σ : ℝ}
    (hA_meas : ∀ i j, AEMeasurable (A i j) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    (weightFn : Matrix m J ℝ → (m → ℝ) → J → ℝ)
    (hweight : ∀ k : J, Measurable fun p : Matrix m J ℝ × (m → ℝ) ↦ weightFn p.1 p.2 k) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    NullMeasurableSet {ω | Optimization.IsDualGradientBound
      (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
      (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
      (weightFn (Aω ω) (yω ω))} μ := by
  intro Aω yω
  have hA_ae : AEMeasurable Aω μ := by
    classical
    let A' : m → J → Ω → ℝ := fun i j ↦ (hA_meas i j).mk (A i j)
    have hm : Measurable (fun ω ↦ Matrix.of fun i j ↦ A' i j ω) :=
      Measurable.of_eval_matrix _ fun i j ↦ (hA_meas i j).measurable_mk
    have hae : (fun ω ↦ Matrix.of fun i j ↦ A' i j ω) =ᵐ[μ] Aω :=
      (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hA_meas i j).ae_eq_mk.symm).mono
        fun ω hω ↦ by ext i j; exact hω i j
    exact hm.aemeasurable.congr hae
  have hy_ae : AEMeasurable yω μ :=
    (measurable_rtPcrLinearizedObs_prod xStar qA).comp_aemeasurable
      (hA_ae.prodMk (aemeasurable_pi_iff.mpr fun i ↦ (hw_law i).aemeasurable))
  have hpair_ae : AEMeasurable (fun ω ↦ (Aω ω, yω ω)) μ := hA_ae.prodMk hy_ae
  have hset : {ω | Optimization.IsDualGradientBound
        (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
        (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
        (weightFn (Aω ω) (yω ω))} =
      ⋂ k : J, {ω | |((Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ
          (surrogateBernoulliResponse (yω ω) (q : ℝ) -
            Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ) *ᵥ xStar)) k| ≤
        weightFn (Aω ω) (yω ω) k} := by
    ext ω
    simp [Optimization.isDualGradientBound_iff]
  rw [hset]
  refine NullMeasurableSet.iInter fun k ↦ ?_
  let denA : ℝ := Real.sqrt ((Fintype.card m : ℝ) * (q : ℝ) * (1 - (q : ℝ)))
  let denY : ℝ := ((Fintype.card m : ℝ) - 1) * denA
  have hA_ent : ∀ i j, AEMeasurable (fun ω ↦ Aω ω i j) μ := fun i j ↦
    (Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hA_ae
  have hy_ent : ∀ i, AEMeasurable (fun ω ↦ yω ω i) μ := fun i ↦
    (measurable_pi_apply i).comp_aemeasurable hy_ae
  have hy_sum : AEMeasurable (fun ω ↦ ∑ l : m, yω ω l) μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦ hy_ent l
  have hgrad_ae : AEMeasurable (fun ω ↦
      |((Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ
        (surrogateBernoulliResponse (yω ω) (q : ℝ) -
          Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ) *ᵥ xStar)) k|) μ := by
    refine continuous_abs.measurable.comp_aemeasurable ?_
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.sub_apply,
      Matrix.surrogateBernoulliMatrix_apply, surrogateBernoulliResponse_apply]
    refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have h1 : AEMeasurable (fun ω ↦ (Aω ω i k - (q : ℝ)) / denA) μ :=
      ((hA_ent i k).sub_const _).div_const _
    have h2 : AEMeasurable (fun ω ↦
        ((Fintype.card m : ℝ) * yω ω i - ∑ l : m, yω ω l) / denY) μ :=
      (((hy_ent i).const_mul _).sub hy_sum).div_const _
    have h3 : AEMeasurable (fun ω ↦
        ∑ j : J, ((Aω ω i j - (q : ℝ)) / denA) * xStar j) μ :=
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        ((((hA_ent i j).sub_const _).div_const _).mul_const _)
    exact h1.mul (h2.sub h3)
  exact nullMeasurableSet_le hgrad_ae ((hweight k).comp_aemeasurable hpair_ae)

private lemma compressive_5e11_1e12_bounds :
    let n : ℕ := 5 * 10 ^ 11
    let p : ℕ := 10 ^ 12
    let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let qA : ℝ := 1 / 2
    let σ : ℝ := 1 / 10 ^ 16
    Real.log (p : ℝ) < 36 ∧
    12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (p : ℝ) ≤ (n : ℝ) * (q : ℝ) ∧
    (σ * Real.log (1 + qA) *
        Real.sqrt (2 * surrogateLogThreshold n (3 * Real.log (p : ℝ))) < 1 ∧
      σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
        (surrogateLogThreshold n (3 * Real.log (p : ℝ))) ^ (-(1 / 2 : ℝ))) ∧
    Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (n : ℝ)) < 1 / 1000 := by
  intro n p q qA σ
  have hq_val : (q : ℝ) = 1 / 2 := rfl
  have hn_val : (n : ℝ) = 5 * 10 ^ 11 := by dsimp [n]; norm_num
  have hp_val : (p : ℝ) = 10 ^ 12 := by dsimp [p]; norm_num
  have hlogp_lt : Real.log (p : ℝ) < 36 := by
    rw [hp_val, Real.log_pow, Nat.cast_ofNat]
    linarith [log_ten_lt_three]
  have hA1 : 12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (p : ℝ) ≤ (n : ℝ) * (q : ℝ) := by
    have hmax : max (q : ℝ) (1 - (q : ℝ)) = 1 / 2 := by rw [hq_val]; norm_num
    rw [hmax, hq_val, hn_val]
    calc 12 * (1 / 2 : ℝ) * Real.log (p : ℝ) ≤ 12 * (1 / 2 : ℝ) * 36 := by gcongr
      _ ≤ (5 * 10 ^ 11 : ℝ) * (1 / 2 : ℝ) := by norm_num
  have hσ_lt : σ < 1 / (2 * Real.log 2 * Real.sqrt (2 * Real.log (p : ℝ))) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by rw [hp_val]; norm_num)
    have hsqrt : Real.sqrt (2 * Real.log (p : ℝ)) < 9 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hden_pos : 0 < 2 * Real.log 2 * Real.sqrt (2 * Real.log (p : ℝ)) :=
      mul_pos (mul_pos (by norm_num) hlog2) (Real.sqrt_pos.mpr (by linarith))
    have hden_lt : 2 * Real.log 2 * Real.sqrt (2 * Real.log (p : ℝ)) < 10 ^ 16 := by
      have h1 : 2 * Real.log 2 < 2 := by linarith [Real.log_two_lt_d9]
      calc 2 * Real.log 2 * Real.sqrt (2 * Real.log (p : ℝ))
          < 2 * 9 := mul_lt_mul h1 hsqrt.le (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
        _ < 10 ^ 16 := by norm_num
    rw [lt_div_iff₀ hden_pos]
    dsimp [σ]
    calc (1 / 10 ^ 16 : ℝ) * (2 * Real.log 2 * Real.sqrt (2 * Real.log (p : ℝ)))
        < (1 / 10 ^ 16 : ℝ) * 10 ^ 16 := mul_lt_mul_of_pos_left hden_lt (by norm_num)
      _ = 1 := by norm_num
  have hA3 := assumptionA3_of_sigma_lt (n := n) (p := p) (qA := qA) (σ := σ)
    (by dsimp [n]; norm_num) (by dsimp [n, p]; norm_num) (by dsimp [qA]; norm_num)
    (by dsimp [qA]; norm_num) (by dsimp [σ]; norm_num) hσ_lt
  have hexp_lt : Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (n : ℝ)) < 1 / 1000 := by
    have harg : -((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (n : ℝ) ≤ -10 := by
      rw [hq_val, hn_val]; norm_num
    have hexp10 : Real.exp (-10) < 1 / 1000 := by
      have hpow : (1000 : ℝ) < (Real.exp 1) ^ (10 : ℕ) :=
        lt_trans (by norm_num : (1000 : ℝ) < (2 : ℝ) ^ (10 : ℕ))
          (by gcongr; exact Real.exp_one_gt_two)
      have hexp_gt : (1000 : ℝ) < Real.exp 10 := by
        simpa [← Real.exp_nat_mul] using hpow
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos 10) (by norm_num)).mpr hexp_gt
    exact (Real.exp_le_exp.mpr harg).trans_lt hexp10
  exact ⟨hlogp_lt, hA1, hA3, hexp_lt⟩

/-- Joint intended-domain non-vacuity witness for the scalar and coordinatewise dual-gradient
bounds on a genuinely compressive design (`|m| = 100 < |J| = 128`, `q = 1 / 2`, `qA = 1 / 2`,
`σ = 1 / 100 > 0`, `xStar = ![100, 0, ...]`, `c = 126`): both dual-gradient bounds hold with
probability strictly greater than `1 - 10 / 128`, and their intersection has positive probability
(`> 3 / 4 > 0`). -/
theorem rtPcrDualGradientBound_compressive_witness :
    let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let qA : ℝ := 1 / 2
    let σ : ℝ := 1 / 100
    let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let Ω := (Fin 100 × Fin 128 → ℝ) × (Fin 100 → ℝ)
    let μ : Measure Ω :=
      (Measure.pi fun _ : Fin 100 × Fin 128 ↦ Ber((1 : ℝ), 0, q)).prod
        (Measure.pi fun _ : Fin 100 ↦ gaussianReal 0 vσ)
    let A : Fin 100 → Fin 128 → Ω → ℝ := fun i j ω ↦ ω.1 (i, j)
    let w : Fin 100 → Ω → ℝ := fun i ω ↦ ω.2 i
    let Aω : Ω → Matrix (Fin 100) (Fin 128) ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let xStar : Fin 128 → ℝ := fun k ↦ if k = 0 then 100 else 0
    let yω : Ω → Fin 100 → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    (100 < 128 ∧ 0 < σ) ∧
    (1 - 10 / (128 : ℝ) < μ.real {ω | Optimization.IsDualGradientBound
        (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
        (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
        (fun _ ↦ rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ 126)}) ∧
    (1 - 10 / (128 : ℝ) < μ.real {ω | Optimization.IsDualGradientBound
        (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
        (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
        (rtPcrWLassoWeights (Aω ω) (yω ω) (q : ℝ) κ 126)}) ∧
    (∃ ω : Ω,
      Optimization.IsDualGradientBound
        (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
        (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
        (fun _ ↦ rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ 126) ∧
      Optimization.IsDualGradientBound
        (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
        (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
        (rtPcrWLassoWeights (Aω ω) (yω ω) (q : ℝ) κ 126)) := by
  intro q qA σ vσ Ω μ A w Aω xStar yω κ
  have : IsProbabilityMeasure (gaussianReal 0 vσ) := instIsProbabilityMeasureGaussianReal _ _
  have hind : iIndepFun (Sum.elim (Function.uncurry A) w) μ :=
    iIndepFun_prod_eval_pi (fun _ : Fin 100 × Fin 128 ↦ Ber((1 : ℝ), 0, q))
      (fun _ : Fin 100 ↦ gaussianReal 0 vσ)
  have hA4 : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ := fun i j ↦
    (measurePreserving_eval (fun _ : Fin 100 × Fin 128 ↦ Ber((1 : ℝ), 0, q)) (i, j)).hasLaw.comp
      measurePreserving_fst.hasLaw
  have hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 vσ) μ := fun i ↦
    (measurePreserving_eval (fun _ : Fin 100 ↦ gaussianReal 0 vσ) i).hasLaw.comp
      measurePreserving_snd.hasLaw
  have hxStar : ∀ k : Fin 128, 0 ≤ xStar k := fun k ↦ by
    dsimp [xStar]; split_ifs <;> norm_num
  have hq_val : (q : ℝ) = 1 / 2 := rfl
  have hlog128_lt : Real.log (128 : ℝ) < 5 := by
    have h128 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
    rw [h128, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hA1 : 12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (Fintype.card (Fin 128) : ℝ) ≤
      (Fintype.card (Fin 100) : ℝ) * (q : ℝ) := by
    have hmax : max (q : ℝ) (1 - (q : ℝ)) = 1 / 2 := by rw [hq_val]; norm_num
    rw [hmax, hq_val, Fintype.card_fin, Fintype.card_fin]
    norm_num
    linarith
  have hA2 : 2 ≤ Fintype.card (Fin 128) := by simp
  have hσ_lt : σ < 1 / (2 * Real.log 2 * Real.sqrt (2 * Real.log (128 : ℝ))) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog128_pos : 0 < Real.log (128 : ℝ) := Real.log_pos (by norm_num)
    have hsqrt : Real.sqrt (2 * Real.log (128 : ℝ)) < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hden_pos : 0 < 2 * Real.log 2 * Real.sqrt (2 * Real.log (128 : ℝ)) :=
      mul_pos (mul_pos (by norm_num) hlog2) (Real.sqrt_pos.mpr (by linarith))
    have hden_lt : 2 * Real.log 2 * Real.sqrt (2 * Real.log (128 : ℝ)) < 100 := by
      have h1 : 2 * Real.log 2 < 2 := by linarith [Real.log_two_lt_d9]
      calc 2 * Real.log 2 * Real.sqrt (2 * Real.log (128 : ℝ))
          < 2 * 4 := mul_lt_mul h1 hsqrt.le (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
        _ < 100 := by norm_num
    rw [lt_div_iff₀ hden_pos]
    dsimp [σ]
    calc (1 / 100 : ℝ) * (2 * Real.log 2 * Real.sqrt (2 * Real.log (128 : ℝ)))
        < (1 / 100 : ℝ) * 100 := mul_lt_mul_of_pos_left hden_lt (by norm_num)
      _ = 1 := by norm_num
  have hA3_base := (assumptionA3_of_sigma_lt (n := 100) (p := 128) (qA := qA) (σ := σ)
    (by norm_num) (by norm_num) (by dsimp [qA]; norm_num) (by dsimp [qA]; norm_num)
    (by dsimp [σ]; norm_num) hσ_lt).2
  have hA3 : σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
      (surrogateLogThreshold (Fintype.card (Fin 100))
        (3 * Real.log (Fintype.card (Fin 128) : ℝ))) ^ (-(1 / 2 : ℝ)) := by
    rw [Fintype.card_fin, Fintype.card_fin]; exact hA3_base
  have hp1 := rtPcrLassoWeight_dualGradientBound_tail hxStar (by rw [hq_val]; norm_num)
    (by rw [hq_val]; norm_num) (hqA := by dsimp [qA]; norm_num) (hσ := by dsimp [σ]; norm_num)
    hA1 hA2 hA3 hind hA4 hw_law (by norm_num : (12 : ℝ) ≤ 126)
  have hp2 := rtPcrWLassoWeights_dualGradientBound_tail hxStar (by rw [hq_val]; norm_num)
    (by rw [hq_val]; norm_num) (hqA := by dsimp [qA]; norm_num) (hσ := by dsimp [σ]; norm_num)
    hA1 hA2 hA3 hind hA4 hw_law (by norm_num : (12 : ℝ) ≤ 126)
  simp only [Fintype.card_fin] at hp1 hp2
  refine ⟨⟨by norm_num, by norm_num⟩, hp1, hp2, ?_⟩
  let E₁ : Set Ω := {ω | Optimization.IsDualGradientBound
    (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
    (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
    (fun _ ↦ rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ 126)}
  let E₂ : Set Ω := {ω | Optimization.IsDualGradientBound
    (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
    (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
    (rtPcrWLassoWeights (Aω ω) (yω ω) (q : ℝ) κ 126)}
  have hE1_meas : NullMeasurableSet E₁ μ :=
    nullMeasurableSet_dualBound xStar q qA (fun i j ↦ (hA4 i j).aemeasurable) hw_law
      (fun M y _ ↦ rtPcrLassoWeight M y (q : ℝ) κ 126)
      (fun _ ↦ measurable_rtPcrLassoWeight (q : ℝ) κ 126)
  have hE2_meas : NullMeasurableSet E₂ μ :=
    nullMeasurableSet_dualBound xStar q qA (fun i j ↦ (hA4 i j).aemeasurable) hw_law
      (fun M y ↦ rtPcrWLassoWeights M y (q : ℝ) κ 126)
      (fun k ↦ measurable_rtPcrWLassoWeights (q : ℝ) κ 126 k)
  have hE1_gt : (1 : ℝ) - 10 / 128 < μ.real E₁ := hp1
  have hE2_gt : (1 : ℝ) - 10 / 128 < μ.real E₂ := hp2
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hcompl_lt : μ.real (E₁ ∩ E₂)ᶜ < 20 / 128 := by
    have h1 : μ.real E₁ᶜ < 10 / 128 := by rw [probReal_compl_eq_one_sub₀ hE1_meas]; linarith
    have h2 : μ.real E₂ᶜ < 10 / 128 := by rw [probReal_compl_eq_one_sub₀ hE2_meas]; linarith
    rw [Set.compl_inter]
    linarith [measureReal_union_le (μ := μ) E₁ᶜ E₂ᶜ]
  have hinter_pos : 0 < μ.real (E₁ ∩ E₂) := by
    rw [← compl_compl (E₁ ∩ E₂), probReal_compl_eq_one_sub₀ (hE1_meas.inter hE2_meas).compl]
    linarith
  by_contra hempty
  push Not at hempty
  have heq : E₁ ∩ E₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨h1, h2⟩ ↦ hempty ω h1 h2
  rw [heq, measureReal_empty] at hinter_pos
  exact lt_irrefl 0 hinter_pos

/-- Joint intended-domain non-vacuity witness for unweighted compressive Lasso recovery
(`rtPcr_surrogate_lasso_recovery_tail`) on `|m| = 5 * 10¹¹ < |J| = 10¹²`, `q = 1 / 2`,
`qA = 1 / 2`, `σ = 10⁻¹⁶ > 0`, `γ = 4`, `ε = 1 / 8`, `c = 126`, `S = {0}`, and
`xStar = ![100, 0, ...]`: all hypotheses hold simultaneously and produce a measurable
high-probability event `Good` (`99 / 100 < μ.real Good`, hence nonempty) on which REC, dual
subgradient feasibility, positivity `0 < β`, existence of Lasso minimizers, and the `ℓ₂`
estimation bound all hold. -/
theorem rtPcr_surrogate_lasso_compressive_witness :
    let n : ℕ := 5 * 10 ^ 11
    let p : ℕ := 10 ^ 12
    let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let qA : ℝ := 1 / 2
    let σ : ℝ := 1 / 10 ^ 16
    let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let Ω := (Fin n × Fin p → ℝ) × (Fin n → ℝ)
    let μ : Measure Ω :=
      (Measure.pi fun _ : Fin n × Fin p ↦ Ber((1 : ℝ), 0, q)).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 vσ)
    let A : Fin n → Fin p → Ω → ℝ := fun i j ω ↦ ω.1 (i, j)
    let w : Fin n → Ω → ℝ := fun i ω ↦ ω.2 i
    let Aω : Ω → Matrix (Fin n) (Fin p) ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let xStar : Fin p → ℝ := fun k ↦ if k = ⟨0, by positivity⟩ then 100 else 0
    let yω : Ω → Fin n → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    let κ₁ : ℝ := 144 / ((q : ℝ) * (1 - (q : ℝ))) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))
    let S : Finset (Fin p) := {⟨0, by positivity⟩}
    (n < p ∧ 0 < σ) ∧
    ∃ Good : Set Ω, NullMeasurableSet Good μ ∧ 99 / 100 < μ.real Good ∧ Good.Nonempty ∧
      ∀ ω ∈ Good,
        (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ)).HasAdditiveRestrictedEigenvalue κ₁
          (1 / 4) ∧
        Optimization.IsDualGradientBound (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
          (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
          (fun _ ↦ rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ 126) ∧
        0 < rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ 126 ∧
        (∃ xHat : Fin p → ℝ, Optimization.IsUnnormalizedWeightedLassoMin
          (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
          (surrogateBernoulliResponse (yω ω) (q : ℝ)) 4
          (fun _ ↦ rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ 126) xHat) ∧
        ∀ xHat : Fin p → ℝ,
          Optimization.IsUnnormalizedWeightedLassoMin
            (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
            (surrogateBernoulliResponse (yω ω) (q : ℝ)) 4
            (fun _ ↦ rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ 126) xHat →
          Matrix.vecL2Norm (xStar - xHat) ≤
            (Optimization.weightedRho 4 / (1 / 8 : ℝ) ^ 2) *
              (rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ 126 * Real.sqrt S.card) := by
  intro n p q qA σ vσ Ω μ A w Aω xStar yω κ κ₁ S
  have : NeZero p := ⟨by dsimp [p]; positivity⟩
  have : IsProbabilityMeasure (gaussianReal 0 vσ) := instIsProbabilityMeasureGaussianReal _ _
  have hind : iIndepFun (Sum.elim (Function.uncurry A) w) μ :=
    iIndepFun_prod_eval_pi (fun _ : Fin n × Fin p ↦ Ber((1 : ℝ), 0, q))
      (fun _ : Fin n ↦ gaussianReal 0 vσ)
  have hA4 : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ := fun i j ↦
    (measurePreserving_eval (fun _ : Fin n × Fin p ↦ Ber((1 : ℝ), 0, q)) (i, j)).hasLaw.comp
      measurePreserving_fst.hasLaw
  have hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 vσ) μ := fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 vσ) i).hasLaw.comp
      measurePreserving_snd.hasLaw
  have hxStar : ∀ k : Fin p, 0 ≤ xStar k := fun k ↦ by
    dsimp [xStar]; split_ifs <;> norm_num
  have hx_ne : xStar ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, by dsimp [p]; positivity⟩
    norm_num [xStar] at h0
  obtain ⟨hlogp_lt, hA1', hA3_both, hexp_lt⟩ := compressive_5e11_1e12_bounds
  have hq_val : (q : ℝ) = 1 / 2 := rfl
  have hn_val : (n : ℝ) = 5 * 10 ^ 11 := by dsimp [n]; norm_num
  have hp_val : (p : ℝ) = 10 ^ 12 := by dsimp [p]; norm_num
  have hA1 : 12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (Fintype.card (Fin p) : ℝ) ≤
      (Fintype.card (Fin n) : ℝ) * (q : ℝ) := by
    rw [Fintype.card_fin, Fintype.card_fin]; exact hA1'
  have hA2 : 2 ≤ Fintype.card (Fin p) := by rw [Fintype.card_fin]; dsimp [p]; norm_num
  have hA3 : σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
      (surrogateLogThreshold (Fintype.card (Fin n))
        (3 * Real.log (Fintype.card (Fin p) : ℝ))) ^ (-(1 / 2 : ℝ)) := by
    rw [Fintype.card_fin, Fintype.card_fin]; exact hA3_both.2
  have hsupp : ∀ k ∉ S, xStar k = 0 := fun k hk ↦ by
    dsimp [xStar]
    split_ifs with h
    · exact absurd h (Finset.mem_singleton.not.mp hk)
    · rfl
  have hS : (144 / ((q : ℝ) * (1 - (q : ℝ))) *
      Real.sqrt (Real.log (Fintype.card (Fin p) : ℝ) / (Fintype.card (Fin n) : ℝ))) *
      Optimization.weightedRho 4 * Real.sqrt S.card ≤ 1 / 4 - 1 / 8 := by
    have hrho : Optimization.weightedRho 4 = 12 := by
      rw [Optimization.weightedRho_def]; norm_num
    have hcardS : Real.sqrt (S.card : ℝ) = 1 := by simp [S]
    have hq_eq : 144 / ((q : ℝ) * (1 - (q : ℝ))) = 576 := by rw [hq_val]; norm_num
    have hsqrt_le : Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) ≤ 1 / 10 ^ 5 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have hdiv : Real.log (p : ℝ) / (n : ℝ) ≤ 36 / (5 * 10 ^ 11 : ℝ) := by
        rw [hn_val]; exact div_le_div_of_nonneg_right hlogp_lt.le (by norm_num)
      exact hdiv.trans (by norm_num)
    rw [Fintype.card_fin, Fintype.card_fin, hrho, hcardS, hq_eq]
    calc 576 * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * 12 * 1
        ≤ 576 * (1 / 10 ^ 5) * 12 * 1 := by gcongr
      _ ≤ 1 / 4 - 1 / 8 := by norm_num
  obtain ⟨Good, hGood_meas, hGood_prob, hGood_spec⟩ :=
    rtPcr_surrogate_lasso_recovery_tail hxStar hx_ne (by rw [hq_val]; norm_num)
      (by rw [hq_val]; norm_num) (hqA := by dsimp [qA]; norm_num) (hσ := by dsimp [σ]; norm_num)
      hA1 hA2 hA3 hind hA4 hw_law (by norm_num : (2 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (12 : ℝ) ≤ 126) hsupp hS
  simp only [Fintype.card_fin] at hGood_prob hGood_spec
  have hprob_99 : 99 / 100 < μ.real Good := by
    have h10p : 10 / (p : ℝ) < 1 / 1000 := by rw [hp_val]; norm_num
    linarith
  have hGood_ne : Good.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hprob_99
    linarith
  exact ⟨⟨by dsimp [n, p]; norm_num, by dsimp [σ]; norm_num⟩,
    Good, hGood_meas, hprob_99, hGood_ne, hGood_spec⟩

/-- Joint intended-domain non-vacuity witness for weighted compressive Lasso recovery
(`rtPcr_surrogate_wlasso_recovery_tail`) on `|m| = 5 * 10¹¹ < |J| = 10¹²`, `q = 1 / 2`,
`qA = 1 / 2`, `σ = 10⁻¹⁶ > 0`, `γ = 4`, `ε = 1 / 8`, `c = 126`, `S = {0}`, and
`xStar = ![100, 0, ...]`: all hypotheses hold simultaneously, and on a measurable
high-probability event `GoodEff` (`9 / 10 < μ.real GoodEff`, hence nonempty), every outcome
satisfies REC, dual subgradient feasibility, strict weight positivity `0 < βω k`, the observable
weight condition `κ₁ ρ_γ ‖β_S‖₂ ≤ β_min (1 / 4 - ε)` unconditionally, existence of WLasso
minimizers, and the `ℓ₂` recovery bound for every minimizer. -/
theorem rtPcr_surrogate_wlasso_compressive_witness :
    let n : ℕ := 5 * 10 ^ 11
    let p : ℕ := 10 ^ 12
    let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let qA : ℝ := 1 / 2
    let σ : ℝ := 1 / 10 ^ 16
    let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let Ω := (Fin n × Fin p → ℝ) × (Fin n → ℝ)
    let μ : Measure Ω :=
      (Measure.pi fun _ : Fin n × Fin p ↦ Ber((1 : ℝ), 0, q)).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 vσ)
    let A : Fin n → Fin p → Ω → ℝ := fun i j ω ↦ ω.1 (i, j)
    let w : Fin n → Ω → ℝ := fun i ω ↦ ω.2 i
    let Aω : Ω → Matrix (Fin n) (Fin p) ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let xStar : Fin p → ℝ := fun k ↦ if k = ⟨0, by positivity⟩ then 100 else 0
    let yω : Ω → Fin n → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    let κ₁ : ℝ := 144 / ((q : ℝ) * (1 - (q : ℝ))) * Real.sqrt (Real.log (p : ℝ) / (n : ℝ))
    let S : Finset (Fin p) := {⟨0, by positivity⟩}
    (n < p ∧ 0 < σ) ∧
    ∃ GoodEff : Set Ω, NullMeasurableSet GoodEff μ ∧ 9 / 10 < μ.real GoodEff ∧
      GoodEff.Nonempty ∧
      ∀ ω ∈ GoodEff,
        let βω : Fin p → ℝ := rtPcrWLassoWeights (Aω ω) (yω ω) (q : ℝ) κ 126
        (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ)).HasAdditiveRestrictedEigenvalue κ₁
          (1 / 4) ∧
        Optimization.IsDualGradientBound (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
          (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar βω ∧
        (∀ k : Fin p, 0 < βω k) ∧
        (κ₁ * Optimization.weightedRho 4 * Matrix.vecL2Norm (Matrix.vecRestrict S βω) ≤
          Finset.univ.inf' Finset.univ_nonempty βω * (1 / 4 - 1 / 8)) ∧
        (∃ xHat : Fin p → ℝ, Optimization.IsUnnormalizedWeightedLassoMin
          (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
          (surrogateBernoulliResponse (yω ω) (q : ℝ)) 4 βω xHat) ∧
        ∀ xHat : Fin p → ℝ,
          Optimization.IsUnnormalizedWeightedLassoMin
            (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
            (surrogateBernoulliResponse (yω ω) (q : ℝ)) 4 βω xHat →
          Matrix.vecL2Norm (xStar - xHat) ≤
            (Optimization.weightedRho 4 / (1 / 8 : ℝ) ^ 2) *
              Matrix.vecL2Norm (Matrix.vecRestrict S βω) := by
  intro n p q qA σ vσ Ω μ A w Aω xStar yω κ κ₁ S
  have : NeZero p := ⟨by dsimp [p]; positivity⟩
  have : IsProbabilityMeasure (gaussianReal 0 vσ) := instIsProbabilityMeasureGaussianReal _ _
  have hind : iIndepFun (Sum.elim (Function.uncurry A) w) μ :=
    iIndepFun_prod_eval_pi (fun _ : Fin n × Fin p ↦ Ber((1 : ℝ), 0, q))
      (fun _ : Fin n ↦ gaussianReal 0 vσ)
  have hA4 : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ := fun i j ↦
    (measurePreserving_eval (fun _ : Fin n × Fin p ↦ Ber((1 : ℝ), 0, q)) (i, j)).hasLaw.comp
      measurePreserving_fst.hasLaw
  have hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 vσ) μ := fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 vσ) i).hasLaw.comp
      measurePreserving_snd.hasLaw
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hxStar : ∀ k : Fin p, 0 ≤ xStar k := fun k ↦ by
    dsimp [xStar]; split_ifs <;> norm_num
  have hx_ne : xStar ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, by dsimp [p]; positivity⟩
    norm_num [xStar] at h0
  obtain ⟨hlogp_lt, hA1', hA3_both, hexp_n⟩ := compressive_5e11_1e12_bounds
  have hq_val : (q : ℝ) = 1 / 2 := rfl
  have hn_val : (n : ℝ) = 5 * 10 ^ 11 := by dsimp [n]; norm_num
  have hp_val : (p : ℝ) = 10 ^ 12 := by dsimp [p]; norm_num
  have hlogp_gt : (1 / 2 : ℝ) < Real.log (p : ℝ) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by rw [hp_val]; norm_num
    exact lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hp2)
  have hA1 : 12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (Fintype.card (Fin p) : ℝ) ≤
      (Fintype.card (Fin n) : ℝ) * (q : ℝ) := by
    rw [Fintype.card_fin, Fintype.card_fin]; exact hA1'
  have hA2 : 2 ≤ Fintype.card (Fin p) := by rw [Fintype.card_fin]; dsimp [p]; norm_num
  have hA3 : σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
      (surrogateLogThreshold (Fintype.card (Fin n))
        (3 * Real.log (Fintype.card (Fin p) : ℝ))) ^ (-(1 / 2 : ℝ)) := by
    rw [Fintype.card_fin, Fintype.card_fin]; exact hA3_both.2
  have hsupp : ∀ k ∉ S, xStar k = 0 := fun k hk ↦ by
    dsimp [xStar]
    split_ifs with h
    · exact absurd h (Finset.mem_singleton.not.mp hk)
    · rfl
  obtain ⟨Good, hGood_meas, hGood_prob, hGood_spec⟩ :=
    rtPcr_surrogate_wlasso_recovery_tail hxStar hx_ne (by rw [hq_val]; norm_num)
      (by rw [hq_val]; norm_num) (hqA := by dsimp [qA]; norm_num) (hσ := by dsimp [σ]; norm_num)
      hA1 hA2 hA3 hind hA4 hw_law (by norm_num : (2 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (12 : ℝ) ≤ 126) hsupp
  simp only [Fintype.card_fin] at hGood_prob hGood_spec
  let θ : ℝ := 3 * Real.log (p : ℝ)
  let φ : ℝ := κ * Real.sqrt (2 * surrogateLogThreshold n θ)
  have hθ_pos : 0 < θ := mul_pos (by norm_num) (Real.log_pos (by rw [hp_val]; norm_num))
  have hφ_lt_half : φ < 1 / 2 := by
    have h2g := (one_sub_one_sub_inv_cube_rpow_gt (n := n) (p := p)
      (by dsimp [n]; norm_num) (by dsimp [n, p]; norm_num)).2
    have hlog_np3 : Real.log ((n : ℝ) * (p : ℝ) ^ 3) ≤ 4 * Real.log (p : ℝ) := by
      have hnp : (n : ℝ) * (p : ℝ) ^ 3 ≤ (p : ℝ) ^ (4 : ℕ) := by rw [hn_val, hp_val]; norm_num
      have h1 : Real.log ((n : ℝ) * (p : ℝ) ^ 3) ≤ Real.log ((p : ℝ) ^ (4 : ℕ)) :=
        Real.log_le_log (by rw [hn_val, hp_val]; positivity) hnp
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hsqrt_g : Real.sqrt (2 * surrogateLogThreshold n θ) < 17 := by
      rw [Real.sqrt_lt' (by norm_num)]
      dsimp [θ]; linarith
    have hlogqA_lt : Real.log (1 + qA) < 1 := by
      have hle : Real.log (1 + qA) ≤ Real.log 2 :=
        Real.log_le_log (by norm_num) (by dsimp [qA]; norm_num)
      linarith [Real.log_two_lt_d9]
    have hκ_lt : κ < 1 / 10 ^ 16 := by
      dsimp [κ, σ]; exact mul_lt_of_lt_one_right (by positivity) hlogqA_lt
    dsimp [φ]
    calc κ * Real.sqrt (2 * surrogateLogThreshold n θ)
        ≤ (1 / 10 ^ 16 : ℝ) * 17 :=
          mul_le_mul hκ_lt.le hsqrt_g.le (Real.sqrt_nonneg _) (by positivity)
      _ < 1 / 2 := by norm_num
  have hφ_lt1 : φ < 1 := lt_trans hφ_lt_half (by norm_num)
  let E_goodNoise : Set Ω := {ω | ∀ i : Fin n, 1 - φ ≤ 1 + Real.log (1 + qA) * w i ω}
  let E_01 : Set Ω := {ω | ∀ i j, Aω ω i j = 0 ∨ Aω ω i j = 1}
  have hw_indep : iIndepFun w μ := hind.precomp (g := Sum.inr) Sum.inr_injective
  have hnoise_meas : NullMeasurableSet E_goodNoise μ := by
    have hset : E_goodNoise = ⋂ i : Fin n, {ω | 1 - φ ≤ 1 + Real.log (1 + qA) * w i ω} := by
      ext ω; simp [E_goodNoise]
    rw [hset]
    exact NullMeasurableSet.iInter fun i ↦
      ((measurable_const.add (measurable_const.mul measurable_id)).comp_aemeasurable
        (hw_law i).aemeasurable).nullMeasurable measurableSet_Ici
  have hnoise_prob : 1 - Real.exp (-θ) ≤ μ.real E_goodNoise := by
    simpa [E_goodNoise, φ, κ, θ, Fintype.card_fin] using
      rtPcrLinearized_goodNoise_prob_ge (m := Fin n) (θ := θ) (hqA := by dsimp [qA]; norm_num)
        (hσ := by dsimp [σ]; norm_num) hθ_pos.le hw_indep hw_law
  have h01_meas : NullMeasurableSet E_01 μ := by
    have hset : E_01 = ⋂ i : Fin n, ⋂ j : Fin p,
        (A i j ⁻¹' ({0} : Set ℝ) ∪ A i j ⁻¹' ({1} : Set ℝ)) := by
      ext ω; simp [E_01, Aω]
    rw [hset]
    exact NullMeasurableSet.iInter fun i ↦ NullMeasurableSet.iInter fun j ↦
      ((hA4 i j).aemeasurable.nullMeasurable (measurableSet_singleton 0)).union
        ((hA4 i j).aemeasurable.nullMeasurable (measurableSet_singleton 1))
  have h01_prob : μ.real E_01 = 1 := by
    have hae : ∀ᵐ ω ∂μ, ω ∈ E_01 := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      simpa [E_01, Aω] using ae_eq_zero_or_one_of_hasLaw_bernoulliMeasure (hA4 i j)
    exact measureReal_congr (ae_eq_univ.mpr hae) |>.trans probReal_univ
  let GoodEff : Set Ω := Good ∩ (E_goodNoise ∩ E_01)
  have hGoodEff_meas : NullMeasurableSet GoodEff μ :=
    hGood_meas.inter (hnoise_meas.inter h01_meas)
  have hprob_9 : 9 / 10 < μ.real GoodEff := by
    have hexp_θ : Real.exp (-θ) < 1 / 100 := by
      have h100_lt_θ : Real.log 100 < θ := by
        have h100_eq : (100 : ℝ) = 10 ^ (2 : ℕ) := by norm_num
        have hlog100 : Real.log 100 < 6 := by
          rw [h100_eq, Real.log_pow, Nat.cast_ofNat]
          linarith [log_ten_lt_three]
        have hlog10_gt : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
        have hθ_gt : 6 < θ := by
          dsimp [θ]
          rw [hp_val, Real.log_pow, Nat.cast_ofNat]
          linarith [Real.log_two_gt_d9]
        exact hlog100.trans hθ_gt
      have hlt := Real.exp_lt_exp.mpr (neg_lt_neg h100_lt_θ)
      rw [Real.exp_neg (Real.log 100), Real.exp_log (by norm_num)] at hlt
      exact hlt.trans_eq (one_div _).symm
    have hGood_c : μ.real Goodᶜ < 1 / 100 := by
      rw [probReal_compl_eq_one_sub₀ hGood_meas]
      have h10p : 10 / (p : ℝ) < 1 / 1000 := by rw [hp_val]; norm_num
      linarith
    have hnoise_c : μ.real E_goodNoiseᶜ < 1 / 100 := by
      rw [probReal_compl_eq_one_sub₀ hnoise_meas]; linarith
    have h01_c : μ.real E_01ᶜ = 0 := by
      rw [probReal_compl_eq_one_sub₀ h01_meas, h01_prob, sub_self]
    have hfail_tot : μ.real GoodEffᶜ < 1 / 10 := by
      have hu1 := measureReal_union_le (μ := μ) Goodᶜ (E_goodNoise ∩ E_01)ᶜ
      have hu2 := measureReal_union_le (μ := μ) E_goodNoiseᶜ E_01ᶜ
      simp only [GoodEff, Set.compl_inter] at hu1 hu2 ⊢
      linarith
    rw [← compl_compl GoodEff, probReal_compl_eq_one_sub₀ hGoodEff_meas.compl]
    linarith
  have hGoodEff_ne : GoodEff.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hprob_9
    linarith
  refine ⟨⟨by dsimp [n, p]; norm_num, by dsimp [σ]; norm_num⟩,
    GoodEff, hGoodEff_meas, hprob_9, hGoodEff_ne, fun ω ⟨hG, hnoise, h01⟩ ↦ ?_⟩
  obtain ⟨hREC, hC1, hβ_pos, hex, hrec⟩ := hGood_spec ω hG
  intro βω
  have hy_nn : ∀ i : Fin n, 0 ≤ yω ω i := fun i ↦ by
    have hAx : 0 ≤ (Aω ω *ᵥ xStar) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (by rcases h01 i j with h | h <;> simp [h]) (hxStar j)
    exact (rtPcrLinearized_quadForm_le_of_goodNoise (Aω ω) xStar (fun _ ↦ 1) (fun l ↦ w l ω)
      hφ_lt1 hnoise).2 i hAx
  have hκ_nn : 0 ≤ κ := mul_nonneg (by positivity) (Real.log_nonneg (by dsimp [qA]; norm_num))
  have hqθ : 4 * max (1 / 2 : ℝ) (1 - 1 / 2) * θ ≤ (Fintype.card (Fin n) : ℝ) * (1 / 2) := by
    have hmax : max (1 / 2 : ℝ) (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    have hθ_le : θ ≤ 3 * 36 := by dsimp [θ]; linarith
    rw [hmax, Fintype.card_fin, hn_val]
    calc 4 * (1 / 2 : ℝ) * θ ≤ 4 * (1 / 2 : ℝ) * (3 * 36) := by gcongr
      _ ≤ (5 * 10 ^ 11 : ℝ) * (1 / 2 : ℝ) := by norm_num
  have hA3_eval : κ * Real.sqrt (2 * surrogateLogThreshold n θ) < 1 := by
    dsimp [κ, σ, θ]
    simpa [qA, n, p] using hA3_both.1
  have hlam_ge : (2 / (n : ℝ)) * ∑ l : Fin n, yω ω l ≤
      rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ := by
    have := two_div_card_mul_sum_le_rtPcrSignalL1Est hy_nn hκ_nn hθ_pos
      (by simpa [Fintype.card_fin] using hqθ) (by simpa [Fintype.card_fin] using hA3_eval)
    simpa [Fintype.card_fin, hq_val] using this
  have hm_ge2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; dsimp [n]; norm_num
  have hR_le : Real.sqrt (∑ l : Fin n,
      surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l ⟨0, by positivity⟩ * yω ω l ^ 2) ≤
      (8 / (n : ℝ)) * ∑ l : Fin n, yω ω l := by
    have h1 := sqrt_sum_surrogateNoiseSq_mul_sq_le hm_ge2 h01 hy_nn (⟨0, by positivity⟩ : Fin p)
    simpa [Fintype.card_fin, hq_val] using h1
  let coef : ℝ := 3 * Real.log (p : ℝ) / (n : ℝ) +
    9 * max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * Real.log (p : ℝ) ^ 2 /
      ((n : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ)))
  let lamHat : ℝ := rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ
  let T₂ : ℝ := 126 * coef * lamHat
  have hT2_le_inf : T₂ ≤ Finset.univ.inf' Finset.univ_nonempty βω := by
    refine Finset.le_inf' Finset.univ_nonempty βω fun k _ ↦ ?_
    change T₂ ≤ rtPcrWLassoWeights (Aω ω) (yω ω) (q : ℝ) κ 126 k
    rw [rtPcrWLassoWeights_apply]
    simp only [Fintype.card_fin]
    have hT1_nn : 0 ≤ Real.sqrt (∑ l : Fin n,
        surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l k * yω ω l ^ 2) *
        (κ * Real.sqrt (6 * Real.log (p : ℝ)) /
          (1 - κ * Real.sqrt (2 * surrogateLogThreshold n (3 * Real.log (p : ℝ))))) :=
      mul_nonneg (Real.sqrt_nonneg _)
        (div_nonneg (mul_nonneg hκ_nn (Real.sqrt_nonneg _)) (sub_pos.mpr hφ_lt1).le)
    change T₂ ≤ _ + T₂
    linarith
  have hS_norm : Matrix.vecL2Norm (Matrix.vecRestrict S βω) = βω ⟨0, by positivity⟩ := by
    rw [Matrix.vecL2Norm_def, Matrix.vecL2NormSq_vecRestrict]
    have hsum_single : ∑ k ∈ S, βω k ^ 2 = βω ⟨0, by positivity⟩ ^ 2 := by
      dsimp [S]; exact Finset.sum_singleton (fun k ↦ βω k ^ 2) ⟨0, by positivity⟩
    rw [hsum_single, Real.sqrt_sq (hβ_pos ⟨0, by positivity⟩).le]
  have hβ0_le : βω ⟨0, by positivity⟩ ≤ (101 / 100 : ℝ) * T₂ := by
    have hsum_nn : 0 ≤ ∑ l : Fin n, yω ω l := Finset.sum_nonneg fun l _ ↦ hy_nn l
    have hlogqA_lt : Real.log (1 + qA) < 1 := by
      have hle : Real.log (1 + qA) ≤ Real.log 2 :=
        Real.log_le_log (by norm_num) (by dsimp [qA]; norm_num)
      linarith [Real.log_two_lt_d9]
    have hκ_le : κ ≤ 1 / 10 ^ 16 := by
      have h1 : κ < 1 / 10 ^ 16 := mul_lt_of_lt_one_right (by dsimp [σ]; positivity) hlogqA_lt
      exact h1.le
    have hsqrt6 : Real.sqrt (6 * Real.log (p : ℝ)) ≤ 15 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, by linarith⟩
    have h1φ : 1 / 2 ≤ 1 - φ := by linarith
    have hfac_le : κ * Real.sqrt (6 * Real.log (p : ℝ)) / (1 - φ) ≤ 30 / 10 ^ 16 := by
      have hnum : κ * Real.sqrt (6 * Real.log (p : ℝ)) ≤ 15 / 10 ^ 16 := by
        calc κ * Real.sqrt (6 * Real.log (p : ℝ)) ≤ (1 / 10 ^ 16) * 15 :=
              mul_le_mul hκ_le hsqrt6 (Real.sqrt_nonneg _) (by positivity)
          _ = 15 / 10 ^ 16 := by ring
      calc κ * Real.sqrt (6 * Real.log (p : ℝ)) / (1 - φ)
          ≤ (15 / 10 ^ 16) / (1 / 2 : ℝ) :=
            div_le_div₀ (by positivity) hnum (by norm_num) h1φ
        _ = 30 / 10 ^ 16 := by norm_num
    have hT1_le : Real.sqrt (∑ l : Fin n,
        surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l ⟨0, by positivity⟩ * yω ω l ^ 2) *
        (κ * Real.sqrt (6 * Real.log (p : ℝ)) / (1 - φ)) ≤
        (240 / (10 ^ 16 * (n : ℝ))) * ∑ l : Fin n, yω ω l := by
      calc Real.sqrt _ * (κ * Real.sqrt (6 * Real.log (p : ℝ)) / (1 - φ))
          ≤ ((8 / (n : ℝ)) * ∑ l : Fin n, yω ω l) * (30 / 10 ^ 16) :=
            mul_le_mul hR_le hfac_le
              (div_nonneg (mul_nonneg hκ_nn (Real.sqrt_nonneg _)) (by linarith))
              (mul_nonneg (div_nonneg (by norm_num) (by dsimp [n]; positivity)) hsum_nn)
        _ = (240 / (10 ^ 16 * (n : ℝ))) * ∑ l : Fin n, yω ω l := by ring
    have hcoef_ge : (3 / 2 : ℝ) / (n : ℝ) ≤ coef := by
      have hq1' : 0 < 1 - (q : ℝ) := by rw [hq_val]; norm_num
      have hrem_nn : 0 ≤ 9 * max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * Real.log (p : ℝ) ^ 2 /
          ((n : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ))) := by
        have hMq : 0 ≤ max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) := le_max_of_le_left (sq_nonneg _)
        positivity
      have h3 : (3 / 2 : ℝ) / (n : ℝ) ≤ 3 * Real.log (p : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (by dsimp [n]; positivity)
      dsimp [coef]
      linarith
    have hT2_ge : (378 / (n : ℝ) ^ 2) * ∑ l : Fin n, yω ω l ≤ T₂ := by
      have hprod : (378 / (n : ℝ) ^ 2) * ∑ l : Fin n, yω ω l =
          126 * ((3 / 2 : ℝ) / (n : ℝ)) * ((2 / (n : ℝ)) * ∑ l : Fin n, yω ω l) := by ring
      rw [hprod]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hcoef_ge (by norm_num)) hlam_ge
        (mul_nonneg (div_nonneg (by norm_num) (by dsimp [n]; positivity)) hsum_nn)
        (by dsimp [coef]; positivity)
    have hT1_le_T2 : Real.sqrt (∑ l : Fin n,
        surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l ⟨0, by positivity⟩ * yω ω l ^ 2) *
        (κ * Real.sqrt (6 * Real.log (p : ℝ)) / (1 - φ)) ≤ (1 / 100 : ℝ) * T₂ := by
      have hcmp : (240 / (10 ^ 16 * (n : ℝ))) * ∑ l : Fin n, yω ω l ≤
          (1 / 100 : ℝ) * ((378 / (n : ℝ) ^ 2) * ∑ l : Fin n, yω ω l) := by
        have hcoef_cmp : 240 / (10 ^ 16 * (n : ℝ)) ≤ (1 / 100 : ℝ) * (378 / (n : ℝ) ^ 2) := by
          rw [hn_val]; norm_num
        exact (mul_le_mul_of_nonneg_right hcoef_cmp hsum_nn).trans_eq (by ring)
      linarith
    have hβ0_eq : βω ⟨0, by positivity⟩ = Real.sqrt (∑ l : Fin n,
        surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l ⟨0, by positivity⟩ * yω ω l ^ 2) *
        (κ * Real.sqrt (6 * Real.log (p : ℝ)) / (1 - φ)) + T₂ := by
      change rtPcrWLassoWeights (Aω ω) (yω ω) (q : ℝ) κ 126 ⟨0, by positivity⟩ = _
      rw [rtPcrWLassoWeights_apply]
      simp only [Fintype.card_fin]
      rfl
    linarith
  have hS_cond : κ₁ * Optimization.weightedRho 4 * Matrix.vecL2Norm (Matrix.vecRestrict S βω) ≤
      Finset.univ.inf' Finset.univ_nonempty βω * (1 / 4 - 1 / 8) := by
    have hrho : Optimization.weightedRho 4 = 12 := by
      rw [Optimization.weightedRho_def]; norm_num
    have hκ₁_le : κ₁ * Optimization.weightedRho 4 ≤ 6912 / 10 ^ 5 := by
      have hq_eq : 144 / ((q : ℝ) * (1 - (q : ℝ))) = 576 := by rw [hq_val]; norm_num
      have hsqrt_le : Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) ≤ 1 / 10 ^ 5 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        have hdiv : Real.log (p : ℝ) / (n : ℝ) ≤ 36 / (5 * 10 ^ 11 : ℝ) := by
          rw [hn_val]; exact div_le_div_of_nonneg_right hlogp_lt.le (by norm_num)
        exact hdiv.trans (by norm_num)
      dsimp [κ₁]
      rw [hq_eq, hrho]
      calc 576 * Real.sqrt (Real.log (p : ℝ) / (n : ℝ)) * 12
          ≤ 576 * (1 / 10 ^ 5) * 12 := by gcongr
        _ = 6912 / 10 ^ 5 := by norm_num
    have hT2_nn : 0 ≤ T₂ := by
      have hlam_nn := rtPcrSignalL1Est_nonneg hy_nn hκ_nn
        (by simpa [Fintype.card_fin] using hA3_eval)
        (mul_sub_bernoulliQuantileSlack_pos_of_four_le (Fintype.card (Fin n)) hθ_pos hqθ)
      have hq1' : 0 < 1 - (q : ℝ) := by rw [hq_val]; norm_num
      have hMq : 0 ≤ max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) := le_max_of_le_left (sq_nonneg _)
      dsimp [T₂, coef, lamHat]
      rw [hq_val]
      positivity
    calc κ₁ * Optimization.weightedRho 4 * Matrix.vecL2Norm (Matrix.vecRestrict S βω)
        ≤ (6912 / 10 ^ 5) * ((101 / 100 : ℝ) * T₂) := by
          rw [hS_norm]
          exact mul_le_mul hκ₁_le hβ0_le (hβ_pos ⟨0, by positivity⟩).le (by norm_num)
      _ ≤ (1 / 8 : ℝ) * T₂ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by norm_num) hT2_nn
      _ ≤ (1 / 8 : ℝ) * Finset.univ.inf' Finset.univ_nonempty βω :=
          mul_le_mul_of_nonneg_left hT2_le_inf (by norm_num)
      _ = Finset.univ.inf' Finset.univ_nonempty βω * (1 / 4 - 1 / 8) := by ring
  exact ⟨hREC, hC1, hβ_pos, hS_cond, hex, hrec hS_cond⟩

end CompressiveWitnesses

section DeterministicWitness

private lemma hadamard4_isOrthonormalCols :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
      if (i = 1 ∧ (j = 1 ∨ j = 3)) ∨ (i = 2 ∧ (j = 2 ∨ j = 3)) ∨
        (i = 3 ∧ (j = 1 ∨ j = 2)) then 0 else 1
    (Matrix.surrogateBernoulliMatrix A (1 / 2)).IsOrthonormalCols := by
  intro A
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  have hden : (Fintype.card (Fin 4) : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2) = 1 := by
    simp; norm_num
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.surrogateBernoulliMatrix_apply,
    hden, Real.sqrt_one, div_one, Matrix.one_apply, Fin.sum_univ_four, A, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Concrete deterministic witness for the Lasso and weighted Lasso oracle error bounds
(`rtPcr_prop3_deterministic`): on the `4 × 4` `{0, 1}` Hadamard pooling matrix `A` at `q = 1 / 2`
(whose surrogate `Atilde` has orthonormal columns), with `xStar = ![10, 0, 0, 0]`,
`ytilde = Atilde *ᵥ ![11, 1, 0, 0]`, non-constant weights `β = ![2, 2, 4, 4]`, scalar
`βScalar = 2`, `γ = 4`, `ε = 1 / 4`, `κ₁ = 1 / 100`, `κ₂ = 1`, `S = {0}`, and explicit minimizers
`xHatWL = xHatL = ![7, 0, 0, 0]`, all hypotheses of `rtPcr_prop3_deterministic` hold with
nontrivial nonzero data and verify both bounds with strict slack (`3 ≤ 384`). -/
theorem rtPcr_prop3_deterministic_witness :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
      if (i = 1 ∧ (j = 1 ∨ j = 3)) ∨ (i = 2 ∧ (j = 2 ∨ j = 3)) ∨
        (i = 3 ∧ (j = 1 ∨ j = 2)) then 0 else 1
    let Atilde : Matrix (Fin 4) (Fin 4) ℝ := Matrix.surrogateBernoulliMatrix A (1 / 2)
    let xStar : Fin 4 → ℝ := ![10, 0, 0, 0]
    let ytilde : Fin 4 → ℝ := Atilde *ᵥ ![11, 1, 0, 0]
    let β : Fin 4 → ℝ := ![2, 2, 4, 4]
    let βScalar : ℝ := 2
    let xHatWL : Fin 4 → ℝ := ![7, 0, 0, 0]
    let xHatL : Fin 4 → ℝ := ![7, 0, 0, 0]
    let S : Finset (Fin 4) := {0}
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    Atilde.IsOrthonormalCols ∧
    (xStar ≠ 0 ∧ xHatWL ≠ 0 ∧ xHatL ≠ 0 ∧ xHatWL ≠ xStar ∧ ytilde ≠ Atilde *ᵥ xStar) ∧
    (∀ k : Fin 4, 0 < β k) ∧ β 0 ≠ β 2 ∧
    Optimization.IsDualGradientBound Atilde ytilde xStar β ∧
    Optimization.IsDualGradientBound Atilde ytilde xStar (fun _ ↦ βScalar) ∧
    Optimization.IsUnnormalizedWeightedLassoMin Atilde ytilde 4 β xHatWL ∧
    Optimization.IsUnnormalizedWeightedLassoMin Atilde ytilde 4 (fun _ ↦ βScalar) xHatL ∧
    Matrix.vecL2Norm (xStar - xHatWL) ≤
      (1 * Optimization.weightedRho 4 / (1 / 4 : ℝ) ^ 2) *
        Matrix.vecL2Norm (Matrix.vecRestrict S β) ∧
    Matrix.vecL2Norm (xStar - xHatL) ≤
      (1 * Optimization.weightedRho 4 / (1 / 4 : ℝ) ^ 2) * (βScalar * Real.sqrt S.card) := by
  intro A Atilde xStar ytilde β βScalar xHatWL xHatL S
  have hA01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hOrth : Atilde.IsOrthonormalCols := hadamard4_isOrthonormalCols
  have hAtA : Atildeᵀ * Atilde = 1 := Matrix.isOrthonormalCols_iff.mp hOrth
  have hxne : xStar ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [xStar] at h0
  have hWLne : xHatWL ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [xHatWL] at h0
  have hLne : xHatL ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [xHatL] at h0
  have hWLneStar : xHatWL ≠ xStar := fun h ↦ by
    have h0 := congrFun h 0; norm_num [xHatWL, xStar] at h0
  have hgrad_vec : Atildeᵀ *ᵥ (ytilde - Atilde *ᵥ xStar) = ![1, 1, 0, 0] := by
    dsimp [ytilde]
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAtA, Matrix.one_mulVec]
    ext k; fin_cases k <;> norm_num [xStar]
  have hyne : ytilde ≠ Atilde *ᵥ xStar := fun h ↦ by
    have hsub : ytilde - Atilde *ᵥ xStar = 0 := sub_eq_zero.mpr h
    have h0 := congrFun hgrad_vec 0
    rw [hsub, Matrix.mulVec_zero, Pi.zero_apply] at h0
    norm_num at h0
  have hβpos : ∀ k : Fin 4, 0 < β k := fun k ↦ by fin_cases k <;> norm_num [β]
  have hβne : β 0 ≠ β 2 := by norm_num [β]
  have hC1_WL : Optimization.IsDualGradientBound Atilde ytilde xStar β := by
    rw [Optimization.isDualGradientBound_iff]
    intro k; rw [hgrad_vec]; fin_cases k <;> norm_num [β]
  have hC1_L : Optimization.IsDualGradientBound Atilde ytilde xStar (fun _ ↦ βScalar) := by
    rw [Optimization.isDualGradientBound_iff]
    intro k; rw [hgrad_vec]; fin_cases k <;> norm_num [βScalar]
  have hsq_eq : ∀ u : Fin 4 → ℝ,
      Matrix.vecL2NormSq (ytilde - Atilde *ᵥ u) = Matrix.vecL2NormSq (![11, 1, 0, 0] - u) :=
    fun u ↦ by
      dsimp [ytilde]
      rw [← Matrix.mulVec_sub]
      exact hOrth.vecL2NormSq_mulVec (![11, 1, 0, 0] - u)
  have hmin_WL : Optimization.IsUnnormalizedWeightedLassoMin Atilde ytilde 4 β xHatWL := by
    rw [Optimization.isUnnormalizedWeightedLassoMin_iff]
    intro z
    rw [Optimization.unnormalizedWeightedLassoObj_def,
      Optimization.unnormalizedWeightedLassoObj_def, hsq_eq xHatWL, hsq_eq z]
    simp only [Matrix.vecL2NormSq_def, Fin.sum_univ_four, Fin.isValue, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, xHatWL, β]
    norm_num
    nlinarith [sq_nonneg (z 0 - 7), le_abs_self (z 0),
      sq_nonneg (|z 1| - 1), le_abs_self (z 1), neg_le_abs (z 1), abs_nonneg (z 1),
      sq_nonneg (z 2), abs_nonneg (z 2), sq_nonneg (z 3), abs_nonneg (z 3)]
  have hmin_L : Optimization.IsUnnormalizedWeightedLassoMin Atilde ytilde 4 (fun _ ↦ βScalar)
      xHatL := by
    rw [Optimization.isUnnormalizedWeightedLassoMin_iff]
    intro z
    rw [Optimization.unnormalizedWeightedLassoObj_def,
      Optimization.unnormalizedWeightedLassoObj_def, hsq_eq xHatL, hsq_eq z]
    simp only [Matrix.vecL2NormSq_def, Fin.sum_univ_four, Fin.isValue, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, xHatL, βScalar]
    norm_num
    nlinarith [sq_nonneg (z 0 - 7), le_abs_self (z 0),
      sq_nonneg (|z 1| - 1), le_abs_self (z 1), neg_le_abs (z 1), abs_nonneg (z 1),
      sq_nonneg (z 2), abs_nonneg (z 2), sq_nonneg (z 3), abs_nonneg (z 3)]
  have hREC : Atilde.HasAdditiveRestrictedEigenvalue (1 / 100) 1 :=
    hOrth.hasAdditiveRestrictedEigenvalue (by norm_num) le_rfl
  obtain ⟨hbound_WL, hbound_L⟩ := rtPcr_prop3_deterministic (by norm_num : (2 : ℝ) < 4)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 100) hβpos
    (by norm_num : (0 : ℝ) < βScalar) hREC hC1_WL hC1_L hmin_WL hmin_L
  have hsupp : ∀ k ∉ S, xStar k = 0 := fun k hk ↦ by
    fin_cases k <;> simp_all [S, xStar]
  have hrho : Optimization.weightedRho 4 = 12 := by
    rw [Optimization.weightedRho_def]; norm_num
  have hnorm_S : Matrix.vecL2Norm (Matrix.vecRestrict S β) = 2 := by
    rw [Matrix.vecL2Norm_def, Matrix.vecL2NormSq_vecRestrict]
    dsimp [S]
    rw [Finset.sum_singleton, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [β]
  have hinf_β : Finset.univ.inf' Finset.univ_nonempty β = 2 := by
    apply le_antisymm
    · exact Finset.inf'_le β (Finset.mem_univ 0)
    · refine Finset.le_inf' Finset.univ_nonempty β fun k _ ↦ ?_
      fin_cases k <;> norm_num [β]
  have hcond_WL : (1 / 100 : ℝ) * Optimization.weightedRho 4 *
      Matrix.vecL2Norm (Matrix.vecRestrict S β) ≤
      Finset.univ.inf' Finset.univ_nonempty β * (1 - 1 / 4) := by
    rw [hrho, hnorm_S, hinf_β]; norm_num
  have hcond_L : (1 / 100 : ℝ) * Optimization.weightedRho 4 * Real.sqrt S.card ≤ 1 - 1 / 4 := by
    rw [hrho]; simp [S]; norm_num
  exact ⟨hA01, hOrth, ⟨hxne, hWLne, hLne, hWLneStar, hyne⟩, hβpos, hβne,
    hC1_WL, hC1_L, hmin_WL, hmin_L, hbound_WL S hsupp hcond_WL, hbound_L S hsupp hcond_L⟩

end DeterministicWitness

end Papers.arxiv_2305_17429

end
