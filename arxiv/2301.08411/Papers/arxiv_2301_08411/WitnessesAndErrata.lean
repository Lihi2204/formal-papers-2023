module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongzhichao Wan, Jieao Zhu, Linglong Dai,
   "Can Continuous Aperture MIMO Achieve Much Better Performance than Discrete MIMO?",
   arXiv:2301.08411 (v1), https://arxiv.org/abs/2301.08411. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_08411/README.md.
-/

public import Papers.arxiv_2301_08411.AppendixA
public import Papers.arxiv_2301_08411.DiscreteTransceiver

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Joint Physical Non-Vacuity Witnesses and Compiling Errata Counterexamples

This module provides:

1. **Joint physical non-vacuity witnesses** at concrete parameters from Sections 3.2 and 4.2
   (`l = 2, d = 1, lam = 0.04, Z₀ = 120 * Real.pi, P = 1, n₀ = 1`), proving strict
   non-triviality of `transceiverOp`, strict positivity of `continuousMutualInfo`,
   `rxDiscreteMutualInfo`, and `txRxDiscreteMutualInfo`, and bundling the joint instantiation of
   Theorem 1 and Theorem 2.
2. **Compiling counterexamples** for all errata identified in `arXiv:2301.08411v1`:
   - `erratum_lemma2_sign_counterexample`: sign reversal in Lemma 2 (line 592) and Lemma 5
     (line 995), where the true difference `d(1) - d_Q(1) = 1 / 12` disagrees with the paper's
     `Q - ∫` series `-1 / 12`.
   - `erratum_eq18_omitted_power_counterexample`: omitted source power factor `P` in the second
     equality of eq. (18) (`ML_double_discrete_point_antenna`, line 553) at `P = 2`.
   - `erratum_appendixA_off_diag_nonneg_counterexample`: falsity of the pointwise off-diagonal
     nonnegativity claim `K_n(x, y) ≥ 0` in Appendix A (line 1304) for both rank-1
     (`K(p, q) = cos p₁ cos q₁`, `n = 1`) and rank-2 (`K(p, q) = 1 + p₁ q₁`, `n = 2`)
     continuous PSD kernels, while confirming compound finite-matrix PSD via
     `compoundKernel_posSemidef_matrix`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_08411

open Complex Filter MeasureTheory PaperLib Set
open scoped ComplexOrder InnerProductSpace Matrix Topology

/-! ### 1. Joint Physical Non-Vacuity Witness (Sections 3.2 and 4.2) -/

section PhysicalWitness

private lemma re_transceiverOp_witness_trace_pos :
    0 < (transceiverOp 2 1 0.04 (120 * Real.pi) 1).operatorTrace.re := by
  rw [re_transceiverOp_operatorTrace_eq (by norm_num) (by norm_num) (by norm_num)]
  exact intervalIntegral_re_kernelE_diag_pos (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by norm_num)

/-- Physical non-vacuity witness: the continuous autocorrelation operator `transceiverOp` is
nonzero at the Section 3.2 / 4.2 parameters `(l = 2, d = 1, lam = 0.04, Z₀ = 120π, P = 1)`. -/
theorem witness_transceiverOp_ne_zero :
    transceiverOp 2 1 0.04 (120 * Real.pi) 1 ≠ 0 := by
  intro h0
  have htr_pos := re_transceiverOp_witness_trace_pos
  rw [h0, ContinuousLinearMap.operatorTrace_zero, Complex.zero_re] at htr_pos
  exact lt_irrefl 0 htr_pos

/-- Physical non-vacuity witness: continuous-aperture mutual information `I₀` is strictly
positive at `(l = 2, d = 1, lam = 0.04, Z₀ = 120π, P = 1, n₀ = 1)`. -/
theorem witness_continuousMutualInfo_pos :
    0 < continuousMutualInfo 2 1 0.04 (120 * Real.pi) 1 1 := by
  rw [continuousMutualInfo_def]
  refine Real.log_pos ?_
  have hdet := ContinuousLinearMap.re_fredholmDet_smul_ge_one_add_trace
    (transceiverOp_isPositive 2 1 0.04 (120 * Real.pi) 1)
    (transceiverOp_nuclearENorm_lt_top 2 1 0.04 (120 * Real.pi) 1)
    (x := 2 / 1) (by norm_num)
  have htr_pos := re_transceiverOp_witness_trace_pos
  linarith

/-- Physical non-vacuity witness: discrete receiver mutual information `I₁` at `m = 1` is
strictly positive at `(l = 2, d = 1, lam = 0.04, Z₀ = 120π, P = 1, n₀ = 1)`. -/
theorem witness_rxDiscreteMutualInfo_pos :
    0 < rxDiscreteMutualInfo 2 1 0.04 (120 * Real.pi) 1 1 1 := by
  rw [rxDiscreteMutualInfo_eq_mimoInstCapacityNats (by norm_num) (by norm_num) (by norm_num)
      (by positivity) (by norm_num) (by norm_num) le_rfl,
    InformationTheory.mimoInstCapacityNats_def]
  refine Real.log_pos ?_
  have hn₁ : 0 < rxNoisePower 2 1 0.04 (120 * Real.pi) 1 1 1 :=
    rxNoisePower_pos (by norm_num) (by norm_num) (by norm_num) (by positivity)
      (by norm_num) (by norm_num) le_rfl
  have hk_pos : 0 < (kernelE 2 1 0.04 (120 * Real.pi) 1
      (antennaNode 2 1 0) (antennaNode 2 1 0)).re :=
    re_kernelE_diag_pos (by norm_num) (by norm_num) (by norm_num) (by positivity) (by norm_num) _
  rw [Matrix.det_fin_one]
  simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply,
    Complex.real_smul, rxCorrelationMatrix_apply, Complex.add_re, Complex.one_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith [div_pos zero_lt_two hn₁]

/-- Physical non-vacuity witness: discrete transceiver mutual information `I₂` at `m₁ = m₂ = 1`
is strictly positive at `(l = 2, d = 1, lam = 0.04, Z₀ = 120π, P = 1, n₀ = 1)`. -/
theorem witness_txRxDiscreteMutualInfo_pos :
    0 < txRxDiscreteMutualInfo 2 1 0.04 (120 * Real.pi) 1 1 1 1 := by
  rw [txRxDiscreteMutualInfo_eq_mimoInstCapacityNats (by norm_num) (by norm_num) (by norm_num)
      (by positivity) (by norm_num) le_rfl le_rfl,
    InformationTheory.mimoInstCapacityNats_def]
  refine Real.log_pos ?_
  have hn₂ : 0 < txRxNoisePower 2 1 0.04 (120 * Real.pi) 1 1 1 :=
    txRxNoisePower_pos (by norm_num) (by norm_num) (by norm_num) (by positivity)
      (by norm_num) le_rfl le_rfl
  have hg_pos : 0 < ‖greenScalar 1 0.04 (120 * Real.pi)
      (antennaNode 2 1 0) (antennaNode 2 1 0)‖ :=
    norm_greenScalar_pos (by norm_num) (by norm_num) (by positivity) _ _
  rw [Matrix.det_fin_one]
  simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply,
    Complex.real_smul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    txRxChannelMatrix_apply, RCLike.star_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Complex.mul_conj', ← Complex.ofReal_pow, Complex.add_re,
    Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  nlinarith [div_pos (by norm_num : (0 : ℝ) < 2 * 1) hn₂, sq_pos_of_pos hg_pos]

/-- Joint non-vacuity witness instantiating `ChannelModel`, Theorem 1 (`DiscreteReceiver`), and
Theorem 2 (`DiscreteTransceiver`) on `(l = 2, d = 1, lam = 0.04, Z₀ = 120π, P = 1, n₀ = 1)`. -/
theorem witness_theorem1_theorem2 :
    let l : ℝ := 2
    let d : ℝ := 1
    let lam : ℝ := 0.04
    let Z₀ : ℝ := 120 * Real.pi
    let P : ℝ := 1
    let n₀ : ℝ := 1
    0 < l ∧ 0 < d ∧ 0 < lam ∧ 0 < Z₀ ∧ 0 < P ∧ 0 < n₀ ∧
      transceiverOp l d lam Z₀ P ≠ 0 ∧
      0 < continuousMutualInfo l d lam Z₀ P n₀ ∧
      0 < rxDiscreteMutualInfo l d lam Z₀ P n₀ 1 ∧
      0 < txRxDiscreteMutualInfo l d lam Z₀ P n₀ 1 1 ∧
      (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ m : ℕ, 1 ≤ m →
        |rxDiscreteMutualInfo l d lam Z₀ P n₀ m - continuousMutualInfo l d lam Z₀ P n₀| ≤
          C₁ / (m : ℝ) ^ 2) ∧
      Tendsto (fun m : ℕ ↦ rxDiscreteMutualInfo l d lam Z₀ P n₀ m)
        atTop (𝓝 (continuousMutualInfo l d lam Z₀ P n₀)) ∧
      (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
        |txRxDiscreteMutualInfo l d lam Z₀ P n₀ m₁ m₂ - continuousMutualInfo l d lam Z₀ P n₀| ≤
          C₂ / ((min m₁ m₂ : ℕ) : ℝ) ^ 2) ∧
      Tendsto (fun p : ℕ × ℕ ↦ txRxDiscreteMutualInfo l d lam Z₀ P n₀ p.1 p.2)
        (atTop ×ˢ atTop) (𝓝 (continuousMutualInfo l d lam Z₀ P n₀)) := by
  intro l d lam Z₀ P n₀
  have hl : 0 < l := by norm_num [l]
  have hd : 0 < d := by norm_num [d]
  have hlam : 0 < lam := by norm_num [lam]
  have hZ₀ : 0 < Z₀ := by positivity
  have hP : 0 < P := by norm_num [P]
  have hn₀ : 0 < n₀ := by norm_num [n₀]
  refine ⟨hl, hd, hlam, hZ₀, hP, hn₀,
    witness_transceiverOp_ne_zero,
    witness_continuousMutualInfo_pos,
    witness_rxDiscreteMutualInfo_pos,
    witness_txRxDiscreteMutualInfo_pos,
    abs_rxDiscreteMutualInfo_sub_continuousMutualInfo_le hl hd hlam hZ₀ hP hn₀,
    tendsto_rxDiscreteMutualInfo hl hd hlam hZ₀ hP hn₀,
    abs_txRxDiscreteMutualInfo_sub_continuousMutualInfo_le hl hd hlam hZ₀ hP.le hn₀,
    tendsto_txRxDiscreteMutualInfo hl hd hlam hZ₀ hP.le hn₀⟩

end PhysicalWitness

/-! ### 2. Compiling Errata Counterexamples -/

section ErrataCounterexamples

private lemma det_rankOne_mul_eq_zero {n : ℕ} (a : Fin (n + 2) → ℂ) :
    (Matrix.of fun i j : Fin (n + 2) ↦ a i * a j).det = 0 := by
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.of fun _ j ↦ a j
  have hmul : (Matrix.of fun i j : Fin (n + 2) ↦ a i * a j) =
      Matrix.of fun i j ↦ a i * M i j := by
    ext i j; simp [M]
  rw [hmul, Matrix.det_mul_column a M]
  have hzero : M.det = 0 := by
    have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.ext_iff.ne.2 (by simp)
    refine Matrix.det_zero_of_row_eq h01 ?_
    ext j; simp [M]
  simp [hzero]

private lemma inner_icc_id_self :
    let μ := iccMeasure 1
    let u₀ : C(Set.Icc (0 : ℝ) 1, ℂ) :=
      ⟨fun x ↦ (x.1 : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩
    let u : Lp ℂ 2 μ := u₀.toLp 2 μ ℂ
    ⟪u, u⟫_ℂ = 1 / 3 := by
  intro μ u₀ u
  rw [L2.inner_def]
  have hae : (fun x : Set.Icc (0 : ℝ) 1 ↦ ⟪u x, u x⟫_ℂ) =ᵐ[μ]
      fun x : Set.Icc (0 : ℝ) 1 ↦ ((x.1 ^ 2 : ℝ) : ℂ) := by
    filter_upwards [u₀.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)] with x hx
    rw [RCLike.inner_apply, hx]
    change (x.1 : ℂ) * starRingEnd ℂ (x.1 : ℂ) = _
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
  rw [integral_congr_ae hae, show μ = iccMeasure 1 from rfl, iccMeasure_def,
    MeasureTheory.integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
      (g' := fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) fun _ ↦ rfl,
    intervalIntegral.integral_ofReal, integral_pow]
  norm_num

/-- **Erratum 1 counterexample (Lemma 2 line 592 & Lemma 5 line 995 sign reversal)**:
on `[0, 1]` with `K(x, y) = x * y`, `m = 1`, `r₀ = 1/2`, `w₀ = 1`, `z = 1`, the integral
operator equals `rankOne ℂ u u` with `⟪u, u⟫_ℂ = 1/3`, giving `d(1) = 4/3`, `d_Q(1) = 5/4`, and
`d(1) - d_Q(1) = 1/12`, whereas the paper's `Q - ∫` series evaluates to `-1/12`. -/
theorem erratum_lemma2_sign_counterexample :
    let μ := iccMeasure 1
    let u₀ : C(Set.Icc (0 : ℝ) 1, ℂ) :=
      ⟨fun x ↦ (x.1 : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩
    let u : Lp ℂ 2 μ := u₀.toLp 2 μ ℂ
    let K : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℂ := fun p ↦ (p.1.1 : ℂ) * (p.2.1 : ℂ)
    let K₀ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℂ) :=
      ⟨K, (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd))⟩
    let K_Lp : Lp ℂ 2 (μ.prod μ) := K₀.toLp 2 (μ.prod μ) ℂ
    let T := hilbertSchmidtIntegralCLM K_Lp
    let r : Fin 1 → Set.Icc (0 : ℝ) 1 := ![⟨1 / 2, by norm_num⟩]
    let w : Fin 1 → ℂ := ![1]
    let d1 : ℂ := ((1 : ℂ) • T).fredholmDet
    let dQ1 : ℂ := (1 + (1 : ℂ) • Matrix.of fun i j : Fin 1 ↦ w j * K (r i, r j)).det
    let Q : ℕ → ℂ := fun k ↦ ∑ f : Fin k → Fin 1, (∏ a : Fin k, w (f a)) *
      (Matrix.of fun a b ↦ K (r (f a), r (f b))).det
    T = InnerProductSpace.rankOne ℂ u u ∧
      ⟪u, u⟫_ℂ = 1 / 3 ∧
      d1 = 4 / 3 ∧
      dQ1 = 5 / 4 ∧
      d1 - dQ1 = 1 / 12 ∧
      (∀ (n : ℕ) (x : Fin (n + 2) → Set.Icc (0 : ℝ) 1),
        (Matrix.of fun i j ↦ K (x i, x j)).det = 0) ∧
      MeasureTheory.kernelDetIntegral K μ 1 = 1 / 3 ∧
      Q 1 = 1 / 4 ∧
      (∑' n : ℕ, ((1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) *
        (Q (n + 1) - MeasureTheory.kernelDetIntegral K μ (n + 1))) = -1 / 12 ∧
      d1 - dQ1 ≠ ∑' n : ℕ, ((1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) *
        (Q (n + 1) - MeasureTheory.kernelDetIntegral K μ (n + 1)) ∧
      d1 - dQ1 = ∑' n : ℕ, ((1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) *
        (MeasureTheory.kernelDetIntegral K μ (n + 1) - Q (n + 1)) := by
  intro μ u₀ u K K₀ K_Lp T r w d1 dQ1 Q
  have hT_eq : T = InnerProductSpace.rankOne ℂ u u := by
    ext1 v
    rw [InnerProductSpace.rankOne_apply, MeasureTheory.hilbertSchmidtIntegralCLM_eq_iff]
    have hK_fst := Measure.ae_ae_of_ae_prod (K₀.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℂ))
    have hu_ae : (u : Set.Icc (0 : ℝ) 1 → ℂ) =ᵐ[μ] fun x ↦ (x.1 : ℂ) :=
      u₀.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)
    have hinner_eq : ⟪u, v⟫_ℂ = ∫ y : Set.Icc (0 : ℝ) 1, (y.1 : ℂ) * v y ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae] with y hy
      rw [RCLike.inner_apply, hy, Complex.conj_ofReal, mul_comm]
    filter_upwards [hK_fst, hu_ae, Lp.coeFn_smul ⟪u, v⟫_ℂ u] with x hxK hxu hsmul
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hxu, hinner_eq, mul_comm, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hxK] with y hy
    change K_Lp (x, y) * v y = _
    rw [hy]
    change ((x.1 : ℂ) * (y.1 : ℂ)) * v y = (x.1 : ℂ) * ((y.1 : ℂ) * v y)
    ring
  have hu_inner : ⟪u, u⟫_ℂ = 1 / 3 := inner_icc_id_self
  have hd1_eq : d1 = 4 / 3 := by
    dsimp only [d1]
    rw [one_smul, hT_eq, ContinuousLinearMap.fredholmDet_rankOne, hu_inner]
    norm_num
  have hdQ1_eq : dQ1 = 5 / 4 := by
    dsimp only [dQ1]
    rw [Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, K, r, w, Matrix.cons_val_fin_one]
    norm_num
  have hdiff : d1 - dQ1 = 1 / 12 := by rw [hd1_eq, hdQ1_eq]; norm_num
  have hdet_ge2 : ∀ (n : ℕ) (x : Fin (n + 2) → Set.Icc (0 : ℝ) 1),
      (Matrix.of fun i j ↦ K (x i, x j)).det = 0 := fun n x ↦
    det_rankOne_mul_eq_zero (fun i ↦ ((x i).1 : ℂ))
  have hint1 : MeasureTheory.kernelDetIntegral K μ 1 = 1 / 3 := by
    rw [MeasureTheory.kernelDetIntegral_def]
    have hmap : ∫ x : Fin 1 → Set.Icc (0 : ℝ) 1, (Matrix.of fun i j ↦ K (x i, x j)).det
        ∂(Measure.pi fun _ ↦ μ) = ∫ y : Set.Icc (0 : ℝ) 1, ((y.1 ^ 2 : ℝ) : ℂ) ∂μ := by
      rw [show (fun x : Fin 1 → Set.Icc (0 : ℝ) 1 ↦
          (Matrix.of fun i j ↦ K (x i, x j)).det) =
          fun x ↦ (fun y : Set.Icc (0 : ℝ) 1 ↦ ((y.1 ^ 2 : ℝ) : ℂ))
            (MeasurableEquiv.funUnique (Fin 1) (Set.Icc (0 : ℝ) 1) x) from
        funext fun x ↦ by rw [Matrix.det_fin_one]; simp [K, ← Complex.ofReal_mul, sq]]
      exact (MeasureTheory.measurePreserving_funUnique μ (Fin 1)).integral_comp'
        (fun y : Set.Icc (0 : ℝ) 1 ↦ ((y.1 ^ 2 : ℝ) : ℂ))
    rw [hmap, show μ = iccMeasure 1 from rfl, iccMeasure_def,
      MeasureTheory.integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one
        (g' := fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) fun _ ↦ rfl,
      intervalIntegral.integral_ofReal, integral_pow]
    norm_num
  have hQ1 : Q 1 = 1 / 4 := by
    dsimp only [Q]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.prod_singleton, Matrix.det_fin_one, Matrix.of_apply, K, r, w,
      Matrix.cons_val_fin_one]
    norm_num
  have hint_ge2 (n : ℕ) : MeasureTheory.kernelDetIntegral K μ (n + 2) = 0 := by
    rw [MeasureTheory.kernelDetIntegral_def]; simp_rw [hdet_ge2 n]; simp
  have hQ_ge2 (n : ℕ) : Q (n + 2) = 0 := by
    dsimp only [Q]
    exact Finset.sum_eq_zero fun f _ ↦ by rw [hdet_ge2 n (fun a ↦ r (f a)), mul_zero]
  have hrhs_rev : (∑' n : ℕ, ((1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) *
      (Q (n + 1) - MeasureTheory.kernelDetIntegral K μ (n + 1))) = -1 / 12 := by
    rw [tsum_eq_single 0]
    · simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
        hQ1, hint1]
      norm_num
    · intro n hn
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hk, hQ_ge2 k, hint_ge2 k, sub_zero, mul_zero]
  have hrhs_true : (∑' n : ℕ, ((1 : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) *
      (MeasureTheory.kernelDetIntegral K μ (n + 1) - Q (n + 1))) = 1 / 12 := by
    rw [tsum_eq_single 0]
    · simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
        hQ1, hint1]
      norm_num
    · intro n hn
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hk, hQ_ge2 k, hint_ge2 k, sub_zero, mul_zero]
  refine ⟨hT_eq, hu_inner, hd1_eq, hdQ1_eq, hdiff, hdet_ge2, hint1, hQ1, hrhs_rev, ?_, ?_⟩
  · rw [hdiff, hrhs_rev]; norm_num
  · rw [hdiff, hrhs_true]

/-- **Erratum 2 counterexample (eq. (18) `ML_double_discrete_point_antenna`, line 553 omitted
power `P`)**: at `(l = 2, d = 1, lam = 0.04, Z₀ = 120π, P = 2, n₀ = 1, m₁ = 1, m₂ = 1)`, the true
discrete transceiver mutual information `I₂` strictly differs from the paper's second equality
omitting `P`. -/
theorem erratum_eq18_omitted_power_counterexample :
    txRxDiscreteMutualInfo 2 1 0.04 (120 * Real.pi) 2 1 1 1 ≠
      InformationTheory.mimoInstCapacityNats
        ((2 / txRxNoisePower 2 1 0.04 (120 * Real.pi) 1 1 1 : ℝ) •
          (txRxChannelMatrix 2 1 0.04 (120 * Real.pi) 1 1 *
            (txRxChannelMatrix 2 1 0.04 (120 * Real.pi) 1 1)ᴴ)) := by
  let n₂ := txRxNoisePower 2 1 0.04 (120 * Real.pi) 1 1 1
  let H := txRxChannelMatrix 2 1 0.04 (120 * Real.pi) 1 1
  have hn₂ : 0 < n₂ :=
    txRxNoisePower_pos (by norm_num) (by norm_num) (by norm_num) (by positivity)
      (by norm_num) le_rfl le_rfl
  have hg_pos : 0 < ‖greenScalar 1 0.04 (120 * Real.pi)
      (antennaNode 2 1 0) (antennaNode 2 1 0)‖ :=
    norm_greenScalar_pos (by norm_num) (by norm_num) (by positivity) _ _
  have hh_eq : (H * Hᴴ) 0 0 =
      ((‖greenScalar 1 0.04 (120 * Real.pi) (antennaNode 2 1 0) (antennaNode 2 1 0)‖ ^ 2 :
        ℝ) : ℂ) := by
    simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, txRxChannelMatrix_apply,
      RCLike.star_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Complex.mul_conj', Complex.ofReal_pow]
  have hre (c : ℝ) : (1 + c • (H * Hᴴ)).det.re =
      1 + c * ‖greenScalar 1 0.04 (120 * Real.pi)
        (antennaNode 2 1 0) (antennaNode 2 1 0)‖ ^ 2 := by
    rw [Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply,
      Complex.real_smul, hh_eq, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [txRxDiscreteMutualInfo_eq_mimoInstCapacityNats (by norm_num) (by norm_num) (by norm_num)
      (by positivity) (by norm_num) le_rfl le_rfl,
    InformationTheory.mimoInstCapacityNats_def, InformationTheory.mimoInstCapacityNats_def,
    hre (2 * 2 / n₂), hre (2 / n₂)]
  refine ne_of_gt (Real.log_lt_log ?_ ?_)
  · have hnn : 0 ≤ (2 / n₂) * ‖greenScalar 1 0.04 (120 * Real.pi)
        (antennaNode 2 1 0) (antennaNode 2 1 0)‖ ^ 2 := by positivity
    linarith
  · have hpos : 0 < (2 / n₂) * ‖greenScalar 1 0.04 (120 * Real.pi)
        (antennaNode 2 1 0) (antennaNode 2 1 0)‖ ^ 2 :=
      mul_pos (div_pos zero_lt_two hn₂) (sq_pos_of_pos hg_pos)
    have hmul : (2 * 2 / n₂) * ‖greenScalar 1 0.04 (120 * Real.pi)
        (antennaNode 2 1 0) (antennaNode 2 1 0)‖ ^ 2 =
        2 * ((2 / n₂) * ‖greenScalar 1 0.04 (120 * Real.pi)
          (antennaNode 2 1 0) (antennaNode 2 1 0)‖ ^ 2) := by ring
    linarith

/-- **Erratum 3 counterexample (Appendix A line 1304 false off-diagonal nonnegativity
`K_n(x, y) ≥ 0`)**: continuous PSD kernels `K_cos(p, q) = cos p₁ cos q₁` (`n = 1`) and
`K_poly(p, q) = 1 + p₁ q₁` (`n = 2`) satisfy finite-matrix PSD for all `N, z` (and hence their
compound kernels `compoundKernel` are PSD by `compoundKernel_posSemidef_matrix`), yet both admit
off-diagonal pairs `x, y` where `(compoundKernel K n x y).re = -1 < 0`. -/
theorem erratum_appendixA_off_diag_nonneg_counterexample :
    let K_cos : ℝ × ℝ → ℝ × ℝ → ℂ := fun p q ↦ ((Real.cos p.1 * Real.cos q.1 : ℝ) : ℂ)
    let x_cos : Fin 1 → ℝ × ℝ := ![((0 : ℝ), (0 : ℝ))]
    let y_cos : Fin 1 → ℝ × ℝ := ![((Real.pi : ℝ), (0 : ℝ))]
    let K_poly : ℝ × ℝ → ℝ × ℝ → ℂ := fun p q ↦ ((1 + p.1 * q.1 : ℝ) : ℂ)
    let x_poly : Fin 2 → ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))]
    let y_poly : Fin 2 → ℝ × ℝ := ![((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))]
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ K_cos p.1 p.2) ∧
      (∀ (N : ℕ) (z : Fin N → ℝ × ℝ),
        (Matrix.of fun i j ↦ K_cos (z i) (z j)).PosSemidef) ∧
      (∀ (n M : ℕ) (u : Fin M → Fin n → ℝ × ℝ),
        (Matrix.of fun a b ↦ compoundKernel K_cos n (u a) (u b)).PosSemidef) ∧
      (compoundKernel K_cos 1 x_cos y_cos).re = -1 ∧
      (compoundKernel K_cos 1 x_cos y_cos).re < 0 ∧
      Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ K_poly p.1 p.2) ∧
      (∀ (N : ℕ) (z : Fin N → ℝ × ℝ),
        (Matrix.of fun i j ↦ K_poly (z i) (z j)).PosSemidef) ∧
      (∀ (n M : ℕ) (u : Fin M → Fin n → ℝ × ℝ),
        (Matrix.of fun a b ↦ compoundKernel K_poly n (u a) (u b)).PosSemidef) ∧
      (compoundKernel K_poly 2 x_poly y_poly).re = -1 ∧
      (compoundKernel K_poly 2 x_poly y_poly).re < 0 := by
  intro K_cos x_cos y_cos K_poly x_poly y_poly
  have hcos_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ K_cos p.1 p.2) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_cos.comp (continuous_fst.comp continuous_fst)).mul
        (Real.continuous_cos.comp (continuous_fst.comp continuous_snd)))
  have hcos_psd : ∀ (N : ℕ) (z : Fin N → ℝ × ℝ),
      (Matrix.of fun i j ↦ K_cos (z i) (z j)).PosSemidef := fun N z ↦ by
    let v : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun i _ ↦ (Real.cos (z i).1 : ℂ)
    have hv : (Matrix.of fun i j ↦ K_cos (z i) (z j)) = v * vᴴ := by
      ext i j
      simp only [v, K_cos, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, RCLike.star_def,
        Complex.conj_ofReal, Complex.ofReal_mul]
    rw [hv]
    exact Matrix.posSemidef_self_mul_conjTranspose v
  have hcos_comp_psd : ∀ (n M : ℕ) (u : Fin M → Fin n → ℝ × ℝ),
      (Matrix.of fun a b ↦ compoundKernel K_cos n (u a) (u b)).PosSemidef :=
    compoundKernel_posSemidef_matrix hcos_psd
  have hcos_neg : (compoundKernel K_cos 1 x_cos y_cos).re = -1 := by
    rw [compoundKernel_def, Matrix.det_fin_one]
    simp [K_cos, x_cos, y_cos]
  have hpoly_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ K_poly p.1 p.2) :=
    Complex.continuous_ofReal.comp (continuous_const.add
      ((continuous_fst.comp continuous_fst).mul (continuous_fst.comp continuous_snd)))
  have hpoly_psd : ∀ (N : ℕ) (z : Fin N → ℝ × ℝ),
      (Matrix.of fun i j ↦ K_poly (z i) (z j)).PosSemidef := fun N z ↦ by
    let w : Matrix (Fin N) (Fin 2) ℂ :=
      Matrix.of fun i k ↦ if k = 0 then 1 else ((z i).1 : ℂ)
    have hw : (Matrix.of fun i j ↦ K_poly (z i) (z j)) = w * wᴴ := by
      ext i j
      simp only [w, K_poly, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, RCLike.star_def, map_one,
        mul_one, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_mul]
    rw [hw]
    exact Matrix.posSemidef_self_mul_conjTranspose w
  have hpoly_comp_psd : ∀ (n M : ℕ) (u : Fin M → Fin n → ℝ × ℝ),
      (Matrix.of fun a b ↦ compoundKernel K_poly n (u a) (u b)).PosSemidef :=
    compoundKernel_posSemidef_matrix hpoly_psd
  have hpoly_neg : (compoundKernel K_poly 2 x_poly y_poly).re = -1 := by
    rw [compoundKernel_def, Matrix.det_fin_two]
    simp [K_poly, x_poly, y_poly]
  exact ⟨hcos_cont, hcos_psd, hcos_comp_psd, hcos_neg, by linarith,
    hpoly_cont, hpoly_psd, hpoly_comp_psd, hpoly_neg, by linarith⟩

end ErrataCounterexamples

end Papers.arxiv_2301_08411
