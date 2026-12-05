module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Computation of Rate-Distortion-Perception Function under f-Divergence Perception
   Constraints", arXiv:2305.04604 (v1), https://arxiv.org/abs/2305.04604. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04604.StoppingBounds
public import Papers.arxiv_2305_04604.JacobianMatrix
public import Papers.arxiv_2305_04604.JacobianConvergence
public import Papers.arxiv_2305_04604.TypicalityCoding

import Papers.arxiv_2305_04604.OperationalConverse

/-!
# Bernoulli($0.15$) Hamming Distortion Benchmark Examples for `arXiv:2305.04604v1`

This module formalizes Section V (Example 1 and Figure 1) of Giuseppe Serra, Photios A. Stavrou,
and Marios Kountouris, *Computation of Rate-Distortion-Perception Function under $f$-Divergence
Perception Constraints* (`arXiv:2305.04604v1`), on canonical `PMF Bool`, `pmfCsiszarFDiv`,
`pmfTV`, `pmfKL`, `pmfChiSq`, and Mathlib's `Real.binEntropy`, under standard Lean axioms.

## Main declarations

- **Divergence specializations**: `example1_tv_eq_pmfCsiszarFDiv`,
  `example1_kl_eq_pmfCsiszarFDiv`, `example1_chiSq_eq_pmfCsiszarFDiv`.
- **Zero-rate regimes and lossless endpoint**: `bernoulli015_rdpf_tv_eq_zero_of_ge`,
  `bernoulli015_rdpf_zero_floor`, `mutualInfo_bernoulli015_pureChannel`.
- **Exact Shannon / Blau–Michaeli curve**: `bernoulli015OptQ`, `partitionSum_bernoulli015OptQ`,
  `scalingFactor_bernoulli015OptQ`, `expectedDistortion_bernoulli015OptQ`,
  `mutualInfo_bernoulli015OptQ`, `bernoulli015_fRdpf_eq_binEntropy_sub`.
- **Joint intended-domain non-vacuity witnesses**: `bernoulli015_hasPositiveEntropy`,
  `bernoulli015_joint_benchmark_witness`, and `active_perception_joint_witness`, simultaneously
  instantiating positive source entropy, KKT optimality, the stopping criterion, the exact
  rate-distortion curve, active perception ($s_2 > 0$, $\Gamma \ne 0$), invertible distortion
  matrix, and complex spectral contraction bounds for $M(q^*)$, $J(q^*)$, and $J_a(q^*)$
  (including the Theorem 7 interval $I_{s_2}^{\epsilon'}$).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04604

open Filter InformationTheory Matrix
open scoped BigOperators ENNReal NNReal Topology

/-! ### Private Helpers -/

private lemma binEntropy_eq_neg_mul_log (u : ℝ) :
    Real.binEntropy u = -u * Real.log u - (1 - u) * Real.log (1 - u) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  ring

private lemma fRdpf_bernoulli015_eq_zero_of_const_self {f : ℝ → ℝ} (hf1 : f 1 = 0)
    {D P : ℝ} (hD : 51 / 200 ≤ D) (hP : 0 ≤ P)
    (hdist : expectedDistortion bernoulli015 (fun _ ↦ bernoulli015) hammingDistortion = 51 / 200) :
    fRdpf bernoulli015 hammingDistortion f D P = 0 := by
  refine le_antisymm ?_ (by rw [fRdpf_def]; exact rdpf_nonneg _ _ _ _ _)
  have hmem : (fun _ : Bool ↦ bernoulli015) ∈
      feasibleSet bernoulli015 hammingDistortion (pmfCsiszarFDiv f) D P := by
    rw [mem_feasibleSet_iff, inducedMarginal_constChannel, pmfCsiszarFDiv_self hf1, hdist]
    exact ⟨hD, ENNReal.ofReal_zero.symm.trans_le (ENNReal.ofReal_le_ofReal hP)⟩
  simpa [fRdpf_def, mutualInfo_constChannel] using rdpf_le_of_mem_feasibleSet hmem

/-! ### Section 1: Example 1 Perception Divergence Specializations -/

section DivergenceSpecializations

/-- Example 1 total variation perception divergence specialization for `bernoulli015`:
$D_{TV}(p_x \Vert q) = D_f(p_x \Vert q)$ with $f(t) = |t - 1| / 2$. -/
theorem example1_tv_eq_pmfCsiszarFDiv (q : PMF Bool) :
    pmfTV bernoulli015 q = pmfCsiszarFDiv (fun t ↦ |t - 1| / 2) bernoulli015 q :=
  (pmfCsiszarFDiv_abs_sub_one_div_two_eq_pmfTV bernoulli015 q).symm

/-- Example 1 Kullback–Leibler perception divergence specialization for `bernoulli015`:
$D_{KL}(p_x \Vert q) = D_f(p_x \Vert q)$ with $f(t) = t \log t$. -/
theorem example1_kl_eq_pmfCsiszarFDiv (q : PMF Bool) :
    pmfKL bernoulli015 q = pmfCsiszarFDiv (fun t ↦ t * Real.log t) bernoulli015 q :=
  (pmfCsiszarFDiv_mul_log_eq_pmfKL bernoulli015 q).symm

/-- Example 1 $\chi^2$ perception divergence specialization for `bernoulli015`:
$D_{\chi^2}(p_x \Vert q) = D_f(p_x \Vert q)$ with $f(t) = (t - 1)^2$. -/
theorem example1_chiSq_eq_pmfCsiszarFDiv (q : PMF Bool) :
    pmfChiSq bernoulli015 q = pmfCsiszarFDiv (fun t ↦ (t - 1) ^ 2) bernoulli015 q :=
  (pmfCsiszarFDiv_sub_one_sq_eq_pmfChiSq bernoulli015 q).symm

end DivergenceSpecializations

/-! ### Section 2: Zero-Rate Regimes and Lossless Endpoint for `bernoulli015` -/

section ZeroRateAndEndpoint

/-- Expected Hamming distortion of the constant channel emitting `false` on `bernoulli015` equals
$p_0 = 3 / 20 = 0.15$. -/
theorem expectedDistortion_bernoulli015_constChannel_pure_false :
    expectedDistortion bernoulli015 (fun _ ↦ PMF.pure false) hammingDistortion = 3 / 20 := by
  simp [expectedDistortion_def, hammingDistortion_apply]

/-- Total variation divergence between `bernoulli015` and $\delta_{\mathrm{false}}$ equals
$p_0 = 3 / 20 = 0.15$. -/
theorem pmfTV_bernoulli015_pure_false :
    pmfTV bernoulli015 (PMF.pure false) = ENNReal.ofReal (3 / 20) := by
  rw [pmfTV_eq_ofReal_sum, Fintype.sum_bool]
  simp only [toReal_bernoulli015_true, toReal_bernoulli015_false, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, ENNReal.toReal_one]
  congr 1; norm_num

/-- In the high-distortion region $D \ge 3 / 20$ and $P \ge 3 / 20$ under total variation
divergence, both the information-theoretic and operational rate-distortion-perception functions
of `bernoulli015` vanish ($R(D, P) = R_{nr}(D, P) = 0$). -/
theorem bernoulli015_rdpf_tv_eq_zero_of_ge {D P : ℝ} (hD : 3 / 20 ≤ D) (hP : 3 / 20 ≤ P) :
    rdpf bernoulli015 hammingDistortion pmfTV D P = 0 ∧
      operationalRDPF bernoulli015 hammingDistortion pmfTV D P = 0 := by
  have hfeas : (fun _ : Bool ↦ PMF.pure false) ∈
      feasibleSet bernoulli015 hammingDistortion pmfTV D P := by
    rw [mem_feasibleSet_iff, inducedMarginal_constChannel,
      expectedDistortion_bernoulli015_constChannel_pure_false, pmfTV_bernoulli015_pure_false]
    exact ⟨hD, ENNReal.ofReal_le_ofReal hP⟩
  have hrdpf0 : rdpf bernoulli015 hammingDistortion pmfTV D P = 0 :=
    le_antisymm ((rdpf_le_of_mem_feasibleSet hfeas).trans_eq (mutualInfo_constChannel _ _))
      (rdpf_nonneg _ _ _ _ _)
  exact ⟨hrdpf0, (operationalRDPF_eq_rdpf_zero hfeas).trans hrdpf0⟩

/-- Expected Hamming distortion of the zero-rate constant channel `fun _ ↦ bernoulli015` with
perfect perceptual quality ($q = p_x$) equals $2 p_0 (1 - p_0) = 51 / 200 = 0.255$. -/
theorem expectedDistortion_bernoulli015_constChannel_self :
    expectedDistortion bernoulli015 (fun _ ↦ bernoulli015) hammingDistortion = 51 / 200 := by
  simp [expectedDistortion_def, hammingDistortion_apply]; norm_num

/-- Zero-rate threshold floor for `bernoulli015` across all three divergence benchmarks (Figures
1a, 1b, and 1c): whenever $D \ge 2 p_0 (1 - p_0) = 51 / 200 = 0.255$ and $P \ge 0$, the
rate-distortion-perception function vanishes under TV, KL, and $\chi^2$ perception constraints. -/
theorem bernoulli015_rdpf_zero_floor {D P : ℝ} (hD : 51 / 200 ≤ D) (hP : 0 ≤ P) :
    rdpf bernoulli015 hammingDistortion pmfTV D P = 0 ∧
      rdpf bernoulli015 hammingDistortion pmfKL D P = 0 ∧
      rdpf bernoulli015 hammingDistortion pmfChiSq D P = 0 ∧
      fRdpf bernoulli015 hammingDistortion (fun t ↦ |t - 1| / 2) D P = 0 ∧
      fRdpf bernoulli015 hammingDistortion (fun t ↦ t * Real.log t) D P = 0 ∧
      fRdpf bernoulli015 hammingDistortion (fun t ↦ (t - 1) ^ 2) D P = 0 := by
  have hdist := expectedDistortion_bernoulli015_constChannel_self
  have hftv : fRdpf bernoulli015 hammingDistortion (fun t ↦ |t - 1| / 2) D P = 0 :=
    fRdpf_bernoulli015_eq_zero_of_const_self (by norm_num) hD hP hdist
  have hfkl : fRdpf bernoulli015 hammingDistortion (fun t ↦ t * Real.log t) D P = 0 :=
    fRdpf_bernoulli015_eq_zero_of_const_self (by simp) hD hP hdist
  have hfchi : fRdpf bernoulli015 hammingDistortion (fun t ↦ (t - 1) ^ 2) D P = 0 :=
    fRdpf_bernoulli015_eq_zero_of_const_self (by norm_num) hD hP hdist
  have htv : rdpf bernoulli015 hammingDistortion pmfTV D P = 0 := by
    have hfun : pmfTV (X := Bool) = pmfCsiszarFDiv (fun t ↦ |t - 1| / 2) :=
      funext fun p ↦ funext fun q ↦ (pmfCsiszarFDiv_abs_sub_one_div_two_eq_pmfTV p q).symm
    rw [hfun, ← fRdpf_def]; exact hftv
  have hkl : rdpf bernoulli015 hammingDistortion pmfKL D P = 0 := by
    have hfun : pmfKL (X := Bool) = pmfCsiszarFDiv (fun t ↦ t * Real.log t) :=
      funext fun p ↦ funext fun q ↦ (pmfCsiszarFDiv_mul_log_eq_pmfKL p q).symm
    rw [hfun, ← fRdpf_def]; exact hfkl
  have hchi : rdpf bernoulli015 hammingDistortion pmfChiSq D P = 0 := by
    have hfun : pmfChiSq (X := Bool) = pmfCsiszarFDiv (fun t ↦ (t - 1) ^ 2) :=
      funext fun p ↦ funext fun q ↦ (pmfCsiszarFDiv_sub_one_sq_eq_pmfChiSq p q).symm
    rw [hfun, ← fRdpf_def]; exact hfchi
  exact ⟨htv, hkl, hchi, hftv, hfkl, hfchi⟩

/-- At $(D, P) = (0, 0)$, the identity channel `PMF.pure` is feasible and achieves mutual
information equal to the binary source entropy `Real.binEntropy (3 / 20)`. -/
theorem mutualInfo_bernoulli015_pureChannel :
    mutualInfo bernoulli015 PMF.pure = Real.binEntropy (3 / 20) ∧
      PMF.pure ∈ feasibleSet bernoulli015 hammingDistortion pmfTV 0 0 := by
  constructor
  · rw [mutualInfo_def, inducedMarginal_pureChannel, binEntropy_eq_neg_mul_log,
      (by norm_num : (1 : ℝ) - 3 / 20 = 17 / 20), Fintype.sum_bool]
    simp only [Fintype.sum_bool, toReal_bernoulli015_true, toReal_bernoulli015_false,
      PMF.pure_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, ENNReal.toReal_one,
      ENNReal.toReal_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_div, Real.log_inv]
    ring
  · rw [mem_feasibleSet_iff, inducedMarginal_pureChannel,
      ← pmfCsiszarFDiv_abs_sub_one_div_two_eq_pmfTV, pmfCsiszarFDiv_self (by norm_num)]
    refine ⟨?_, bot_le⟩
    simp [expectedDistortion_def, hammingDistortion_apply]

end ZeroRateAndEndpoint

/-! ### Section 3: Exact Shannon / Blau–Michaeli Curve for `bernoulli015` -/

section ExactShannonCurve

/-- Optimal reconstruction marginal $q^* \sim \mathrm{Ber}\!\left(\frac{3/20 - D}{1 - 2 D}\right)$
for `bernoulli015` on the active distortion interval $D \le 3 / 20$. -/
def bernoulli015OptQ (D : ℝ) (hD1 : D ≤ 3 / 20) : PMF Bool :=
  bernoulliPMF ((3 / 20 - D) / (1 - 2 * D))
    (div_nonneg (by linarith) (by linarith))
    (div_le_one_of_le₀ (by linarith) (by linarith))

theorem bernoulli015OptQ_def (D : ℝ) (hD1 : D ≤ 3 / 20) :
    bernoulli015OptQ D hD1 =
      bernoulliPMF ((3 / 20 - D) / (1 - 2 * D))
        (div_nonneg (by linarith) (by linarith))
        (div_le_one_of_le₀ (by linarith) (by linarith)) := by rfl

@[simp, grind =]
theorem toReal_bernoulli015OptQ_true (D : ℝ) (hD1 : D ≤ 3 / 20) :
    (bernoulli015OptQ D hD1 true).toReal = (3 / 20 - D) / (1 - 2 * D) := by
  rw [bernoulli015OptQ_def, toReal_bernoulliPMF_true]

@[simp, grind =]
theorem toReal_bernoulli015OptQ_false (D : ℝ) (hD1 : D ≤ 3 / 20) :
    (bernoulli015OptQ D hD1 false).toReal = (17 / 20 - D) / (1 - 2 * D) := by
  rw [bernoulli015OptQ_def, toReal_bernoulliPMF_false]
  have h12D : (1 - D * 2) ≠ 0 := by linarith
  field_simp; ring

/-- For $D < 3 / 20$, `bernoulli015OptQ D` is strictly positive. -/
theorem bernoulli015OptQ_isStrictlyPositive {D : ℝ} (hD1 : D < 3 / 20) :
    IsStrictlyPositive (bernoulli015OptQ D hD1.le) :=
  bernoulliPMF_isStrictlyPositive
    (div_pos (by linarith) (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith))

private theorem boltzmannKernel_bernoulli015OptQ (f df : ℝ → ℝ) (p v : PMF Bool)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 3 / 20) (x i : Bool) :
    boltzmannKernel f df p v hammingDistortion (Real.log ((1 - D) / D)) 0 x i =
      if x = i then 1 else D / (1 - D) := by
  have h1D : 0 < 1 - D := by linarith
  rw [boltzmannKernel_def, hammingDistortion_apply]
  split_ifs
  · simp
  · simp [Real.exp_neg, Real.exp_log (div_pos h1D hD0)]

/-- Exact partition sum evaluation for `bernoulli015OptQ D` at
$s_1 = \log((1 - D) / D)$ and $s_2 = 0$: $Z(x) = p_x(x) / (1 - D)$ for all $x \in \mathrm{Bool}$. -/
theorem partitionSum_bernoulli015OptQ (f df : ℝ → ℝ) (v : PMF Bool)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 3 / 20) (x : Bool) :
    partitionSum f df bernoulli015 (bernoulli015OptQ D hD1) v
      hammingDistortion (Real.log ((1 - D) / D)) 0 x =
      (bernoulli015 x).toReal / (1 - D) := by
  have h1D : (1 - D) ≠ 0 := by linarith
  have h12D : (1 - D * 2) ≠ 0 := by linarith
  rw [partitionSum_def, Fintype.sum_bool]
  simp_rw [boltzmannKernel_bernoulli015OptQ f df bernoulli015 v hD0 hD1]
  cases x
  · simp only [toReal_bernoulli015OptQ_true, toReal_bernoulli015OptQ_false, Bool.false_eq_true,
      ↓reduceIte, toReal_bernoulli015_false]
    field_simp; ring
  · simp only [toReal_bernoulli015OptQ_true, toReal_bernoulli015OptQ_false, Bool.true_eq_false,
      ↓reduceIte, toReal_bernoulli015_true]
    field_simp; ring

/-- Exact KKT fixed-point scaling factor $c(\hat{x}) = 1$ for `bernoulli015OptQ D` at
$s_1 = \log((1 - D) / D)$ and $s_2 = 0$. -/
theorem scalingFactor_bernoulli015OptQ (f df : ℝ → ℝ) (v : PMF Bool)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 3 / 20) (xh : Bool) :
    scalingFactor f df bernoulli015 (bernoulli015OptQ D hD1) v
      hammingDistortion (Real.log ((1 - D) / D)) 0 xh = 1 := by
  have h1D : (1 - D) ≠ 0 := by linarith
  rw [scalingFactor_def, Fintype.sum_bool]
  simp_rw [partitionSum_bernoulli015OptQ f df v hD0 hD1,
    boltzmannKernel_bernoulli015OptQ f df bernoulli015 v hD0 hD1]
  cases xh
  · simp only [Bool.true_eq_false, ↓reduceIte, toReal_bernoulli015_true, toReal_bernoulli015_false]
    field_simp; ring
  · simp only [Bool.false_eq_true, ↓reduceIte, toReal_bernoulli015_true, toReal_bernoulli015_false]
    field_simp; ring

/-- Exact distortion $\mathbb{E}_{Q^*}[d_H] = D$ of the tilted channel associated with
`bernoulli015OptQ D` at $s_1 = \log((1 - D) / D)$ and $s_2 = 0$. -/
theorem expectedDistortion_bernoulli015OptQ (f df : ℝ → ℝ) (v : PMF Bool)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 3 / 20) :
    expectedDistortion bernoulli015
      (tiltedChannel f df bernoulli015 (bernoulli015OptQ D hD1) v
        hammingDistortion (Real.log ((1 - D) / D)) 0)
      hammingDistortion = D := by
  have h1D : (1 - D) ≠ 0 := by linarith
  have h12D : (1 - D * 2) ≠ 0 := by linarith
  rw [expectedDistortion_def, Fintype.sum_bool]
  simp_rw [Fintype.sum_bool, toReal_tiltedChannel_apply,
    partitionSum_bernoulli015OptQ f df v hD0 hD1,
    boltzmannKernel_bernoulli015OptQ f df bernoulli015 v hD0 hD1]
  simp only [toReal_bernoulli015OptQ_true, toReal_bernoulli015OptQ_false,
    hammingDistortion_apply, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, mul_zero,
    mul_one, add_zero, zero_add, toReal_bernoulli015_true, toReal_bernoulli015_false]
  field_simp; ring

/-- Exact mutual information $I(p_x, Q^*) = H_b(3 / 20) - H_b(D)$ of the tilted channel associated
with `bernoulli015OptQ D` at $s_1 = \log((1 - D) / D)$ and $s_2 = 0$. -/
theorem mutualInfo_bernoulli015OptQ (f df : ℝ → ℝ) (v : PMF Bool)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 3 / 20) :
    mutualInfo bernoulli015
      (tiltedChannel f df bernoulli015 (bernoulli015OptQ D hD1) v
        hammingDistortion (Real.log ((1 - D) / D)) 0) =
      Real.binEntropy (3 / 20) - Real.binEntropy D := by
  have h1D : 0 < 1 - D := by linarith
  have hc : ∀ xh : Bool,
      scalingFactor f df bernoulli015 (bernoulli015OptQ D hD1) v
        hammingDistortion (Real.log ((1 - D) / D)) 0 xh ≤ 1 := fun xh ↦
    (scalingFactor_bernoulli015OptQ f df v hD0 hD1 xh).le
  have hzero := dual_scalingFactor_eq_zero_of_le_one hc
  rw [expectedDistortion_bernoulli015OptQ f df v hD0 hD1, zero_mul, add_zero] at hzero
  have hZ_sum : (∑ x : Bool, (bernoulli015 x).toReal *
      Real.log (partitionSum f df bernoulli015 (bernoulli015OptQ D hD1) v
        hammingDistortion (Real.log ((1 - D) / D)) 0 x)) =
      -Real.binEntropy (3 / 20) - Real.log (1 - D) := by
    simp_rw [partitionSum_bernoulli015OptQ f df v hD0 hD1]
    rw [Fintype.sum_bool, binEntropy_eq_neg_mul_log, (by norm_num : (1 : ℝ) - 3 / 20 = 17 / 20)]
    simp only [toReal_bernoulli015_true, toReal_bernoulli015_false,
      Real.log_div (by norm_num : (3 / 20 : ℝ) ≠ 0) h1D.ne',
      Real.log_div (by norm_num : (17 / 20 : ℝ) ≠ 0) h1D.ne']
    ring
  have hs1D : Real.log ((1 - D) / D) * D =
      D * Real.log (1 - D) - D * Real.log D := by
    rw [Real.log_div h1D.ne' hD0.ne']; ring
  rw [hZ_sum, hs1D] at hzero
  rw [binEntropy_eq_neg_mul_log D]
  linarith

/-- Exact Blau–Michaeli / Shannon rate-distortion-perception curve
$R(D, P) = H_b(3 / 20) - H_b(D)$ for `bernoulli015` on $0 < D \le 3 / 20$ whenever the perception
threshold $P$ satisfies $D_f(p_x \Vert q^*) \le P$ (the inactive-perception / large-$P$ regime in
Figure 1). -/
theorem bernoulli015_fRdpf_eq_binEntropy_sub (f : ℝ → ℝ)
    {D P : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 3 / 20)
    (hP : pmfCsiszarFDiv f bernoulli015 (bernoulli015OptQ D hD1) ≤ ENNReal.ofReal P) :
    fRdpf bernoulli015 hammingDistortion f D P =
      Real.binEntropy (3 / 20) - Real.binEntropy D := by
  set qStar := bernoulli015OptQ D hD1
  set s₁ := Real.log ((1 - D) / D)
  set QStar := tiltedChannel f (fun _ ↦ 0) bernoulli015 qStar qStar hammingDistortion s₁ 0
  have hc : ∀ xh : Bool,
      scalingFactor f (fun _ ↦ 0) bernoulli015 qStar qStar hammingDistortion s₁ 0 xh ≤ 1 :=
    fun xh ↦ (scalingFactor_bernoulli015OptQ f (fun _ ↦ 0) qStar hD0 hD1 xh).le
  have hfp : inducedMarginal bernoulli015 QStar = qStar :=
    inducedMarginal_tiltedChannel_eq_self_of_le_one hc
  have hdist : expectedDistortion bernoulli015 QStar hammingDistortion = D :=
    expectedDistortion_bernoulli015OptQ f (fun _ ↦ 0) qStar hD0 hD1
  have hMI : mutualInfo bernoulli015 QStar = Real.binEntropy (3 / 20) - Real.binEntropy D :=
    mutualInfo_bernoulli015OptQ f (fun _ ↦ 0) qStar hD0 hD1
  have hmem : QStar ∈ feasibleSet bernoulli015 hammingDistortion (pmfCsiszarFDiv f) D P := by
    rw [mem_feasibleSet_iff, hdist, hfp]; exact ⟨le_rfl, hP⟩
  have hne : (feasibleSet bernoulli015 hammingDistortion (pmfCsiszarFDiv f) D P).Nonempty :=
    ⟨QStar, hmem⟩
  rw [← hMI, fRdpf_def]
  refine le_antisymm (rdpf_le_of_mem_feasibleSet hmem) ?_
  rw [rdpf_def]
  refine le_csInf (hne.image (mutualInfo bernoulli015)) ?_
  rintro _ ⟨Q', hQ', rfl⟩
  rw [mem_feasibleSet_iff] at hQ'
  have hlag := lagrangianObj_tiltedChannel_le_of_scalingFactor_le_one_s2_zero
    f (fun _ ↦ 0) bernoulli015 qStar qStar hammingDistortion s₁ hc Q'
  change lagrangianObj f bernoulli015 hammingDistortion s₁ 0 QStar ≤
    lagrangianObj f bernoulli015 hammingDistortion s₁ 0 Q' at hlag
  rw [lagrangianObj_def, lagrangianObj_def, hdist] at hlag
  have hs1_nonneg : 0 ≤ s₁ :=
    Real.log_nonneg ((one_le_div hD0).mpr (by linarith))
  have hD_le : s₁ * expectedDistortion bernoulli015 Q' hammingDistortion ≤ s₁ * D :=
    mul_le_mul_of_nonneg_left hQ'.1 hs1_nonneg
  linarith

end ExactShannonCurve

/-! ### Section 4: Joint Intended-Domain Non-Vacuity Witness -/

section BenchmarkWitness

/-- Joint intended-domain non-vacuity witness on the paper's benchmark `bernoulli015` source at
distortion $D = 1 / 11 \in (0, 3 / 20)$ ($s_1 = \log 10 > 0, s_2 = 0$) with Hamming distortion and
$\chi^2$-divergence ($f(t) = (t - 1)^2, f'(t) = 2(t - 1), f''(t) = 2$), simultaneously inhabiting
the KKT fixed-point optimality equations, the stopping criterion $\omega = 0$, the exact
rate-distortion-perception value $H_b(3 / 20) - H_b(1 / 11)$, and the strict complex spectral
contraction bounds ($\mathrm{Im} = 0, 0 < \mathrm{Re} \le 1$ for $M(q^*)$ and
$\mathrm{Im} = 0, 0 \le \mathrm{Re} < 1$ for $J_a(q^*)$). -/
theorem bernoulli015_joint_benchmark_witness :
    let p : PMF Bool := bernoulli015
    let D : ℝ := 1 / 11
    let qStar : PMF Bool := bernoulli015OptQ D (by norm_num)
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let df : ℝ → ℝ := fun t ↦ 2 * (t - 1)
    let secDeriv : Bool → ℝ :=
      fDivSecondPartial (fun _ ↦ 2) (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)
    let s₁ : ℝ := Real.log 10
    let s₂ : ℝ := 0
    let QStar := tiltedChannel f df p qStar qStar hammingDistortion s₁ s₂
    let P : ℝ := (pmfCsiszarFDiv f p qStar).toReal
    IsStrictlyPositive p ∧
      IsStrictlyPositive qStar ∧
      IsGeneratorSubgrad f df ∧
      (∀ xh : Bool, scalingFactor f df p qStar qStar hammingDistortion s₁ s₂ xh = 1) ∧
      maxScalingFactor f df p qStar qStar hammingDistortion s₁ s₂ = 1 ∧
      stoppingOmega f df p qStar qStar hammingDistortion s₁ s₂ = 0 ∧
      algOneStepQ f df p qStar qStar hammingDistortion s₁ s₂ = qStar ∧
      expectedDistortion p QStar hammingDistortion = D ∧
      pmfCsiszarFDiv f p qStar = ENNReal.ofReal P ∧
      fRdpf p hammingDistortion f D P = Real.binEntropy (3 / 20) - Real.binEntropy D ∧
      IsUnit (distMatrix (hammingDistortion : Bool → Bool → ℝ) s₁).det ∧
      (∀ μ : ℂ,
        (∃ v ≠ 0,
          ((matrixM (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)
            hammingDistortion s₁ s₂ f df).map Complex.ofReal).mulVec v = μ • v) →
        μ.im = 0 ∧ 0 < μ.re ∧ μ.re ≤ 1) ∧
      (∀ θ : ℂ,
        (∃ v ≠ 0,
          ((jacobianApprox (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)
            hammingDistortion s₁ s₂ f df secDeriv).map Complex.ofReal).mulVec v = θ • v) →
        θ.im = 0 ∧ 0 ≤ θ.re ∧ θ.re < 1) := by
  intro p D qStar f df secDeriv s₁ s₂ QStar P
  have hpPos : IsStrictlyPositive p := bernoulli015_isStrictlyPositive
  have hqPos : IsStrictlyPositive qStar :=
    bernoulli015OptQ_isStrictlyPositive (by norm_num : (1 / 11 : ℝ) < 3 / 20)
  have hsub : IsGeneratorSubgrad f df := isGeneratorSubgrad_chiSq
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f := convexOn_Ioi_of_isGeneratorSubgrad hsub
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    ((continuous_id.sub continuous_const).pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hfin : pmfCsiszarFDiv f p qStar ≠ ⊤ :=
    pmfCsiszarFDiv_ne_top_of_pos hf_cvx (by norm_num [f]) hcont0 hqPos
  have hP_eq : pmfCsiszarFDiv f p qStar = ENNReal.ofReal P :=
    (ENNReal.ofReal_toReal hfin).symm
  have hs1_eq : Real.log ((1 - D) / D) = s₁ := by
    dsimp [D, s₁]; congr 1; norm_num
  have hs1_pos : 0 < s₁ := by
    dsimp [s₁]; exact Real.log_pos (by norm_num)
  have hc_eq : ∀ xh : Bool,
      scalingFactor f df p qStar qStar hammingDistortion s₁ s₂ xh = 1 := by
    intro xh
    rw [← hs1_eq]
    exact scalingFactor_bernoulli015OptQ f df qStar (by norm_num) (by norm_num) xh
  have hc_le : ∀ xh : Bool,
      scalingFactor f df p qStar qStar hammingDistortion s₁ s₂ xh ≤ 1 :=
    fun xh ↦ (hc_eq xh).le
  have hmax_eq : maxScalingFactor f df p qStar qStar hammingDistortion s₁ s₂ = 1 :=
    (maxScalingFactor_eq_one_iff f df p qStar qStar hammingDistortion s₁ s₂).mpr hc_le
  have homega_eq : stoppingOmega f df p qStar qStar hammingDistortion s₁ s₂ = 0 :=
    stoppingOmega_eq_zero_of_scalingFactor_le_one hc_le
  have hfp : algOneStepQ f df p qStar qStar hammingDistortion s₁ s₂ = qStar := by
    rw [algOneStepQ_def]; exact inducedMarginal_tiltedChannel_eq_self_of_le_one hc_le
  have hdist : expectedDistortion p QStar hammingDistortion = D := by
    dsimp [QStar]; rw [← hs1_eq]
    exact expectedDistortion_bernoulli015OptQ f df qStar (by norm_num) (by norm_num)
  have hrdpf : fRdpf p hammingDistortion f D P = Real.binEntropy (3 / 20) - Real.binEntropy D :=
    bernoulli015_fRdpf_eq_binEntropy_sub f (by norm_num) (by norm_num) hP_eq.le
  have hdet : IsUnit (distMatrix (hammingDistortion : Bool → Bool → ℝ) s₁).det :=
    hammingDistortion_distMatrix_isUnit_det hs1_pos
  have hcFactor_le : ∀ i : Bool,
      cFactor (fun x ↦ (p x).toReal) (fun j ↦ (qStar j).toReal) (fun j ↦ (qStar j).toReal)
        hammingDistortion s₁ s₂ f df i ≤ 1 := fun i ↦ by
    rw [← scalingFactor_eq_cFactor]; exact hc_le i
  have hM_eig : ∀ μ : ℂ,
      (∃ v ≠ 0,
        ((matrixM (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)
          hammingDistortion s₁ s₂ f df).map Complex.ofReal).mulVec v = μ • v) →
      μ.im = 0 ∧ 0 < μ.re ∧ μ.re ≤ 1 := fun μ hμ ↦
    matrixM_complex_eigenvalue_bounds (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)
      hammingDistortion s₁ s₂ f df hpPos.toReal_pos hqPos.toReal_pos hdet hcFactor_le hμ
  have hJ_eig : ∀ θ : ℂ,
      (∃ v ≠ 0,
        ((jacobianApprox (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)
          hammingDistortion s₁ s₂ f df secDeriv).map Complex.ofReal).mulVec v = θ • v) →
      θ.im = 0 ∧ 0 ≤ θ.re ∧ θ.re < 1 := fun θ hθ ↦
    jacobianApprox_complex_eigenvalue_bounds (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)
      hammingDistortion s₁ s₂ f df secDeriv hpPos.toReal_pos hqPos.toReal_pos hdet hcFactor_le
      le_rfl
      (fun i ↦ fDivSecondPartial_nonneg (fun _ ↦ 2) _ _ i (hqPos.toReal_pos i) (by norm_num))
      (fun i ↦ by rw [matrixGamma_apply_same]; dsimp [s₂]; norm_num) hθ
  exact ⟨hpPos, hqPos, hsub, hc_eq, hmax_eq, homega_eq, hfp, hdist, hP_eq, hrdpf, hdet, hM_eig,
    hJ_eig⟩

/-- The benchmark source `bernoulli015` has positive entropy (`HasPositiveEntropy`), inhabiting
the standing coding hypothesis of Theorem 1 (`operationalRDPF_eq_rdpf`). -/
theorem bernoulli015_hasPositiveEntropy : HasPositiveEntropy bernoulli015 := by
  have h := bernoulli015_isStrictlyPositive
  rw [isStrictlyPositive_def] at h
  rw [hasPositiveEntropy_iff]
  exact ⟨true, false, by decide, h true, h false⟩

/-- Unconditional active-perception ($s_2 > 0$, $\Gamma \ne 0$) joint intended-domain non-vacuity
witness on $p = q^* = \mathrm{Ber}(1/2)$ with Hamming distortion, Pearson $\chi^2$-divergence
($f(t) = (t - 1)^2, f'(t) = 2(t - 1), f''(t) = 2$), $s_1 = 1 > 0$, and $s_2 = 1 / 4 > 0$.
Simultaneously instantiates KKT optimality, $\omega = 0$, nonzero diagonal $\Gamma = \frac{1}{2} I$,
invertible distortion matrix, complex spectral bounds for $M(q^*)$, $J_a(q^*)$, and an explicit
fixed-point Jacobian $J = (I - M)(I - \Gamma J)$, and the Theorem 7 interval $I_{s_2}^{\epsilon'}$
on $[0, 1]$. -/
theorem active_perception_joint_witness :
    let p : PMF Bool := bernoulliPMF (1 / 2) (by norm_num) (by norm_num)
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let df : ℝ → ℝ := fun t ↦ 2 * (t - 1)
    let f'' : ℝ → ℝ := fun _ ↦ 2
    let s₁ : ℝ := 1
    let s₂ : ℝ := 1 / 4
    let pv : Bool → ℝ := fun x ↦ (p x).toReal
    let secDeriv : Bool → ℝ := fDivSecondPartial f'' pv pv
    let M : Matrix Bool Bool ℝ := matrixM pv pv hammingDistortion s₁ s₂ f df
    let Γ : Matrix Bool Bool ℝ := matrixGamma s₂ secDeriv pv
    let e : ℝ := Real.exp (-1)
    let α : ℝ := 2 * e / (1 + e) ^ 2
    let β : ℝ := α / (1 + α)
    let J : Matrix Bool Bool ℝ := Matrix.of fun i j ↦ if i = j then β else -β
    0 < s₁ ∧ 0 < s₂ ∧
      IsStrictlyPositive p ∧
      HasPositiveEntropy p ∧
      IsGeneratorSubgrad f df ∧
      (∀ xh : Bool, scalingFactor f df p p p hammingDistortion s₁ s₂ xh = 1) ∧
      stoppingOmega f df p p p hammingDistortion s₁ s₂ = 0 ∧
      Γ ≠ 0 ∧
      IsUnit (distMatrix (hammingDistortion : Bool → Bool → ℝ) s₁).det ∧
      J = (1 - M) * (1 - Γ * J) ∧
      (∀ μ : ℂ, (∃ v ≠ 0, (M.map Complex.ofReal).mulVec v = μ • v) →
        μ.im = 0 ∧ 0 < μ.re ∧ μ.re ≤ 1) ∧
      (∀ θa : ℂ,
        (∃ v ≠ 0,
          ((jacobianApprox pv pv hammingDistortion s₁ s₂ f df secDeriv).map Complex.ofReal).mulVec
            v = θa • v) →
        θa.im = 0 ∧ 0 ≤ θa.re ∧ θa.re < 1) ∧
      (∃ ε' ∈ Set.Ioo (0 : ℝ) 1, ∀ s₂' ∈ Set.Icc (0 : ℝ) (1 - ε'),
        (∀ i, cFactor pv pv pv hammingDistortion s₁ s₂' f df i ≤ 1) →
        ∀ θa : ℂ,
          (∃ v ≠ 0,
            (jacobianApprox pv pv hammingDistortion s₁ s₂' f df secDeriv).map
              Complex.ofReal *ᵥ v = θa • v) →
          θa.im = 0 ∧ 0 ≤ θa.re ∧ θa.re < 1) ∧
      (∀ θ : ℂ, (∃ v ≠ 0, (J.map Complex.ofReal).mulVec v = θ • v) →
        θ.im = 0 ∧ 0 ≤ θ.re ∧ θ.re < 1) := by
  intro p f df f'' s₁ s₂ pv secDeriv M Γ e α β J
  have hs₁_pos : 0 < s₁ := by dsimp [s₁]; norm_num
  have hs₂_pos : 0 < s₂ := by dsimp [s₂]; norm_num
  have hpPos : IsStrictlyPositive p := bernoulliPMF_isStrictlyPositive (by norm_num) (by norm_num)
  have hpEnt : HasPositiveEntropy p := by
    have h := hpPos
    rw [isStrictlyPositive_def] at h
    rw [hasPositiveEntropy_iff]
    exact ⟨true, false, by decide, h true, h false⟩
  have hsub : IsGeneratorSubgrad f df := isGeneratorSubgrad_chiSq
  have hpv : ∀ x : Bool, pv x = 1 / 2 := fun x ↦ by
    cases x
    · simp [pv, p]; norm_num
    · simp [pv, p]
  have hg0 : ∀ xh : Bool, perceptionGradTerm f df p p xh = 0 := fun xh ↦ by
    rw [perceptionGradTerm_def]
    change f (pv xh / pv xh) - (pv xh / pv xh) * df (pv xh / pv xh) = 0
    rw [hpv xh]; dsimp [f, df]; norm_num
  have hgTerm0 : ∀ i : Bool, gTerm pv pv f df i = 0 := fun i ↦ by
    rw [← perceptionGradTerm_eq_gTerm]; exact hg0 i
  have he_pos : 0 < e := Real.exp_pos _
  have h1e_ne : 1 + e ≠ 0 := by linarith
  have hA_eq : ∀ x i : Bool,
      boltzmannFactor pv pv hammingDistortion s₁ s₂ f df x i = if x = i then 1 else e :=
    fun x i ↦ by
      rw [boltzmannFactor_apply, hgTerm0, hammingDistortion_apply]
      split_ifs <;> simp [s₁, e]
  have hZ_eq : ∀ x : Bool, denomZ pv pv pv hammingDistortion s₁ s₂ f df x = (1 + e) / 2 :=
    fun x ↦ by
      rw [denomZ_apply, Fintype.sum_bool]
      cases x <;> simp only [hpv, hA_eq, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;>
        ring
  have hc_eq : ∀ xh : Bool, scalingFactor f df p p p hammingDistortion s₁ s₂ xh = 1 := fun xh ↦ by
    rw [scalingFactor_eq_cFactor, cFactor_apply, Fintype.sum_bool]
    cases xh
    · simp only [show (fun y ↦ (p y).toReal) = pv from rfl, hA_eq, hZ_eq,
        Bool.true_eq_false, ↓reduceIte]
      rw [show (p true).toReal = 1 / 2 from hpv true, show (p false).toReal = 1 / 2 from hpv false]
      field_simp [h1e_ne]; ring
    · simp only [show (fun y ↦ (p y).toReal) = pv from rfl, hA_eq, hZ_eq,
        Bool.false_eq_true, ↓reduceIte]
      rw [show (p true).toReal = 1 / 2 from hpv true, show (p false).toReal = 1 / 2 from hpv false]
      field_simp [h1e_ne]
  have hc_le : ∀ xh : Bool, scalingFactor f df p p p hammingDistortion s₁ s₂ xh ≤ 1 :=
    fun xh ↦ (hc_eq xh).le
  have hcFactor_le : ∀ i : Bool, cFactor pv pv pv hammingDistortion s₁ s₂ f df i ≤ 1 := fun i ↦ by
    rw [show pv = fun y ↦ (p y).toReal from rfl, ← scalingFactor_eq_cFactor]; exact hc_le i
  have homega : stoppingOmega f df p p p hammingDistortion s₁ s₂ = 0 :=
    stoppingOmega_eq_zero_of_scalingFactor_le_one hc_le
  have hsec_eq : ∀ i : Bool, secDeriv i = 4 := fun i ↦ by
    dsimp [secDeriv]; rw [fDivSecondPartial_apply, hpv i]; dsimp [f'']; norm_num
  have hΓ_diag : ∀ i : Bool, Γ i i = 1 / 2 := fun i ↦ by
    dsimp [Γ]; rw [matrixGamma_apply_same, hpv i, hsec_eq i]; dsimp [s₂]; norm_num
  have hΓ_ne : Γ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun A : Matrix Bool Bool ℝ ↦ A true true) h
    rw [hΓ_diag true, Matrix.zero_apply] at h0
    norm_num at h0
  have hdet : IsUnit (distMatrix (hammingDistortion : Bool → Bool → ℝ) s₁).det :=
    hammingDistortion_distMatrix_isUnit_det hs₁_pos
  have hM_eq : ∀ i j : Bool, M i j = if i = j then (1 + e ^ 2) / (1 + e) ^ 2 else α :=
    fun i j ↦ by
      dsimp [M]; rw [matrixM_apply, Fintype.sum_bool]
      cases i <;> cases j
      · simp only [hpv, hA_eq, hZ_eq, Bool.true_eq_false, ↓reduceIte]
        field_simp [h1e_ne]; ring
      · simp only [hpv, hA_eq, hZ_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, α]
        field_simp [h1e_ne]; ring
      · simp only [hpv, hA_eq, hZ_eq, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, α]
        field_simp [h1e_ne]; ring
      · simp only [hpv, hA_eq, hZ_eq, Bool.false_eq_true, ↓reduceIte]
        field_simp [h1e_ne]
  have h1M_eq : ∀ i j : Bool, (1 - M) i j = if i = j then α else -α := fun i j ↦ by
    rw [Matrix.sub_apply, hM_eq]
    cases i <;> cases j <;>
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne, Bool.true_eq_false, Bool.false_eq_true,
        ↓reduceIte, ne_eq, not_false_eq_true, α] <;>
      (field_simp [h1e_ne]; ring)
  have hΓ_off : ∀ i j : Bool, i ≠ j → Γ i j = 0 := fun i j hij ↦ by
    dsimp [Γ]; rw [matrixGamma_def, Matrix.diagonal_apply_ne _ hij]
  have h1α_pos : 0 < 1 + α := by
    have hα_pos : 0 < α := div_pos (by linarith) (sq_pos_of_pos (by linarith))
    linarith
  have hJ_eq : J = (1 - M) * (1 - Γ * J) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_bool]
    simp_rw [h1M_eq]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_bool]
    cases i <;> cases j <;>
      simp only [J, Matrix.of_apply, hΓ_diag, hΓ_off true false (by decide),
        hΓ_off false true (by decide), Matrix.one_apply_eq, Matrix.one_apply_ne,
        Bool.true_eq_false, Bool.false_eq_true, ne_eq, not_false_eq_true, ↓reduceIte, β] <;>
      (field_simp [h1α_pos.ne']; ring)
  have hM_eig : ∀ μ : ℂ, (∃ v ≠ 0, (M.map Complex.ofReal).mulVec v = μ • v) →
      μ.im = 0 ∧ 0 < μ.re ∧ μ.re ≤ 1 := fun μ hμ ↦
    matrixM_complex_eigenvalue_bounds pv pv hammingDistortion s₁ s₂ f df hpPos.toReal_pos
      hpPos.toReal_pos hdet hcFactor_le hμ
  have hJa_eig : ∀ θa : ℂ,
      (∃ v ≠ 0,
        ((jacobianApprox pv pv hammingDistortion s₁ s₂ f df secDeriv).map Complex.ofReal).mulVec
          v = θa • v) →
      θa.im = 0 ∧ 0 ≤ θa.re ∧ θa.re < 1 := fun θa hθa ↦
    jacobianApprox_complex_eigenvalue_bounds pv pv hammingDistortion s₁ s₂ f df secDeriv
      hpPos.toReal_pos hpPos.toReal_pos hdet hcFactor_le hs₂_pos.le
      (fun i ↦ by rw [hsec_eq i]; norm_num)
      (fun i ↦ by rw [show matrixGamma s₂ secDeriv pv i i = Γ i i from rfl, hΓ_diag i]; norm_num)
      hθa
  have hInt : ∃ ε' ∈ Set.Ioo (0 : ℝ) 1, ∀ s₂' ∈ Set.Icc (0 : ℝ) (1 - ε'),
      (∀ i, cFactor pv pv pv hammingDistortion s₁ s₂' f df i ≤ 1) →
      ∀ θa : ℂ,
        (∃ v ≠ 0,
          (jacobianApprox pv pv hammingDistortion s₁ s₂' f df secDeriv).map
            Complex.ofReal *ᵥ v = θa • v) →
        θa.im = 0 ∧ 0 ≤ θa.re ∧ θa.re < 1 :=
    exists_approx_exponential_interval p (fun _ ↦ p) hammingDistortion s₁ 1 (1 / 2) f df f''
      (by norm_num) hpPos (by norm_num) (fun _ _ i ↦ by rw [show (p i).toReal = pv i from rfl,
        hpv i]) hdet continuous_const.continuousOn (fun _ _ ↦ by dsimp [f'']; norm_num)
  have hJ_eig : ∀ θ : ℂ, (∃ v ≠ 0, (J.map Complex.ofReal).mulVec v = θ • v) →
      θ.im = 0 ∧ 0 ≤ θ.re ∧ θ.re < 1 := fun θ hθ ↦
    jacobian_complex_eigenvalue_bounds pv pv hammingDistortion s₁ s₂ f df secDeriv J hJ_eq
      hpPos.toReal_pos hpPos.toReal_pos hdet hcFactor_le hs₂_pos.le
      (fun i ↦ by rw [hsec_eq i]; norm_num) hθ
  exact ⟨hs₁_pos, hs₂_pos, hpPos, hpEnt, hsub, hc_eq, homega, hΓ_ne, hdet, hJ_eq, hM_eig,
    hJa_eig, hInt, hJ_eig⟩

end BenchmarkWitness

end Papers.arxiv_2305_04604
end
