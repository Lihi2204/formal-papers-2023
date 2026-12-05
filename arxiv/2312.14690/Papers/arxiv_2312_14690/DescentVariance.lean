module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youcheng Niu, Jinming Xu, Ying Sun, Yan
   Huang, Li Chai, "Distributed Stochastic Bilevel Optimization: Improved Complexity and
   Heterogeneity Analysis", arXiv:2312.14690, https://arxiv.org/abs/2312.14690. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14690.StochasticOracles

/-!
# Descent, Hypergradient Approximation, and Momentum Variance Recursions for `LoPA`

This module establishes the `L^2(μ)` regularity and `ℱ^k`-measurability of bilevel quantities along
Algorithm 1 (`lopaSeq`), together with the outer objective descent lemma (`Lemma 2`), the averaged
hypergradient and variance error recursions (`Lemma 3`), and the per-node hypergradient and
variance error recursions (`Lemma 9`) of `arXiv:2312.14690`.

## Main declarations

* `memLp_nodeAvg`, `nodeAvg_ySeq_memLp`, `nodeAvg_zSeq_memLp`, `memLp_thetaStar_nodeAvg_xSeq`,
  `memLp_vStar_nodeAvg_xSeq`, `memLp_localHypergrad_nodeAvg_xSeq`,
  `memLp_globalHypergrad_nodeAvg_xSeq`, `memLp_lopaExpS_seq`, `memLp_nodeAvg_lopaExpS_seq`:
  `L^2(μ)` regularity of bilevel quantities along `lopaSeq`.
* `stronglyMeasurable_nodeAvg`, `stronglyMeasurable_lopaExpS_seq`, `continuous_localHypergrad`,
  `lopaDirS_sum_variance_bound`: measurability, continuity, and `s`-oracle variance bounds along
  `lopaSeq`.
* `sum_norm_localHypergrad_sub_lopaExpS_sq_le`, `le_local_hypergradient_error`,
  `le_hypergradient_error`: pointwise and expected hypergradient approximation error bounds
  (`Lemmas 3 and 9`).
* `le_descent`: outer objective descent recursion (`Lemma 2`).
* `le_avg_variance_error`, `le_variance_error`: averaged and per-node momentum variance recursions
  (`Lemmas 3 and 9`).
-/

public section

open Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_14690

universe u

/-! ### Elementary norm, convexity, and Lipschitz helpers -/

section ElementaryHelpers

private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_convex_comb_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : E) :
    ‖(1 - t) • a + t • b‖ ^ 2 ≤ (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  have htri : ‖(1 - t) • a + t • b‖ ≤ (1 - t) * ‖a‖ + t * ‖b‖ := by
    calc ‖(1 - t) • a + t • b‖
        ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
      _ = (1 - t) * ‖a‖ + t * ‖b‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
  have hsq : ‖(1 - t) • a + t • b‖ ^ 2 ≤ ((1 - t) * ‖a‖ + t * ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : ((1 - t) * ‖a‖ + t * ‖b‖) ^ 2 ≤ (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 := by
    have hnn : 0 ≤ t * (1 - t) * (‖a‖ - ‖b‖) ^ 2 :=
      mul_nonneg (mul_nonneg ht0 h1t) (sq_nonneg _)
    linarith
  exact hsq.trans hdiff

private lemma norm_momentum_comb_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (a b c : E) :
    ‖(1 - γ) • a + γ • b + c‖ ^ 2 ≤
      (1 - γ) * ‖a‖ ^ 2 + 2 * γ * ‖b‖ ^ 2 + (2 / γ) * ‖c‖ ^ 2 := by
  have heq : (1 - γ) • a + γ • b + c = (1 - γ) • a + γ • (b + γ⁻¹ • c) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hγ0.ne', one_smul, add_assoc]
  rw [heq]
  have hconv := norm_convex_comb_sq_le hγ0.le hγ1.le a (b + γ⁻¹ • c)
  have htwo := norm_add_sq_le_two b (γ⁻¹ • c)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ0.le), mul_pow] at htwo
  have hmul : γ * ‖b + γ⁻¹ • c‖ ^ 2 ≤ γ * (2 * ‖b‖ ^ 2 + 2 * ((γ⁻¹) ^ 2 * ‖c‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left htwo hγ0.le
  have hcoeff : γ * (2 * ‖b‖ ^ 2 + 2 * ((γ⁻¹) ^ 2 * ‖c‖ ^ 2)) =
      2 * γ * ‖b‖ ^ 2 + (2 / γ) * ‖c‖ ^ 2 := by
    field_simp [hγ0.ne']
  linarith

private lemma norm_nodeAvg_sq_le {m : ℕ} (hm : 0 < m) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : Fin m → E) :
    ‖nodeAvg u‖ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖u i‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h := sum_norm_sub_eq_sum_norm_sub_nodeAvg hm u 0
  simp only [sub_zero] at h
  have hsum_nn : 0 ≤ ∑ i : Fin m, ‖u i - nodeAvg u‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← div_eq_inv_mul, le_div_iff₀ hm_pos]
  linarith

private lemma continuous_of_lipschitz {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {φ : E₁ → E₂} {C : ℝ} (hC : 0 ≤ C) (hlip : ∀ x x', ‖φ x - φ x'‖ ≤ C * ‖x - x'‖) :
    Continuous φ :=
  (LipschitzWith.of_dist_le_mul (K := ⟨C, hC⟩) fun x y ↦ by
    change dist (φ x) (φ y) ≤ C * dist x y
    simpa only [dist_eq_norm] using hlip x y).continuous

private lemma continuous_of_joint_lipschitz {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {φ : E₁ → E₂ → E₃} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x θ x' θ', ‖φ x θ - φ x' θ'‖ ≤ C * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) :
    Continuous (fun q : E₁ × E₂ ↦ φ q.1 q.2) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨2 * C, by positivity⟩) fun q q' ↦ by
    change dist (φ q.1 q.2) (φ q'.1 q'.2) ≤ 2 * C * dist q q'
    have h1 : ‖q.1 - q'.1‖ ≤ dist q q' :=
      (norm_fst_le (q - q')).trans_eq (dist_eq_norm q q').symm
    have h2 : ‖q.2 - q'.2‖ ≤ dist q q' :=
      (norm_snd_le (q - q')).trans_eq (dist_eq_norm q q').symm
    have hd : 0 ≤ dist q q' := dist_nonneg
    have hsqrt : Real.sqrt (‖q.1 - q'.1‖ ^ 2 + ‖q.2 - q'.2‖ ^ 2) ≤ 2 * dist q q' :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        have hs1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hs2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        nlinarith [sq_nonneg (dist q q')]⟩
    rw [dist_eq_norm]
    exact (hlip q.1 q.2 q'.1 q'.2).trans <|
      (mul_le_mul_of_nonneg_left hsqrt hC).trans_eq (by ring)).continuous

private lemma memLp_comp_lipschitz {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {X : Ω → E₁} (hX : MemLp X 2 μ) {φ : E₁ → E₂} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x x', ‖φ x - φ x'‖ ≤ C * ‖x - x'‖) :
    MemLp (fun ω ↦ φ (X ω)) 2 μ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ φ (X ω)) μ :=
    (continuous_of_lipschitz hC hlip).comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hdom : MemLp (fun ω ↦ ‖φ 0‖ + C * ‖X ω‖) 2 μ :=
    (memLp_const _).add (hX.norm.const_mul C)
  refine hdom.mono haesm (ae_of_all _ fun ω ↦ ?_)
  have hsub : ‖φ (X ω) - φ 0‖ ≤ C * ‖X ω‖ := by simpa only [sub_zero] using hlip (X ω) 0
  have htri : ‖φ (X ω)‖ ≤ ‖φ 0‖ + ‖φ (X ω) - φ 0‖ := by
    simpa only [add_sub_cancel] using norm_add_le (φ 0) (φ (X ω) - φ 0)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖φ 0‖ + C * ‖X ω‖)]
  linarith

private lemma memLp_comp_joint_lipschitz {Ω E₁ E₂ E₃ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {X : Ω → E₁} {Θ : Ω → E₂} (hX : MemLp X 2 μ) (hΘ : MemLp Θ 2 μ)
    {φ : E₁ → E₂ → E₃} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x θ x' θ', ‖φ x θ - φ x' θ'‖ ≤ C * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) :
    MemLp (fun ω ↦ φ (X ω) (Θ ω)) 2 μ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ φ (X ω) (Θ ω)) μ :=
    (continuous_of_joint_lipschitz hC hlip).comp_aestronglyMeasurable
      (hX.aestronglyMeasurable.prodMk hΘ.aestronglyMeasurable)
  have hdom : MemLp (fun ω ↦ ‖φ 0 0‖ + C * (‖X ω‖ + ‖Θ ω‖)) 2 μ :=
    (memLp_const _).add ((hX.norm.add hΘ.norm).const_mul C)
  refine hdom.mono haesm (ae_of_all _ fun ω ↦ ?_)
  have hsqrt : Real.sqrt (‖X ω - 0‖ ^ 2 + ‖Θ ω - 0‖ ^ 2) ≤ ‖X ω‖ + ‖Θ ω‖ := by
    rw [sub_zero, sub_zero]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (X ω), norm_nonneg (Θ ω)]⟩
  have hsub := (hlip (X ω) (Θ ω) 0 0).trans (mul_le_mul_of_nonneg_left hsqrt hC)
  have htri : ‖φ (X ω) (Θ ω)‖ ≤ ‖φ 0 0‖ + ‖φ (X ω) (Θ ω) - φ 0 0‖ := by
    simpa only [add_sub_cancel] using norm_add_le (φ 0 0) (φ (X ω) (Θ ω) - φ 0 0)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖φ 0 0‖ + C * (‖X ω‖ + ‖Θ ω‖))]
  linarith

private lemma integrable_norm_sub_sq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {X Y : Ω → E} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) μ :=
  (hX.sub hY).integrable_norm_pow (by norm_num)

private lemma integrable_sum_norm_sq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {m : ℕ} {X : Fin m → Ω → E} (hX : ∀ i, MemLp (X i) 2 μ) :
    Integrable (fun ω ↦ ∑ i : Fin m, ‖X i ω‖ ^ 2) μ :=
  integrable_finsetSum Finset.univ fun i _ ↦ (hX i).integrable_norm_pow (by norm_num)

private lemma integrable_sum_norm_sub_sq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {m : ℕ} {X Y : Fin m → Ω → E}
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ i, MemLp (Y i) 2 μ) :
    Integrable (fun ω ↦ ∑ i : Fin m, ‖X i ω - Y i ω‖ ^ 2) μ :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_norm_sub_sq (hX i) (hY i)

end ElementaryHelpers

/-! ### Reusable `L^2(μ)` regularity and measurability along `lopaSeq` -/

section GenericRegularity

/-- Node-wise average of any family of `mℱ`-strongly measurable random vectors is `mℱ`-strongly
measurable. -/
theorem stronglyMeasurable_nodeAvg {Ω E : Type*} {mℱ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {X : Fin m → Ω → E}
    (hX : ∀ i, StronglyMeasurable[mℱ] (X i)) :
    StronglyMeasurable[mℱ] (fun ω ↦ nodeAvg (fun i ↦ X i ω)) := by
  have hsum : StronglyMeasurable[mℱ] (fun ω ↦ ∑ i : Fin m, X i ω) := by
    convert Finset.stronglyMeasurable_sum Finset.univ (fun i _ ↦ hX i) using 1
    ext ω
    simp
  convert hsum.const_smul (m : ℝ)⁻¹ using 1
  ext ω
  simp [nodeAvg_def]

/-- Node-wise average of any family of `L^2(μ)` random vectors lies in `L^2(μ)`. -/
theorem memLp_nodeAvg {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {X : Fin m → Ω → E} (hX : ∀ i, MemLp (X i) 2 μ) :
    MemLp (fun ω ↦ nodeAvg (fun i ↦ X i ω)) 2 μ := by
  simp only [nodeAvg_def]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hX i).const_smul (m : ℝ)⁻¹

/-- Scalar multiple of a conditionally zero-mean random vector has conditional expectation zero. -/
theorem condExp_smul_zero {Ω E : Type*} {mℱ : MeasurableSpace Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : ℝ) {Y : Ω → E} (hY : μ[Y | mℱ] =ᵐ[μ] 0) :
    μ[fun ω ↦ c • Y ω | mℱ] =ᵐ[μ] 0 := by
  filter_upwards [condExp_smul c Y mℱ, hY] with ω hsm hz
  simp only [Pi.smul_apply, Pi.zero_apply] at hsm hz ⊢
  change μ[c • Y | mℱ] ω = 0
  rw [hsm, hz, smul_zero]

end GenericRegularity

section SequenceRegularity

variable {m n p : ℕ}
  {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
  {W : Matrix (Fin m) (Fin m) ℝ}
  {Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ : Type u}
  [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] [MeasurableSpace Ξ₃]
  [MeasurableSpace Sig₁] [MeasurableSpace Sig₂]
  {oracles : LoPAOracles m n p Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂}
  {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {sampleVar : ∀ idx : ℕ × Fin m × StochSlot, Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
  {σgθ σgθθ σgxθ σfθ σfx : ℝ}

/-- Node-averaged outer descent direction `\bar y^k` lies in `L^2(μ)`. -/
theorem nodeAvg_ySeq_memLp {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    MemLp (fun ω ↦ nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).y) 2 μ :=
  memLp_nodeAvg (lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k).2.2.2.2

/-- Node-averaged momentum hypergradient `\bar z^k` lies in `L^2(μ)`. -/
theorem nodeAvg_zSeq_memLp {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    MemLp (fun ω ↦ nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).z) 2 μ :=
  memLp_nodeAvg (lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k).2.2.2.1

/-- Optimal inner solution `θ_i^*(\bar x^k)` lies in `L^2(μ)` for every node `i` and step `k`. -/
theorem memLp_thetaStar_nodeAvg_xSeq {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) (i : Fin m) :
    MemLp (fun ω ↦
      thetaStar g i (nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x)) 2 μ :=
  memLp_comp_lipschitz (nodeAvg_xSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k)
    (by rw [lThetaStar_def]; positivity [hIn.1.2.2.2.2.le, hIn.1.1.le])
    (thetaStar_lipschitz hIn i)

/-- Optimal Hv vector `v_i^*(\bar x^k)` lies in `L^2(μ)` for every node `i` and step `k`. -/
theorem memLp_vStar_nodeAvg_xSeq {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) (i : Fin m) :
    MemLp (fun ω ↦ vStar (f := f) hIn i
      (nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x)) 2 μ :=
  memLp_comp_lipschitz (nodeAvg_xSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k)
    (by
      rw [lvStar_def, lv_def, lThetaStar_def]
      positivity [hOut.1.2.1.le, hOut.1.2.2.le, hIn.1.1.le, hIn.1.2.2.2.1.le, hIn.1.2.2.2.2.le])
    (vStar_lipschitz hOut hIn i)

/-- Exact local hypergradient `∇Φ_i(\bar x^k)` lies in `L^2(μ)` for every node `i` and step
`k`. -/
theorem memLp_localHypergrad_nodeAvg_xSeq {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) (i : Fin m) :
    MemLp (fun ω ↦ localHypergrad (f := f) hIn i
      (nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x)) 2 μ :=
  memLp_comp_lipschitz (nodeAvg_xSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k)
    (by
      rw [lPhi_def, lf_def, lv_def, lThetaStar_def]
      positivity [hOut.1.1.le, hOut.1.2.1.le, hOut.1.2.2.le, hIn.1.1.le, hIn.1.2.2.1.le,
        hIn.1.2.2.2.1.le, hIn.1.2.2.2.2.le])
    (localHypergrad_lipschitz hOut hIn i)

/-- Exact global hypergradient `∇Φ(\bar x^k)` lies in `L^2(μ)` for every step `k`. -/
theorem memLp_globalHypergrad_nodeAvg_xSeq {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    MemLp (fun ω ↦ globalHypergrad (f := f) hIn
      (nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x)) 2 μ :=
  memLp_nodeAvg fun i ↦
    memLp_localHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k i

/-- Conditional surrogate hypergradient `lopaExpS f g st^k i` lies in `L^2(μ)` for every node `i`
and step `k`. -/
theorem memLp_lopaExpS_seq {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) (i : Fin m) :
    MemLp (fun ω ↦
      lopaExpS f g (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω) i) 2 μ := by
  rcases lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k with ⟨hx, hθ, hv, _⟩
  have h1 : MemLp (fun ω ↦ outerGradX f i
      ((lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x i)
      ((lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).θ i)) 2 μ :=
    memLp_comp_joint_lipschitz (hx i) (hθ i) hOut.1.1.le (hOut.2.2.1 i)
  have h2 : MemLp (fun ω ↦ innerHessXTheta g i
      ((lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x i)
      ((lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).θ i)
      ((lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).v i)) 2 μ := by
    have hclm : Continuous (fun q :
        (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin p) ↦ q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    have hJ : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
        innerHessXTheta g i q.1 q.2) :=
      continuous_of_joint_lipschitz hIn.1.2.2.1.le (hIn.2.2.2.2.1 i)
    have haesm : AEStronglyMeasurable (fun ω ↦ innerHessXTheta g i
        ((lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x i)
        ((lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).θ i)
        ((lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).v i)) μ :=
      hclm.comp_aestronglyMeasurable
        ((hJ.comp_aestronglyMeasurable
          ((hx i).aestronglyMeasurable.prodMk (hθ i).aestronglyMeasurable)).prodMk
          (hv i).aestronglyMeasurable)
    refine ((hv i).norm.const_mul Cgxθ).mono haesm (ae_of_all _ fun ω ↦ ?_)
    set stω := lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω
    have hbd : ‖innerHessXTheta g i (stω.x i) (stω.θ i) (stω.v i)‖ ≤ Cgxθ * ‖stω.v i‖ :=
      (ContinuousLinearMap.le_opNorm
        (innerHessXTheta g i (stω.x i) (stω.θ i)) (stω.v i)).trans
        (mul_le_mul_of_nonneg_right (hIn.2.2.2.2.2.2 i (stω.x i) (stω.θ i)) (norm_nonneg _))
    simpa [Real.norm_of_nonneg (mul_nonneg hIn.1.2.2.2.2.le (norm_nonneg (stω.v i)))] using hbd
  convert h1.sub h2 using 1
  ext ω
  simp only [lopaExpS_def, Pi.sub_apply]

/-- Node-averaged conditional surrogate hypergradient `nodeAvg (lopaExpS f g st^k)` lies in
`L^2(μ)`. -/
theorem memLp_nodeAvg_lopaExpS_seq {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    MemLp (fun ω ↦
      nodeAvg (lopaExpS f g (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω))) 2 μ :=
  memLp_nodeAvg fun i ↦ memLp_lopaExpS_seq (W := W) hOut hIn hStoch useGT α β lam γ τ init k i

/-- Continuity of each exact local hypergradient `x ↦ ∇Φ_i(x)`. -/
theorem continuous_localHypergrad {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (i : Fin m) : Continuous (localHypergrad (f := f) hIn i) :=
  continuous_of_lipschitz
    (by
      rw [lPhi_def, lf_def, lv_def, lThetaStar_def]
      positivity [hOut.1.1.le, hOut.1.2.1.le, hOut.1.2.2.le, hIn.1.1.le, hIn.1.2.2.1.le,
        hIn.1.2.2.2.1.le, hIn.1.2.2.2.2.le])
    (localHypergrad_lipschitz hOut hIn i)

omit [IsProbabilityMeasure μ] in
/-- `ℱ^k`-strong measurability of the conditional surrogate hypergradient `lopaExpS f g st^k i`. -/
theorem stronglyMeasurable_lopaExpS_seq {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) (i : Fin m) :
    StronglyMeasurable[lopaFiltration sampleVar k] (fun ω ↦
      lopaExpS f g (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω) i) := by
  rcases lopaSeq_stronglyMeasurable (W := W) hStoch useGT α β lam γ τ init k with
    ⟨smx, smθ, smv, _⟩
  have h1 : StronglyMeasurable[lopaFiltration sampleVar k] (fun ω ↦ outerGradX f i
      ((lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x i)
      ((lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).θ i)) :=
    (continuous_of_joint_lipschitz hOut.1.1.le (hOut.2.2.1 i)).comp_stronglyMeasurable
      ((smx i).prodMk (smθ i))
  have hclm : Continuous (fun q :
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin p) ↦ q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hJ : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
      innerHessXTheta g i q.1 q.2) :=
    continuous_of_joint_lipschitz hIn.1.2.2.1.le (hIn.2.2.2.2.1 i)
  have h2 : StronglyMeasurable[lopaFiltration sampleVar k] (fun ω ↦ innerHessXTheta g i
      ((lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x i)
      ((lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).θ i)
      ((lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).v i)) :=
    hclm.comp_stronglyMeasurable
      ((hJ.comp_stronglyMeasurable ((smx i).prodMk (smθ i))).prodMk (smv i))
  convert h1.sub h2 using 1
  ext ω
  simp only [lopaExpS_def, Pi.sub_apply]

private lemma sum_integral_norm_v_sq_le {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    ∑ i : Fin m, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ ≤
      2 * (m : ℝ) * (boundM Cfθ μg) ^ 2 +
        2 * ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ := by
  intro st
  have hv := (lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k).2.2.1
  have hvStar := memLp_vStar_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hvDiff : Integrable (fun ω ↦
      ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hv hvStar
  have hpt : ∀ ω, ∑ i : Fin m, ‖(st ω).v i‖ ^ 2 ≤
      2 * (m : ℝ) * (boundM Cfθ μg) ^ 2 +
        2 * ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 := by
    intro ω
    have hnode : ∀ i : Fin m, ‖(st ω).v i‖ ^ 2 ≤
        2 * (boundM Cfθ μg) ^ 2 +
          2 * ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 := by
      intro i
      have hsplit : (st ω).v i =
          vStar (f := f) hIn i (nodeAvg (st ω).x) +
            ((st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)) := by abel
      have h2 := norm_add_sq_le_two (vStar (f := f) hIn i (nodeAvg (st ω).x))
        ((st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x))
      rw [← hsplit] at h2
      have hbd := pow_le_pow_left₀ (norm_nonneg _) (pr_boundness hOut hIn i (nodeAvg (st ω).x)) 2
      linarith
    calc ∑ i : Fin m, ‖(st ω).v i‖ ^ 2
        ≤ ∑ i : Fin m, (2 * (boundM Cfθ μg) ^ 2 +
            2 * ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hnode i
      _ = 2 * (m : ℝ) * (boundM Cfθ μg) ^ 2 +
            2 * ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
  rw [← integral_finsetSum Finset.univ fun i _ ↦ (hv i).integrable_norm_pow (by norm_num)]
  have hint_le := integral_mono (integrable_sum_norm_sq hv)
    ((integrable_const _).add (hvDiff.const_mul 2)) hpt
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_add (integrable_const _) (hvDiff.const_mul 2),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint_le
  exact hint_le

/-- Summed variance bound for the stochastic hypergradient surrogate `lopaDirS` in terms of `M`
and the Hv tracking error. -/
theorem lopaDirS_sum_variance_bound (hm : 0 < m) {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    ∫ ω, ∑ i : Fin m, ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
        lopaExpS f g (st ω) i‖ ^ 2 ∂μ ≤
      (m : ℝ) * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2) := by
  intro st
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hvar := (lopaDirS_condExp_and_variance (W := W) hOut hIn hStoch useGT α β lam γ τ init k)
    |>.2.2.2.1
  have hvbd := sum_integral_norm_v_sq_le (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hmul := mul_le_mul_of_nonneg_left hvbd (sq_nonneg σgxθ)
  have hid : (m : ℝ) * σfx ^ 2 + σgxθ ^ 2 * (2 * (m : ℝ) * (boundM Cfθ μg) ^ 2 +
      2 * ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) =
      (m : ℝ) * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2) := by
    field_simp [hm0]
  linarith

private lemma lopaDirS_avg_variance_bound (hm : 0 < m) {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    ∫ ω, ‖nodeAvg (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω)) -
        nodeAvg (lopaExpS f g (st ω))‖ ^ 2 ∂μ ≤
      (1 / (m : ℝ)) * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2) := by
  intro st
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hvar := (lopaDirS_condExp_and_variance (W := W) hOut hIn hStoch useGT α β lam γ τ init k)
    |>.2.2.2.2
  have hvbd := sum_integral_norm_v_sq_le (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hmul := mul_le_mul_of_nonneg_left hvbd (by positivity : 0 ≤ ((m : ℝ) ^ 2)⁻¹ * σgxθ ^ 2)
  have hid : (m : ℝ)⁻¹ * σfx ^ 2 + ((m : ℝ) ^ 2)⁻¹ * σgxθ ^ 2 *
      (2 * (m : ℝ) * (boundM Cfθ μg) ^ 2 +
        2 * ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) =
      (1 / (m : ℝ)) * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2) := by
    field_simp [hm0]
  linarith

end SequenceRegularity

/-! ### Pointwise hypergradient approximation error bound -/

section PointwiseHypergradError

/-- Pointwise per-node squared hypergradient approximation error bound in terms of consensus,
inner-level, and Hv-product errors. -/
theorem sum_norm_localHypergrad_sub_lopaExpS_sq_le {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (st : LoPAState m n p) :
    ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg st.x) - lopaExpS f g st i‖ ^ 2 ≤
      Lfgx Lfx Cfθ μg Lgxθ * ∑ i : Fin m, ‖st.x i - nodeAvg st.x‖ ^ 2 +
      Lfgx Lfx Cfθ μg Lgxθ * ∑ i : Fin m, ‖st.θ i - thetaStar g i (nodeAvg st.x)‖ ^ 2 +
      4 * Cgxθ ^ 2 * ∑ i : Fin m, ‖st.v i - vStar (f := f) hIn i (nodeAvg st.x)‖ ^ 2 := by
  let xBar := nodeAvg st.x
  have hnode : ∀ i : Fin m,
      ‖localHypergrad (f := f) hIn i xBar - lopaExpS f g st i‖ ^ 2 ≤
        Lfgx Lfx Cfθ μg Lgxθ * ‖st.x i - xBar‖ ^ 2 +
        Lfgx Lfx Cfθ μg Lgxθ * ‖st.θ i - thetaStar g i xBar‖ ^ 2 +
        4 * Cgxθ ^ 2 * ‖st.v i - vStar (f := f) hIn i xBar‖ ^ 2 := by
    intro i
    let θs := thetaStar g i xBar
    let vs := vStar (f := f) hIn i xBar
    let t₁ := outerGradX f i xBar θs - outerGradX f i (st.x i) (st.θ i)
    let t₂ := innerHessXTheta g i (st.x i) (st.θ i) (st.v i - vs)
    let t₃ := (innerHessXTheta g i (st.x i) (st.θ i) - innerHessXTheta g i xBar θs) vs
    have hsplit : localHypergrad (f := f) hIn i xBar - lopaExpS f g st i = t₁ + (t₂ + t₃) := by
      simp only [localHypergrad_def, surrogateHypergrad_def, lopaExpS_def, vStar_def,
        t₁, t₂, t₃, θs, vs, map_sub, sub_apply]
      abel
    have hsplit_le : ‖localHypergrad (f := f) hIn i xBar - lopaExpS f g st i‖ ^ 2 ≤
        2 * ‖t₁‖ ^ 2 + 4 * ‖t₂‖ ^ 2 + 4 * ‖t₃‖ ^ 2 := by
      rw [hsplit]
      linarith [norm_add_sq_le_two t₁ (t₂ + t₃), norm_add_sq_le_two t₂ t₃]
    have ht₁ : ‖t₁‖ ^ 2 ≤ Lfx ^ 2 * (‖st.x i - xBar‖ ^ 2 + ‖st.θ i - θs‖ ^ 2) := by
      have h := outerGradX_sub_sq_le hOut i (st.x i) (st.θ i) xBar θs
      simpa only [t₁, norm_sub_rev] using h
    have ht₂ : ‖t₂‖ ^ 2 ≤ Cgxθ ^ 2 * ‖st.v i - vs‖ ^ 2 := by
      have h1 : ‖t₂‖ ≤ Cgxθ * ‖st.v i - vs‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hIn.2.2.2.2.2.2 i (st.x i) (st.θ i)) (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [mul_pow] at hsq
    have ht₃ : ‖t₃‖ ^ 2 ≤
        (boundM Cfθ μg) ^ 2 * Lgxθ ^ 2 * (‖st.x i - xBar‖ ^ 2 + ‖st.θ i - θs‖ ^ 2) := by
      have h1 : ‖t₃‖ ≤ ‖innerHessXTheta g i (st.x i) (st.θ i) - innerHessXTheta g i xBar θs‖ *
          boundM Cfθ μg :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (pr_boundness hOut hIn i xBar) (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow] at hsq
      have hlip := innerHessXTheta_sub_sq_le hIn i (st.x i) (st.θ i) xBar θs
      have hmul := mul_le_mul_of_nonneg_right hlip (sq_nonneg (boundM Cfθ μg))
      linarith [hsq.trans hmul]
    rw [lfgx_def]
    linarith
  calc ∑ i : Fin m, ‖localHypergrad (f := f) hIn i xBar - lopaExpS f g st i‖ ^ 2
      ≤ ∑ i : Fin m, (Lfgx Lfx Cfθ μg Lgxθ * ‖st.x i - xBar‖ ^ 2 +
          Lfgx Lfx Cfθ μg Lgxθ * ‖st.θ i - thetaStar g i xBar‖ ^ 2 +
          4 * Cgxθ ^ 2 * ‖st.v i - vStar (f := f) hIn i xBar‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hnode i
    _ = Lfgx Lfx Cfθ μg Lgxθ * ∑ i : Fin m, ‖st.x i - xBar‖ ^ 2 +
        Lfgx Lfx Cfθ μg Lgxθ * ∑ i : Fin m, ‖st.θ i - thetaStar g i xBar‖ ^ 2 +
        4 * Cgxθ ^ 2 * ∑ i : Fin m, ‖st.v i - vStar (f := f) hIn i xBar‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

end PointwiseHypergradError

/-! ### Descent, hypergradient approximation, and variance recursions (`Lemmas 2, 3, 9`) -/

section DescentAndVariance

variable {m n p : ℕ}
  {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
  {W : Matrix (Fin m) (Fin m) ℝ}
  {Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ : Type u}
  [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] [MeasurableSpace Ξ₃]
  [MeasurableSpace Sig₁] [MeasurableSpace Sig₂]
  {oracles : LoPAOracles m n p Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂}
  {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {sampleVar : ∀ idx : ℕ × Fin m × StochSlot, Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
  {σgθ σgθθ σgxθ σfθ σfx : ℝ}

/-- Descent lemma (`Lemma 2`, `EQ-descentlemma`): one-step decrease of the expected global
objective `E[Φ(\bar x^{k+1})]` controlled by the average variance error
`E[‖∇Φ(\bar x^k) - \bar z^k‖^2]`. -/
theorem le_descent (hm : 0 < m) {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p)
    (hyz : nodeAvg init.y = nodeAvg init.z) (k : ℕ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    let stNext := lopaSeq W oracles useGT α β lam γ τ sampleVar init (k + 1)
    ∫ ω, globalObjective f g (nodeAvg (stNext ω).x) ∂μ ≤
      ∫ ω, globalObjective f g (nodeAvg (st ω).x) ∂μ -
      (τ * α / 2) * ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 ∂μ -
      (τ * α / 2) * (1 - τ * α * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) *
        ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ +
      (τ * α / 2) *
        ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (st ω).z‖ ^ 2 ∂μ := by
  intro st stNext
  have hpt : ∀ ω, globalObjective f g (nodeAvg (stNext ω).x) ≤
      globalObjective f g (nodeAvg (st ω).x) -
      (τ * α / 2) * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 -
      (τ * α / 2) * (1 - τ * α * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) *
        ‖nodeAvg (st ω).y‖ ^ 2 +
      (τ * α / 2) * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (st ω).z‖ ^ 2 := by
    intro ω
    have hxNext : nodeAvg (stNext ω).x = nodeAvg (st ω).x - (τ * α) • nodeAvg (st ω).y :=
      nodeAvg_x_lopaStep hNet.2.2.1 oracles useGT α β lam γ τ (fun idx ↦ sampleVar idx ω) k (st ω)
    have hyz_k : nodeAvg (st ω).y = nodeAvg (st ω).z :=
      nodeAvg_y_eq_nodeAvg_z hNet.2.2.1 oracles useGT α β lam γ τ sampleVar init hyz k ω
    have hdesc := globalObjective_descent hm hOut hIn (nodeAvg (st ω).x) (nodeAvg (stNext ω).x)
    have hsub : nodeAvg (stNext ω).x - nodeAvg (st ω).x = -(τ * α) • nodeAvg (st ω).y := by
      rw [hxNext, sub_sub_cancel_left, neg_smul]
    have hnorm : ‖-(τ * α) • nodeAvg (st ω).y‖ ^ 2 = (τ * α) ^ 2 * ‖nodeAvg (st ω).y‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hin := norm_sub_sq_real (globalHypergrad (f := f) hIn (nodeAvg (st ω).x))
      (nodeAvg (st ω).y)
    rw [hsub, real_inner_smul_right, hnorm] at hdesc
    have hcross : (-(τ * α)) * ⟪globalHypergrad (f := f) hIn (nodeAvg (st ω).x),
        nodeAvg (st ω).y⟫_ℝ =
        -(τ * α / 2) * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 -
        (τ * α / 2) * ‖nodeAvg (st ω).y‖ ^ 2 +
        (τ * α / 2) * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) -
          nodeAvg (st ω).y‖ ^ 2 := by
      have hmul := congrArg (fun t ↦ (τ * α / 2) * t) hin
      linarith
    rw [hcross] at hdesc
    rw [← hyz_k]
    linarith
  have hi_next := integrable_globalObjective_nodeAvg_xSeq (W := W) hm hOut hIn hStoch useGT
    α β lam γ τ init (k + 1)
  have hi_curr := integrable_globalObjective_nodeAvg_xSeq (W := W) hm hOut hIn hStoch useGT
    α β lam γ τ init k
  have hg := memLp_globalHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hy := nodeAvg_ySeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hz := nodeAvg_zSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hi_g : Integrable (fun ω ↦ ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2) μ :=
    hg.integrable_norm_pow (by norm_num)
  have hi_y : Integrable (fun ω ↦ ‖nodeAvg (st ω).y‖ ^ 2) μ :=
    hy.integrable_norm_pow (by norm_num)
  have hi_gz : Integrable (fun ω ↦
      ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (st ω).z‖ ^ 2) μ :=
    integrable_norm_sub_sq hg hz
  have h1 : Integrable (fun ω ↦
      globalObjective f g (nodeAvg (st ω).x) -
      (τ * α / 2) * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2) μ :=
    hi_curr.sub (hi_g.const_mul _)
  have h2 : Integrable (fun ω ↦
      globalObjective f g (nodeAvg (st ω).x) -
      (τ * α / 2) * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 -
      (τ * α / 2) * (1 - τ * α * LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) *
        ‖nodeAvg (st ω).y‖ ^ 2) μ :=
    h1.sub (hi_y.const_mul _)
  have hle := integral_mono hi_next (h2.add (hi_gz.const_mul _)) hpt
  dsimp only [Pi.add_apply] at hle
  rw [integral_add h2 (hi_gz.const_mul _), integral_sub h1 (hi_y.const_mul _),
    integral_sub hi_curr (hi_g.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hle
  exact hle

/-- Per-node hypergradient approximation error bound (`Lemma 9`, `EQ-hypergradient-error-2`). -/
theorem le_local_hypergradient_error {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ ≤
      Lfgx Lfx Cfθ μg Lgxθ * ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ +
      Lfgx Lfx Cfθ μg Lgxθ *
        ∫ ω, ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
      4 * Cgxθ ^ 2 *
        ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ := by
  intro st
  rcases lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k with ⟨hx, hθ, hv, _⟩
  have hxBar := nodeAvg_xSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hloc := memLp_localHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hsExp := memLp_lopaExpS_seq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hθs := memLp_thetaStar_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hvs := memLp_vStar_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hi_lhs : Integrable (fun ω ↦ ∑ i : Fin m,
      ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hloc hsExp
  have hi_x : Integrable (fun ω ↦ ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hx (fun _ ↦ hxBar)
  have hi_θ : Integrable (fun ω ↦
      ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hθ hθs
  have hi_v : Integrable (fun ω ↦
      ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hv hvs
  have h1 : Integrable (fun ω ↦
      Lfgx Lfx Cfθ μg Lgxθ * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 +
      Lfgx Lfx Cfθ μg Lgxθ *
        ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2) μ :=
    (hi_x.const_mul _).add (hi_θ.const_mul _)
  have hle := integral_mono hi_lhs (h1.add (hi_v.const_mul _))
    fun ω ↦ sum_norm_localHypergrad_sub_lopaExpS_sq_le hOut hIn (st ω)
  dsimp only [Pi.add_apply] at hle
  rw [integral_add h1 (hi_v.const_mul _), integral_add (hi_x.const_mul _) (hi_θ.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hle
  exact hle

/-- Global averaged hypergradient approximation error bound (`Lemma 3`,
`EQ-hypergradient-error`). -/
theorem le_hypergradient_error (hm : 0 < m) {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) -
        nodeAvg (lopaExpS f g (st ω))‖ ^ 2 ∂μ ≤
      (Lfgx Lfx Cfθ μg Lgxθ / m) * ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ +
      (Lfgx Lfx Cfθ μg Lgxθ / m) *
        ∫ ω, ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
      (4 * Cgxθ ^ 2 / m) *
        ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ := by
  intro st
  have hloc := memLp_localHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hsExp := memLp_lopaExpS_seq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hg := memLp_globalHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hsAvg := memLp_nodeAvg_lopaExpS_seq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hi_avg : Integrable (fun ω ↦
      ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (lopaExpS f g (st ω))‖ ^ 2) μ :=
    integrable_norm_sub_sq hg hsAvg
  have hi_sum : Integrable (fun ω ↦ ∑ i : Fin m,
      ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hloc hsExp
  have hjensen : ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) -
        nodeAvg (lopaExpS f g (st ω))‖ ^ 2 ∂μ ≤
      (m : ℝ)⁻¹ * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hi_avg (hi_sum.const_mul _) fun ω ↦ ?_
    have hdiff : globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (lopaExpS f g (st ω)) =
        nodeAvg (fun i ↦ localHypergrad (f := f) hIn i (nodeAvg (st ω).x) -
          lopaExpS f g (st ω) i) := by
      rw [globalHypergrad_def, ← nodeAvg_sub]
    rw [hdiff]
    exact norm_nodeAvg_sq_le hm _
  have hloc_le := le_local_hypergradient_error (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hmul := mul_le_mul_of_nonneg_left hloc_le (inv_nonneg.2 (Nat.cast_nonneg m))
  have hstep := hjensen.trans hmul
  calc ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) -
          nodeAvg (lopaExpS f g (st ω))‖ ^ 2 ∂μ
      ≤ (m : ℝ)⁻¹ * (Lfgx Lfx Cfθ μg Lgxθ *
            ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ +
          Lfgx Lfx Cfθ μg Lgxθ *
            ∫ ω, ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
          4 * Cgxθ ^ 2 *
            ∫ ω, ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) :=
        hstep
    _ = _ := by ring

/-- Average variance error recursion (`Lemma 3`, `LE-stochastic-error`). -/
theorem le_avg_variance_error (hm : 0 < m) {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (init : LoPAState m n p) (k : ℕ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    let stNext := lopaSeq W oracles useGT α β lam γ τ sampleVar init (k + 1)
    ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (stNext ω).x) - nodeAvg (stNext ω).z‖ ^ 2 ∂μ ≤
      (1 - γ) * ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (st ω).z‖ ^ 2 ∂μ +
      2 * γ * ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) -
        nodeAvg (lopaExpS f g (st ω))‖ ^ 2 ∂μ +
      (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 *
        ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ +
      (γ ^ 2 / (m : ℝ)) * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2) := by
  intro st stNext
  let ℱ := lopaFiltration sampleVar
  let X : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    (1 - γ) • (globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (st ω).z) +
      γ • (globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (lopaExpS f g (st ω))) +
      (globalHypergrad (f := f) hIn (nodeAvg (stNext ω).x) -
        globalHypergrad (f := f) hIn (nodeAvg (st ω).x))
  let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    (-γ) • (nodeAvg (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω)) -
      nodeAvg (lopaExpS f g (st ω)))
  have hsplit : ∀ ω,
      globalHypergrad (f := f) hIn (nodeAvg (stNext ω).x) - nodeAvg (stNext ω).z =
        X ω + Y ω := by
    intro ω
    have hzNext_fn : (stNext ω).z = fun i ↦
        lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i +
          (1 - γ) • ((st ω).z i - lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i) :=
      funext fun i ↦
        lopaStep_z W oracles useGT α β lam γ τ (fun idx ↦ sampleVar idx ω) k (st ω) i
    have hzNext : nodeAvg (stNext ω).z =
        nodeAvg (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω)) +
          (1 - γ) • (nodeAvg (st ω).z -
            nodeAvg (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω))) := by
      rw [hzNext_fn, nodeAvg_add, nodeAvg_smul, nodeAvg_sub]
    rw [hzNext]
    simp only [X, Y, smul_sub, sub_smul, one_smul, neg_smul]
    abel
  rcases lopaSeq_stronglyMeasurable (W := W) hStoch useGT α β lam γ τ init k with
    ⟨smx, _, _, smz, smy⟩
  have hsm_xBar : StronglyMeasurable[ℱ k] (fun ω ↦ nodeAvg (st ω).x) :=
    stronglyMeasurable_nodeAvg smx
  have hsm_yBar : StronglyMeasurable[ℱ k] (fun ω ↦ nodeAvg (st ω).y) :=
    stronglyMeasurable_nodeAvg smy
  have hsm_zBar : StronglyMeasurable[ℱ k] (fun ω ↦ nodeAvg (st ω).z) :=
    stronglyMeasurable_nodeAvg smz
  have hxNext_eq : ∀ ω, nodeAvg (stNext ω).x = nodeAvg (st ω).x - (τ * α) • nodeAvg (st ω).y :=
    fun ω ↦ nodeAvg_x_lopaStep hNet.2.2.1 oracles useGT α β lam γ τ
      (fun idx ↦ sampleVar idx ω) k (st ω)
  have hsm_xNextBar : StronglyMeasurable[ℱ k] (fun ω ↦ nodeAvg (stNext ω).x) := by
    have heq : (fun ω ↦ nodeAvg (stNext ω).x) =
        fun ω ↦ nodeAvg (st ω).x - (τ * α) • nodeAvg (st ω).y := funext hxNext_eq
    rw [heq]
    exact hsm_xBar.sub (hsm_yBar.const_smul (τ * α))
  have hcont_g : Continuous (globalHypergrad (f := f) hIn) :=
    continuous_of_lipschitz
      (by
        rw [lPhi_def, lf_def, lv_def, lThetaStar_def]
        positivity [hOut.1.1.le, hOut.1.2.1.le, hOut.1.2.2.le, hIn.1.1.le, hIn.1.2.2.1.le,
          hIn.1.2.2.2.1.le, hIn.1.2.2.2.2.le])
      (globalHypergrad_lipschitz hm hOut hIn)
  have hsm_g : StronglyMeasurable[ℱ k] (fun ω ↦ globalHypergrad (f := f) hIn (nodeAvg (st ω).x)) :=
    hcont_g.comp_stronglyMeasurable hsm_xBar
  have hsm_gNext : StronglyMeasurable[ℱ k]
      (fun ω ↦ globalHypergrad (f := f) hIn (nodeAvg (stNext ω).x)) :=
    hcont_g.comp_stronglyMeasurable hsm_xNextBar
  have hsm_sExpAvg : StronglyMeasurable[ℱ k] (fun ω ↦ nodeAvg (lopaExpS f g (st ω))) :=
    stronglyMeasurable_nodeAvg fun i ↦
      stronglyMeasurable_lopaExpS_seq (W := W) hOut hIn hStoch useGT α β lam γ τ init k i
  have hX_meas : StronglyMeasurable[ℱ k] X :=
    (((hsm_g.sub hsm_zBar).const_smul (1 - γ)).add
      ((hsm_g.sub hsm_sExpAvg).const_smul γ)).add (hsm_gNext.sub hsm_g)
  have hg := memLp_globalHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hgNext := memLp_globalHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ
    init (k + 1)
  have hy := nodeAvg_ySeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hz := nodeAvg_zSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hsExp := memLp_nodeAvg_lopaExpS_seq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hX_L2 : MemLp X 2 μ :=
    (((hg.sub hz).const_smul (1 - γ)).add ((hg.sub hsExp).const_smul γ)).add (hgNext.sub hg)
  have hS := lopaDirS_condExp_and_variance (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hY_L2 : MemLp Y 2 μ := by
    have havg : MemLp (fun ω ↦
        nodeAvg (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω)) -
          nodeAvg (lopaExpS f g (st ω))) 2 μ := by
      have heq : (fun ω ↦ nodeAvg (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω)) -
            nodeAvg (lopaExpS f g (st ω))) =
          fun ω ↦ nodeAvg (fun i ↦
            lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - lopaExpS f g (st ω) i) := by
        ext ω; rw [← nodeAvg_sub]
      rw [heq]
      exact memLp_nodeAvg hS.1
    exact havg.const_smul (-γ)
  have hY_zero : μ[Y | ℱ k] =ᵐ[μ] 0 := by
    dsimp only [Y]
    exact condExp_smul_zero (-γ) hS.2.2.1
  have hpyth := integral_norm_add_sq_of_condExp_zero hX_meas hX_L2 hY_L2 hY_zero
  have hlhs_eq : ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (stNext ω).x) -
        nodeAvg (stNext ω).z‖ ^ 2 ∂μ =
      ∫ ω, ‖X ω‖ ^ 2 ∂μ + ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
    rw [← hpyth]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [hsplit ω])
  have hX_le : ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤
      (1 - γ) * ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (st ω).z‖ ^ 2 ∂μ +
      2 * γ * ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) -
        nodeAvg (lopaExpS f g (st ω))‖ ^ 2 ∂μ +
      (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 *
        ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ := by
    have hi_1 : Integrable (fun ω ↦
        ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (st ω).z‖ ^ 2) μ :=
      integrable_norm_sub_sq hg hz
    have hi_2 : Integrable (fun ω ↦
        ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) -
          nodeAvg (lopaExpS f g (st ω))‖ ^ 2) μ :=
      integrable_norm_sub_sq hg hsExp
    have hi_3 : Integrable (fun ω ↦ ‖nodeAvg (st ω).y‖ ^ 2) μ :=
      hy.integrable_norm_pow (by norm_num)
    have hpt : ∀ ω, ‖X ω‖ ^ 2 ≤
        (1 - γ) * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (st ω).z‖ ^ 2 +
        2 * γ * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) -
          nodeAvg (lopaExpS f g (st ω))‖ ^ 2 +
        (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 *
          ‖nodeAvg (st ω).y‖ ^ 2 := by
      intro ω
      have hcomb := norm_momentum_comb_sq_le hγ0 hγ1
        (globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (st ω).z)
        (globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (lopaExpS f g (st ω)))
        (globalHypergrad (f := f) hIn (nodeAvg (stNext ω).x) -
          globalHypergrad (f := f) hIn (nodeAvg (st ω).x))
      have hlip := globalHypergrad_lipschitz hm hOut hIn (nodeAvg (stNext ω).x) (nodeAvg (st ω).x)
      have hdx : ‖nodeAvg (stNext ω).x - nodeAvg (st ω).x‖ = |τ * α| * ‖nodeAvg (st ω).y‖ := by
        rw [hxNext_eq ω, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
      have hlip_sq : ‖globalHypergrad (f := f) hIn (nodeAvg (stNext ω).x) -
            globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 ≤
          (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 * τ ^ 2 * α ^ 2 * ‖nodeAvg (st ω).y‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        rw [hdx, mul_pow, mul_pow, sq_abs] at hsq
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hlip_sq (by positivity : 0 ≤ 2 / γ)
      have hcoeff : (2 / γ) * ((LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 * τ ^ 2 * α ^ 2 *
            ‖nodeAvg (st ω).y‖ ^ 2) =
          (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 *
            ‖nodeAvg (st ω).y‖ ^ 2 := by ring
      linarith
    have h12 : Integrable (fun ω ↦
        (1 - γ) * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (st ω).z‖ ^ 2 +
        2 * γ * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) -
          nodeAvg (lopaExpS f g (st ω))‖ ^ 2) μ :=
      (hi_1.const_mul _).add (hi_2.const_mul _)
    have hle := integral_mono (hX_L2.integrable_norm_pow (by norm_num))
      (h12.add (hi_3.const_mul _)) hpt
    dsimp only [Pi.add_apply] at hle
    rw [integral_add h12 (hi_3.const_mul _), integral_add (hi_1.const_mul _) (hi_2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hle
    exact hle
  have hY_le : ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤
      (γ ^ 2 / (m : ℝ)) * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2) := by
    have hY_eq : ∫ ω, ‖Y ω‖ ^ 2 ∂μ = γ ^ 2 * ∫ ω,
        ‖nodeAvg (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω)) -
          nodeAvg (lopaExpS f g (st ω))‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [Y, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    rw [hY_eq]
    have hbd := mul_le_mul_of_nonneg_left
      (lopaDirS_avg_variance_bound (W := W) hm hOut hIn hStoch useGT α β lam γ τ init k)
      (sq_nonneg γ)
    simpa only [← mul_assoc, mul_one_div] using hbd
  linarith

/-- Per-node variance error recursion (`Lemma 9`, `EQ-stochastic-error-2`). -/
theorem le_variance_error (hm : 0 < m) {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (init : LoPAState m n p) (k : ℕ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    let stNext := lopaSeq W oracles useGT α β lam γ τ sampleVar init (k + 1)
    ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (stNext ω).x) - (stNext ω).z i‖ ^ 2 ∂μ ≤
      (1 - γ) * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
      2 * γ * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
      (m : ℝ) * (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 *
        ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ +
      (m : ℝ) * γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2) := by
  intro st stNext
  let ℱ := lopaFiltration sampleVar
  rcases lopaSeq_stronglyMeasurable (W := W) hStoch useGT α β lam γ τ init k with
    ⟨smx, _, _, smz, smy⟩
  have hsm_xBar : StronglyMeasurable[ℱ k] (fun ω ↦ nodeAvg (st ω).x) :=
    stronglyMeasurable_nodeAvg smx
  have hsm_yBar : StronglyMeasurable[ℱ k] (fun ω ↦ nodeAvg (st ω).y) :=
    stronglyMeasurable_nodeAvg smy
  have hxNext_eq : ∀ ω, nodeAvg (stNext ω).x = nodeAvg (st ω).x - (τ * α) • nodeAvg (st ω).y :=
    fun ω ↦ nodeAvg_x_lopaStep hNet.2.2.1 oracles useGT α β lam γ τ
      (fun idx ↦ sampleVar idx ω) k (st ω)
  have hsm_xNextBar : StronglyMeasurable[ℱ k] (fun ω ↦ nodeAvg (stNext ω).x) := by
    have heq : (fun ω ↦ nodeAvg (stNext ω).x) =
        fun ω ↦ nodeAvg (st ω).x - (τ * α) • nodeAvg (st ω).y := funext hxNext_eq
    rw [heq]
    exact hsm_xBar.sub (hsm_yBar.const_smul (τ * α))
  have hz := (lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k).2.2.2.1
  have hzNext := (lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init (k + 1)).2.2.2.1
  have hy := nodeAvg_ySeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hloc := memLp_localHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hlocNext := memLp_localHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ
    init (k + 1)
  have hsExp := memLp_lopaExpS_seq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hS := lopaDirS_condExp_and_variance (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hnode : ∀ i : Fin m,
      ∫ ω, ‖localHypergrad (f := f) hIn i (nodeAvg (stNext ω).x) - (stNext ω).z i‖ ^ 2 ∂μ ≤
        (1 - γ) * ∫ ω, ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
        2 * γ * ∫ ω, ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) -
          lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
        (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 *
          ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ +
        γ ^ 2 * ∫ ω, ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
          lopaExpS f g (st ω) i‖ ^ 2 ∂μ := by
    intro i
    let Xi : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      (1 - γ) • (localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i) +
        γ • (localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i) +
        (localHypergrad (f := f) hIn i (nodeAvg (stNext ω).x) -
          localHypergrad (f := f) hIn i (nodeAvg (st ω).x))
    let Yi : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      (-γ) • (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - lopaExpS f g (st ω) i)
    have hsplit : ∀ ω,
        localHypergrad (f := f) hIn i (nodeAvg (stNext ω).x) - (stNext ω).z i = Xi ω + Yi ω := by
      intro ω
      simp only [stNext, lopaSeq_succ, lopaStep_z, Xi, Yi, smul_sub, sub_smul, one_smul, neg_smul]
      abel
    have hsm_gi := (continuous_localHypergrad hOut hIn i).comp_stronglyMeasurable hsm_xBar
    have hsm_giNext := (continuous_localHypergrad hOut hIn i).comp_stronglyMeasurable hsm_xNextBar
    have hsm_si := stronglyMeasurable_lopaExpS_seq (W := W) hOut hIn hStoch useGT
      α β lam γ τ init k i
    have hXi_meas : StronglyMeasurable[ℱ k] Xi :=
      (((hsm_gi.sub (smz i)).const_smul (1 - γ)).add
        ((hsm_gi.sub hsm_si).const_smul γ)).add (hsm_giNext.sub hsm_gi)
    have hXi_L2 : MemLp Xi 2 μ :=
      ((((hloc i).sub (hz i)).const_smul (1 - γ)).add
        (((hloc i).sub (hsExp i)).const_smul γ)).add ((hlocNext i).sub (hloc i))
    have hYi_L2 : MemLp Yi 2 μ := (hS.1 i).const_smul (-γ)
    have hYi_zero : μ[Yi | ℱ k] =ᵐ[μ] 0 := by
      dsimp only [Yi]
      exact condExp_smul_zero (-γ) (hS.2.1 i)
    have hpyth := integral_norm_add_sq_of_condExp_zero hXi_meas hXi_L2 hYi_L2 hYi_zero
    have hlhs_eq : ∫ ω, ‖localHypergrad (f := f) hIn i (nodeAvg (stNext ω).x) -
          (stNext ω).z i‖ ^ 2 ∂μ =
        ∫ ω, ‖Xi ω‖ ^ 2 ∂μ + ∫ ω, ‖Yi ω‖ ^ 2 ∂μ := by
      rw [← hpyth]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [hsplit ω])
    have hYi_eq : ∫ ω, ‖Yi ω‖ ^ 2 ∂μ = γ ^ 2 * ∫ ω,
        ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - lopaExpS f g (st ω) i‖ ^ 2 ∂μ :=
      by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [Yi, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    have hi_1 : Integrable (fun ω ↦
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2) μ :=
      integrable_norm_sub_sq (hloc i) (hz i)
    have hi_2 : Integrable (fun ω ↦
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2) μ :=
      integrable_norm_sub_sq (hloc i) (hsExp i)
    have hi_3 : Integrable (fun ω ↦ ‖nodeAvg (st ω).y‖ ^ 2) μ :=
      hy.integrable_norm_pow (by norm_num)
    have hXi_le : ∫ ω, ‖Xi ω‖ ^ 2 ∂μ ≤
        (1 - γ) * ∫ ω, ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
        2 * γ * ∫ ω, ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) -
          lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
        (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 *
          ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ := by
      have hpt : ∀ ω, ‖Xi ω‖ ^ 2 ≤
          (1 - γ) * ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 +
          2 * γ * ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 +
          (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 *
            ‖nodeAvg (st ω).y‖ ^ 2 := by
        intro ω
        have hcomb := norm_momentum_comb_sq_le hγ0 hγ1
          (localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i)
          (localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i)
          (localHypergrad (f := f) hIn i (nodeAvg (stNext ω).x) -
            localHypergrad (f := f) hIn i (nodeAvg (st ω).x))
        have hlip := localHypergrad_lipschitz hOut hIn i (nodeAvg (stNext ω).x) (nodeAvg (st ω).x)
        have hdx : ‖nodeAvg (stNext ω).x - nodeAvg (st ω).x‖ = |τ * α| * ‖nodeAvg (st ω).y‖ := by
          rw [hxNext_eq ω, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
        have hlip_sq : ‖localHypergrad (f := f) hIn i (nodeAvg (stNext ω).x) -
              localHypergrad (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ≤
            (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 * τ ^ 2 * α ^ 2 * ‖nodeAvg (st ω).y‖ ^ 2 := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
          rw [hdx, mul_pow, mul_pow, sq_abs] at hsq
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hlip_sq (by positivity : 0 ≤ 2 / γ)
        have hcoeff : (2 / γ) * ((LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 * τ ^ 2 * α ^ 2 *
              ‖nodeAvg (st ω).y‖ ^ 2) =
            (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 *
              ‖nodeAvg (st ω).y‖ ^ 2 := by ring
        linarith
      have h12 : Integrable (fun ω ↦
          (1 - γ) * ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 +
          2 * γ * ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) -
            lopaExpS f g (st ω) i‖ ^ 2) μ :=
        (hi_1.const_mul _).add (hi_2.const_mul _)
      have hle := integral_mono (hXi_L2.integrable_norm_pow (by norm_num))
        (h12.add (hi_3.const_mul _)) hpt
      dsimp only [Pi.add_apply] at hle
      rw [integral_add h12 (hi_3.const_mul _), integral_add (hi_1.const_mul _) (hi_2.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul] at hle
      exact hle
    linarith
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_norm_sub_sq (hlocNext i) (hzNext i)]
  have hsum_le : ∑ i : Fin m, ∫ ω,
        ‖localHypergrad (f := f) hIn i (nodeAvg (stNext ω).x) - (stNext ω).z i‖ ^ 2 ∂μ ≤
      (1 - γ) * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
      2 * γ * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
      (m : ℝ) * (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 *
        ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ +
      γ ^ 2 * ∫ ω, ∑ i : Fin m,
        ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
          lopaExpS f g (st ω) i‖ ^ 2 ∂μ := by
    calc ∑ i : Fin m, ∫ ω,
            ‖localHypergrad (f := f) hIn i (nodeAvg (stNext ω).x) - (stNext ω).z i‖ ^ 2 ∂μ
        ≤ ∑ i : Fin m,
            ((1 - γ) * ∫ ω,
              ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
            2 * γ * ∫ ω,
              ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
            (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 *
              ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ +
            γ ^ 2 * ∫ ω,
              ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
                lopaExpS f g (st ω) i‖ ^ 2 ∂μ) :=
          Finset.sum_le_sum fun i _ ↦ hnode i
      _ = (1 - γ) * ∑ i : Fin m, ∫ ω,
            ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
          2 * γ * ∑ i : Fin m, ∫ ω,
            ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
          (m : ℝ) * (2 * (LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg) ^ 2 / γ) * τ ^ 2 * α ^ 2 *
            ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂μ +
          γ ^ 2 * ∑ i : Fin m, ∫ ω,
            ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
              lopaExpS f g (st ω) i‖ ^ 2 ∂μ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ = _ := by
          rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_norm_sub_sq (hloc i) (hz i),
            ← integral_finsetSum Finset.univ fun i _ ↦ integrable_norm_sub_sq (hloc i) (hsExp i),
            ← integral_finsetSum Finset.univ fun i _ ↦
                (hS.1 i).integrable_norm_pow (by norm_num)]
  have hvar := mul_le_mul_of_nonneg_left
    (lopaDirS_sum_variance_bound (W := W) hm hOut hIn hStoch useGT α β lam γ τ init k)
    (sq_nonneg γ)
  have hcomm : γ ^ 2 * ((m : ℝ) * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
      (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
        ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2)) =
      (m : ℝ) * γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
      (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
        ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2) := by ring
  linarith

end DescentAndVariance

end Papers.arxiv_2312_14690
