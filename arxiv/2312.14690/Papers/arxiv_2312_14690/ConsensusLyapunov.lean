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

public import Papers.arxiv_2312_14690.DescentVariance

/-!
# Consensus, Gradient-Error Recursions, and Unified Lyapunov Functional for `LoPA`

This module establishes the outer-variable consensus error recursion (`Lemma 6`), the gradient
error bounds for `LoPA-LG` (`Lemma 7`) and `LoPA-GT` (`Lemma 8`), and the unified Lyapunov
functional `lopaLyapunov` (`V^k`, `EQ-V`) together with its integrability, linearity expansion,
and lower-bound properties.

## Main declarations

* `le_consensus_error`: outer-variable consensus error recursion (`Lemma 6`).
* `le_gradient_error_lg`: gradient error bound for `LoPA-LG` (`Lemma 7`).
* `le_gradient_error_gt`: gradient tracking error recursion for `LoPA-GT` (`Lemma 8`).
* `lopaLyapunov`, `lopaLyapunov_def`, `lopaLyapunov_ge_of_bddBelow`, `integrable_lopaLyapunov`,
  `integral_lopaLyapunov_eq`, `integral_lopaLyapunov_ge_of_bddBelow`: unified Lyapunov functional
  `V^k` and expectation expansion.
-/

public section

open Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_14690

universe u

/-! ### Elementary norm and integrability helpers -/

section Helpers

private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_add3_sq_le_three {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h1 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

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

private lemma sum_norm_add_sq_le_of_contraction {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    {ρ A : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hA : 0 ≤ A)
    {u v : Fin m → E} (hu : ∑ i : Fin m, ‖u i‖ ^ 2 ≤ ρ * A) :
    ∑ i : Fin m, ‖u i + v i‖ ^ 2 ≤
      ((1 + ρ) / 2) * A + (2 / (1 - ρ)) * ∑ i : Fin m, ‖v i‖ ^ 2 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · rw [zero_mul] at hu
    have hu0 : ∀ i : Fin m, u i = 0 := by
      intro i
      have hle : ‖u i‖ ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (Finset.mem_univ i)).trans hu
      have hsq0 : ‖u i‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    have heq : ∑ i : Fin m, ‖u i + v i‖ ^ 2 = ∑ i : Fin m, ‖v i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hu0 i, zero_add]
    have hv_nn : 0 ≤ ∑ i : Fin m, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [heq]
    norm_num
    linarith
  · let η : ℝ := (1 - ρ) / (2 * ρ)
    have hη_pos : 0 < η := div_pos h1ρ (by positivity)
    have hpt : ∀ i : Fin m, ‖u i + v i‖ ^ 2 ≤ (1 + η) * ‖u i‖ ^ 2 + (1 + η⁻¹) * ‖v i‖ ^ 2 := by
      intro i
      have h1 : ‖u i + v i‖ ^ 2 ≤ (‖u i‖ + ‖v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      have h2 : 0 ≤ η⁻¹ * (η * ‖u i‖ - ‖v i‖) ^ 2 :=
        mul_nonneg (inv_nonneg.2 hη_pos.le) (sq_nonneg _)
      have h3 : η⁻¹ * (η * ‖u i‖ - ‖v i‖) ^ 2 =
          η * ‖u i‖ ^ 2 - 2 * ‖u i‖ * ‖v i‖ + η⁻¹ * ‖v i‖ ^ 2 := by
        field_simp [hη_pos.ne']
        ring
      nlinarith
    have hsum : ∑ i : Fin m, ‖u i + v i‖ ^ 2 ≤
        (1 + η) * (∑ i : Fin m, ‖u i‖ ^ 2) + (1 + η⁻¹) * (∑ i : Fin m, ‖v i‖ ^ 2) := by
      calc ∑ i : Fin m, ‖u i + v i‖ ^ 2
          ≤ ∑ i : Fin m, ((1 + η) * ‖u i‖ ^ 2 + (1 + η⁻¹) * ‖v i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
        _ = (1 + η) * (∑ i : Fin m, ‖u i‖ ^ 2) + (1 + η⁻¹) * (∑ i : Fin m, ‖v i‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hterm1 : (1 + η) * (∑ i : Fin m, ‖u i‖ ^ 2) ≤ ((1 + ρ) / 2) * A := by
      have hmul := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1 + η)
      have hid : (1 + η) * (ρ * A) = ((1 + ρ) / 2) * A := by
        dsimp only [η]
        field_simp [hρ_pos.ne']
        ring
      exact hmul.trans_eq hid
    have hterm2 : (1 + η⁻¹) * (∑ i : Fin m, ‖v i‖ ^ 2) ≤
        (2 / (1 - ρ)) * (∑ i : Fin m, ‖v i‖ ^ 2) := by
      have hcoeff : 1 + η⁻¹ ≤ 2 / (1 - ρ) := by
        have hid : 1 + η⁻¹ = (1 + ρ) / (1 - ρ) := by
          dsimp only [η]
          field_simp [h1ρ.ne', hρ_pos.ne']
          ring
        rw [hid]
        exact div_le_div_of_nonneg_right (by linarith) h1ρ.le
      exact mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith

private lemma integrable_norm_sub_sq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {X Y : Ω → E} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) μ :=
  (hX.sub hY).integrable_norm_pow (by norm_num)

private lemma integrable_sum_norm_sub_sq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {m : ℕ} {X Y : Fin m → Ω → E}
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ i, MemLp (Y i) 2 μ) :
    Integrable (fun ω ↦ ∑ i : Fin m, ‖X i ω - Y i ω‖ ^ 2) μ :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_norm_sub_sq (hX i) (hY i)

end Helpers

/-! ### Consensus and gradient error recursions (`Lemmas 6, 7, 8`) -/

section ConsensusAndGradient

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

/-- Consensus error recursion (`Lemma 6`, `LE-consensus`), valid for all spectral factors
`ρ ∈ [0, 1)` (including `ρ = 0`) and damping parameters `0 < τ < 1`. -/
theorem le_consensus_error {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (init : LoPAState m n p) (k : ℕ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    let stNext := lopaSeq W oracles useGT α β lam γ τ sampleVar init (k + 1)
    ∫ ω, ∑ i : Fin m, ‖(stNext ω).x i - nodeAvg (stNext ω).x‖ ^ 2 ∂μ ≤
      (1 - τ * (1 - ρ) / 2) * ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ +
      (2 * τ * α ^ 2 / (1 - ρ)) * ∫ ω, ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2 ∂μ := by
  intro st stNext
  have hpt : ∀ ω, ∑ i : Fin m, ‖(stNext ω).x i - nodeAvg (stNext ω).x‖ ^ 2 ≤
      (1 - τ * (1 - ρ) / 2) * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 +
      (2 * τ * α ^ 2 / (1 - ρ)) * ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2 := by
    intro ω
    have hxNext : nodeAvg (stNext ω).x = nodeAvg (st ω).x - (τ * α) • nodeAvg (st ω).y :=
      nodeAvg_x_lopaStep hNet.2.2.1 oracles useGT α β lam γ τ (fun idx ↦ sampleVar idx ω) k (st ω)
    let u : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
      consensusMix W (st ω).x i - nodeAvg (st ω).x
    let v : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
      (-α) • ((st ω).y i - nodeAvg (st ω).y)
    have hsplit : ∀ i : Fin m, (stNext ω).x i - nodeAvg (stNext ω).x =
        (1 - τ) • ((st ω).x i - nodeAvg (st ω).x) + τ • (u i + v i) := by
      intro i
      have hx_i : (stNext ω).x i =
          (1 - τ) • (st ω).x i + τ • (consensusMix W (st ω).x i - α • (st ω).y i) :=
        lopaStep_x W oracles useGT α β lam γ τ (fun idx ↦ sampleVar idx ω) k (st ω) i
      rw [hx_i, hxNext]
      simp only [u, v, smul_add, smul_sub, sub_smul, one_smul, neg_smul, smul_neg, smul_smul]
      abel
    have hconv : ∑ i : Fin m, ‖(stNext ω).x i - nodeAvg (stNext ω).x‖ ^ 2 ≤
        (1 - τ) * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 +
        τ * ∑ i : Fin m, ‖u i + v i‖ ^ 2 := by
      calc ∑ i : Fin m, ‖(stNext ω).x i - nodeAvg (stNext ω).x‖ ^ 2
          ≤ ∑ i : Fin m, ((1 - τ) * ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 +
              τ * ‖u i + v i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [hsplit i]
              exact norm_convex_comb_sq_le hτ0.le hτ1.le _ _
        _ = (1 - τ) * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 +
            τ * ∑ i : Fin m, ‖u i + v i‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hcontr : ∑ i : Fin m, ‖u i + v i‖ ^ 2 ≤
        ((1 + ρ) / 2) * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 +
        (2 / (1 - ρ)) * ∑ i : Fin m, ‖v i‖ ^ 2 :=
      sum_norm_add_sq_le_of_contraction hNet.2.2.2.1.1 hNet.2.2.2.1.2
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sum_norm_consensusMix_sub_nodeAvg_sq_le hNet (st ω).x)
    have hv_sum : ∑ i : Fin m, ‖v i‖ ^ 2 = α ^ 2 * ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2
        := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [v, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
    rw [hv_sum] at hcontr
    have hmul := mul_le_mul_of_nonneg_left hcontr hτ0.le
    have hcomb : (1 - τ) * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 +
        τ * (((1 + ρ) / 2) * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 +
          (2 / (1 - ρ)) * (α ^ 2 * ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2)) =
        (1 - τ * (1 - ρ) / 2) * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 +
        (2 * τ * α ^ 2 / (1 - ρ)) * ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2 := by ring
    linarith
  have hx := (lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k).1
  have hy := (lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k).2.2.2.2
  have hxNext := (lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init (k + 1)).1
  have hxBar := nodeAvg_xSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hyBar := nodeAvg_ySeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hxNextBar := nodeAvg_xSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init (k + 1)
  have hi_next : Integrable (fun ω ↦ ∑ i : Fin m, ‖(stNext ω).x i - nodeAvg (stNext ω).x‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hxNext (fun _ ↦ hxNextBar)
  have hi_x : Integrable (fun ω ↦ ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hx (fun _ ↦ hxBar)
  have hi_y : Integrable (fun ω ↦ ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hy (fun _ ↦ hyBar)
  have hle := integral_mono hi_next ((hi_x.const_mul _).add (hi_y.const_mul _)) hpt
  dsimp only [Pi.add_apply] at hle
  rw [integral_add (hi_x.const_mul _) (hi_y.const_mul _),
    integral_const_mul, integral_const_mul] at hle
  exact hle

/-- Gradient error bound for `LoPA-LG` (`Lemma 7`, `EQ-y-heterogeity`). -/
theorem le_gradient_error_lg (hm : 0 < m)
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ bfSq bgSq : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hHet : AssHeterogeneity f g bfSq bgSq)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (α β lam γ τ : ℝ) (init : LoPAState m n p) (hyz : init.y = init.z) (k : ℕ) :
    let st := lopaSeq W oracles false α β lam γ τ sampleVar init k
    ∫ ω, ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2 ∂μ ≤
      3 * heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq +
      3 * (m : ℝ) * ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
      3 * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ := by
  intro st
  have hpt : ∀ ω, ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2 ≤
      3 * heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq +
      3 * (m : ℝ) * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 +
      3 * ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 := by
    intro ω
    have hcenter := sum_norm_sub_nodeAvg_sq_le hm (st ω).y
    have hyz_k : (st ω).y = (st ω).z :=
      y_eq_z_of_not_useGT W oracles α β lam γ τ sampleVar init hyz k ω
    have hnode : ∀ i : Fin m, ‖(st ω).z i‖ ^ 2 ≤
        3 * ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 +
        3 * ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) -
          globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 +
        3 * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 := by
      intro i
      have hsplit : (st ω).z i =
          ((st ω).z i - localHypergrad (f := f) hIn i (nodeAvg (st ω).x)) +
          (localHypergrad (f := f) hIn i (nodeAvg (st ω).x) -
            globalHypergrad (f := f) hIn (nodeAvg (st ω).x)) +
          globalHypergrad (f := f) hIn (nodeAvg (st ω).x) := by abel
      have h3 := norm_add3_sq_le_three
        ((st ω).z i - localHypergrad (f := f) hIn i (nodeAvg (st ω).x))
        (localHypergrad (f := f) hIn i (nodeAvg (st ω).x) -
          globalHypergrad (f := f) hIn (nodeAvg (st ω).x))
        (globalHypergrad (f := f) hIn (nodeAvg (st ω).x))
      rw [← hsplit, norm_sub_rev ((st ω).z i)] at h3
      exact h3
    have hhet := le_hyper_heterogeneity hm hOut hIn hHet (nodeAvg (st ω).x)
    have hsum : ∑ i : Fin m, ‖(st ω).z i‖ ^ 2 ≤
        3 * ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 +
        3 * ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) -
          globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 +
        3 * (m : ℝ) * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 := by
      calc ∑ i : Fin m, ‖(st ω).z i‖ ^ 2
          ≤ ∑ i : Fin m,
              (3 * ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 +
              3 * ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) -
                globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2 +
              3 * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hnode i
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hcenter' : ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2 ≤ ∑ i : Fin m, ‖(st ω).z i‖ ^ 2
        := by
      simpa only [hyz_k] using hcenter
    linarith
  have hy := (lopaSeq_memLp (W := W) hOut hIn hStoch false α β lam γ τ init k).2.2.2.2
  have hz := (lopaSeq_memLp (W := W) hOut hIn hStoch false α β lam γ τ init k).2.2.2.1
  have hyBar := nodeAvg_ySeq_memLp (W := W) hOut hIn hStoch false α β lam γ τ init k
  have hg := memLp_globalHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch false α β lam γ τ init k
  have hloc := memLp_localHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch false α β lam γ τ init k
  have hi_y : Integrable (fun ω ↦ ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hy (fun _ ↦ hyBar)
  have hi_g : Integrable (fun ω ↦ ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2) μ :=
    hg.integrable_norm_pow (by norm_num)
  have hi_z : Integrable (fun ω ↦
      ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hloc hz
  have h12 : Integrable (fun ω ↦
      3 * heterogeneityB2 μg Lfx Lfθ Lgxθ Lgθθ Cfθ Cgxθ bfSq bgSq +
      3 * (m : ℝ) * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x)‖ ^ 2) μ :=
    (integrable_const _).add (hi_g.const_mul _)
  have hle := integral_mono hi_y (h12.add (hi_z.const_mul _)) hpt
  dsimp only [Pi.add_apply] at hle
  rw [integral_add h12 (hi_z.const_mul _),
    integral_add (integrable_const _) (hi_g.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_const_mul] at hle
  exact hle

/-- Gradient tracking error recursion for `LoPA-GT` (`Lemma 8`, `LE-TE`), valid for all spectral
factors `ρ ∈ [0, 1)` (including `ρ = 0`). -/
theorem le_gradient_error_gt (hm : 0 < m) {ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hNet : AssNetwork m W ρ) (hOut : AssOutlevel f g Lfx Lfθ Cfθ)
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    let st := lopaSeq W oracles true α β lam γ τ sampleVar init k
    let stNext := lopaSeq W oracles true α β lam γ τ sampleVar init (k + 1)
    ∫ ω, ∑ i : Fin m, ‖(stNext ω).y i - nodeAvg (stNext ω).y‖ ^ 2 ∂μ ≤
      ((1 + ρ) / 2) * ∫ ω, ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2 ∂μ +
      (4 / (1 - ρ)) * γ ^ 2 * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
      (4 / (1 - ρ)) * γ ^ 2 * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
      (2 / (1 - ρ)) * (m : ℝ) * γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2) := by
  intro st stNext
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hNet.2.2.2.1.2
  have hpt_y : ∀ ω, ∑ i : Fin m, ‖(stNext ω).y i - nodeAvg (stNext ω).y‖ ^ 2 ≤
      ((1 + ρ) / 2) * ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2 +
      (2 / (1 - ρ)) * ∑ i : Fin m, ‖(stNext ω).z i - (st ω).z i‖ ^ 2 := by
    intro ω
    let u : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
      consensusMix W (st ω).y i - nodeAvg (st ω).y
    let dz : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ (stNext ω).z i - (st ω).z i
    let v : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ dz i - nodeAvg dz
    have hy_i : ∀ i : Fin m, (stNext ω).y i = consensusMix W (st ω).y i + dz i := by
      intro i
      have h0 : (stNext ω).y i = consensusMix W (st ω).y i + (stNext ω).z i - (st ω).z i :=
        lopaStep_y_true W oracles α β lam γ τ (fun idx ↦ sampleVar idx ω) k (st ω) i
      rw [h0]
      dsimp only [dz]
      abel
    have hyAvg : nodeAvg (stNext ω).y = nodeAvg (st ω).y + nodeAvg dz := by
      have hfn : (stNext ω).y = fun i ↦ consensusMix W (st ω).y i + dz i := funext hy_i
      rw [hfn, nodeAvg_add, nodeAvg_consensusMix hNet.2.2.1]
    have hsplit : ∀ i : Fin m, (stNext ω).y i - nodeAvg (stNext ω).y = u i + v i := by
      intro i
      rw [hy_i i, hyAvg]
      dsimp only [u, v]
      abel
    have hcontr : ∑ i : Fin m, ‖u i + v i‖ ^ 2 ≤
        ((1 + ρ) / 2) * ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2 +
        (2 / (1 - ρ)) * ∑ i : Fin m, ‖v i‖ ^ 2 :=
      sum_norm_add_sq_le_of_contraction hNet.2.2.2.1.1 hNet.2.2.2.1.2
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sum_norm_consensusMix_sub_nodeAvg_sq_le hNet (st ω).y)
    have hcenter := sum_norm_sub_nodeAvg_sq_le hm dz
    have hmul := mul_le_mul_of_nonneg_left hcenter (by positivity : 0 ≤ 2 / (1 - ρ))
    have hsum_eq : ∑ i : Fin m, ‖(stNext ω).y i - nodeAvg (stNext ω).y‖ ^ 2 =
        ∑ i : Fin m, ‖u i + v i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hsplit i]
    rw [hsum_eq]
    linarith
  have hy := (lopaSeq_memLp (W := W) hOut hIn hStoch true α β lam γ τ init k).2.2.2.2
  have hz := (lopaSeq_memLp (W := W) hOut hIn hStoch true α β lam γ τ init k).2.2.2.1
  have hyNext := (lopaSeq_memLp (W := W) hOut hIn hStoch true α β lam γ τ init (k + 1)).2.2.2.2
  have hzNext := (lopaSeq_memLp (W := W) hOut hIn hStoch true α β lam γ τ init (k + 1)).2.2.2.1
  have hyBar := nodeAvg_ySeq_memLp (W := W) hOut hIn hStoch true α β lam γ τ init k
  have hyNextBar := nodeAvg_ySeq_memLp (W := W) hOut hIn hStoch true α β lam γ τ init (k + 1)
  have hi_yNext : Integrable (fun ω ↦ ∑ i : Fin m, ‖(stNext ω).y i - nodeAvg (stNext ω).y‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hyNext (fun _ ↦ hyNextBar)
  have hi_y : Integrable (fun ω ↦ ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hy (fun _ ↦ hyBar)
  have hi_dz : Integrable (fun ω ↦ ∑ i : Fin m, ‖(stNext ω).z i - (st ω).z i‖ ^ 2) μ :=
    integrable_sum_norm_sub_sq hzNext hz
  have hy_step : ∫ ω, ∑ i : Fin m, ‖(stNext ω).y i - nodeAvg (stNext ω).y‖ ^ 2 ∂μ ≤
      ((1 + ρ) / 2) * ∫ ω, ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2 ∂μ +
      (2 / (1 - ρ)) * ∫ ω, ∑ i : Fin m, ‖(stNext ω).z i - (st ω).z i‖ ^ 2 ∂μ := by
    have hle := integral_mono hi_yNext ((hi_y.const_mul _).add (hi_dz.const_mul _)) hpt_y
    dsimp only [Pi.add_apply] at hle
    rw [integral_add (hi_y.const_mul _) (hi_dz.const_mul _),
      integral_const_mul, integral_const_mul] at hle
    exact hle
  let ℱ := lopaFiltration sampleVar
  rcases lopaSeq_stronglyMeasurable (W := W) hStoch true α β lam γ τ init k with
    ⟨smx, _, _, smz, _⟩
  have hsm_xBar : StronglyMeasurable[ℱ k] (fun ω ↦ nodeAvg (st ω).x) :=
    stronglyMeasurable_nodeAvg smx
  have hloc := memLp_localHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch true α β lam γ τ init k
  have hsExp := memLp_lopaExpS_seq (W := W) hOut hIn hStoch true α β lam γ τ init k
  have hS := lopaDirS_condExp_and_variance (W := W) hOut hIn hStoch true α β lam γ τ init k
  have hdz_node : ∀ i : Fin m,
      ∫ ω, ‖(stNext ω).z i - (st ω).z i‖ ^ 2 ∂μ ≤
        2 * γ ^ 2 * ∫ ω,
          ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
        2 * γ ^ 2 * ∫ ω,
          ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
        γ ^ 2 * ∫ ω,
          ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
            lopaExpS f g (st ω) i‖ ^ 2 ∂μ := by
    intro i
    let Xi : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      γ • (localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i) +
        γ • (lopaExpS f g (st ω) i - localHypergrad (f := f) hIn i (nodeAvg (st ω).x))
    let Yi : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      γ • (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - lopaExpS f g (st ω) i)
    have hsplit : ∀ ω, (stNext ω).z i - (st ω).z i = Xi ω + Yi ω := by
      intro ω
      simp only [stNext, lopaSeq_succ, lopaStep_z, Xi, Yi, smul_sub, sub_smul, one_smul]
      abel
    have hsm_gi := (continuous_localHypergrad hOut hIn i).comp_stronglyMeasurable hsm_xBar
    have hsm_si := stronglyMeasurable_lopaExpS_seq (W := W) hOut hIn hStoch true
      α β lam γ τ init k i
    have hXi_meas : StronglyMeasurable[ℱ k] Xi :=
      ((hsm_gi.sub (smz i)).const_smul γ).add ((hsm_si.sub hsm_gi).const_smul γ)
    have hXi_L2 : MemLp Xi 2 μ :=
      (((hloc i).sub (hz i)).const_smul γ).add (((hsExp i).sub (hloc i)).const_smul γ)
    have hYi_L2 : MemLp Yi 2 μ := (hS.1 i).const_smul γ
    have hYi_zero : μ[Yi | ℱ k] =ᵐ[μ] 0 := by
      dsimp only [Yi]
      exact condExp_smul_zero γ (hS.2.1 i)
    have hpyth := integral_norm_add_sq_of_condExp_zero hXi_meas hXi_L2 hYi_L2 hYi_zero
    have hlhs_eq : ∫ ω, ‖(stNext ω).z i - (st ω).z i‖ ^ 2 ∂μ =
        ∫ ω, ‖Xi ω‖ ^ 2 ∂μ + ∫ ω, ‖Yi ω‖ ^ 2 ∂μ := by
      rw [← hpyth]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [hsplit ω])
    have hYi_eq : ∫ ω, ‖Yi ω‖ ^ 2 ∂μ = γ ^ 2 * ∫ ω,
        ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - lopaExpS f g (st ω) i‖ ^ 2 ∂μ :=
      by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [Yi, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hi_1 : Integrable (fun ω ↦
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2) μ :=
      integrable_norm_sub_sq (hloc i) (hsExp i)
    have hi_2 : Integrable (fun ω ↦
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2) μ :=
      integrable_norm_sub_sq (hloc i) (hz i)
    have hXi_le : ∫ ω, ‖Xi ω‖ ^ 2 ∂μ ≤
        2 * γ ^ 2 * ∫ ω,
          ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
        2 * γ ^ 2 * ∫ ω,
          ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ := by
      have hpt : ∀ ω, ‖Xi ω‖ ^ 2 ≤
          2 * γ ^ 2 *
            ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 +
          2 * γ ^ 2 *
            ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 := by
        intro ω
        have h2 := norm_add_sq_le_two
          (γ • (localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i))
          (γ • (lopaExpS f g (st ω) i - localHypergrad (f := f) hIn i (nodeAvg (st ω).x)))
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          norm_sub_rev (lopaExpS f g (st ω) i)] at h2
        linarith
      have hle := integral_mono (hXi_L2.integrable_norm_pow (by norm_num))
        ((hi_1.const_mul _).add (hi_2.const_mul _)) hpt
      dsimp only [Pi.add_apply] at hle
      rw [integral_add (hi_1.const_mul _) (hi_2.const_mul _),
        integral_const_mul, integral_const_mul] at hle
      exact hle
    linarith
  have hdz_sum : ∫ ω, ∑ i : Fin m, ‖(stNext ω).z i - (st ω).z i‖ ^ 2 ∂μ ≤
      2 * γ ^ 2 * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
      2 * γ ^ 2 * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
      (m : ℝ) * γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2) := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_norm_sub_sq (hzNext i) (hz i)]
    have hsum1 : ∑ i : Fin m, ∫ ω, ‖(stNext ω).z i - (st ω).z i‖ ^ 2 ∂μ ≤
        2 * γ ^ 2 * ∫ ω, ∑ i : Fin m,
          ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
        2 * γ ^ 2 * ∫ ω, ∑ i : Fin m,
          ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
        γ ^ 2 * ∫ ω, ∑ i : Fin m,
          ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
            lopaExpS f g (st ω) i‖ ^ 2 ∂μ := by
      calc ∑ i : Fin m, ∫ ω, ‖(stNext ω).z i - (st ω).z i‖ ^ 2 ∂μ
          ≤ ∑ i : Fin m,
              (2 * γ ^ 2 * ∫ ω,
                ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
              2 * γ ^ 2 * ∫ ω,
                ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
              γ ^ 2 * ∫ ω,
                ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
                  lopaExpS f g (st ω) i‖ ^ 2 ∂μ) :=
            Finset.sum_le_sum fun i _ ↦ hdz_node i
        _ = 2 * γ ^ 2 * ∑ i : Fin m, ∫ ω,
              ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
            2 * γ ^ 2 * ∑ i : Fin m, ∫ ω,
              ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
            γ ^ 2 * ∑ i : Fin m, ∫ ω,
              ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
                lopaExpS f g (st ω) i‖ ^ 2 ∂μ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = _ := by
            rw [← integral_finsetSum Finset.univ
                fun i _ ↦ integrable_norm_sub_sq (hloc i) (hsExp i),
              ← integral_finsetSum Finset.univ
                fun i _ ↦ integrable_norm_sub_sq (hloc i) (hz i),
              ← integral_finsetSum Finset.univ fun i _ ↦
                  (hS.1 i).integrable_norm_pow (by norm_num)]
    have hvar := mul_le_mul_of_nonneg_left
      (lopaDirS_sum_variance_bound (W := W) hm hOut hIn hStoch true α β lam γ τ init k)
      (sq_nonneg γ)
    have hcomm : γ ^ 2 * ((m : ℝ) * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2)) =
        (m : ℝ) * γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdz_sum (by positivity : 0 ≤ 2 / (1 - ρ))
  have hexp : (2 / (1 - ρ)) * (2 * γ ^ 2 * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
      2 * γ ^ 2 * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
      (m : ℝ) * γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2)) =
      (4 / (1 - ρ)) * γ ^ 2 * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - lopaExpS f g (st ω) i‖ ^ 2 ∂μ +
      (4 / (1 - ρ)) * γ ^ 2 * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
      (2 / (1 - ρ)) * (m : ℝ) * γ ^ 2 * (σfx ^ 2 + (2 * (boundM Cfθ μg) ^ 2 +
        (2 / (m : ℝ)) * ∫ ω, ∑ i : Fin m,
          ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ) * σgxθ ^ 2) := by ring
  linarith

end ConsensusAndGradient

/-! ### Unified Lyapunov functional `V^k` (`EQ-V`) -/

section UnifiedLyapunov

/-- Unified Lyapunov functional `V^k` (`EQ-V`, `LoPA_jmrl.tex:1033–1038`) combining the global
objective value with the six normalized multi-agent tracking, variance, consensus, and gradient
errors. -/
def lopaLyapunov {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (d₀ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ) (st : LoPAState m n p) : ℝ :=
  d₀ * globalObjective f g (nodeAvg st.x) +
  (d₁ / m) * ∑ i : Fin m, ‖st.v i - vStar (f := f) hIn i (nodeAvg st.x)‖ ^ 2 +
  (d₂ / m) * ∑ i : Fin m, ‖st.θ i - thetaStar g i (nodeAvg st.x)‖ ^ 2 +
  d₃ * ‖globalHypergrad (f := f) hIn (nodeAvg st.x) - nodeAvg st.z‖ ^ 2 +
  (d₄ / m) * ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg st.x) - st.z i‖ ^ 2 +
  (d₅ / m) * ∑ i : Fin m, ‖st.x i - nodeAvg st.x‖ ^ 2 +
  (d₆ / m) * ∑ i : Fin m, ‖st.y i - nodeAvg st.y‖ ^ 2

/-- Definitional expansion of `lopaLyapunov`. -/
theorem lopaLyapunov_def {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (d₀ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ) (st : LoPAState m n p) :
    lopaLyapunov (f := f) hIn d₀ d₁ d₂ d₃ d₄ d₅ d₆ st =
      d₀ * globalObjective f g (nodeAvg st.x) +
      (d₁ / m) * ∑ i : Fin m, ‖st.v i - vStar (f := f) hIn i (nodeAvg st.x)‖ ^ 2 +
      (d₂ / m) * ∑ i : Fin m, ‖st.θ i - thetaStar g i (nodeAvg st.x)‖ ^ 2 +
      d₃ * ‖globalHypergrad (f := f) hIn (nodeAvg st.x) - nodeAvg st.z‖ ^ 2 +
      (d₄ / m) * ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg st.x) - st.z i‖ ^ 2 +
      (d₅ / m) * ∑ i : Fin m, ‖st.x i - nodeAvg st.x‖ ^ 2 +
      (d₆ / m) * ∑ i : Fin m, ‖st.y i - nodeAvg st.y‖ ^ 2 := by rfl

/-- Pointwise lower bound on `lopaLyapunov` when the global objective `Φ` is bounded below by
`phiMin` and all seven Lyapunov weights `d₀, ..., d₆` are nonnegative. -/
theorem lopaLyapunov_ge_of_bddBelow {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ} (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    {d₀ d₁ d₂ d₃ d₄ d₅ d₆ phiMin : ℝ}
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃)
    (hd₄ : 0 ≤ d₄) (hd₅ : 0 ≤ d₅) (hd₆ : 0 ≤ d₆)
    (hlow : ∀ x, phiMin ≤ globalObjective f g x) (st : LoPAState m n p) :
    d₀ * phiMin ≤ lopaLyapunov (f := f) hIn d₀ d₁ d₂ d₃ d₄ d₅ d₆ st := by
  rw [lopaLyapunov_def]
  have h0 : d₀ * phiMin ≤ d₀ * globalObjective f g (nodeAvg st.x) :=
    mul_le_mul_of_nonneg_left (hlow (nodeAvg st.x)) hd₀
  have h1 : 0 ≤ (d₁ / m) * ∑ i : Fin m, ‖st.v i - vStar (f := f) hIn i (nodeAvg st.x)‖ ^ 2 :=
    mul_nonneg (div_nonneg hd₁ (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (d₂ / m) * ∑ i : Fin m, ‖st.θ i - thetaStar g i (nodeAvg st.x)‖ ^ 2 :=
    mul_nonneg (div_nonneg hd₂ (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h3 : 0 ≤ d₃ * ‖globalHypergrad (f := f) hIn (nodeAvg st.x) - nodeAvg st.z‖ ^ 2 :=
    mul_nonneg hd₃ (sq_nonneg _)
  have h4 : 0 ≤ (d₄ / m) *
      ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg st.x) - st.z i‖ ^ 2 :=
    mul_nonneg (div_nonneg hd₄ (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h5 : 0 ≤ (d₅ / m) * ∑ i : Fin m, ‖st.x i - nodeAvg st.x‖ ^ 2 :=
    mul_nonneg (div_nonneg hd₅ (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h6 : 0 ≤ (d₆ / m) * ∑ i : Fin m, ‖st.y i - nodeAvg st.y‖ ^ 2 :=
    mul_nonneg (div_nonneg hd₆ (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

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

/-- Integrability of the unified Lyapunov functional `lopaLyapunov` along `lopaSeq`. -/
theorem integrable_lopaLyapunov (hm : 0 < m) {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p)
    (d₀ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ lopaLyapunov (f := f) hIn d₀ d₁ d₂ d₃ d₄ d₅ d₆
      (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω)) μ := by
  rcases lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k with ⟨hx, hθ, hv, hz, hy⟩
  have hxBar := nodeAvg_xSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hyBar := nodeAvg_ySeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hzBar := nodeAvg_zSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hθs := memLp_thetaStar_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hvs := memLp_vStar_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hloc := memLp_localHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hg := memLp_globalHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hi0 := (integrable_globalObjective_nodeAvg_xSeq (W := W) hm hOut hIn hStoch useGT
    α β lam γ τ init k).const_mul d₀
  have hi1 := (integrable_sum_norm_sub_sq hv hvs).const_mul (d₁ / m)
  have hi2 := (integrable_sum_norm_sub_sq hθ hθs).const_mul (d₂ / m)
  have hi3 := (integrable_norm_sub_sq hg hzBar).const_mul d₃
  have hi4 := (integrable_sum_norm_sub_sq hloc hz).const_mul (d₄ / m)
  have hi5 := (integrable_sum_norm_sub_sq hx (fun _ ↦ hxBar)).const_mul (d₅ / m)
  have hi6 := (integrable_sum_norm_sub_sq hy (fun _ ↦ hyBar)).const_mul (d₆ / m)
  exact (((((hi0.add hi1).add hi2).add hi3).add hi4).add hi5).add hi6

/-- Exact linearity expansion of the expected unified Lyapunov functional `E[V^k]`. -/
theorem integral_lopaLyapunov_eq (hm : 0 < m) {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p)
    (d₀ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ) (k : ℕ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    ∫ ω, lopaLyapunov (f := f) hIn d₀ d₁ d₂ d₃ d₄ d₅ d₆ (st ω) ∂μ =
      d₀ * ∫ ω, globalObjective f g (nodeAvg (st ω).x) ∂μ +
      (d₁ / m) * ∫ ω, ∑ i : Fin m,
        ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
      (d₂ / m) * ∫ ω, ∑ i : Fin m,
        ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂μ +
      d₃ * ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (st ω).z‖ ^ 2 ∂μ +
      (d₄ / m) * ∫ ω, ∑ i : Fin m,
        ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2 ∂μ +
      (d₅ / m) * ∫ ω, ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂μ +
      (d₆ / m) * ∫ ω, ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2 ∂μ := by
  intro st
  rcases lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k with ⟨hx, hθ, hv, hz, hy⟩
  have hxBar := nodeAvg_xSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hyBar := nodeAvg_ySeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hzBar := nodeAvg_zSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hθs := memLp_thetaStar_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hvs := memLp_vStar_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hloc := memLp_localHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hg := memLp_globalHypergrad_nodeAvg_xSeq (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  let f0 : Ω → ℝ := fun ω ↦ d₀ * globalObjective f g (nodeAvg (st ω).x)
  let f1 : Ω → ℝ := fun ω ↦
    (d₁ / m) * ∑ i : Fin m, ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦
    (d₂ / m) * ∑ i : Fin m, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2
  let f3 : Ω → ℝ := fun ω ↦
    d₃ * ‖globalHypergrad (f := f) hIn (nodeAvg (st ω).x) - nodeAvg (st ω).z‖ ^ 2
  let f4 : Ω → ℝ := fun ω ↦
    (d₄ / m) * ∑ i : Fin m, ‖localHypergrad (f := f) hIn i (nodeAvg (st ω).x) - (st ω).z i‖ ^ 2
  let f5 : Ω → ℝ := fun ω ↦ (d₅ / m) * ∑ i : Fin m, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2
  let f6 : Ω → ℝ := fun ω ↦ (d₆ / m) * ∑ i : Fin m, ‖(st ω).y i - nodeAvg (st ω).y‖ ^ 2
  have hi0 : Integrable f0 μ :=
    (integrable_globalObjective_nodeAvg_xSeq (W := W) hm hOut hIn hStoch useGT
      α β lam γ τ init k).const_mul d₀
  have hi1 : Integrable f1 μ := (integrable_sum_norm_sub_sq hv hvs).const_mul (d₁ / m)
  have hi2 : Integrable f2 μ := (integrable_sum_norm_sub_sq hθ hθs).const_mul (d₂ / m)
  have hi3 : Integrable f3 μ := (integrable_norm_sub_sq hg hzBar).const_mul d₃
  have hi4 : Integrable f4 μ := (integrable_sum_norm_sub_sq hloc hz).const_mul (d₄ / m)
  have hi5 : Integrable f5 μ := (integrable_sum_norm_sub_sq hx (fun _ ↦ hxBar)).const_mul (d₅ / m)
  have hi6 : Integrable f6 μ := (integrable_sum_norm_sub_sq hy (fun _ ↦ hyBar)).const_mul (d₆ / m)
  have h01 : Integrable (fun ω ↦ f0 ω + f1 ω) μ := hi0.add hi1
  have h02 : Integrable (fun ω ↦ f0 ω + f1 ω + f2 ω) μ := h01.add hi2
  have h03 : Integrable (fun ω ↦ f0 ω + f1 ω + f2 ω + f3 ω) μ := h02.add hi3
  have h04 : Integrable (fun ω ↦ f0 ω + f1 ω + f2 ω + f3 ω + f4 ω) μ := h03.add hi4
  have h05 : Integrable (fun ω ↦ f0 ω + f1 ω + f2 ω + f3 ω + f4 ω + f5 ω) μ := h04.add hi5
  calc ∫ ω, lopaLyapunov (f := f) hIn d₀ d₁ d₂ d₃ d₄ d₅ d₆ (st ω) ∂μ
      = ∫ ω, (((((f0 ω + f1 ω) + f2 ω) + f3 ω) + f4 ω) + f5 ω) + f6 ω ∂μ := by
          simp only [lopaLyapunov_def, f0, f1, f2, f3, f4, f5, f6]
    _ = ∫ ω, f0 ω ∂μ + ∫ ω, f1 ω ∂μ + ∫ ω, f2 ω ∂μ + ∫ ω, f3 ω ∂μ +
          ∫ ω, f4 ω ∂μ + ∫ ω, f5 ω ∂μ + ∫ ω, f6 ω ∂μ := by
          rw [integral_add h05 hi6, integral_add h04 hi5, integral_add h03 hi4,
            integral_add h02 hi3, integral_add h01 hi2, integral_add hi0 hi1]
    _ = _ := by
          simp only [f0, f1, f2, f3, f4, f5, f6, integral_const_mul]

/-- Expected lower bound `d₀ * phiMin ≤ E[V^k]` when `Φ` is bounded below by `phiMin` and all
Lyapunov weights are nonnegative. -/
theorem integral_lopaLyapunov_ge_of_bddBelow (hm : 0 < m)
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p)
    {d₀ d₁ d₂ d₃ d₄ d₅ d₆ phiMin : ℝ}
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃)
    (hd₄ : 0 ≤ d₄) (hd₅ : 0 ≤ d₅) (hd₆ : 0 ≤ d₆)
    (hlow : ∀ x, phiMin ≤ globalObjective f g x) (k : ℕ) :
    d₀ * phiMin ≤ ∫ ω, lopaLyapunov (f := f) hIn d₀ d₁ d₂ d₃ d₄ d₅ d₆
      (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω) ∂μ := by
  have hi := integrable_lopaLyapunov (W := W) hm hOut hIn hStoch useGT α β lam γ τ init
    d₀ d₁ d₂ d₃ d₄ d₅ d₆ k
  have hle := integral_mono (integrable_const (d₀ * phiMin)) hi fun ω ↦
    lopaLyapunov_ge_of_bddBelow (f := f) hIn hd₀ hd₁ hd₂ hd₃ hd₄ hd₅ hd₆ hlow _
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hle

end UnifiedLyapunov

end Papers.arxiv_2312_14690
