module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinglun Li, Li Shen, Guanghao Li, Quanjun
   Yin, Dacheng Tao, "DFedADMM: Dual Constraints Controlled Model Inconsistency for
   Decentralized Federated Learning", arXiv:2308.08290 (v1), https://arxiv.org/abs/2308.08290.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08290.AssumptionsAndDualBounds
public import Papers.arxiv_2308_08290.GossipMixing

/-!
# Local Drift, Consensus Drift, and Auxiliary Sequence Deviation Bounds

This module formalizes Appendix Lemmas 6, 7, 8, and 10 of *DFedADMM: Dual Constraints Controlled
Model Inconsistency for Decentralized Federated Learning* (`arXiv:2308.08290v1`) under standard
Lean axioms, building directly on `Papers.arxiv_2308_08290.AssumptionsAndDualBounds` and
`Papers.arxiv_2308_08290.GossipMixing`.

## Main declarations

- `Papers.arxiv_2308_08290.localDriftBoundC0`,
  `Papers.arxiv_2308_08290.integral_norm_localIterModel_sub_clientModel_sq_le`,
  `Papers.arxiv_2308_08290.avg_integral_norm_localIterModel_sub_clientModel_sq_le`,
  `Papers.arxiv_2308_08290.weighted_avg_integral_norm_localIterModel_sub_clientModel_sq_le`:
  per-step, client-averaged, and $\gamma_k / \gamma$-weighted local primal drift bounds
  (Appendix Lemmas 6 and 7).
- `Papers.arxiv_2308_08290.consensusDriftBoundC2`,
  `Papers.arxiv_2308_08290.avg_integral_norm_clientModel_sub_avgModel_sq_le`:
  decentralized consensus drift bound
  $\frac{1}{m}\sum_{i=1}^m \mathbb{E}\|x_i^t - \overline{x^t}\|^2 \le \frac{2 C_2}{(1 - \psi)^2}$
  (Appendix Lemma 8).
- `Papers.arxiv_2308_08290.integral_norm_auxSeqW_sub_avgModel_sq_le`,
  `Papers.arxiv_2308_08290.avg_integral_norm_auxSeqW_sub_avgModel_sq_le`:
  expected squared deviation $\mathbb{E}\|w^t - \overline{x^t}\|^2$ between the auxiliary sequence
  and the averaged client model (Appendix Lemma 10).

## Source correspondence

- Appendix, Lemma `\label{Bounded global error}` (Lemma 6) and
  Lemma `\label{Bounded local error}` (Lemma 7, Eqs. 12–13 `\label{c_k^t}`):
  `localDriftBoundC0`, `integral_norm_localIterModel_sub_clientModel_sq_le`,
  `avg_integral_norm_localIterModel_sub_clientModel_sq_le`,
  `weighted_avg_integral_norm_localIterModel_sub_clientModel_sq_le`
- Appendix, Lemma `\label{bounded_e_x}` (Lemma 8, `\label{xtglobal}`–`\label{xtglobal4}`):
  `consensusDriftBoundC2`, `avg_integral_norm_clientModel_sub_avgModel_sq_le`
- Appendix, Lemma `\label{10}` (Lemma 10):
  `integral_norm_auxSeqW_sub_avgModel_sq_le`, `avg_integral_norm_auxSeqW_sub_avgModel_sq_le`

## Source notes

- The closed-form representation of $x_{i,k}^t - x_i^t$ directly yields the per-client bound
  $4 \eta_l^2 K^2 (\sigma_l^2 + B^2) \le 16 \eta_l^2 K^2 C_0(t)$ for all $0 < \eta_l \le \lambda$
  and $K \ge 1$, avoiding both the paper's loose $\eta_l \le 2\lambda$ condition and the
  arithmetic error in Lemma 6's inductive step (`tex/7-proof.tex` lines 159–172, which fails at
  $K = 1$ by dividing by $K - 1$).
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2308_08290

/-! ### Appendix Lemmas 6 and 7: Bounded Local Primal Drift -/

/-- Round-$t$ local primal drift factor
$C_0(t) = (3\sigma_g^2 + \sigma_l^2) + \frac{3}{m}\sum_{i=1}^m \mathbb{E}\|\nabla f(x_i^t)\|^2 +
(\sigma_l^2 + B^2)$. -/
noncomputable def localDriftBoundC0 {m : ℕ} {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (gradF : Fin m → E → E) (x₀ : Ω → Fin m → E) (g : Ω → ℕ → Fin m → ℕ → E)
    (σ_g σ_l B : ℝ) (t : ℕ) : ℝ :=
  (3 * σ_g ^ 2 + σ_l ^ 2) +
    3 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ) +
    (σ_l ^ 2 + B ^ 2)

theorem localDriftBoundC0_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (gradF : Fin m → E → E) (x₀ : Ω → Fin m → E) (g : Ω → ℕ → Fin m → ℕ → E)
    (σ_g σ_l B : ℝ) (t : ℕ) :
    localDriftBoundC0 μ W η_l lam K gradF x₀ g σ_g σ_l B t =
      (3 * σ_g ^ 2 + σ_l ^ 2) +
        3 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ) +
        (σ_l ^ 2 + B ^ 2) := by rfl

/-- The second-moment factor $\sigma_l^2 + B^2$ is bounded above by $C_0(t)$. -/
theorem le_localDriftBoundC0 {m : ℕ} {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (gradF : Fin m → E → E) (x₀ : Ω → Fin m → E) (g : Ω → ℕ → Fin m → ℕ → E)
    (σ_g σ_l B : ℝ) (t : ℕ) :
    σ_l ^ 2 + B ^ 2 ≤ localDriftBoundC0 μ W η_l lam K gradF x₀ g σ_g σ_l B t := by
  rw [localDriftBoundC0_def]
  have h1 : 0 ≤ 3 * σ_g ^ 2 + σ_l ^ 2 := by positivity
  have h2 : 0 ≤ 3 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ) :=
    mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
  linarith

/-- Under `IsBoundedGrad B gradF`, $C_0(t) \le 3\sigma_g^2 + 2\sigma_l^2 + 4 B^2$. -/
theorem localDriftBoundC0_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    {gradF : Fin m → E → E} (x₀ : Ω → Fin m → E) (g : Ω → ℕ → Fin m → ℕ → E)
    (σ_g σ_l : ℝ) {B : ℝ} (hGrad : IsBoundedGrad B gradF) (t : ℕ) :
    localDriftBoundC0 μ W η_l lam K gradF x₀ g σ_g σ_l B t ≤
      3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2 := by
  rw [localDriftBoundC0_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hint_le : ∀ i : Fin m,
      ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ ≤ B ^ 2 := by
    intro i
    by_cases hInt : MeasureTheory.Integrable
        (fun ω ↦ ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2) μ
    · calc
        ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ
          ≤ ∫ _ω, B ^ 2 ∂μ :=
            MeasureTheory.integral_mono hInt (MeasureTheory.integrable_const (B ^ 2))
              fun ω ↦ hGrad.norm_globalGrad_sq_le _
        _ = B ^ 2 := by simp
    · rw [MeasureTheory.integral_undef hInt]; positivity
  have havg_le : (m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ ≤ B ^ 2 := by
    calc
      (m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖globalGrad gradF (clientModel W η_l lam K (x₀ ω) (g ω) t i)‖ ^ 2 ∂μ
        ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, B ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hint_le i)
            (inv_nonneg.mpr hm_pos.le)
      _ = B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne']
  linarith

private theorem localPrimalIter_sub_init_eq_sum_pow {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η_l lam : ℝ) (xInit gHat : E) (g : ℕ → E) (k : ℕ) :
    localPrimalIter η_l lam xInit gHat g k - xInit =
      -(η_l • ∑ j ∈ Finset.range k, (1 - η_l / lam) ^ (k - 1 - j) • (g j - gHat)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [localPrimalIter_succ_sub_init, ih, Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, one_smul]
    have hsum : ∑ j ∈ Finset.range k, (1 - η_l / lam) ^ (k - j) • (g j - gHat) =
        (1 - η_l / lam) •
          ∑ j ∈ Finset.range k, (1 - η_l / lam) ^ (k - 1 - j) • (g j - gHat) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ', mul_smul]
    rw [hsum, smul_add, smul_neg, smul_comm (1 - η_l / lam) η_l]; module

private theorem norm_sub_sq_le_two_mul_add_two_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hdiff : 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 - ‖u - v‖ ^ 2 = ‖u + v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hnonneg : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
  linarith

private theorem norm_add_sq_le_two_mul_add_two_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [sub_neg_eq_add, norm_neg] using norm_sub_sq_le_two_mul_add_two_mul u (-v)

private theorem norm_localPrimalIter_sub_init_sq_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η_l lam : ℝ} (hη : 0 ≤ η_l) (hlam : 0 < lam) (hle : η_l ≤ lam)
    (xInit gHat : E) (g : ℕ → E) (k : ℕ) :
    ‖localPrimalIter η_l lam xInit gHat g k - xInit‖ ^ 2 ≤
      η_l ^ 2 * (k : ℝ) * ∑ j ∈ Finset.range k, (2 * ‖g j‖ ^ 2 + 2 * ‖gHat‖ ^ 2) := by
  rw [localPrimalIter_sub_init_eq_sum_pow, norm_neg, norm_smul, Real.norm_of_nonneg hη, mul_pow]
  have hbase_nonneg : 0 ≤ 1 - η_l / lam := sub_nonneg.mpr ((div_le_one hlam).mpr hle)
  have hbase_le_one : 1 - η_l / lam ≤ 1 := sub_le_self 1 (div_nonneg hη hlam.le)
  have htri : ‖∑ j ∈ Finset.range k, (1 - η_l / lam) ^ (k - 1 - j) • (g j - gHat)‖ ≤
      ∑ j ∈ Finset.range k, ‖g j - gHat‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hbase_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hbase_nonneg hbase_le_one)
  have hsq : ‖∑ j ∈ Finset.range k, (1 - η_l / lam) ^ (k - 1 - j) • (g j - gHat)‖ ^ 2 ≤
      (k : ℝ) * ∑ j ∈ Finset.range k, ‖g j - gHat‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
      (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖g j - gHat‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  calc
    η_l ^ 2 * ‖∑ j ∈ Finset.range k, (1 - η_l / lam) ^ (k - 1 - j) • (g j - gHat)‖ ^ 2
      ≤ η_l ^ 2 * ((k : ℝ) * ∑ j ∈ Finset.range k, ‖g j - gHat‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = η_l ^ 2 * (k : ℝ) * ∑ j ∈ Finset.range k, ‖g j - gHat‖ ^ 2 := by ring
    _ ≤ η_l ^ 2 * (k : ℝ) * ∑ j ∈ Finset.range k, (2 * ‖g j‖ ^ 2 + 2 * ‖gHat‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ norm_sub_sq_le_two_mul_add_two_mul _ _)
          (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg k))

/-- Per-client, per-step local primal drift bound: for every $k \le K$,
$\mathbb{E}\|x_{i,k}^t - x_i^t\|^2 \le 4\eta_l^2 K^2 (\sigma_l^2 + B^2)$. -/
theorem integral_norm_localIterModel_sub_clientModel_sq_le {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {W : Matrix (Fin m) (Fin m) ℝ} {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K)
    (t : ℕ) (i : Fin m) {k : ℕ} (hk : k ≤ K) :
    ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
        clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ ≤
      4 * η_l ^ 2 * (K : ℝ) ^ 2 * (σ_l ^ 2 + B ^ 2) := by
  have hdiff_int : MeasureTheory.Integrable
      (fun ω ↦ ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
        clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2) μ :=
    ((memLp_localIterModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t i k).sub
      (memLp_clientModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t i)).norm.integrable_sq
  have hprev_int : MeasureTheory.Integrable
      (fun ω ↦ ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2) μ :=
    (memLp_prevDualVar W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t i).norm.integrable_sq
  have hterm_int : ∀ j, MeasureTheory.Integrable
      (fun ω ↦ 2 * ‖g ω t i j‖ ^ 2 + 2 * ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2) μ :=
    fun j ↦ ((hStoch.memLp_g t i j).norm.integrable_sq.const_mul 2).add (hprev_int.const_mul 2)
  have hdom_int : MeasureTheory.Integrable
      (fun ω ↦ η_l ^ 2 * (k : ℝ) * ∑ j ∈ Finset.range k,
        (2 * ‖g ω t i j‖ ^ 2 + 2 * ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2)) μ :=
    (MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int j).const_mul (η_l ^ 2 * (k : ℝ))
  have hint_le := MeasureTheory.integral_mono hdiff_int hdom_int fun ω ↦ by
    rw [localIterModel_def]
    exact norm_localPrimalIter_sub_init_sq_le hη.le hlam hle _ _ _ k
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun j _ ↦ hterm_int j] at hint_le
  have hsum_le :
      ∑ j ∈ Finset.range k,
          ∫ ω, (2 * ‖g ω t i j‖ ^ 2 + 2 * ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2) ∂μ ≤
        (k : ℝ) * (4 * (σ_l ^ 2 + B ^ 2)) := by
    calc
      ∑ j ∈ Finset.range k,
          ∫ ω, (2 * ‖g ω t i j‖ ^ 2 + 2 * ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2) ∂μ
        ≤ ∑ _j ∈ Finset.range k, (4 * (σ_l ^ 2 + B ^ 2)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [MeasureTheory.integral_add ((hStoch.memLp_g t i j).norm.integrable_sq.const_mul 2)
            (hprev_int.const_mul 2), MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul]
          have hg_le := integral_norm_stochGrad_sq_le hStoch hGrad t i j
          have hprev_le := integral_norm_prevDualVar_sq_le W hStoch hGrad hη hlam hle hK t i
          linarith
      _ = (k : ℝ) * (4 * (σ_l ^ 2 + B ^ 2)) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hk_le : (k : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk) 2
  have h1 : η_l ^ 2 * (k : ℝ) *
      ∑ j ∈ Finset.range k,
        ∫ ω, (2 * ‖g ω t i j‖ ^ 2 + 2 * ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2) ∂μ ≤
      4 * η_l ^ 2 * (k : ℝ) ^ 2 * (σ_l ^ 2 + B ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (sq_nonneg η_l) (Nat.cast_nonneg k))
    linarith
  have h2 : 4 * η_l ^ 2 * (k : ℝ) ^ 2 * (σ_l ^ 2 + B ^ 2) ≤
      4 * η_l ^ 2 * (K : ℝ) ^ 2 * (σ_l ^ 2 + B ^ 2) := by
    have hpos : 0 ≤ 4 * η_l ^ 2 * (σ_l ^ 2 + B ^ 2) := by positivity
    nlinarith
  exact hint_le.trans (h1.trans h2)

/-- Bounded local primal error at step $k \le K$ (Appendix Lemma 7):
$\frac{1}{m}\sum_{i=1}^m \mathbb{E}\|x_{i,k}^t - x_i^t\|^2 \le 16\eta_l^2 K^2 C_0(t)$. -/
theorem avg_integral_norm_localIterModel_sub_clientModel_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {W : Matrix (Fin m) (Fin m) ℝ} {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} (σ_g : ℝ) {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K)
    (t : ℕ) {k : ℕ} (hk : k ≤ K) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
          clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ ≤
      16 * η_l ^ 2 * (K : ℝ) ^ 2 * localDriftBoundC0 μ W η_l lam K gradF x₀ g σ_g σ_l B t := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have havg : (m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
        clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ ≤
      4 * η_l ^ 2 * (K : ℝ) ^ 2 * (σ_l ^ 2 + B ^ 2) := by
    calc
      (m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
             clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ
        ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (4 * η_l ^ 2 * (K : ℝ) ^ 2 * (σ_l ^ 2 + B ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦
              integral_norm_localIterModel_sub_clientModel_sq_le
                hStoch hGrad hη hlam hle hK t i hk)
            (inv_nonneg.mpr hm_pos.le)
      _ = 4 * η_l ^ 2 * (K : ℝ) ^ 2 * (σ_l ^ 2 + B ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne']
  have hC0 := le_localDriftBoundC0 μ W η_l lam K gradF x₀ g σ_g σ_l B t
  have hnonneg : 0 ≤ η_l ^ 2 * (K : ℝ) ^ 2 := by positivity
  have hSB_nonneg : 0 ≤ σ_l ^ 2 + B ^ 2 := by positivity
  nlinarith

/-- Bounded $\gamma_k / \gamma$-weighted local primal error (Appendix Lemma 6):
$\frac{1}{m}\sum_{i=1}^m \sum_{k=0}^{K-1} \frac{\gamma_k}{\gamma}
\mathbb{E}\|x_{i,k}^t - x_i^t\|^2 \le 16\eta_l^2 K^2 C_0(t)$. -/
theorem weighted_avg_integral_norm_localIterModel_sub_clientModel_sq_le
    {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {W : Matrix (Fin m) (Fin m) ℝ} {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} (σ_g : ℝ) {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (localWeight η_l lam K k / totalWeight η_l lam K) *
          ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
            clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ ≤
      16 * η_l ^ 2 * (K : ℝ) ^ 2 * localDriftBoundC0 μ W η_l lam K gradF x₀ g σ_g σ_l B t := by
  set γ := totalWeight η_l lam K
  set Bnd := 16 * η_l ^ 2 * (K : ℝ) ^ 2 * localDriftBoundC0 μ W η_l lam K gradF x₀ g σ_g σ_l B t
  have hγ_pos : 0 < γ := totalWeight_pos hη hlam hle hK
  have hswap : (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ k ∈ Finset.range K,
        (localWeight η_l lam K k / γ) *
          ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
            clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ =
      ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) *
        ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
            clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm]
  rw [hswap]
  calc
    ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) *
        ((m : ℝ)⁻¹ * ∑ i : Fin m,
          ∫ ω, ‖localIterModel W η_l lam K (x₀ ω) (g ω) t i k -
            clientModel W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ)
      ≤ ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) * Bnd := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (avg_integral_norm_localIterModel_sub_clientModel_sq_le σ_g hStoch hGrad hη hlam hle hK
            t (Nat.le_of_lt (Finset.mem_range.mp hk))) ?_
        exact div_nonneg (localWeight_nonneg hη.le hlam hle K k) hγ_pos.le
    _ = Bnd := by
        dsimp only [γ]
        rw [← Finset.sum_mul, sum_localWeight_div_totalWeight hγ_pos.ne', one_mul]

/-! ### Appendix Lemma 8: Decentralized Consensus Drift -/

/-- Consensus drift constant
$C_2 = 16\eta_l^2 K^2 (3\sigma_g^2 + 2\sigma_l^2 + 4B^2) + \lambda^2 (\sigma_l^2 + B^2)$. -/
noncomputable def consensusDriftBoundC2 (η_l lam : ℝ) (K : ℕ) (σ_g σ_l B : ℝ) : ℝ :=
  16 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) +
    lam ^ 2 * (σ_l ^ 2 + B ^ 2)

theorem consensusDriftBoundC2_def (η_l lam : ℝ) (K : ℕ) (σ_g σ_l B : ℝ) :
    consensusDriftBoundC2 η_l lam K σ_g σ_l B =
      16 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) +
        lam ^ 2 * (σ_l ^ 2 + B ^ 2) := by rfl

theorem consensusDriftBoundC2_nonneg (η_l lam : ℝ) (K : ℕ) (σ_g σ_l B : ℝ) :
    0 ≤ consensusDriftBoundC2 η_l lam K σ_g σ_l B := by
  rw [consensusDriftBoundC2_def]; positivity

/-- Gossip aggregation with a gossip matrix is non-expansive on client-wise $L^2$ norms:
$\sum_{i=1}^m \|(\mathbf{W} U)_i\|^2 \le \sum_{i=1}^m \|U_i\|^2$. -/
theorem IsGossipMatrix.sum_norm_gossipUpdate_sq_le {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) (U : Fin m → E) :
    ∑ i : Fin m, ‖gossipUpdate W U i‖ ^ 2 ≤ ∑ i : Fin m, ‖U i‖ ^ 2 := by
  have hrow_le : ∀ i : Fin m, ‖gossipUpdate W U i‖ ^ 2 ≤ ∑ l : Fin m, W i l * ‖U l‖ ^ 2 := by
    intro i
    have htri : ‖gossipUpdate W U i‖ ≤ ∑ l : Fin m, W i l * ‖U l‖ := by
      rw [gossipUpdate_def]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ ↦ ?_))
      rw [norm_smul, Real.norm_of_nonneg (hW.entry_nonneg i l)]
    have hcs : (∑ l : Fin m, W i l * ‖U l‖) ^ 2 ≤
        (∑ l : Fin m, W i l) * (∑ l : Fin m, W i l * ‖U l‖ ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun l : Fin m ↦ Real.sqrt (W i l)) (fun l : Fin m ↦ Real.sqrt (W i l) * ‖U l‖)
      have hL : ∑ l : Fin m, Real.sqrt (W i l) * (Real.sqrt (W i l) * ‖U l‖) =
          ∑ l : Fin m, W i l * ‖U l‖ :=
        Finset.sum_congr rfl fun l _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt (hW.entry_nonneg i l)]
      have hR1 : ∑ l : Fin m, Real.sqrt (W i l) ^ 2 = ∑ l : Fin m, W i l :=
        Finset.sum_congr rfl fun l _ ↦ Real.sq_sqrt (hW.entry_nonneg i l)
      have hR2 : ∑ l : Fin m, (Real.sqrt (W i l) * ‖U l‖) ^ 2 =
          ∑ l : Fin m, W i l * ‖U l‖ ^ 2 :=
        Finset.sum_congr rfl fun l _ ↦ by rw [mul_pow, Real.sq_sqrt (hW.entry_nonneg i l)]
      rwa [hL, hR1, hR2] at h1
    rw [hW.row_sum_eq_one i, one_mul] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  calc
    ∑ i : Fin m, ‖gossipUpdate W U i‖ ^ 2
      ≤ ∑ i : Fin m, ∑ l : Fin m, W i l * ‖U l‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow_le i
    _ = ∑ l : Fin m, (∑ i : Fin m, W i l) * ‖U l‖ ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_mul]
    _ = ∑ l : Fin m, ‖U l‖ ^ 2 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hW.col_sum_eq_one l, one_mul]

private theorem completeConsensus_mul_pow {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) (k : ℕ) :
    Matrix.completeConsensus (Fin m) * W ^ k = Matrix.completeConsensus (Fin m) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mul_assoc, hW.completeConsensus_mul, ih]

private theorem gossipUpdate_finset_sum {ι : Type*} {m : ℕ} {E : Type*}
    [AddCommMonoid E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (s : Finset ι) (v : ι → Fin m → E) :
    gossipUpdate W (∑ j ∈ s, v j) = ∑ j ∈ s, gossipUpdate W (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp_rw [Finset.sum_insert ha, gossipUpdate_add, ih]

private theorem clientModel_eq_gossipUpdate_pow_sub_sum {m : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (x₀ : Fin m → E) (g : ℕ → Fin m → ℕ → E) (t : ℕ) :
    clientModel W η_l lam K x₀ g t =
      gossipUpdate (W ^ t) x₀ -
        ∑ j ∈ Finset.range t,
          gossipUpdate (W ^ (t - 1 - j))
            (gossipUpdate W (clientModel W η_l lam K x₀ g j - preCommVar W η_l lam K x₀ g j)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let ζ : ℕ → Fin m → E := fun j ↦
      gossipUpdate W (clientModel W η_l lam K x₀ g j - preCommVar W η_l lam K x₀ g j)
    have hstep : clientModel W η_l lam K x₀ g (t + 1) =
        gossipUpdate W (clientModel W η_l lam K x₀ g t) - ζ t := by
      rw [clientModel_succ]
      dsimp only [ζ]
      rw [← gossipUpdate_sub]
      congr 1; module
    rw [hstep, ih, gossipUpdate_sub, gossipUpdate_comp, ← pow_succ',
      gossipUpdate_finset_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, gossipUpdate_one]
    have hsum : ∑ j ∈ Finset.range t,
          gossipUpdate W (gossipUpdate (W ^ (t - 1 - j)) (ζ j)) =
        ∑ j ∈ Finset.range t, gossipUpdate (W ^ (t - j)) (ζ j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < t := Finset.mem_range.mp hj
      have hexp : t - j = (t - 1 - j) + 1 := by omega
      rw [gossipUpdate_comp, hexp, pow_succ']
    rw [hsum]
    module

private theorem clientModel_sub_avgModel_eq_sum {m : ℕ} [NeZero m] {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) (η_l lam : ℝ) (K : ℕ)
    {x₀ : Fin m → E} (hx₀ : ∀ i j : Fin m, x₀ i = x₀ j)
    (g : ℕ → Fin m → ℕ → E) (t : ℕ) :
    (fun i : Fin m ↦ clientModel W η_l lam K x₀ g t i - avgModel W η_l lam K x₀ g t) =
      -∑ j ∈ Finset.range t,
        gossipUpdate (W ^ (t - 1 - j) - Matrix.completeConsensus (Fin m))
          (gossipUpdate W (clientModel W η_l lam K x₀ g j - preCommVar W η_l lam K x₀ g j)) := by
  let X := clientModel W η_l lam K x₀ g t
  let ζ : ℕ → Fin m → E := fun j ↦
    gossipUpdate W (clientModel W η_l lam K x₀ g j - preCommVar W η_l lam K x₀ g j)
  have hLHS : (fun i : Fin m ↦ X i - avgModel W η_l lam K x₀ g t) =
      gossipUpdate (1 - Matrix.completeConsensus (Fin m)) X := by
    ext i
    rw [gossipUpdate_sub_left, Pi.sub_apply, gossipUpdate_one, gossipUpdate_completeConsensus,
      avgModel_def]
  have hx₀_const : ∀ u : Fin m, x₀ = fun _ ↦ x₀ u := fun u ↦ funext fun i ↦ hx₀ i u
  have hx₀_inv : gossipUpdate W x₀ = x₀ := by
    ext i; rw [gossipUpdate_def]
    simp_rw [hx₀ _ i, ← Finset.sum_smul, hW.row_sum_eq_one i, one_smul]
  have hx₀_pow : ∀ n : ℕ, gossipUpdate (W ^ n) x₀ = x₀ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← gossipUpdate_comp, ih, hx₀_inv]
  have hx₀_proj :
      gossipUpdate (1 - Matrix.completeConsensus (Fin m)) (gossipUpdate (W ^ t) x₀) = 0 := by
    rw [hx₀_pow t]
    ext i
    rw [gossipUpdate_sub_left, Pi.sub_apply, gossipUpdate_one, gossipUpdate_completeConsensus]
    have hmean : clientMean x₀ = x₀ i := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      rw [clientMean_def]
      simp_rw [hx₀ _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
    rw [hmean, sub_self, Pi.zero_apply]
  have hterm : ∀ j : ℕ,
      gossipUpdate (1 - Matrix.completeConsensus (Fin m))
        (gossipUpdate (W ^ (t - 1 - j)) (ζ j)) =
        gossipUpdate (W ^ (t - 1 - j) - Matrix.completeConsensus (Fin m)) (ζ j) := fun j ↦ by
    rw [gossipUpdate_comp, Matrix.sub_mul, Matrix.one_mul, completeConsensus_mul_pow hW]
  rw [hLHS]
  change gossipUpdate (1 - Matrix.completeConsensus (Fin m))
    (clientModel W η_l lam K x₀ g t) = _
  rw [clientModel_eq_gossipUpdate_pow_sub_sum W η_l lam K x₀ g t, gossipUpdate_sub,
    hx₀_proj, zero_sub, gossipUpdate_finset_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hterm j

private theorem sqrt_sum_norm_sum_le {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {m : ℕ} (v : ι → Fin m → E) :
    Real.sqrt (∑ i : Fin m, ‖∑ j ∈ s, v j i‖ ^ 2) ≤
      ∑ j ∈ s, Real.sqrt (∑ i : Fin m, ‖v j i‖ ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hpair : ∀ x y : Fin m → E,
        Real.sqrt (∑ i : Fin m, ‖x i + y i‖ ^ 2) ≤
          Real.sqrt (∑ i : Fin m, ‖x i‖ ^ 2) + Real.sqrt (∑ i : Fin m, ‖y i‖ ^ 2) := by
      intro x y
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hcs : ∑ i : Fin m, ‖x i‖ * ‖y i‖ ≤
          Real.sqrt (∑ i : Fin m, ‖x i‖ ^ 2) * Real.sqrt (∑ i : Fin m, ‖y i‖ ^ 2) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun i ↦ ‖x i‖) (fun i ↦ ‖y i‖)
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
      have hpt : ∀ i : Fin m, ‖x i + y i‖ ^ 2 ≤ ‖x i‖ ^ 2 + 2 * (‖x i‖ * ‖y i‖) + ‖y i‖ ^ 2 :=
        fun i ↦ by
        have htri : ‖x i + y i‖ ≤ ‖x i‖ + ‖y i‖ := norm_add_le _ _
        calc
          ‖x i + y i‖ ^ 2 ≤ (‖x i‖ + ‖y i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = ‖x i‖ ^ 2 + 2 * (‖x i‖ * ‖y i‖) + ‖y i‖ ^ 2 := by ring
      calc
        ∑ i : Fin m, ‖x i + y i‖ ^ 2
          ≤ ∑ i : Fin m, (‖x i‖ ^ 2 + 2 * (‖x i‖ * ‖y i‖) + ‖y i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
        _ = (∑ i : Fin m, ‖x i‖ ^ 2) + 2 * (∑ i : Fin m, ‖x i‖ * ‖y i‖) +
              (∑ i : Fin m, ‖y i‖ ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (∑ i : Fin m, ‖x i‖ ^ 2) +
              2 * (Real.sqrt (∑ i : Fin m, ‖x i‖ ^ 2) * Real.sqrt (∑ i : Fin m, ‖y i‖ ^ 2)) +
              (∑ i : Fin m, ‖y i‖ ^ 2) := by linarith
        _ = (Real.sqrt (∑ i : Fin m, ‖x i‖ ^ 2) + Real.sqrt (∑ i : Fin m, ‖y i‖ ^ 2)) ^ 2 := by
            rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            ring
    exact (hpair (v a) (fun i ↦ ∑ j ∈ s, v j i)).trans (add_le_add le_rfl ih)

private theorem sum_pow_le_inv_one_sub {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ < 1) (t : ℕ) :
    ∑ k ∈ Finset.range t, ψ ^ k ≤ (1 - ψ)⁻¹ := by
  have hmul : (1 - ψ) * ∑ k ∈ Finset.range t, ψ ^ k = 1 - ψ ^ t := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hle : (1 - ψ) * ∑ k ∈ Finset.range t, ψ ^ k ≤ 1 := by
    rw [hmul]; linarith [pow_nonneg h0 t]
  have hpos : 0 < 1 - ψ := sub_pos.mpr h1
  have hinv := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, mul_one] at hinv

private theorem integral_mono_add {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {f g₁ g₂ : Ω → ℝ} (hf : MeasureTheory.Integrable f μ)
    (hg₁ : MeasureTheory.Integrable g₁ μ) (hg₂ : MeasureTheory.Integrable g₂ μ)
    (hpt : ∀ ω, f ω ≤ g₁ ω + g₂ ω) :
    ∫ ω, f ω ∂μ ≤ (∫ ω, g₁ ω ∂μ) + ∫ ω, g₂ ω ∂μ :=
  (MeasureTheory.integral_mono hf (hg₁.add hg₂) hpt).trans_eq (MeasureTheory.integral_add hg₁ hg₂)

/-- Bounded decentralized consensus drift (Appendix Lemma 8): under
consensus initialization,
$\frac{1}{m}\sum_{i=1}^m \mathbb{E}\|x_i^t - \overline{x^t}\|^2 \le \frac{2 C_2}{(1 - \psi)^2}$. -/
theorem avg_integral_norm_clientModel_sub_avgModel_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    (hx₀_cons : ∀ ω (i j : Fin m), x₀ ω i = x₀ ω j)
    {xEval g : Ω → ℕ → Fin m → ℕ → E} (σ_g : ℝ) {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖clientModel W η_l lam K (x₀ ω) (g ω) t i -
          avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ ≤
      2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B / (1 - spectralRadiusPsi hW) ^ 2 := by
  let ψ := spectralRadiusPsi hW
  have hψ0 : 0 ≤ ψ := spectralRadiusPsi_nonneg hW
  have hψ1 : ψ < 1 := spectralRadiusPsi_lt_one hW
  have hgap : 0 < 1 - ψ := sub_pos.mpr hψ1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  let D : ℕ → Ω → Fin m → E := fun j ω ↦
    clientModel W η_l lam K (x₀ ω) (g ω) j - preCommVar W η_l lam K (x₀ ω) (g ω) j
  let ζ : ℕ → Ω → Fin m → E := fun j ω ↦ gossipUpdate W (D j ω)
  have hpt : ∀ ω,
      ∑ i : Fin m,
        ‖clientModel W η_l lam K (x₀ ω) (g ω) t i - avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ≤
        (1 - ψ)⁻¹ * ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) * ∑ i : Fin m, ‖D j ω i‖ ^ 2 := by
    intro ω
    have heq := clientModel_sub_avgModel_eq_sum hW η_l lam K (hx₀_cons ω) (g ω) t
    have hnorm_eq :
        ∑ i : Fin m,
          ‖clientModel W η_l lam K (x₀ ω) (g ω) t i - avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 =
          ∑ i : Fin m, ‖∑ j ∈ Finset.range t,
            gossipUpdate (W ^ (t - 1 - j) - Matrix.completeConsensus (Fin m)) (ζ j ω) i‖ ^ 2 :=
      by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := congr_fun heq i
      dsimp only [ζ]
      simp only [Pi.neg_apply, Finset.sum_apply] at hi
      rw [hi, norm_neg]
    have htri :
        Real.sqrt (∑ i : Fin m, ‖∑ j ∈ Finset.range t,
          gossipUpdate (W ^ (t - 1 - j) - Matrix.completeConsensus (Fin m)) (ζ j ω) i‖ ^ 2) ≤
          ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) * Real.sqrt (∑ i : Fin m, ‖ζ j ω i‖ ^ 2) := by
      refine (sqrt_sum_norm_sum_le (Finset.range t) _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      exact sqrt_sum_norm_gossipUpdate_pow_sub_completeConsensus_sq_le hW (t - 1 - j) (ζ j ω)
    have hsq :
        ∑ i : Fin m, ‖∑ j ∈ Finset.range t,
          gossipUpdate (W ^ (t - 1 - j) - Matrix.completeConsensus (Fin m)) (ζ j ω) i‖ ^ 2 ≤
          (∑ j ∈ Finset.range t, ψ ^ (t - 1 - j)) *
            ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) * ∑ i : Fin m, ‖ζ j ω i‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
        (fun j ↦ Real.sqrt (ψ ^ (t - 1 - j)))
        (fun j ↦ Real.sqrt (ψ ^ (t - 1 - j)) * Real.sqrt (∑ i : Fin m, ‖ζ j ω i‖ ^ 2))
      have hL : ∑ j ∈ Finset.range t,
            Real.sqrt (ψ ^ (t - 1 - j)) *
              (Real.sqrt (ψ ^ (t - 1 - j)) * Real.sqrt (∑ i : Fin m, ‖ζ j ω i‖ ^ 2)) =
          ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) * Real.sqrt (∑ i : Fin m, ‖ζ j ω i‖ ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hψ0 _)]
      have hR1 : ∑ j ∈ Finset.range t, Real.sqrt (ψ ^ (t - 1 - j)) ^ 2 =
          ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) :=
        Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (pow_nonneg hψ0 _)
      have hR2 : ∑ j ∈ Finset.range t,
            (Real.sqrt (ψ ^ (t - 1 - j)) * Real.sqrt (∑ i : Fin m, ‖ζ j ω i‖ ^ 2)) ^ 2 =
          ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) * ∑ i : Fin m, ‖ζ j ω i‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_pow, Real.sq_sqrt (pow_nonneg hψ0 _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [hL, hR1, hR2] at hcs
      exact h1.trans hcs
    have hgeom : ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) ≤ (1 - ψ)⁻¹ := by
      have href : ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) = ∑ k ∈ Finset.range t, ψ ^ k :=
        Finset.sum_range_reflect (fun k ↦ ψ ^ k) t
      rw [href]
      exact sum_pow_le_inv_one_sub hψ0 hψ1 t
    have hzeta_le : ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) * ∑ i : Fin m, ‖ζ j ω i‖ ^ 2 ≤
        ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) * ∑ i : Fin m, ‖D j ω i‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (hW.sum_norm_gossipUpdate_sq_le (D j ω)) (pow_nonneg hψ0 _)
    have hnonneg2 : 0 ≤ ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) * ∑ i : Fin m, ‖ζ j ω i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hψ0 _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc
      ∑ i : Fin m,
          ‖clientModel W η_l lam K (x₀ ω) (g ω) t i - avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2
        = ∑ i : Fin m, ‖∑ j ∈ Finset.range t,
            gossipUpdate (W ^ (t - 1 - j) - Matrix.completeConsensus (Fin m)) (ζ j ω) i‖ ^ 2 :=
            hnorm_eq
      _ ≤ (∑ j ∈ Finset.range t, ψ ^ (t - 1 - j)) *
            ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) * ∑ i : Fin m, ‖ζ j ω i‖ ^ 2 := hsq
      _ ≤ (1 - ψ)⁻¹ * ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) * ∑ i : Fin m, ‖ζ j ω i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hgeom hnonneg2
      _ ≤ (1 - ψ)⁻¹ * ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) * ∑ i : Fin m, ‖D j ω i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hzeta_le (inv_nonneg.mpr hgap.le)
  have hLHS_int : ∀ i : Fin m, MeasureTheory.Integrable
      (fun ω ↦ ‖clientModel W η_l lam K (x₀ ω) (g ω) t i -
        avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2) μ := fun i ↦
    ((memLp_clientModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t i).sub
      (memLp_avgModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t)).norm.integrable_sq
  have hD_int : ∀ j (i : Fin m), MeasureTheory.Integrable (fun ω ↦ ‖D j ω i‖ ^ 2) μ :=
    fun j i ↦
      ((memLp_clientModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g j i).sub
        (memLp_preCommVar W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g j i)).norm.integrable_sq
  have hRHS_int : MeasureTheory.Integrable
      (fun ω ↦ (1 - ψ)⁻¹ * ∑ j ∈ Finset.range t,
        ψ ^ (t - 1 - j) * ∑ i : Fin m, ‖D j ω i‖ ^ 2) μ :=
    (MeasureTheory.integrable_finsetSum _ fun j _ ↦
      (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hD_int j i).const_mul _).const_mul _
  have hint_mono := MeasureTheory.integral_mono
    (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hLHS_int i) hRHS_int hpt
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hLHS_int i,
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun j _ ↦
      (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hD_int j i).const_mul _] at hint_mono
  have hD_bound : ∀ j, (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖D j ω i‖ ^ 2 ∂μ ≤
      2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B := by
    intro j
    have hlocal_int : ∀ i : Fin m, MeasureTheory.Integrable
        (fun ω ↦ ‖localIterModel W η_l lam K (x₀ ω) (g ω) j i K -
          clientModel W η_l lam K (x₀ ω) (g ω) j i‖ ^ 2) μ := fun i ↦
      ((memLp_localIterModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g j i K).sub
        (memLp_clientModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g j i)).norm.integrable_sq
    have hprev_int : ∀ i : Fin m, MeasureTheory.Integrable
        (fun ω ↦ ‖prevDualVar W η_l lam K (x₀ ω) (g ω) j i‖ ^ 2) μ := fun i ↦
      (memLp_prevDualVar W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g j i).norm.integrable_sq
    have hi_le : ∀ i : Fin m,
        ∫ ω, ‖D j ω i‖ ^ 2 ∂μ ≤
          2 * (4 * η_l ^ 2 * (K : ℝ) ^ 2 * (σ_l ^ 2 + B ^ 2)) +
            2 * lam ^ 2 * (σ_l ^ 2 + B ^ 2) := by
      intro i
      have hpt_i : ∀ ω, ‖D j ω i‖ ^ 2 ≤
          2 * ‖localIterModel W η_l lam K (x₀ ω) (g ω) j i K -
              clientModel W η_l lam K (x₀ ω) (g ω) j i‖ ^ 2 +
            2 * lam ^ 2 * ‖prevDualVar W η_l lam K (x₀ ω) (g ω) j i‖ ^ 2 := fun ω ↦ by
        have hEq : D j ω i =
            -(localIterModel W η_l lam K (x₀ ω) (g ω) j i K -
                clientModel W η_l lam K (x₀ ω) (g ω) j i) +
              lam • prevDualVar W η_l lam K (x₀ ω) (g ω) j i := by
          dsimp only [D]
          rw [Pi.sub_apply, preCommVar_def, preCommModel_def]
          module
        rw [hEq]
        refine (norm_add_sq_le_two_mul_add_two_mul _ _).trans_eq ?_
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
        ring
      have hint_i := integral_mono_add (hD_int j i)
        ((hlocal_int i).const_mul 2) ((hprev_int i).const_mul (2 * lam ^ 2)) hpt_i
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hint_i
      have h1 := integral_norm_localIterModel_sub_clientModel_sq_le (W := W)
        hStoch hGrad hη hlam hle hK j i (le_refl K)
      have h2 := integral_norm_prevDualVar_sq_le W hStoch hGrad hη hlam hle hK j i
      have hlam2 : 0 ≤ 2 * lam ^ 2 := by positivity
      have h2' := mul_le_mul_of_nonneg_left h2 hlam2
      linarith
    have hsum_le : (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖D j ω i‖ ^ 2 ∂μ ≤
        2 * (4 * η_l ^ 2 * (K : ℝ) ^ 2 * (σ_l ^ 2 + B ^ 2)) +
          2 * lam ^ 2 * (σ_l ^ 2 + B ^ 2) := by
      calc
        (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖D j ω i‖ ^ 2 ∂μ
          ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m,
              (2 * (4 * η_l ^ 2 * (K : ℝ) ^ 2 * (σ_l ^ 2 + B ^ 2)) +
                2 * lam ^ 2 * (σ_l ^ 2 + B ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi_le i)
              (inv_nonneg.mpr hm_pos.le)
        _ = 2 * (4 * η_l ^ 2 * (K : ℝ) ^ 2 * (σ_l ^ 2 + B ^ 2)) +
              2 * lam ^ 2 * (σ_l ^ 2 + B ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    have hsb : σ_l ^ 2 + B ^ 2 ≤ 3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2 := by
      have h1 : 0 ≤ σ_g ^ 2 := sq_nonneg _
      have h2 : 0 ≤ σ_l ^ 2 := sq_nonneg _
      have h3 : 0 ≤ B ^ 2 := sq_nonneg _
      linarith
    have hC2_expand : 2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B =
        2 * (16 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2)) +
          2 * lam ^ 2 * (σ_l ^ 2 + B ^ 2) := by
      rw [consensusDriftBoundC2_def]; ring
    have hstep_le : 4 * η_l ^ 2 * (K : ℝ) ^ 2 * (σ_l ^ 2 + B ^ 2) ≤
        16 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) := by
      have hpos1 : 0 ≤ η_l ^ 2 * (K : ℝ) ^ 2 := by positivity
      have hpos2 : 0 ≤ σ_l ^ 2 + B ^ 2 := by positivity
      nlinarith
    linarith
  have hterm_eq : ∀ j,
      ∫ ω, ψ ^ (t - 1 - j) * ∑ i : Fin m, ‖D j ω i‖ ^ 2 ∂μ =
        ψ ^ (t - 1 - j) * ∑ i : Fin m, ∫ ω, ‖D j ω i‖ ^ 2 ∂μ := fun j ↦ by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i _ ↦ hD_int j i]
  have hgeom : ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) ≤ (1 - ψ)⁻¹ := by
    have href : ∑ j ∈ Finset.range t, ψ ^ (t - 1 - j) = ∑ k ∈ Finset.range t, ψ ^ k :=
      Finset.sum_range_reflect (fun k ↦ ψ ^ k) t
    rw [href]
    exact sum_pow_le_inv_one_sub hψ0 hψ1 t
  calc
    (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∫ ω, ‖clientModel W η_l lam K (x₀ ω) (g ω) t i -
          avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ
      ≤ (1 - ψ)⁻¹ * ∑ j ∈ Finset.range t,
          ψ ^ (t - 1 - j) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖D j ω i‖ ^ 2 ∂μ) := by
        have hmul := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hm_pos.le)
        refine hmul.trans_eq ?_
        rw [mul_left_comm (m : ℝ)⁻¹ (1 - ψ)⁻¹]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hterm_eq j, mul_left_comm]
    _ ≤ (1 - ψ)⁻¹ * ∑ j ∈ Finset.range t,
          ψ ^ (t - 1 - j) * (2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hD_bound j) (pow_nonneg hψ0 _)) (inv_nonneg.mpr hgap.le)
    _ = (1 - ψ)⁻¹ * ((∑ j ∈ Finset.range t, ψ ^ (t - 1 - j)) *
          (2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B)) := by rw [← Finset.sum_mul]
    _ ≤ (1 - ψ)⁻¹ * ((1 - ψ)⁻¹ * (2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hgeom
            (mul_nonneg (by norm_num) (consensusDriftBoundC2_nonneg _ _ _ _ _ _)))
          (inv_nonneg.mpr hgap.le)
    _ = 2 * consensusDriftBoundC2 η_l lam K σ_g σ_l B / (1 - ψ) ^ 2 := by
        rw [div_eq_mul_inv, ← inv_pow]; ring

/-! ### Appendix Lemma 10: Auxiliary Sequence Deviation Bound -/

/-- Expected squared deviation between the auxiliary sequence $w^t$ and the client average
$\overline{x^t}$ (Appendix Lemma 10):
$\mathbb{E}\|w^t - \overline{x^t}\|^2 \le
2\lambda^2(\gamma - 1)^2\left(1 + \frac{(\gamma - 1)^2}{\gamma^2}\right)(\sigma_l^2 + B^2)$. -/
theorem integral_norm_auxSeqW_sub_avgModel_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {W : Matrix (Fin m) (Fin m) ℝ} (hcol : ∀ l : Fin m, ∑ i : Fin m, W i l = 1)
    {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ) :
    ∫ ω, ‖auxSeqW W η_l lam K (x₀ ω) (g ω) t -
        avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ ≤
      2 * lam ^ 2 * (totalWeight η_l lam K - 1) ^ 2 *
        (1 + (totalWeight η_l lam K - 1) ^ 2 / totalWeight η_l lam K ^ 2) * (σ_l ^ 2 + B ^ 2) := by
  set γ := totalWeight η_l lam K
  have hγ_pos : 0 < γ := totalWeight_pos hη hlam hle hK
  cases t with
  | zero =>
    simp only [auxSeqW_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, MeasureTheory.integral_zero]
    have hsb : 0 ≤ σ_l ^ 2 + B ^ 2 := by positivity
    positivity
  | succ s =>
    let u : Ω → E := fun ω ↦ clientMean (fun i ↦
      ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) • g ω s i k)
    let v : Ω → E := fun ω ↦ clientMean (prevDualVar W η_l lam K (x₀ ω) (g ω) s)
    have hrep : ∀ ω, auxSeqW W η_l lam K (x₀ ω) (g ω) (s + 1) -
        avgModel W η_l lam K (x₀ ω) (g ω) (s + 1) =
        -(lam * (1 - γ)) • u ω - (lam * ((1 - γ) ^ 2 / γ)) • v ω := fun ω ↦ by
      rw [auxSeqW_succ_eq_add_sub hcol η_l hlam.ne' K (x₀ ω) (g ω) s, add_sub_cancel_left,
        avgModel_succ_sub_eq hcol η_l hlam.ne' K (x₀ ω) (g ω) s]
      have hdual : dualVar W η_l lam K (x₀ ω) (g ω) s =
          (fun i ↦ (1 - γ) • prevDualVar W η_l lam K (x₀ ω) (g ω) s i) +
            (fun i ↦ γ • ∑ k ∈ Finset.range K,
              (localWeight η_l lam K k / γ) • g ω s i k) := by
        ext i
        rw [Pi.add_apply, dualVar_def, localIterModel_def]
        exact dualUpdate_localPrimalIter_eq_normalized η_l lam hlam.ne' hγ_pos.ne' _ _ _
      have hmean_dual : clientMean (dualVar W η_l lam K (x₀ ω) (g ω) s) =
          (1 - γ) • v ω + γ • u ω := by
        rw [hdual, clientMean_add, clientMean_smul, clientMean_smul]
      rw [hmean_dual, smul_neg, smul_smul, smul_add, smul_smul, smul_smul]
      have hc1 : (1 - γ) / γ * lam * (1 - γ) = lam * ((1 - γ) ^ 2 / γ) := by
        field_simp [hγ_pos.ne']
      have hc2 : (1 - γ) / γ * lam * γ = lam * (1 - γ) := by
        field_simp [hγ_pos.ne']
      rw [hc1, hc2, neg_add, sub_eq_add_neg]
      module
    have hpt : ∀ ω, ‖auxSeqW W η_l lam K (x₀ ω) (g ω) (s + 1) -
        avgModel W η_l lam K (x₀ ω) (g ω) (s + 1)‖ ^ 2 ≤
        2 * lam ^ 2 * (1 - γ) ^ 2 * ‖u ω‖ ^ 2 +
          2 * lam ^ 2 * ((1 - γ) ^ 2 / γ) ^ 2 * ‖v ω‖ ^ 2 := fun ω ↦ by
      rw [hrep ω]
      refine (norm_sub_sq_le_two_mul_add_two_mul _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs]
      ring
    have hdiff_int : MeasureTheory.Integrable
        (fun ω ↦ ‖auxSeqW W η_l lam K (x₀ ω) (g ω) (s + 1) -
          avgModel W η_l lam K (x₀ ω) (g ω) (s + 1)‖ ^ 2) μ :=
      ((memLp_auxSeqW W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g (s + 1)).sub
        (memLp_avgModel W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g (s + 1))).norm.integrable_sq
    have hu_lp : MeasureTheory.MemLp u 2 μ := by
      refine memLp_clientMean fun i ↦ MeasureTheory.memLp_finsetSum _ fun k _ ↦ ?_
      exact (hStoch.memLp_g s i k).const_smul (localWeight η_l lam K k / γ)
    have hu_int : MeasureTheory.Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ := hu_lp.norm.integrable_sq
    have hv_int : MeasureTheory.Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ :=
      (memLp_clientMean
        (memLp_prevDualVar W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g s)).norm.integrable_sq
    have hint_le := integral_mono_add hdiff_int
      (hu_int.const_mul (2 * lam ^ 2 * (1 - γ) ^ 2))
      (hv_int.const_mul (2 * lam ^ 2 * ((1 - γ) ^ 2 / γ) ^ 2)) hpt
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hint_le
    have hu_le : ∫ ω, ‖u ω‖ ^ 2 ∂μ ≤ σ_l ^ 2 + B ^ 2 :=
      integral_norm_clientMean_weighted_stochGrad_sq_le hStoch hGrad hη hlam hle hK s
    have hv_le : ∫ ω, ‖v ω‖ ^ 2 ∂μ ≤ σ_l ^ 2 + B ^ 2 :=
      integral_norm_clientMean_prevDualVar_sq_le W hStoch hGrad hη hlam hle hK s
    have h1 : 2 * lam ^ 2 * (1 - γ) ^ 2 * ∫ ω, ‖u ω‖ ^ 2 ∂μ ≤
        2 * lam ^ 2 * (1 - γ) ^ 2 * (σ_l ^ 2 + B ^ 2) :=
      mul_le_mul_of_nonneg_left hu_le (by positivity)
    have h2 : 2 * lam ^ 2 * ((1 - γ) ^ 2 / γ) ^ 2 * ∫ ω, ‖v ω‖ ^ 2 ∂μ ≤
        2 * lam ^ 2 * ((1 - γ) ^ 2 / γ) ^ 2 * (σ_l ^ 2 + B ^ 2) :=
      mul_le_mul_of_nonneg_left hv_le (by positivity)
    have hid : 2 * lam ^ 2 * (1 - γ) ^ 2 * (σ_l ^ 2 + B ^ 2) +
        2 * lam ^ 2 * ((1 - γ) ^ 2 / γ) ^ 2 * (σ_l ^ 2 + B ^ 2) =
        2 * lam ^ 2 * (γ - 1) ^ 2 * (1 + (γ - 1) ^ 2 / γ ^ 2) * (σ_l ^ 2 + B ^ 2) := by
      have hsq : (1 - γ) ^ 2 = (γ - 1) ^ 2 := by ring
      rw [hsq, div_pow, ← pow_mul]
      ring
    linarith

/-- Client-averaged form of Appendix Lemma 10:
$\frac{1}{m}\sum_{i=1}^m \mathbb{E}\|w^t - \overline{x^t}\|^2 \le
2\lambda^2(\gamma - 1)^2\left(1 + \frac{(\gamma - 1)^2}{\gamma^2}\right)(\sigma_l^2 + B^2)$. -/
theorem avg_integral_norm_auxSeqW_sub_avgModel_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {W : Matrix (Fin m) (Fin m) ℝ} (hcol : ∀ l : Fin m, ∑ i : Fin m, W i l = 1)
    {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ) :
    (m : ℝ)⁻¹ * ∑ _i : Fin m,
        ∫ ω, ‖auxSeqW W η_l lam K (x₀ ω) (g ω) t -
          avgModel W η_l lam K (x₀ ω) (g ω) t‖ ^ 2 ∂μ ≤
      2 * lam ^ 2 * (totalWeight η_l lam K - 1) ^ 2 *
        (1 + (totalWeight η_l lam K - 1) ^ 2 / totalWeight η_l lam K ^ 2) * (σ_l ^ 2 + B ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  exact integral_norm_auxSeqW_sub_avgModel_sq_le hcol hStoch hGrad hη hlam hle hK t

end Papers.arxiv_2308_08290
