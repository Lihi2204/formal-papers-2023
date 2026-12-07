module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06515.GeneralizationBound

/-!
# Convergence Rates, Universal Consistency, and Constrained Penalty Convergence

Formalizes Section 5 (line 426), Appendix B
Lemmas 6–7, and Appendix C Theorem 2 and
Corollary 2 of Bertsimas &
Villalobos Carballo, *"Multistage Stochastic Optimization via Kernels"* (`arXiv:2303.06515v1`).

## Main declarations & source correspondence
* Appendix B Lemma 6 (Eq. (44), lines 974–1007):
  `lemma6_sum_bound`, `lemma6_rate_conv_popMin`, `lemma6_rate_conv_avgIterate`,
  `rate_conv_smokEmpiricalMin` (with corrected $\|\mathbf{u}^\lambda - \mathbf{u}^0\|^2$ numerator).
* Section 5 Theorem 1 (lines 405–415) & Appendix C Theorem 2
  (lines 1026–1042): `theorem2_convergence_rate_penalized`,
  `theorem2_convergence_rate_bddBelow`, `theorem1_convergence_rate`,
  `theorem1_convergence_rate_bddBelow`.
* Section 5 Corollary 1 (lines 416–426):
  `inf_expectedLoss_eq_uncondExpectedCost`, `corollary1_l1_convergence`,
  `corollary1_convergence_in_probability`.
* Appendix B Lemma 7 (lines 1009–1021) & Appendix C Corollary 2
  (lines 1044–1085): `lemma7_constraintViolation_le`,
  `lemma7_constraintViolation_le_of_lower_bound`, `lemma7_tendsto_constraintViolation_zero`,
  `corollary2a_constraintViolation_eventually_lt`, `corollary2a_constraintViolation_tendsto_zero`,
  `corollary2b_penalized_l1_convergence`, `corollary2c_expected_cost_asymptotic_le`.

## Formalization Notes
* **Theorem 1 / Theorem 2 & Appendix B, Lemma 6 (lines 405–415, 978, 992–1004)**: Lemma 6 drops
  the exponent $2$ on $\|\mathbf{u}^\lambda - \mathbf{u}^0\|_{\mathcal{H}}^2$, prints $P_1$ for
  $P_2$, and compares $E^\lambda(\mathbf{u}^*_{\mathcal{S}})$ to the population minimum;
  `rate_conv_smokEmpiricalMin` bridges via `GeneralizationBound.lean`, and the uniform
  $\mathcal{O}(\eta/\lambda)$ forms (`theorem1_convergence_rate_bddBelow`,
  `theorem2_convergence_rate_bddBelow`) require bounded-below cost `E_star ≤ expectedLoss` and
  `lam ≤ 1` (without needing `η ≤ 1`).
* **Appendix B, Lemma 7 (line 1018)**: drops $-c_0$; `lemma7_constraintViolation_le_of_lower_bound`
  and `lemma7_constraintViolation_le` require only continuity of each $g_q$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open scoped BigOperators Topology NNReal

namespace Papers.arxiv_2303_06515

/-! ### 1. Appendix B Lemma 6: Expected Regret and Iterate Convergence -/

section Lemma6

private lemma fin_sum_castSucc_sub_succ : ∀ {N : ℕ} (f : Fin (N + 1) → ℝ),
    ∑ n : Fin N, (f n.castSucc - f n.succ) = f 0 - f (Fin.last N)
  | 0, f => by simp
  | k + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have ih := fin_sum_castSucc_sub_succ (fun j : Fin (k + 1) ↦ f j.castSucc)
      have hcongr : ∑ i : Fin k, (f i.castSucc.castSucc - f i.castSucc.succ) =
          ∑ i : Fin k,
            (f (i.castSucc : Fin (k + 1)).castSucc - f (i.succ : Fin (k + 1)).castSucc) :=
        Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hcongr, ih]; change f 0 - f (Fin.last k).castSucc + (f (Fin.last k).castSucc -
        f (Fin.last (k + 1))) = f 0 - f (Fin.last (k + 1)); ring

private lemma integrable_expectedLoss_smokEmpiricalMin {X : Type*} {T : ℕ} {W : Fin T → Type*}
    [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
    [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)]
    (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}
    {M : ℕ} {L_obj L_alg : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C_obj C_alg lam lam_alg η P₂ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hobj2 : Assumption2 L_obj C_obj) (hm_obj : ∀ v, Measurable (fun z ↦ L_obj v z))
    (hobj0 : Integrable (fun z ↦ L_obj 0 z) μ)
    (halg2 : Assumption2 L_alg C_alg) (halg3 : Assumption3 L_alg)
    (hm_alg : ∀ v, Measurable (fun z ↦ L_alg v z))
    (hlam_alg : 0 < lam_alg) (hη : 0 ≤ η) (hη_lam : η * lam_alg ≤ 1)
    (h0_norm : ‖(smokZeroInit (X := X) (W := W) H (r := r)).u‖ ≤ κ * C_alg / lam_alg) :
    Integrable (fun S : Fin (M + 1) → FullData X W ↦
      regExpectedLoss H L_obj μ lam
        (smokEmpiricalMin H L_alg lam_alg (fun _ ↦ η) (fun _ ↦ P₂ * η ^ 2)
          (smokZeroInit H) S))
      (Measure.pi fun _ : Fin (M + 1) ↦ μ) := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, _, _, hk_bdd⟩
  refine integrable_regExpectedLoss_of_norm_le (R := κ * C_alg / lam_alg) H hA1 hobj2 hm_obj hobj0
    lam (fun S ↦ ?_) (measurable_comp_smokEmpiricalMin H hA1 halg2 halg3 hm_alg lam_alg _ _
      (smokZeroInit H) (continuous_regExpectedLoss H hA1 hobj2 hm_obj hobj0 lam))
  rw [smokEmpiricalMin_def]
  exact lemma2b_iterate_norm_le H hκ (fun t m ↦ hk_bdd t (S m)) halg2 hlam_alg
    (fun _ ↦ hη) (fun _ ↦ hη_lam) h0_norm _

private lemma eventually_smok_schedule {lam : ℕ → ℝ} {P₁ : ℝ}
    (hlam_zero : Tendsto lam atTop (𝓝 0))
    (hlam_sqrt : Tendsto (fun N : ℕ ↦ lam (N + 1) * √(N + 1 : ℝ)) atTop atTop) :
    (∀ᶠ M in atTop, lam (M + 1) ≤ 1) ∧ (∀ᶠ M in atTop, P₁ ≤ lam (M + 1) * √(M + 1 : ℝ)) ∧
    (∀ᶠ M : ℕ in atTop, P₁ / √(M + 1 : ℝ) ≤ 1) := by
  have hrt : Tendsto (fun M : ℕ ↦ √((M : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨(hlam_zero.comp (tendsto_add_atTop_nat 1)).eventually (ge_mem_nhds one_pos),
    hlam_sqrt.eventually_ge_atTop P₁,
    (tendsto_const_nhds.div_atTop hrt).eventually (ge_mem_nhds one_pos)⟩

private lemma eventually_smok_rate_lt {lam : ℕ → ℝ}
    (hlam_sqrt : Tendsto (fun N : ℕ ↦ lam (N + 1) * √(N + 1 : ℝ)) atTop atTop) {K P₁ b : ℝ}
    (hb : 0 < b) : ∀ᶠ M : ℕ in atTop, K * ((P₁ / √(M + 1 : ℝ)) / lam (M + 1)) < b := by
  have ht : Tendsto (fun M : ℕ ↦ K * ((P₁ / √(M + 1 : ℝ)) / lam (M + 1))) atTop (𝓝 0) := by
    rw [show (fun M : ℕ ↦ K * ((P₁ / √(M + 1 : ℝ)) / lam (M + 1))) =
        fun M ↦ K * (P₁ / (lam (M + 1) * √(M + 1 : ℝ))) from
      funext fun M ↦ by rw [div_div, mul_comm √(M + 1 : ℝ) (lam (M + 1))]]
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hlam_sqrt)
  exact ht.eventually (gt_mem_nhds hb)

private lemma eventually_smok_norm_lt {lam : ℕ → ℝ} (hlam_zero : Tendsto lam atTop (𝓝 0))
    {s b : ℝ} (hb : 0 < b) : ∀ᶠ M in atTop, (lam (M + 1) / 2) * s < b :=
  (by simpa using ((hlam_zero.comp (tendsto_add_atTop_nat 1)).div_const 2).mul_const s :
    Tendsto (fun M : ℕ ↦ (lam (M + 1) / 2) * s) atTop (𝓝 0)).eventually (gt_mem_nhds hb)

private lemma smok_eta_schedule_step {X : Type*} {T : ℕ} {W : Fin T → Type*}
    (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] {r : Fin T → ℕ} {M : ℕ}
    {κ C P₁ lam_M : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hP₁ : 0 < P₁) (hlam : 0 < lam_M)
    (hlam1 : lam_M ≤ 1) (hsqrt : P₁ ≤ lam_M * √(M + 1 : ℝ)) :
    0 < P₁ / √(M + 1 : ℝ) ∧ (P₁ / √(M + 1 : ℝ)) * lam_M ≤ 1 ∧
    ‖(smokZeroInit (X := X) (W := W) H (r := r)).u‖ ≤ κ * C / lam_M := by
  have hrt : 0 < √(M + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨div_pos hP₁ hrt, ?_, by rw [smokZeroInit_u, norm_zero]; positivity⟩
  rw [div_mul_eq_mul_div, div_le_one hrt]; nlinarith

private lemma integrable_regExpectedLoss_smokIterate_sub {X : Type*} {T : ℕ} {W : Fin T → Type*}
    [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
    [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)]
    (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}
    {N : ℕ} {L : DecisionVec T r → FullData X W → ℝ} {μ : Measure (FullData X W)}
    [IsProbabilityMeasure μ] {κ C lam : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hL2 : Assumption2 L C) (hL3 : Assumption3 L) (hmeas : ∀ v, Measurable (fun z ↦ L v z))
    (hL0 : Integrable (fun z ↦ L 0 z) μ) (hlam : 0 < lam) {η ε : Fin N → ℝ}
    (hη0 : ∀ n, 0 ≤ η n) (hη1 : ∀ n, η n * lam ≤ 1) {it₀ : SMOKIterate X W H r}
    (hit₀_norm : ‖it₀.u‖ ≤ κ * C / lam) (k : Fin (N + 1)) (c_off : ℝ) :
    Integrable (fun S : Fin N → FullData X W ↦
      regExpectedLoss H L μ lam (smokIterate H L lam η ε it₀ S k) - c_off)
      (Measure.pi fun _ : Fin N ↦ μ) := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, _, _, hk_bdd⟩
  exact (integrable_regExpectedLoss_of_norm_le (R := κ * C / lam) H hA1 hL2 hmeas hL0 lam
    (fun S ↦ lemma2b_iterate_norm_le H hκ (fun t m ↦ hk_bdd t (S m)) hL2 hlam hη0 hη1
      hit₀_norm k) (measurable_comp_smokIterate H hA1 hL3 hmeas lam η ε it₀ k
      (continuous_regExpectedLoss H hA1 hL2 hmeas hL0 lam))).sub (integrable_const c_off)

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) (s : Finset ι) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero α ℝ μ
  | insert a s ha ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
        funext fun x ↦ Finset.sum_insert ha]; exact (hf a).add ih

private lemma integrable_sum_univ {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i : ι, f i x) μ := integrable_finset_sum_fun hf Finset.univ

private lemma integral_sum_univ {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    (∫ x, ∑ i : ι, f i x ∂μ) = ∑ i : ι, ∫ x, f i x ∂μ := by
  classical
  have hs : ∀ s : Finset ι, (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
          funext fun x ↦ Finset.sum_insert ha, integral_add (hf a)
          (integrable_finset_sum_fun hf s), Finset.sum_insert ha, ih]
  exact hs Finset.univ

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
  [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
  [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)]
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

omit [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
  [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)] in
/-- Norm bound `‖smokEmpiricalMin ... S‖ ≤ κ * C / lam` along SMOK. -/
theorem norm_smokEmpiricalMin_le {M : ℕ} {L : DecisionVec T r → FullData X W → ℝ}
    {κ C lam : ℝ} (hκ : 0 ≤ κ) {S : Fin (M + 1) → FullData X W}
    (hk : ∀ t n, stageKernel H t (prefixDataProj t (S n)) (prefixDataProj t (S n)) ≤ κ ^ 2)
    (hL2 : Assumption2 L C) (hlam : 0 < lam) {η ε : Fin (M + 1) → ℝ}
    (hη0 : ∀ n, 0 ≤ η n) (hη1 : ∀ n, η n * lam ≤ 1)
    {it₀ : SMOKIterate X W H r} (hit₀ : ‖it₀.u‖ ≤ κ * C / lam) :
    ‖smokEmpiricalMin H L lam η ε it₀ S‖ ≤ κ * C / lam := by
  rw [smokEmpiricalMin_def]
  exact lemma2b_iterate_norm_le H hκ hk hL2 hlam hη0 hη1 hit₀ _

omit [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
  [OpensMeasurableSpace (FullData X W)] in
/-- Norm bound `‖smokPopMin ... S‖ ≤ κ * C / lam` along SMOK. -/
theorem norm_smokPopMin_le {M : ℕ} {L : DecisionVec T r → FullData X W → ℝ}
    (μ : Measure (FullData X W)) {κ C lam : ℝ} (hκ : 0 ≤ κ) {S : Fin (M + 1) → FullData X W}
    (hk : ∀ t n, stageKernel H t (prefixDataProj t (S n)) (prefixDataProj t (S n)) ≤ κ ^ 2)
    (hL2 : Assumption2 L C) (hlam : 0 < lam) {η ε : Fin (M + 1) → ℝ}
    (hη0 : ∀ n, 0 ≤ η n) (hη1 : ∀ n, η n * lam ≤ 1)
    {it₀ : SMOKIterate X W H r} (hit₀ : ‖it₀.u‖ ≤ κ * C / lam) :
    ‖smokPopMin H L μ lam η ε it₀ S‖ ≤ κ * C / lam := by
  rw [smokPopMin_def]
  exact lemma2b_iterate_norm_le H hκ hk hL2 hlam hη0 hη1 hit₀ _

omit [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
  [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)] in
/-- Norm bound `‖smokAvgIterate ... S‖ ≤ κ * C / lam` along SMOK when `0 < η n`. -/
theorem norm_smokAvgIterate_le {M : ℕ} {L : DecisionVec T r → FullData X W → ℝ}
    {κ C lam : ℝ} (hκ : 0 ≤ κ) {S : Fin (M + 1) → FullData X W}
    (hk : ∀ t n, stageKernel H t (prefixDataProj t (S n)) (prefixDataProj t (S n)) ≤ κ ^ 2)
    (hL2 : Assumption2 L C) (hlam : 0 < lam) {η ε : Fin (M + 1) → ℝ}
    (hη : ∀ n, 0 < η n) (hη1 : ∀ n, η n * lam ≤ 1)
    {it₀ : SMOKIterate X W H r} (hit₀ : ‖it₀.u‖ ≤ κ * C / lam) :
    ‖smokAvgIterate H L lam η ε it₀ S‖ ≤ κ * C / lam := by
  have hη0 : ∀ n, 0 ≤ η n := fun n ↦ (hη n).le
  have hsum_pos : 0 < ∑ n : Fin (M + 1), η n :=
    Finset.sum_pos (fun n _ ↦ hη n) Finset.univ_nonempty
  rw [smokAvgIterate_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / ∑ n : Fin (M + 1), η n) * ‖∑ n : Fin (M + 1), η n •
          smokIterate H L lam η ε it₀ S n.castSucc‖
      ≤ (1 / ∑ n : Fin (M + 1), η n) * ∑ n : Fin (M + 1),
          ‖η n • smokIterate H L lam η ε it₀ S n.castSucc‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / ∑ n : Fin (M + 1), η n) * ∑ n : Fin (M + 1), η n * (κ * C / lam) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
        rw [norm_smul, Real.norm_of_nonneg (hη0 n)]
        exact mul_le_mul_of_nonneg_left
          (lemma2b_iterate_norm_le H hκ hk hL2 hlam hη0 hη1 hit₀ n.castSucc) (hη0 n)
    _ = κ * C / lam := by
        rw [← Finset.sum_mul]
        field_simp [hsum_pos.ne']

/-- **Appendix B, Lemma 6 (Eq. (44), lines 988–996, corrected with squared initial
distance)**: expected step-size-weighted population excess risk along the SMOK trajectory. -/
theorem lemma6_sum_bound {N : ℕ} {L : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C lam P₂ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ)
    (hlam : 0 < lam) {η ε : Fin N → ℝ} (hη : ∀ n, 0 < η n) (hη1 : ∀ n, η n * lam ≤ 1)
    (hP₂ : 0 ≤ P₂) (hε : ∀ n, ε n = P₂ * (η n) ^ 2) {it₀ : SMOKIterate X W H r}
    (hit₀_span : it₀.MemSpan H) (hit₀_norm : ‖it₀.u‖ ≤ κ * C / lam)
    {u_lam : ProductRKHS H r} (hu_lam : ‖u_lam‖ ≤ κ * C / lam) :
    ∑ n : Fin N, η n *
        (∫ S, (regExpectedLoss H L μ lam (smokIterate H L lam η ε it₀ S n.castSucc) -
          regExpectedLoss H L μ lam u_lam) ∂(Measure.pi fun _ : Fin N ↦ μ)) ≤
      (1 / 2) * ‖u_lam - it₀.u‖ ^ 2 +
        (2 * P₂ * κ * C / lam + 4 * κ ^ 2 * C ^ 2) * ∑ n : Fin N, (η n) ^ 2 +
        ∑ n : Fin N, (ε n) ^ 2 := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  let P := Measure.pi (fun _ : Fin N ↦ μ)
  have hε_nn : ∀ n, 0 ≤ ε n := fun n ↦ by rw [hε n]; positivity
  have hη0 : ∀ n, 0 ≤ η n := fun n ↦ (hη n).le
  have hnorm_it : ∀ S k, ‖smokIterate H L lam η ε it₀ S k‖ ≤ κ * C / lam := fun S k ↦
    lemma2b_iterate_norm_le H hκ (fun t m ↦ hk_bdd t (S m)) hL2 hlam hη0 hη1 hit₀_norm k
  have hstep_pt : ∀ S (n : Fin N),
      η n * (regStochasticLoss H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc) -
          regStochasticLoss H L (S n) lam u_lam) ≤
        (1 / 2) * (‖smokIterate H L lam η ε it₀ S n.castSucc - u_lam‖ ^ 2 -
            ‖smokIterate H L lam η ε it₀ S n.succ - u_lam‖ ^ 2) +
          (η n) ^ 2 * ‖regStochasticGrad H L (S n) lam
            (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2 +
          2 * ε n * (κ * C / lam) + (ε n) ^ 2 := fun S n ↦ by
    have hl5 := mul_le_mul_of_nonneg_left
      (lemma5_stochastic_regret_step H hL3 hlam.le hit₀_span S n (hη n) (hε_nn n) u_lam)
      (hη0 n)
    have hmul : η n * ((1 / (2 * η n)) *
          (‖smokIterate H L lam η ε it₀ S n.castSucc - u_lam‖ ^ 2 -
            ‖smokIterate H L lam η ε it₀ S n.succ - u_lam‖ ^ 2) +
          η n * ‖regStochasticGrad H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2 +
          (ε n / η n) * ‖smokIterate H L lam η ε it₀ S n.castSucc - u_lam‖ + (ε n) ^ 2 / η n) =
        (1 / 2) * (‖smokIterate H L lam η ε it₀ S n.castSucc - u_lam‖ ^ 2 -
            ‖smokIterate H L lam η ε it₀ S n.succ - u_lam‖ ^ 2) +
          (η n) ^ 2 * ‖regStochasticGrad H L (S n) lam
            (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2 +
          ε n * ‖smokIterate H L lam η ε it₀ S n.castSucc - u_lam‖ + (ε n) ^ 2 := by
      field_simp [(hη n).ne']
    have hdiff : ‖smokIterate H L lam η ε it₀ S n.castSucc - u_lam‖ ≤ 2 * (κ * C / lam) :=
      (norm_sub_le _ _).trans (by linarith [hnorm_it S n.castSucc, hu_lam])
    have hcross : ε n * ‖smokIterate H L lam η ε it₀ S n.castSucc - u_lam‖ ≤
        2 * ε n * (κ * C / lam) := by nlinarith [hε_nn n]
    linarith
  have hsum_pt : ∀ S : Fin N → FullData X W,
      ∑ n : Fin N, η n * (regStochasticLoss H L (S n) lam
          (smokIterate H L lam η ε it₀ S n.castSucc) - regStochasticLoss H L (S n) lam u_lam) ≤
        (1 / 2) * ‖u_lam - it₀.u‖ ^ 2 + ∑ n : Fin N, (η n) ^ 2 *
            ‖regStochasticGrad H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2 +
          (2 * P₂ * κ * C / lam) * ∑ n : Fin N, (η n) ^ 2 + ∑ n : Fin N, (ε n) ^ 2 := fun S ↦ by
    have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun n _ ↦ hstep_pt S n
    simp only [Finset.sum_add_distrib] at hsum1
    have htel : ∑ n : Fin N, (1 / 2 : ℝ) *
          (‖smokIterate H L lam η ε it₀ S n.castSucc - u_lam‖ ^ 2 -
            ‖smokIterate H L lam η ε it₀ S n.succ - u_lam‖ ^ 2) ≤
        (1 / 2) * ‖u_lam - it₀.u‖ ^ 2 := by
      rw [← Finset.mul_sum,
        fin_sum_castSucc_sub_succ (fun k ↦ ‖smokIterate H L lam η ε it₀ S k - u_lam‖ ^ 2),
        smokIterate_zero, norm_sub_rev it₀.u u_lam]
      nlinarith [sq_nonneg ‖smokIterate H L lam η ε it₀ S (Fin.last N) - u_lam‖]
    have hcross : ∑ n : Fin N, 2 * ε n * (κ * C / lam) =
        (2 * P₂ * κ * C / lam) * ∑ n : Fin N, (η n) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [hε n]; ring
    linarith
  have hint_stoc_u : ∀ n : Fin N, Integrable
      (fun S : Fin N → FullData X W ↦ regStochasticLoss H L (S n) lam u_lam) P := fun n ↦ by
    have hz : Integrable (fun z ↦ regStochasticLoss H L z lam u_lam) μ := by
      simp_rw [regStochasticLoss_def]
      exact (integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 u_lam).add
        (integrable_const _)
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μ) n).integrable_comp_of_integrable
      hz
  have hint_lhs : ∀ n : Fin N, Integrable (fun S : Fin N → FullData X W ↦
      η n * (regStochasticLoss H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc) -
        regStochasticLoss H L (S n) lam u_lam)) P := fun n ↦
    ((integrable_regStochasticLoss_smokIterate (ε := ε) H hA1 hL2 hL3 hmeas hL0 hlam hη0 hη1
      hit₀_norm n).sub (hint_stoc_u n)).const_mul (η n)
  have hint_grad : ∀ n : Fin N, Integrable (fun S : Fin N → FullData X W ↦
      (η n) ^ 2 * ‖regStochasticGrad H L (S n) lam
        (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2) P := fun n ↦
    (integrable_norm_regStochasticGrad_sq_smokIterate (ε := ε) H hA1 hL2 hL3 hmeas hlam hη0 hη1
      hit₀_norm n).const_mul ((η n) ^ 2)
  have hint_R : Integrable (fun S : Fin N → FullData X W ↦
      (1 / 2) * ‖u_lam - it₀.u‖ ^ 2 + ∑ n : Fin N, (η n) ^ 2 *
          ‖regStochasticGrad H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2 +
        (2 * P₂ * κ * C / lam) * ∑ n : Fin N, (η n) ^ 2 + ∑ n : Fin N, (ε n) ^ 2) P :=
    (((integrable_const _).add (integrable_sum_univ hint_grad)).add
      (integrable_const _)).add (integrable_const _)
  have hint_mono := integral_mono (integrable_sum_univ hint_lhs) hint_R hsum_pt
  rw [integral_sum_univ hint_lhs] at hint_mono
  have hlhs_eq : (∑ n : Fin N, ∫ S, η n * (regStochasticLoss H L (S n) lam
          (smokIterate H L lam η ε it₀ S n.castSucc) - regStochasticLoss H L (S n) lam u_lam) ∂P) =
      ∑ n : Fin N, η n * (∫ S, (regExpectedLoss H L μ lam
        (smokIterate H L lam η ε it₀ S n.castSucc) - regExpectedLoss H L μ lam u_lam) ∂P) :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [integral_const_mul, integral_regStochasticLoss_sub_smokIterate_eq H hA1 hL2 hL3 hmeas hL0
        hlam hη0 hη1 hit₀_norm n u_lam]
  have hrhs_eq : (∫ S, ((1 / 2) * ‖u_lam - it₀.u‖ ^ 2 + ∑ n : Fin N, (η n) ^ 2 *
            ‖regStochasticGrad H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2 +
          (2 * P₂ * κ * C / lam) * ∑ n : Fin N, (η n) ^ 2 + ∑ n : Fin N, (ε n) ^ 2) ∂P) =
      (1 / 2) * ‖u_lam - it₀.u‖ ^ 2 + (∑ n : Fin N, (η n) ^ 2 * ∫ S, ‖regStochasticGrad H L (S n)
          lam (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2 ∂P) +
        (2 * P₂ * κ * C / lam) * ∑ n : Fin N, (η n) ^ 2 + ∑ n : Fin N, (ε n) ^ 2 := by
    have h12 : Integrable (fun S ↦ (1 / 2) * ‖u_lam - it₀.u‖ ^ 2 + ∑ n : Fin N, (η n) ^ 2 *
        ‖regStochasticGrad H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2) P :=
      (integrable_const _).add (integrable_sum_univ hint_grad)
    have h123 : Integrable (fun S ↦ (1 / 2) * ‖u_lam - it₀.u‖ ^ 2 + ∑ n : Fin N, (η n) ^ 2 *
          ‖regStochasticGrad H L (S n) lam (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2 +
        (2 * P₂ * κ * C / lam) * ∑ n : Fin N, (η n) ^ 2) P := h12.add (integrable_const _)
    rw [integral_add h123 (integrable_const _), integral_add h12 (integrable_const _),
      integral_add (integrable_const _) (integrable_sum_univ hint_grad),
      integral_sum_univ hint_grad]
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
      integral_const_mul]
  have hgrad_sum : (∑ n : Fin N, (η n) ^ 2 * ∫ S, ‖regStochasticGrad H L (S n) lam
        (smokIterate H L lam η ε it₀ S n.castSucc)‖ ^ 2 ∂P) ≤
      (4 * κ ^ 2 * C ^ 2) * ∑ n : Fin N, (η n) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ ↦ ?_; rw [mul_comm ((η n) ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (integral_norm_regStochasticGrad_sq_smokIterate_le H hA1 hL2 hL3 hmeas hlam hη0 hη1
        hit₀_norm n) (sq_nonneg _)
  rw [hlhs_eq, hrhs_eq] at hint_mono; linarith

/-- **Appendix B, Lemma 6 (lines 974–1007) for `smokPopMin`**:
expected excess regularized risk of $\mathbf{u}^{N^*}$ with corrected
$\|\mathbf{u}^\lambda - \mathbf{u}^0\|_{\mathcal{H}}^2$ numerator. -/
theorem lemma6_rate_conv_popMin {M : ℕ} {L : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C lam P₂ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ)
    (hlam : 0 < lam) {η ε : Fin (M + 1) → ℝ} (hη : ∀ n, 0 < η n) (hη1 : ∀ n, η n * lam ≤ 1)
    (hP₂ : 0 ≤ P₂) (hε : ∀ n, ε n = P₂ * (η n) ^ 2) {it₀ : SMOKIterate X W H r}
    (hit₀_span : it₀.MemSpan H) (hit₀_norm : ‖it₀.u‖ ≤ κ * C / lam)
    {u_lam : ProductRKHS H r} (hu_lam : ‖u_lam‖ ≤ κ * C / lam) :
    (∫ S, (regExpectedLoss H L μ lam (smokPopMin H L μ lam η ε it₀ S) -
        regExpectedLoss H L μ lam u_lam) ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤
      ‖u_lam - it₀.u‖ ^ 2 / (2 * ∑ n : Fin (M + 1), η n) +
        ((∑ n : Fin (M + 1), (η n) ^ 2) / ∑ n : Fin (M + 1), η n) *
          (2 * P₂ * κ * C / lam + 4 * κ ^ 2 * C ^ 2) +
        (∑ n : Fin (M + 1), (ε n) ^ 2) / ∑ n : Fin (M + 1), η n := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, _, _, hk_bdd⟩
  let P := Measure.pi (fun _ : Fin (M + 1) ↦ μ); have hη0 : ∀ n, 0 ≤ η n := fun n ↦ (hη n).le
  have hint_pop : Integrable (fun S ↦ regExpectedLoss H L μ lam (smokPopMin H L μ lam η ε it₀ S) -
      regExpectedLoss H L μ lam u_lam) P :=
    (integrable_regExpectedLoss_of_norm_le H hA1 hL2 hmeas hL0 lam
      (fun S ↦ norm_smokPopMin_le H μ hκ (fun t m ↦ hk_bdd t (S m)) hL2 hlam hη0 hη1 hit₀_norm)
      (measurable_comp_smokPopMin H hA1 hL2 hL3 hmeas hL0 lam η ε it₀
        (continuous_regExpectedLoss H hA1 hL2 hmeas hL0 lam))).sub (integrable_const _)
  have hint_it : ∀ n : Fin (M + 1), Integrable (fun S ↦
      regExpectedLoss H L μ lam (smokIterate H L lam η ε it₀ S n.castSucc) -
        regExpectedLoss H L μ lam u_lam) P := fun n ↦
    integrable_regExpectedLoss_smokIterate_sub H hA1 hL2 hL3 hmeas hL0 hlam hη0 hη1 hit₀_norm
      n.castSucc _
  have hmin_le : ∀ n : Fin (M + 1),
      (∫ S, (regExpectedLoss H L μ lam (smokPopMin H L μ lam η ε it₀ S) -
          regExpectedLoss H L μ lam u_lam) ∂P) ≤
        ∫ S, (regExpectedLoss H L μ lam (smokIterate H L lam η ε it₀ S n.castSucc) -
          regExpectedLoss H L μ lam u_lam) ∂P := fun n ↦
    integral_mono hint_pop (hint_it n) fun S ↦
      sub_le_sub_right (regExpectedLoss_smokPopMin_le H L μ lam η ε it₀ S n) _
  have hsum_le : (∑ n : Fin (M + 1), η n) *
        (∫ S, (regExpectedLoss H L μ lam (smokPopMin H L μ lam η ε it₀ S) -
          regExpectedLoss H L μ lam u_lam) ∂P) ≤
      ∑ n : Fin (M + 1), η n * (∫ S, (regExpectedLoss H L μ lam
        (smokIterate H L lam η ε it₀ S n.castSucc) - regExpectedLoss H L μ lam u_lam) ∂P) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hmin_le n) (hη0 n)
  have hsum_bd := lemma6_sum_bound H hA1 hL2 hL3 hmeas hL0 hlam hη hη1 hP₂ hε hit₀_span hit₀_norm
    hu_lam
  have hsum_pos : 0 < ∑ n : Fin (M + 1), η n :=
    Finset.sum_pos (fun n _ ↦ hη n) Finset.univ_nonempty
  have hdiv : (∫ S, (regExpectedLoss H L μ lam (smokPopMin H L μ lam η ε it₀ S) -
        regExpectedLoss H L μ lam u_lam) ∂P) ≤
      ((1 / 2) * ‖u_lam - it₀.u‖ ^ 2 +
        (2 * P₂ * κ * C / lam + 4 * κ ^ 2 * C ^ 2) * ∑ n : Fin (M + 1), (η n) ^ 2 +
        ∑ n : Fin (M + 1), (ε n) ^ 2) / ∑ n : Fin (M + 1), η n :=
    (le_div_iff₀ hsum_pos).mpr (by rw [mul_comm]; exact hsum_le.trans hsum_bd)
  refine hdiv.trans_eq ?_; field_simp [hsum_pos.ne']

/-- **Appendix B, Lemma 6 for `smokAvgIterate`**:
step-size-weighted ergodic average bound via Jensen's inequality on `convexOn_regExpectedLoss`. -/
theorem lemma6_rate_conv_avgIterate {M : ℕ} {L : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C lam P₂ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ)
    (hlam : 0 < lam) {η ε : Fin (M + 1) → ℝ} (hη : ∀ n, 0 < η n) (hη1 : ∀ n, η n * lam ≤ 1)
    (hP₂ : 0 ≤ P₂) (hε : ∀ n, ε n = P₂ * (η n) ^ 2) {it₀ : SMOKIterate X W H r}
    (hit₀_span : it₀.MemSpan H) (hit₀_norm : ‖it₀.u‖ ≤ κ * C / lam)
    {u_lam : ProductRKHS H r} (hu_lam : ‖u_lam‖ ≤ κ * C / lam) :
    (∫ S, (regExpectedLoss H L μ lam (smokAvgIterate H L lam η ε it₀ S) -
        regExpectedLoss H L μ lam u_lam) ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤
      ‖u_lam - it₀.u‖ ^ 2 / (2 * ∑ n : Fin (M + 1), η n) +
        ((∑ n : Fin (M + 1), (η n) ^ 2) / ∑ n : Fin (M + 1), η n) *
          (2 * P₂ * κ * C / lam + 4 * κ ^ 2 * C ^ 2) +
        (∑ n : Fin (M + 1), (ε n) ^ 2) / ∑ n : Fin (M + 1), η n := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  let P := Measure.pi (fun _ : Fin (M + 1) ↦ μ); have hη0 : ∀ n, 0 ≤ η n := fun n ↦ (hη n).le
  have hsum_pos : 0 < ∑ n : Fin (M + 1), η n := Finset.sum_pos (fun n _ ↦ hη n) Finset.univ_nonempty
  let S_η : ℝ := ∑ n : Fin (M + 1), η n
  have hconv := convexOn_regExpectedLoss H hκ hk_cont hk_bdd hL2 hL3 hmeas hL0 hlam.le
  have hjensen : ∀ S, regExpectedLoss H L μ lam (smokAvgIterate H L lam η ε it₀ S) -
        regExpectedLoss H L μ lam u_lam ≤
      (1 / S_η) * ∑ n : Fin (M + 1), η n *
        (regExpectedLoss H L μ lam (smokIterate H L lam η ε it₀ S n.castSucc) -
          regExpectedLoss H L μ lam u_lam) := fun S ↦ by
    have havg_eq : smokAvgIterate H L lam η ε it₀ S =
        ∑ n : Fin (M + 1), (η n / S_η) • smokIterate H L lam η ε it₀ S n.castSucc := by
      rw [smokAvgIterate_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_smul]; congr 1; ring
    have hj := hconv.map_sum_le
      (p := fun n : Fin (M + 1) ↦ smokIterate H L lam η ε it₀ S n.castSucc)
      (fun n _ ↦ div_nonneg (hη0 n) hsum_pos.le)
      (by rw [← Finset.sum_div, div_self hsum_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at hj
    change regExpectedLoss H L μ lam
        (∑ i : Fin (M + 1), (η i / S_η) • smokIterate H L lam η ε it₀ S i.castSucc) ≤
      ∑ x : Fin (M + 1), (η x / S_η) *
        regExpectedLoss H L μ lam (smokIterate H L lam η ε it₀ S x.castSucc) at hj
    rw [← havg_eq] at hj
    have hsum_mul_eq : (∑ n : Fin (M + 1), (η n / S_η) *
          regExpectedLoss H L μ lam (smokIterate H L lam η ε it₀ S n.castSucc)) -
          regExpectedLoss H L μ lam u_lam =
        (1 / S_η) * ∑ n : Fin (M + 1), η n *
          (regExpectedLoss H L μ lam (smokIterate H L lam η ε it₀ S n.castSucc) -
            regExpectedLoss H L μ lam u_lam) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, div_mul_eq_mul_div,
        ← Finset.sum_div]
      rw [one_mul, sub_div (∑ x, _) ((∑ i, η i) * _), mul_div_cancel_left₀ _ hsum_pos.ne']
    linarith
  have hint_avg : Integrable (fun S ↦ regExpectedLoss H L μ lam (smokAvgIterate H L lam η ε it₀ S) -
      regExpectedLoss H L μ lam u_lam) P :=
    (integrable_regExpectedLoss_of_norm_le H hA1 hL2 hmeas hL0 lam
      (fun S ↦ norm_smokAvgIterate_le H hκ (fun t m ↦ hk_bdd t (S m)) hL2 hlam hη hη1 hit₀_norm)
      (measurable_comp_smokAvgIterate H hA1 hL3 hmeas lam η ε it₀
        (continuous_regExpectedLoss H hA1 hL2 hmeas hL0 lam))).sub (integrable_const _)
  have hint_it : ∀ n : Fin (M + 1), Integrable (fun S ↦ η n *
      (regExpectedLoss H L μ lam (smokIterate H L lam η ε it₀ S n.castSucc) -
        regExpectedLoss H L μ lam u_lam)) P := fun n ↦
    (integrable_regExpectedLoss_smokIterate_sub H hA1 hL2 hL3 hmeas hL0 hlam hη0 hη1 hit₀_norm
      n.castSucc _).const_mul (η n)
  have hmono := integral_mono hint_avg ((integrable_sum_univ hint_it).const_mul (1 / S_η)) hjensen
  rw [integral_const_mul, integral_sum_univ hint_it] at hmono; simp_rw [integral_const_mul] at hmono
  have hsum_bd := lemma6_sum_bound H hA1 hL2 hL3 hmeas hL0 hlam hη hη1 hP₂ hε hit₀_span hit₀_norm
    hu_lam
  refine (hmono.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))).trans_eq ?_
  dsimp only [S_η]; field_simp [hsum_pos.ne']

omit [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
  [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)] in
private lemma regEmpiricalLoss_sub_le_of_ball {M : ℕ}
    {L : DecisionVec T r → FullData X W → ℝ} {κ C lam : ℝ}
    (hκ : 0 ≤ κ) (hL2 : Assumption2 L C) (hlam : 0 < lam) {S : Fin (M + 1) → FullData X W}
    (hk : ∀ t n, stageKernel H t (prefixDataProj t (S n)) (prefixDataProj t (S n)) ≤ κ ^ 2)
    {u v : ProductRKHS H r} (hu : ‖u‖ ≤ κ * C / lam) (hv : ‖v‖ ≤ κ * C / lam) :
    regEmpiricalLoss H L S lam u - regEmpiricalLoss H L S lam v ≤ 2 * κ * C * ‖u - v‖ := by
  rw [regEmpiricalLoss_def, regEmpiricalLoss_def]
  rcases (assumption2_iff L C).mp hL2 with ⟨hC, hL2_lip⟩
  have hL_diff : (1 / ((M + 1 : ℕ) : ℝ)) * ∑ n : Fin (M + 1), L (evalDecision H u (S n)) (S n) -
      (1 / ((M + 1 : ℕ) : ℝ)) * ∑ n : Fin (M + 1), L (evalDecision H v (S n)) (S n) ≤
      κ * C * ‖u - v‖ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsum : ∑ n : Fin (M + 1),
          (L (evalDecision H u (S n)) (S n) - L (evalDecision H v (S n)) (S n)) ≤
        ∑ _n : Fin (M + 1), (κ * C * ‖u - v‖) := Finset.sum_le_sum fun n _ ↦
      (le_abs_self _).trans <| (hL2_lip _ _ _).trans <| mul_le_mul_of_nonneg_left
        (norm_evalDecision_sub_le H hκ (fun t ↦ hk t n) u v) hC |>.trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hMpos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
    field_simp [hMpos.ne']
  have hreg_diff : (lam / 2) * ‖u‖ ^ 2 - (lam / 2) * ‖v‖ ^ 2 ≤ κ * C * ‖u - v‖ := by
    have h1 : ‖u‖ ^ 2 - ‖v‖ ^ 2 ≤ ‖u - v‖ * (2 * (κ * C / lam)) := by
      rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) by ring]
      exact (mul_le_mul_of_nonneg_right (norm_sub_norm_le u v)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hlam.le zero_le_two)
    have hid : (lam / 2) * (‖u - v‖ * (2 * (κ * C / lam))) = κ * C * ‖u - v‖ := by
      field_simp [hlam.ne']
    linarith
  linarith

/-- **Appendix B, Lemma 6 / Finite-Sample Bound for Algorithm 2's `smokEmpiricalMin`**:
bridges empirical minimization across $\{\mathbf{u}^1, \dots, \mathbf{u}^{M+1}\}$ to the
telescoping average of `lemma6_sum_bound` via one-step drift (`norm_smokIterate_succ_sub_le`) and
the RKHS-ball Rademacher generalization bound (`GeneralizationBound.lean`). -/
theorem rate_conv_smokEmpiricalMin {M : ℕ} {L : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C lam η P₂ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ)
    (hlam : 0 < lam) (hη : 0 < η) (hη1 : η * lam ≤ 1) (hP₂ : 0 ≤ P₂)
    {it₀ : SMOKIterate X W H r} (hit₀_span : it₀.MemSpan H) (hit₀_norm : ‖it₀.u‖ ≤ κ * C / lam)
    {u_lam : ProductRKHS H r} (hu_lam : ‖u_lam‖ ≤ κ * C / lam) :
    (∫ S, (regExpectedLoss H L μ lam
          (smokEmpiricalMin H L lam (fun _ ↦ η) (fun _ ↦ P₂ * η ^ 2) it₀ S) -
        regExpectedLoss H L μ lam u_lam) ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤
      ‖u_lam - it₀.u‖ ^ 2 / (2 * ((M + 1 : ℝ)) * η) +
        (2 * P₂ * κ * C / lam + 8 * κ ^ 2 * C ^ 2) * η +
        2 * P₂ * κ * C * η ^ 2 + P₂ ^ 2 * η ^ 3 +
        2 * rademacherConst T r * κ ^ 2 * C ^ 2 / (lam * √(M + 1 : ℝ)) := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, _, _, hk_bdd⟩
  let P := Measure.pi (fun _ : Fin (M + 1) ↦ μ)
  let ηv : Fin (M + 1) → ℝ := fun _ ↦ η; let εv : Fin (M + 1) → ℝ := fun _ ↦ P₂ * η ^ 2
  have hε_nn : 0 ≤ P₂ * η ^ 2 := by positivity
  let B_shift : ℝ := 2 * κ * C * (2 * κ * C * η + P₂ * η ^ 2)
  have hu_emp_norm : ∀ S, ‖smokEmpiricalMin H L lam ηv εv it₀ S‖ ≤ κ * C / lam := fun S ↦
    norm_smokEmpiricalMin_le H hκ (fun t m ↦ hk_bdd t (S m)) hL2 hlam (fun _ ↦ hη.le)
      (fun _ ↦ hη1) hit₀_norm
  have hu_emp_meas : Measurable (fun S : Fin (M + 1) → FullData X W ↦
      regExpectedLoss H L μ lam (smokEmpiricalMin H L lam ηv εv it₀ S)) :=
    measurable_comp_smokEmpiricalMin H hA1 hL2 hL3 hmeas lam ηv εv it₀
      (continuous_regExpectedLoss H hA1 hL2 hmeas hL0 lam)
  have hint_emp : Integrable (fun S ↦
      regExpectedLoss H L μ lam (smokEmpiricalMin H L lam ηv εv it₀ S) -
        regExpectedLoss H L μ lam u_lam) P :=
    (integrable_regExpectedLoss_of_norm_le H hA1 hL2 hmeas hL0 lam hu_emp_norm
      hu_emp_meas).sub (integrable_const _)
  have hint_it : ∀ n : Fin (M + 1), Integrable (fun S ↦
      regExpectedLoss H L μ lam (smokIterate H L lam ηv εv it₀ S n.castSucc) -
        regExpectedLoss H L μ lam u_lam) P := fun n ↦
    integrable_regExpectedLoss_smokIterate_sub H hA1 hL2 hL3 hmeas hL0 hlam (fun _ ↦ hη.le)
      (fun _ ↦ hη1) hit₀_norm n.castSucc _
  have hgen_n : ∀ n : Fin (M + 1),
      (∫ S, (regExpectedLoss H L μ lam (smokEmpiricalMin H L lam ηv εv it₀ S) -
          regExpectedLoss H L μ lam u_lam) ∂P) -
        (∫ S, (regExpectedLoss H L μ lam (smokIterate H L lam ηv εv it₀ S n.castSucc) -
          regExpectedLoss H L μ lam u_lam) ∂P) ≤
        B_shift + 2 * rademacherConst T r * κ ^ 2 * C ^ 2 / (lam * √(M + 1 : ℝ)) := fun n ↦ by
    have hshift : ∀ S : Fin (M + 1) → FullData X W,
        regEmpiricalLoss H L S lam (smokEmpiricalMin H L lam ηv εv it₀ S) -
          regEmpiricalLoss H L S lam (smokIterate H L lam ηv εv it₀ S n.castSucc) ≤ B_shift :=
      fun S ↦ by
        have hmin := regEmpiricalLoss_smokEmpiricalMin_le H L lam ηv εv it₀ S n
        have hit_n := fun k ↦ lemma2b_iterate_norm_le (ε := εv) H hκ (fun t m ↦ hk_bdd t (S m))
          hL2 hlam (fun _ ↦ hη.le) (fun _ ↦ hη1) hit₀_norm k
        have hstep := regEmpiricalLoss_sub_le_of_ball H hκ hL2 hlam (fun t m ↦ hk_bdd t (S m))
          (hit_n n.succ) (hit_n n.castSucc)
        have hdrift := norm_smokIterate_succ_sub_le H hκ (fun t m ↦ hk_bdd t (S m)) hL2 hlam
          hit₀_span n hη hε_nn (hit_n n.castSucc)
        have hmul := mul_le_mul_of_nonneg_left hdrift
          (mul_nonneg (mul_nonneg zero_le_two hκ) ((assumption2_iff L C).mp hL2).1)
        linarith
    have htransfer := integral_regExpectedLoss_sub_le_of_emp_shift H hA1 hL2 hmeas hL0 lam
      hu_emp_norm
      (fun S ↦ lemma2b_iterate_norm_le (ε := εv) H hκ (fun t m ↦ hk_bdd t (S m)) hL2 hlam
        (fun _ ↦ hη.le) (fun _ ↦ hη1) hit₀_norm n.castSucc)
      hu_emp_meas (measurable_comp_smokIterate H hA1 hL3 hmeas lam ηv εv it₀ n.castSucc
        (continuous_regExpectedLoss H hA1 hL2 hmeas hL0 lam)) hshift
    have hdiff_eq : (∫ S, (regExpectedLoss H L μ lam (smokEmpiricalMin H L lam ηv εv it₀ S) -
          regExpectedLoss H L μ lam u_lam) ∂P) -
        (∫ S, (regExpectedLoss H L μ lam (smokIterate H L lam ηv εv it₀ S n.castSucc) -
          regExpectedLoss H L μ lam u_lam) ∂P) =
        ∫ S, (regExpectedLoss H L μ lam (smokEmpiricalMin H L lam ηv εv it₀ S) -
          regExpectedLoss H L μ lam (smokIterate H L lam ηv εv it₀ S n.castSucc)) ∂P := by
      rw [← integral_sub hint_emp (hint_it n)]
      exact integral_congr_ae (ae_of_all _ fun S ↦ by ring)
    rw [hdiff_eq]; refine htransfer.trans_eq ?_; ring
  have hsum_gen : ((M + 1 : ℕ) : ℝ) *
        (∫ S, (regExpectedLoss H L μ lam (smokEmpiricalMin H L lam ηv εv it₀ S) -
          regExpectedLoss H L μ lam u_lam) ∂P) -
      ∑ n : Fin (M + 1), ∫ S, (regExpectedLoss H L μ lam
          (smokIterate H L lam ηv εv it₀ S n.castSucc) -
        regExpectedLoss H L μ lam u_lam) ∂P ≤
      ((M + 1 : ℕ) : ℝ) *
        (B_shift + 2 * rademacherConst T r * κ ^ 2 * C ^ 2 / (lam * √(M + 1 : ℝ))) := by
    have h1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hgen_n n
    rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h1
  have hsum6 := lemma6_sum_bound H hA1 hL2 hL3 hmeas hL0 hlam (η := ηv) (ε := εv) (fun _ ↦ hη)
    (fun _ ↦ hη1) hP₂ (fun _ ↦ rfl) hit₀_span hit₀_norm hu_lam
  have hMpos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have hMη_pos : 0 < ((M + 1 : ℕ) : ℝ) * η := mul_pos hMpos hη
  have hsum6' : (∑ n : Fin (M + 1), ∫ S, (regExpectedLoss H L μ lam
        (smokIterate H L lam ηv εv it₀ S n.castSucc) - regExpectedLoss H L μ lam u_lam) ∂P) * η ≤
      (1 / 2) * ‖u_lam - it₀.u‖ ^ 2 +
        (2 * P₂ * κ * C / lam + 4 * κ ^ 2 * C ^ 2) * (((M + 1 : ℕ) : ℝ) * η ^ 2) +
        ((M + 1 : ℕ) : ℝ) * (P₂ * η ^ 2) ^ 2 := by
    rw [mul_comm]; simpa only [ηv, εv, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using hsum6
  have havg6 : (∑ n : Fin (M + 1), ∫ S, (regExpectedLoss H L μ lam
          (smokIterate H L lam ηv εv it₀ S n.castSucc) - regExpectedLoss H L μ lam u_lam) ∂P) /
        ((M + 1 : ℕ) : ℝ) ≤
      ‖u_lam - it₀.u‖ ^ 2 / (2 * ((M + 1 : ℝ)) * η) +
        (2 * P₂ * κ * C / lam + 4 * κ ^ 2 * C ^ 2) * η + P₂ ^ 2 * η ^ 3 := by
    have h2 := div_le_div_of_nonneg_right hsum6' hMη_pos.le
    rw [show (∑ n : Fin (M + 1), ∫ S, (regExpectedLoss H L μ lam
          (smokIterate H L lam ηv εv it₀ S n.castSucc) - regExpectedLoss H L μ lam u_lam) ∂P) /
        ((M + 1 : ℕ) : ℝ) = ((∑ n : Fin (M + 1), ∫ S, (regExpectedLoss H L μ lam
          (smokIterate H L lam ηv εv it₀ S n.castSucc) - regExpectedLoss H L μ lam u_lam) ∂P) *
        η) / (((M + 1 : ℕ) : ℝ) * η) from by field_simp [hMpos.ne', hη.ne']]
    refine h2.trans_eq ?_; push_cast; field_simp [hMpos.ne', hη.ne']
  have hgen_avg : (∫ S, (regExpectedLoss H L μ lam (smokEmpiricalMin H L lam ηv εv it₀ S) -
        regExpectedLoss H L μ lam u_lam) ∂P) ≤
      (∑ n : Fin (M + 1), ∫ S, (regExpectedLoss H L μ lam
        (smokIterate H L lam ηv εv it₀ S n.castSucc) - regExpectedLoss H L μ lam u_lam) ∂P) /
        ((M + 1 : ℕ) : ℝ) +
      (B_shift + 2 * rademacherConst T r * κ ^ 2 * C ^ 2 / (lam * √(M + 1 : ℝ))) := by
    have hdiv := div_le_div_of_nonneg_right (sub_le_iff_le_add'.mp hsum_gen) hMpos.le
    rwa [mul_div_cancel_left₀ _ hMpos.ne', add_div, mul_div_cancel_left₀ _ hMpos.ne'] at hdiv
  have hcomb : (∫ S, (regExpectedLoss H L μ lam (smokEmpiricalMin H L lam ηv εv it₀ S) -
        regExpectedLoss H L μ lam u_lam) ∂P) ≤
      (‖u_lam - it₀.u‖ ^ 2 / (2 * ((M + 1 : ℝ)) * η) +
          (2 * P₂ * κ * C / lam + 4 * κ ^ 2 * C ^ 2) * η + P₂ ^ 2 * η ^ 3) +
        (B_shift + 2 * rademacherConst T r * κ ^ 2 * C ^ 2 / (lam * √(M + 1 : ℝ))) := by
    linarith [havg6]
  refine hcomb.trans_eq ?_; dsimp only [B_shift]; ring

end Lemma6

/-! ### 2. Theorems 1 & 2: Convergence Rates in η/λ and 1/(λ√N) -/

section Theorems1And2

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
  [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
  [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)]
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

/-- **Appendix C, Theorem 2 — Constant Step-Size Form**:
under Assumptions 1–3, with zero initialization, constant step size $\eta \in (0, 1/\lambda]$,
and error bound $\varepsilon = P_2 \eta^2$, the regularized excess risk is bounded by explicit
$O(\frac{\|\mathbf{u}^\lambda\|^2}{N \eta} + \frac{\eta}{\lambda} + \frac{1}{\lambda \sqrt{N}})$
terms. -/
theorem theorem2_convergence_rate_penalized {M : ℕ} {L : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C lam η P₂ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ)
    (hlam : 0 < lam) (hη : 0 < η) (hη1 : η * lam ≤ 1) (hP₂ : 0 ≤ P₂)
    {u_lam : ProductRKHS H r} (hmin : IsMinOn (regExpectedLoss H L μ lam) Set.univ u_lam) :
    (∫ S, (regExpectedLoss H L μ lam
          (smokEmpiricalMin H L lam (fun _ ↦ η) (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H) S) -
        regExpectedLoss H L μ lam u_lam) ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤
      ‖u_lam‖ ^ 2 / (2 * ((M + 1 : ℝ)) * η) +
        (2 * P₂ * κ * C / lam + 8 * κ ^ 2 * C ^ 2) * η +
        2 * P₂ * κ * C * η ^ 2 + P₂ ^ 2 * η ^ 3 +
        2 * rademacherConst T r * κ ^ 2 * C ^ 2 / (lam * √(M + 1 : ℝ)) := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, _, _, _⟩
  have hC : 0 ≤ C := ((assumption2_iff L C).mp hL2).1
  have hu_lam := lemma2a_minimizer_norm_le H hA1 hL2 hmeas hL0 hlam hmin
  have h0_norm : ‖(smokZeroInit (X := X) (W := W) H (r := r)).u‖ ≤ κ * C / lam := by
    rw [smokZeroInit_u, norm_zero]; positivity
  simpa only [smokZeroInit_u, sub_zero] using rate_conv_smokEmpiricalMin (M := M) H hA1 hL2 hL3
    hmeas hL0 hlam hη hη1 hP₂ (smokZeroInit_memSpan H) h0_norm hu_lam

/-- **Appendix C, Theorem 2 — Explicit
$\mathcal{O}(\eta / \lambda)$ / $\mathcal{O}(1 / (\lambda \sqrt{N}))$ Form under Bounded-Below
Loss**: when $\eta = P_1 / \sqrt{M + 1} \le 1 / \lambda$ and $\forall u,\; E_* \le E(u)$,
$\mathbb{E}[E^\lambda(\mathbf{u}^*_{\mathcal{S}}) - E^\lambda(\mathbf{u}^\lambda)] \le
C_1 (\eta / \lambda) = (C_1 P_1) / (\lambda \sqrt{M + 1})$. -/
theorem theorem2_convergence_rate_bddBelow {M : ℕ} {L : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C lam P₁ P₂ E_star : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C) (hL3 : Assumption3 L)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂)
    (hη_le : (P₁ / √(M + 1 : ℝ)) * lam ≤ 1)
    (hlow : ∀ u : ProductRKHS H r, E_star ≤ expectedLoss H L μ u)
    {u_lam : ProductRKHS H r} (hmin : IsMinOn (regExpectedLoss H L μ lam) Set.univ u_lam) :
    let η : ℝ := P₁ / √(M + 1 : ℝ)
    (∫ S, (regExpectedLoss H L μ lam
          (smokEmpiricalMin H L lam (fun _ ↦ η) (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H) S) -
        regExpectedLoss H L μ lam u_lam) ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤
      ((expectedLoss H L μ 0 - E_star) / P₁ ^ 2 + 2 * P₂ * κ * C + 8 * κ ^ 2 * C ^ 2 +
        2 * P₂ * κ * C + P₂ ^ 2 * P₁ ^ 2 + 2 * rademacherConst T r * κ ^ 2 * C ^ 2 / P₁) *
        (η / lam) := by
  intro η; rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, _, _, _⟩
  have hC : 0 ≤ C := ((assumption2_iff L C).mp hL2).1
  have hMpos : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hrt_pos : 0 < √(M + 1 : ℝ) := Real.sqrt_pos.mpr hMpos
  have hrt_ge_one : (1 : ℝ) ≤ √(M + 1 : ℝ) :=
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(M + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hη : 0 < η := div_pos hP₁ hrt_pos
  have hη_le_P₁ : η ≤ P₁ := div_le_self hP₁.le hrt_ge_one
  have hlam_norm : (lam / 2) * ‖u_lam‖ ^ 2 ≤ expectedLoss H L μ 0 - E_star := by
    have hopt : regExpectedLoss H L μ lam u_lam ≤ regExpectedLoss H L μ lam 0 :=
      hmin (Set.mem_univ 0)
    rw [regExpectedLoss_def, regExpectedLoss_def, norm_zero] at hopt; linarith [hlow u_lam]
  have hrate := theorem2_convergence_rate_penalized (M := M) H hA1 hL2 hL3 hmeas hL0 hlam hη hη_le
    hP₂ hmin
  have hterm1 : ‖u_lam‖ ^ 2 / (2 * ((M + 1 : ℝ)) * η) ≤
      ((expectedLoss H L μ 0 - E_star) / P₁ ^ 2) * (η / lam) := by
    have hid1 : ((expectedLoss H L μ 0 - E_star) / P₁ ^ 2) * (η / lam) =
        (expectedLoss H L μ 0 - E_star) / (lam * P₁ * √(M + 1 : ℝ)) := by
      dsimp only [η]; field_simp [hP₁.ne', hlam.ne', hrt_pos.ne']
    have hid2 : 2 * ((M + 1 : ℝ)) * η = 2 * P₁ * √(M + 1 : ℝ) := by
      calc 2 * ((M + 1 : ℝ)) * η =
            2 * (√(M + 1 : ℝ) * √(M + 1 : ℝ)) * (P₁ / √(M + 1 : ℝ)) := by
              dsimp only [η]; rw [Real.mul_self_sqrt hMpos.le]
        _ = 2 * P₁ * √(M + 1 : ℝ) := by field_simp [hrt_pos.ne']
    rw [hid1, hid2]
    have hdiv_norm : ‖u_lam‖ ^ 2 / 2 ≤ (expectedLoss H L μ 0 - E_star) / lam :=
      (le_div_iff₀ hlam).mpr (by linarith)
    calc ‖u_lam‖ ^ 2 / (2 * P₁ * √(M + 1 : ℝ)) = (‖u_lam‖ ^ 2 / 2) / (P₁ * √(M + 1 : ℝ)) := by ring
      _ ≤ ((expectedLoss H L μ 0 - E_star) / lam) / (P₁ * √(M + 1 : ℝ)) :=
          div_le_div_of_nonneg_right hdiv_norm (by positivity)
      _ = (expectedLoss H L μ 0 - E_star) / (lam * P₁ * √(M + 1 : ℝ)) := by ring
  have hterm2 : (2 * P₂ * κ * C / lam + 8 * κ ^ 2 * C ^ 2) * η ≤
      (2 * P₂ * κ * C + 8 * κ ^ 2 * C ^ 2) * (η / lam) := by
    have h2 : 8 * κ ^ 2 * C ^ 2 ≤ 8 * κ ^ 2 * C ^ 2 / lam :=
      (le_div_iff₀ hlam).mpr (mul_le_of_le_one_right (by positivity) hlam1)
    calc (2 * P₂ * κ * C / lam + 8 * κ ^ 2 * C ^ 2) * η ≤
          ((2 * P₂ * κ * C + 8 * κ ^ 2 * C ^ 2) / lam) * η :=
          mul_le_mul_of_nonneg_right (by rw [add_div]; exact add_le_add_right h2 _) hη.le
      _ = (2 * P₂ * κ * C + 8 * κ ^ 2 * C ^ 2) * (η / lam) := by ring
  have hterm3 : 2 * P₂ * κ * C * η ^ 2 ≤ (2 * P₂ * κ * C) * (η / lam) :=
    mul_le_mul_of_nonneg_left (by nlinarith [hη.le, (le_div_iff₀ hlam).mpr hη_le,
      show η * (1 / lam) = η / lam from by ring]) (by positivity)
  have hterm4 : P₂ ^ 2 * η ^ 3 ≤ (P₂ ^ 2 * P₁ ^ 2) * (η / lam) := by
    have hη2_le : η ^ 2 ≤ P₁ ^ 2 := by nlinarith [mul_le_mul hη_le_P₁ hη_le_P₁ hη.le hP₁.le]
    have hη_le_div : η ≤ η / lam := (le_div_iff₀ hlam).mpr (mul_le_of_le_one_right hη.le hlam1)
    simpa only [show η ^ 3 = η ^ 2 * η from by ring, mul_assoc] using
      mul_le_mul_of_nonneg_left (mul_le_mul hη2_le hη_le_div hη.le (sq_nonneg _)) (sq_nonneg P₂)
  have hterm5 : 2 * rademacherConst T r * κ ^ 2 * C ^ 2 / (lam * √(M + 1 : ℝ)) =
      (2 * rademacherConst T r * κ ^ 2 * C ^ 2 / P₁) * (η / lam) := by
    dsimp only [η]; field_simp [hP₁.ne', hlam.ne', hrt_pos.ne']
  linarith

/-- **Section 5, Theorem 1 (lines 405–415)** for unpenalized cost $c$
($\psi = 0$ specialization of `theorem2_convergence_rate_penalized`). -/
theorem theorem1_convergence_rate {M : ℕ} {c : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C lam η P₂ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hc2 : Assumption2 c C) (hc3 : Assumption3 c)
    (hmeas : ∀ v, Measurable (fun z ↦ c v z)) (hc0 : Integrable (fun z ↦ c 0 z) μ)
    (hlam : 0 < lam) (hη : 0 < η) (hη1 : η * lam ≤ 1) (hP₂ : 0 ≤ P₂)
    {u_lam : ProductRKHS H r} (hmin : IsMinOn (regExpectedLoss H c μ lam) Set.univ u_lam) :
    (∫ S, (regExpectedLoss H c μ lam
          (smokEmpiricalMin H c lam (fun _ ↦ η) (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H) S) -
        regExpectedLoss H c μ lam u_lam) ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤
      ‖u_lam‖ ^ 2 / (2 * ((M + 1 : ℝ)) * η) +
        (2 * P₂ * κ * C / lam + 8 * κ ^ 2 * C ^ 2) * η +
        2 * P₂ * κ * C * η ^ 2 + P₂ ^ 2 * η ^ 3 +
        2 * rademacherConst T r * κ ^ 2 * C ^ 2 / (lam * √(M + 1 : ℝ)) :=
  theorem2_convergence_rate_penalized H hA1 hc2 hc3 hmeas hc0 hlam hη hη1 hP₂ hmin

/-- **Section 5, Theorem 1** — $\mathcal{O}(\eta / \lambda)$ /
$\mathcal{O}(1 / (\lambda \sqrt{N}))$ bound for unpenalized cost $c$ under `E_star ≤ E(u)`. -/
theorem theorem1_convergence_rate_bddBelow {M : ℕ} {c : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C lam P₁ P₂ E_star : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hc2 : Assumption2 c C) (hc3 : Assumption3 c)
    (hmeas : ∀ v, Measurable (fun z ↦ c v z)) (hc0 : Integrable (fun z ↦ c 0 z) μ)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂)
    (hη_le : (P₁ / √(M + 1 : ℝ)) * lam ≤ 1)
    (hlow : ∀ u : ProductRKHS H r, E_star ≤ expectedLoss H c μ u)
    {u_lam : ProductRKHS H r} (hmin : IsMinOn (regExpectedLoss H c μ lam) Set.univ u_lam) :
    let η : ℝ := P₁ / √(M + 1 : ℝ)
    (∫ S, (regExpectedLoss H c μ lam
          (smokEmpiricalMin H c lam (fun _ ↦ η) (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H) S) -
        regExpectedLoss H c μ lam u_lam) ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤
      ((expectedLoss H c μ 0 - E_star) / P₁ ^ 2 + 2 * P₂ * κ * C + 8 * κ ^ 2 * C ^ 2 +
        2 * P₂ * κ * C + P₂ ^ 2 * P₁ ^ 2 + 2 * rademacherConst T r * κ ^ 2 * C ^ 2 / P₁) *
        (η / lam) :=
  theorem2_convergence_rate_bddBelow H hA1 hc2 hc3 hmeas hc0 hlam hlam1 hP₁ hP₂
    hη_le hlow hmin

end Theorems1And2

/-! ### 3. Section 5 Corollary 1: $L_1$ Consistency and Convergence in Probability -/

section Corollary1

private lemma integrable_loss_evalAugmentedRule {X : Type*} {T : ℕ} {W : Fin T → Type*}
    [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
    [MeasurableSpace (FullData X W)] [OpensMeasurableSpace (FullData X W)]
    {r : Fin T → ℕ} {L : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {C : ℝ} (hL2 : Assumption2 L C) (hmeas : ∀ v, Measurable (fun z ↦ L v z))
    (hL0 : Integrable (fun z ↦ L 0 z) μ) (u : AugmentedRule X W r) :
    Integrable (fun z ↦ L (evalAugmentedRule u z) z) μ := by
  rcases (assumption2_iff L C).mp hL2 with ⟨hC, hL_lip⟩
  have hcont := continuous_evalAugmentedRule u
  have hm := (measurable_uncurry_loss_of_assumption2 hL2 hmeas).comp
    (hcont.measurable.prodMk measurable_id)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_norm.comp hcont).continuousOn
  have hdiff : Integrable (fun z ↦ L (evalAugmentedRule u z) z - L 0 z) μ := by
    refine Integrable.of_bound (hm.sub (hmeas 0)).aestronglyMeasurable (C * B)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |L (evalAugmentedRule u z) z - L 0 z|
        ≤ C * ‖evalAugmentedRule u z - 0‖ := hL_lip z _ _
      _ ≤ C * B := by
          rw [sub_zero]; exact mul_le_mul_of_nonneg_left
            (by simpa [abs_of_nonneg (norm_nonneg _)] using hB z (Set.mem_univ z)) hC
  exact (hdiff.add hL0).congr (ae_of_all _ fun z ↦ sub_add_cancel _ _)

private lemma const_le_expectedLoss_of_le {X : Type*} {T : ℕ} {W : Fin T → Type*}
    [TopologicalSpace X] [∀ t, TopologicalSpace (W t)] [MeasurableSpace (FullData X W)]
    [OpensMeasurableSpace (FullData X W)]
    (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}
    {L : DecisionVec T r → FullData X W → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C c₀ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ)
    (hlow : ∀ v z, c₀ ≤ L v z) (u : ProductRKHS H r) : c₀ ≤ expectedLoss H L μ u := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  rw [expectedLoss_def]
  exact (by simp [Measure.real_def] : c₀ = ∫ _z, c₀ ∂μ).le.trans (integral_mono
    (integrable_const c₀) (integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 u)
    fun z ↦ hlow _ z)

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
  [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
  [MeasurableSpace X] [∀ t, MeasurableSpace (W t)] [OpensMeasurableSpace (FullData X W)]
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

/-- **Universal-kernel zero approximation gap over $\mathcal{F}$**:
every continuous augmented rule $u_{\mathrm{Bar}} \in \mathcal{F}$ is approximated arbitrarily
closely in expected loss by $\mathbf{u}_{\mathcal{H}} \in \mathcal{H}$, while conversely every
$\mathbf{u}_{\mathcal{H}} \in \mathcal{H}$ embeds into $\mathcal{F}$ via `toAugmentedRule`
with identical expected cost. -/
theorem inf_expectedLoss_eq_uncondExpectedCost {L : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hL2 : Assumption2 L C)
    (hmeas : ∀ v, Measurable (fun z ↦ L v z)) (hL0 : Integrable (fun z ↦ L 0 z) μ)
    (uBar : AugmentedRule X W r) :
    (∀ u : ProductRKHS H r,
      uncondExpectedCost L μ (toAugmentedRule H ((assumption1_iff H κ).mp hA1).2.1 u) =
        expectedLoss H L μ u) ∧
    (∀ δ > 0, ∃ u : ProductRKHS H r,
      expectedLoss H L μ u ≤ uncondExpectedCost L μ uBar + δ) := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, huniv, hk_bdd⟩
  rcases (assumption2_iff L C).mp hL2 with ⟨hC, hL_lip⟩
  refine ⟨fun u ↦ by simp [uncondExpectedCost_def, expectedLoss_def,
    evalAugmentedRule_toAugmentedRule], fun δ hδ ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_productRKHS_dist_evalDecision_lt H r huniv uBar
    (ε := δ / (C + 1)) (div_pos hδ (by linarith))
  refine ⟨u, ?_⟩
  have hint_u := integrable_loss_evalDecision H hκ hk_cont hk_bdd hL2 hmeas hL0 u
  have hint_bar := integrable_loss_evalAugmentedRule hL2 hmeas hL0 uBar
  rw [expectedLoss_def, uncondExpectedCost_def]
  calc (∫ z, L (evalDecision H u z) z ∂μ)
      ≤ ∫ z, (L (evalAugmentedRule uBar z) z + δ) ∂μ := by
        refine integral_mono hint_u (hint_bar.add (integrable_const δ)) fun z ↦ ?_
        have h1 : L (evalDecision H u z) z - L (evalAugmentedRule uBar z) z ≤ δ :=
          ((le_abs_self _).trans (hL_lip z _ _)).trans <|
            (mul_le_mul_of_nonneg_left (hu z).le hC).trans <|
              by rw [← mul_div_assoc]; exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
        linarith
    _ = (∫ z, L (evalAugmentedRule uBar z) z ∂μ) + δ := by
        rw [integral_add hint_bar (integrable_const δ)]; simp [Measure.real_def]

/-- **Section 5, Corollary 1 (lines 416–422)**:
under Assumptions 1–3, with universal kernels, $\lambda_N \to 0$,
$\lambda_N \sqrt{N} \to \infty$, $\eta_N = P_1 / \sqrt{N}$, and $\varepsilon_N = P_2 \eta_N^2$,
Algorithm 2 converges in $L_1$ to the optimal augmented rule cost $E(\mathbf{u}^*)$ over
$\mathcal{F}$: $\lim_{M \to \infty} \mathbb{E}[|E(\mathbf{u}^*_{\mathcal{S}}) -
E(\mathbf{u}^*)|] = 0$. -/
theorem corollary1_l1_convergence {c : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C P₁ P₂ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hc2 : Assumption2 c C) (hc3 : Assumption3 c)
    (hmeas : ∀ v, Measurable (fun z ↦ c v z)) (hc0 : Integrable (fun z ↦ c 0 z) μ)
    (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) (uStar : AugmentedRule X W r)
    (huStar : IsMinOn (uncondExpectedCost c μ) Set.univ uStar) (lam : ℕ → ℝ)
    (hlam_pos : ∀ N, 0 < lam N) (hlam_zero : Tendsto lam atTop (𝓝 0))
    (hlam_sqrt : Tendsto (fun N : ℕ ↦ lam (N + 1) * √(N + 1 : ℝ)) atTop atTop) :
    Tendsto (fun M : ℕ ↦
        let η : ℝ := P₁ / √(M + 1 : ℝ)
        ∫ S, |expectedLoss H c μ
            (smokEmpiricalMin H c (lam (M + 1)) (fun _ ↦ η) (fun _ ↦ P₂ * η ^ 2)
              (smokZeroInit H) S) - uncondExpectedCost c μ uStar|
          ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ))
      atTop (𝓝 0) := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, _, _, _⟩
  have hC : 0 ≤ C := ((assumption2_iff c C).mp hc2).1
  have hgap := inf_expectedLoss_eq_uncondExpectedCost H hA1 hc2 hmeas hc0 uStar
  have hge_star : ∀ u : ProductRKHS H r, uncondExpectedCost c μ uStar ≤ expectedLoss H c μ u :=
    fun u ↦ (huStar trivial).trans_eq (hgap.1 u)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨u_δ, hu_δ⟩ := hgap.2 (δ / 3) (by positivity)
  rcases eventually_smok_schedule (P₁ := P₁) hlam_zero hlam_sqrt with
    ⟨hlam_ev1, hsqrt_ev, _⟩
  let K_rate : ℝ := (expectedLoss H c μ 0 - uncondExpectedCost c μ uStar) / P₁ ^ 2 +
    2 * P₂ * κ * C + 8 * κ ^ 2 * C ^ 2 + 2 * P₂ * κ * C + P₂ ^ 2 * P₁ ^ 2 +
    2 * rademacherConst T r * κ ^ 2 * C ^ 2 / P₁
  have hM_ev := hlam_ev1.and ((eventually_smok_norm_lt hlam_zero (s := ‖u_δ‖ ^ 2) (b := δ / 3)
    (by positivity)).and (hsqrt_ev.and
      (eventually_smok_rate_lt hlam_sqrt (K := K_rate) (P₁ := P₁) (b := δ / 3)
        (by positivity))))
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hM_ev
  refine ⟨M₀, fun M hM ↦ ?_⟩
  rcases hM₀ M hM with ⟨hlam1, hlam_uδ, hsqrt_M, hrate_M⟩
  let η : ℝ := P₁ / √(M + 1 : ℝ)
  let P := Measure.pi (fun _ : Fin (M + 1) ↦ μ)
  let u_S : (Fin (M + 1) → FullData X W) → ProductRKHS H r :=
    smokEmpiricalMin H c (lam (M + 1)) (fun _ ↦ η) (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H)
  obtain ⟨hη, hη_lam, h0_norm⟩ := smok_eta_schedule_step H hκ hC hP₁ (hlam_pos (M + 1)) hlam1
    hsqrt_M
  obtain ⟨u_lam, hu_lam_min⟩ :=
    (existsUnique_isMinOn_regExpectedLoss H hA1 hc2 hc3 hmeas hc0 (hlam_pos (M + 1))).exists
  have hbd := theorem1_convergence_rate_bddBelow (M := M) H hA1 hc2 hc3 hmeas hc0
    (hlam_pos (M + 1)) hlam1 hP₁ hP₂ hη_lam hge_star hu_lam_min
  have hreg_uδ : regExpectedLoss H c μ (lam (M + 1)) u_lam - uncondExpectedCost c μ uStar <
      2 * (δ / 3) := by
    have h1 : regExpectedLoss H c μ (lam (M + 1)) u_lam ≤
        regExpectedLoss H c μ (lam (M + 1)) u_δ := hu_lam_min (Set.mem_univ u_δ)
    simp only [regExpectedLoss_def] at h1 ⊢; linarith
  have hpt_abs : ∀ S, |expectedLoss H c μ (u_S S) - uncondExpectedCost c μ uStar| ≤
      (regExpectedLoss H c μ (lam (M + 1)) (u_S S) -
          regExpectedLoss H c μ (lam (M + 1)) u_lam) +
        (regExpectedLoss H c μ (lam (M + 1)) u_lam - uncondExpectedCost c μ uStar) := fun S ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (hge_star (u_S S))), regExpectedLoss_def]
    linarith [mul_nonneg (div_nonneg (hlam_pos (M + 1)).le zero_le_two) (sq_nonneg ‖u_S S‖)]
  have hu_S_int := integrable_expectedLoss_smokEmpiricalMin (M := M) H hA1 hc2 hmeas hc0 hc2 hc3
    hmeas (hlam_pos (M + 1)) hη.le hη_lam h0_norm (lam := lam (M + 1)) (P₂ := P₂)
  have hu_S_int0 : Integrable (fun S ↦ expectedLoss H c μ (u_S S)) P := by
    simpa only [regExpectedLoss_def, zero_div, zero_mul, add_zero] using
      integrable_expectedLoss_smokEmpiricalMin (M := M) H hA1 hc2 hmeas hc0 hc2 hc3 hmeas
        (hlam_pos (M + 1)) hη.le hη_lam h0_norm (lam := 0) (P₂ := P₂)
  have hint1 : Integrable (fun S ↦ regExpectedLoss H c μ (lam (M + 1)) (u_S S) -
      regExpectedLoss H c μ (lam (M + 1)) u_lam) P := hu_S_int.sub (integrable_const _)
  have hint_rhs : Integrable (fun S ↦ (regExpectedLoss H c μ (lam (M + 1)) (u_S S) -
      regExpectedLoss H c μ (lam (M + 1)) u_lam) +
      (regExpectedLoss H c μ (lam (M + 1)) u_lam - uncondExpectedCost c μ uStar)) P :=
    hint1.add (integrable_const _)
  have hint_mono := integral_mono (hu_S_int0.sub (integrable_const _)).abs hint_rhs hpt_abs
  have hadd : (∫ S, (regExpectedLoss H c μ (lam (M + 1)) (u_S S) -
        regExpectedLoss H c μ (lam (M + 1)) u_lam) +
      (regExpectedLoss H c μ (lam (M + 1)) u_lam - uncondExpectedCost c μ uStar) ∂P) =
      (∫ S, regExpectedLoss H c μ (lam (M + 1)) (u_S S) -
        regExpectedLoss H c μ (lam (M + 1)) u_lam ∂P) +
      (regExpectedLoss H c μ (lam (M + 1)) u_lam - uncondExpectedCost c μ uStar) := by
    rw [integral_add hint1 (integrable_const _), integral_const]
    simp [P, Measure.real_def]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact hint_mono.trans_lt (by rw [hadd]; linarith)

/-- **Section 5, Convergence in Probability (line 426)**:
since $L_1$ convergence implies convergence in probability (via Markov's inequality),
for every $\varepsilon > 0$,
$\mathbb{P}(|E(\mathbf{u}^*_{\mathcal{S}}) - E(\mathbf{u}^*)| \ge \varepsilon) \to 0$ as
$M \to \infty$. -/
theorem corollary1_convergence_in_probability {c : DecisionVec T r → FullData X W → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C P₁ P₂ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hc2 : Assumption2 c C) (hc3 : Assumption3 c)
    (hmeas : ∀ v, Measurable (fun z ↦ c v z)) (hc0 : Integrable (fun z ↦ c 0 z) μ)
    (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) (uStar : AugmentedRule X W r)
    (huStar : IsMinOn (uncondExpectedCost c μ) Set.univ uStar) (lam : ℕ → ℝ)
    (hlam_pos : ∀ N, 0 < lam N) (hlam_zero : Tendsto lam atTop (𝓝 0))
    (hlam_sqrt : Tendsto (fun N : ℕ ↦ lam (N + 1) * √(N + 1 : ℝ)) atTop atTop)
    {ε_prob : ℝ} (hε : 0 < ε_prob) :
    Tendsto (fun M : ℕ ↦
        let η : ℝ := P₁ / √(M + 1 : ℝ)
        (Measure.pi fun _ : Fin (M + 1) ↦ μ)
          {S | ε_prob ≤ |expectedLoss H c μ
            (smokEmpiricalMin H c (lam (M + 1)) (fun _ ↦ η) (fun _ ↦ P₂ * η ^ 2)
              (smokZeroInit H) S) - uncondExpectedCost c μ uStar|})
      atTop (𝓝 0) := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, _, _, _⟩
  have hC : 0 ≤ C := ((assumption2_iff c C).mp hc2).1
  have hl1 := corollary1_l1_convergence H hA1 hc2 hc3 hmeas hc0 hP₁ hP₂ uStar huStar lam
    hlam_pos hlam_zero hlam_sqrt
  have h_enn : Tendsto (fun M : ℕ ↦ ENNReal.ofReal ((∫ S, |expectedLoss H c μ
      (smokEmpiricalMin H c (lam (M + 1)) (fun _ ↦ P₁ / √(M + 1 : ℝ))
        (fun _ ↦ P₂ * (P₁ / √(M + 1 : ℝ)) ^ 2) (smokZeroInit H) S) -
      uncondExpectedCost c μ uStar| ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) / ε_prob))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal (by simpa using hl1.div_const ε_prob)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_enn
    (Filter.Eventually.of_forall fun _ ↦ by simp) ?_
  rcases eventually_smok_schedule (P₁ := P₁) hlam_zero hlam_sqrt with ⟨hlam_ev1, hsqrt_ev, _⟩
  filter_upwards [hsqrt_ev, hlam_ev1] with M hsqrt_M hlam1
  let η : ℝ := P₁ / √(M + 1 : ℝ); let P := Measure.pi (fun _ : Fin (M + 1) ↦ μ)
  let f : (Fin (M + 1) → FullData X W) → ℝ := fun S ↦ |expectedLoss H c μ (smokEmpiricalMin H c
    (lam (M + 1)) (fun _ ↦ η) (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H) S) -
    uncondExpectedCost c μ uStar|
  obtain ⟨hη, hη_lam, h0_norm⟩ := smok_eta_schedule_step H hκ hC hP₁ (hlam_pos (M + 1)) hlam1
    hsqrt_M
  have hf_int : Integrable f P := by
    have h1 := integrable_expectedLoss_smokEmpiricalMin (M := M) H hA1 hc2 hmeas hc0 hc2 hc3 hmeas
      (hlam_pos (M + 1)) hη.le hη_lam h0_norm (lam := 0) (P₂ := P₂)
    simp only [regExpectedLoss_def, zero_div, zero_mul, add_zero] at h1
    exact (h1.sub (integrable_const _)).abs
  have hle_real : P.real {S | ε_prob ≤ f S} ≤ (∫ S, f S ∂P) / ε_prob := by
    rw [le_div_iff₀ hε, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun S ↦ abs_nonneg _) hf_int ε_prob
  change P {S | ε_prob ≤ f S} ≤ ENNReal.ofReal ((∫ S, f S ∂P) / ε_prob)
  rw [show P {S | ε_prob ≤ f S} = ENNReal.ofReal (P.real {S | ε_prob ≤ f S}) from by
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]]
  exact ENNReal.ofReal_le_ofReal hle_real

end Corollary1

/-! ### 4. Appendix B Lemma 7 and Appendix C Corollary 2: Constrained Penalty Convergence -/

section Lemma7

variable {X : Type*} {T Q : ℕ} {W : Fin T → Type*}
  [TopologicalSpace X] [∀ t, TopologicalSpace (W t)]
  [MeasurableSpace X] [∀ t, MeasurableSpace (W t)] [OpensMeasurableSpace (FullData X W)]
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

private lemma integrable_constraintViolation_evalDecision {c : DecisionVec T r → FullData X W → ℝ}
    {g : Fin Q → DecisionVec T r → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C C_pen ψ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hc2 : Assumption2 c C) (hm_c : ∀ v, Measurable (fun z ↦ c v z))
    (hc0 : Integrable (fun z ↦ c 0 z) μ) (hψ : 0 < ψ)
    (hp2 : Assumption2 (penalizedLoss c g ψ) C_pen)
    (hm_p : ∀ v, Measurable (fun z ↦ penalizedLoss c g ψ v z))
    (hp0 : Integrable (fun z ↦ penalizedLoss c g ψ 0 z) μ) (u : ProductRKHS H r) :
    Integrable (fun z ↦ constraintViolation g (evalDecision H u z)) μ ∧
    ∫ z, constraintViolation g (evalDecision H u z) ∂μ =
      (expectedLoss H (penalizedLoss c g ψ) μ u - expectedLoss H c μ u) / ψ := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  have hint_p := integrable_loss_evalDecision H hκ hk_cont hk_bdd hp2 hm_p hp0 u
  have hint_c := integrable_loss_evalDecision H hκ hk_cont hk_bdd hc2 hm_c hc0 u
  have hfun : (fun z ↦ constraintViolation g (evalDecision H u z)) =
      fun z ↦ ψ⁻¹ * (penalizedLoss c g ψ (evalDecision H u z) z - c (evalDecision H u z) z) :=
    funext fun z ↦ by rw [penalizedLoss_def]; field_simp [hψ.ne']; ring
  refine ⟨by rw [hfun]; exact (hint_p.sub hint_c).const_mul ψ⁻¹, ?_⟩
  rw [hfun, integral_const_mul, integral_sub hint_p hint_c, expectedLoss_def, expectedLoss_def]
  ring

private lemma expectedLoss_constraintViolation_continuous {c : DecisionVec T r → FullData X W → ℝ}
    {g : Fin Q → DecisionVec T r → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C C_pen ψ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) (hc2 : Assumption2 c C)
    (hm_c : ∀ v, Measurable (fun z ↦ c v z)) (hc0 : Integrable (fun z ↦ c 0 z) μ) (hψ : 0 < ψ)
    (hp2 : Assumption2 (penalizedLoss c g ψ) C_pen)
    (hm_p : ∀ v, Measurable (fun z ↦ penalizedLoss c g ψ v z))
    (hp0 : Integrable (fun z ↦ penalizedLoss c g ψ 0 z) μ) :
    Continuous (fun u : ProductRKHS H r ↦ ∫ z, constraintViolation g (evalDecision H u z) ∂μ) := by
  rw [show (fun u : ProductRKHS H r ↦ ∫ z, constraintViolation g (evalDecision H u z) ∂μ) =
      fun u ↦ (expectedLoss H (penalizedLoss c g ψ) μ u - expectedLoss H c μ u) / ψ from
    funext fun u ↦ (integrable_constraintViolation_evalDecision H hA1 hc2 hm_c hc0 hψ hp2 hm_p
      hp0 u).2]
  exact ((continuous_expectedLoss H hA1 hp2 hm_p hp0).sub
    (continuous_expectedLoss H hA1 hc2 hm_c hc0)).div_const ψ

private lemma integrable_constraintViolation_of_continuous {c : DecisionVec T r → FullData X W → ℝ}
    {g : Fin Q → DecisionVec T r → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C ψ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) (hc2 : Assumption2 c C)
    (hm_c : ∀ v, Measurable (fun z ↦ c v z)) (hc0 : Integrable (fun z ↦ c 0 z) μ) (hψ : 0 < ψ)
    (hg_cont : ∀ q, Continuous (g q)) (u : ProductRKHS H r) :
    Integrable (fun z ↦ constraintViolation g (evalDecision H u z)) μ ∧
    ∫ z, constraintViolation g (evalDecision H u z) ∂μ =
      (expectedLoss H (penalizedLoss c g ψ) μ u - expectedLoss H c μ u) / ψ := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  have hcv_cont : Continuous (constraintViolation g) := by
    rw [show constraintViolation g = fun v ↦ ∑ q : Fin Q, max (0 : ℝ) (g q v) ^ 2 from
      funext (constraintViolation_def g)]; fun_prop
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : DecisionVec T r) (κ * ‖u‖))
    |>.exists_bound_of_continuousOn hcv_cont.continuousOn
  have hint_V : Integrable (fun z ↦ constraintViolation g (evalDecision H u z)) μ :=
    Integrable.of_bound ((hcv_cont.comp (continuous_evalDecision_of_continuous_stageKernel H
      hk_cont u)).measurable.aestronglyMeasurable) B (ae_of_all _ fun z ↦
      hB _ (mem_closedBall_zero_iff.mpr (norm_evalDecision_le_of_kernel_sq_le H hκ
        (fun t ↦ hk_bdd t z) u)))
  have hint_c := integrable_loss_evalDecision H hκ hk_cont hk_bdd hc2 hm_c hc0 u
  have hfun : (fun z ↦ penalizedLoss c g ψ (evalDecision H u z) z) =
      fun z ↦ c (evalDecision H u z) z + ψ * constraintViolation g (evalDecision H u z) :=
    funext fun z ↦ penalizedLoss_def c g ψ _ z
  refine ⟨hint_V, ?_⟩
  rw [expectedLoss_def, expectedLoss_def, hfun, integral_add hint_c (hint_V.const_mul ψ),
    integral_const_mul]; field_simp [hψ.ne']; ring

private lemma expectedLoss_penalized_hat_le {c : DecisionVec T r → FullData X W → ℝ}
    {g : Fin Q → DecisionVec T r → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C C₀ lam ψ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hc2 : Assumption2 c C) (hm_c : ∀ v, Measurable (fun z ↦ c v z))
    (hc0 : Integrable (fun z ↦ c 0 z) μ) {u_hat : ProductRKHS H r}
    (hfeas : ∀ z, IsVecFeasible g (evalDecision H u_hat z))
    (hC₀ : ∀ z, c (evalDecision H u_hat z) z ≤ C₀) {u_opt : ProductRKHS H r}
    (hmin : IsMinOn (regExpectedLoss H (penalizedLoss c g ψ) μ lam) Set.univ u_opt) :
    expectedLoss H (penalizedLoss c g ψ) μ u_opt + (lam / 2) * ‖u_opt‖ ^ 2 ≤
      C₀ + (lam / 2) * ‖u_hat‖ ^ 2 := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  have hE_hat : expectedLoss H (penalizedLoss c g ψ) μ u_hat = expectedLoss H c μ u_hat := by
    simp only [expectedLoss_def]
    exact integral_congr_ae (ae_of_all _ fun z ↦ penalizedLoss_eq_of_isVecFeasible (hfeas z) z)
  have hE_hat_le : expectedLoss H c μ u_hat ≤ C₀ := by
    rw [expectedLoss_def]
    exact (integral_mono (integrable_loss_evalDecision H hκ hk_cont hk_bdd hc2 hm_c hc0 u_hat)
      (integrable_const C₀) hC₀).trans_eq (by simp [Measure.real_def])
  have hmin_le : regExpectedLoss H (penalizedLoss c g ψ) μ lam u_opt ≤
      regExpectedLoss H (penalizedLoss c g ψ) μ lam u_hat := hmin (Set.mem_univ u_hat)
  simp_rw [regExpectedLoss_def] at hmin_le; rw [hE_hat] at hmin_le; linarith

/-- **Appendix B, Lemma 7 (lines 1009–1021) — Unconditional Form**:
given continuous constraints $g_q$ and a feasible RKHS rule $\hat{\mathbf{u}}$ with
$c(\hat{\mathbf{u}}(\mathbf{z}), \mathbf{z}) \le C_0$, using `Assumption2 c C` to lower-bound
$E^\lambda(\mathbf{u}^{\lambda, \psi}) \ge E(0) - \frac{\kappa^2 C^2}{2 \lambda}$ without
assuming $c \ge 0$ or global Lipschitz continuity of `penalizedLoss`. -/
theorem lemma7_constraintViolation_le {c : DecisionVec T r → FullData X W → ℝ}
    {g : Fin Q → DecisionVec T r → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C C₀ lam ψ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hc2 : Assumption2 c C) (hm_c : ∀ v, Measurable (fun z ↦ c v z))
    (hc0 : Integrable (fun z ↦ c 0 z) μ) (hlam : 0 < lam) (hψ : 0 < ψ)
    (hg_cont : ∀ q, Continuous (g q))
    {u_hat : ProductRKHS H r} (hfeas : ∀ z, IsVecFeasible g (evalDecision H u_hat z))
    (hC₀ : ∀ z, c (evalDecision H u_hat z) z ≤ C₀)
    {u_lam_psi : ProductRKHS H r}
    (hmin : IsMinOn (regExpectedLoss H (penalizedLoss c g ψ) μ lam) Set.univ u_lam_psi) :
    ∫ z, constraintViolation g (evalDecision H u_lam_psi z) ∂μ ≤
      (C₀ + (lam / 2) * ‖u_hat‖ ^ 2 - (expectedLoss H c μ 0 - (κ * C) ^ 2 / (2 * lam))) / ψ := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  have hV := integrable_constraintViolation_of_continuous H hA1 hc2 hm_c hc0 hψ hg_cont u_lam_psi
  have hhat := expectedLoss_penalized_hat_le H hA1 hc2 hm_c hc0 hfeas hC₀ hmin
  have hlip := abs_expectedLoss_sub_le H hκ hk_cont hk_bdd hc2 hm_c hc0 u_lam_psi 0
  rw [sub_zero] at hlip
  have hE_low : expectedLoss H c μ 0 - κ * C * ‖u_lam_psi‖ ≤ expectedLoss H c μ u_lam_psi := by
    linarith [(abs_le.mp hlip).1]
  have hquad : 0 ≤ (lam * ‖u_lam_psi‖ - κ * C) ^ 2 / (2 * lam) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have halg : expectedLoss H c μ 0 - κ * C * ‖u_lam_psi‖ + (lam / 2) * ‖u_lam_psi‖ ^ 2 -
        (expectedLoss H c μ 0 - (κ * C) ^ 2 / (2 * lam)) =
      (lam * ‖u_lam_psi‖ - κ * C) ^ 2 / (2 * lam) := by field_simp [hlam.ne']; ring
  rw [hV.2]; exact div_le_div_of_nonneg_right (by linarith) hψ.le

/-- **Appendix B, Lemma 7 (line 1018) — Lower-Bounded Cost Form**:
when $c_0 \le c(\mathbf{v}, \mathbf{z})$ everywhere and each $g_q$ is continuous, the constraint
violation is bounded by $(C_0 + \frac{\lambda}{2} \|\hat{\mathbf{u}}\|^2 - c_0) / \psi$. -/
theorem lemma7_constraintViolation_le_of_lower_bound {c : DecisionVec T r → FullData X W → ℝ}
    {g : Fin Q → DecisionVec T r → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C c₀ C₀ lam ψ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hc2 : Assumption2 c C) (hm_c : ∀ v, Measurable (fun z ↦ c v z))
    (hc0 : Integrable (fun z ↦ c 0 z) μ) (hlam : 0 < lam) (hψ : 0 < ψ)
    (hg_cont : ∀ q, Continuous (g q))
    (hc_low : ∀ v z, c₀ ≤ c v z) {u_hat : ProductRKHS H r}
    (hfeas : ∀ z, IsVecFeasible g (evalDecision H u_hat z))
    (hC₀ : ∀ z, c (evalDecision H u_hat z) z ≤ C₀) {u_lam_psi : ProductRKHS H r}
    (hmin : IsMinOn (regExpectedLoss H (penalizedLoss c g ψ) μ lam) Set.univ u_lam_psi) :
    ∫ z, constraintViolation g (evalDecision H u_lam_psi z) ∂μ ≤
      (C₀ + (lam / 2) * ‖u_hat‖ ^ 2 - c₀) / ψ := by
  have hV := integrable_constraintViolation_of_continuous H hA1 hc2 hm_c hc0 hψ hg_cont u_lam_psi
  have hhat := expectedLoss_penalized_hat_le H hA1 hc2 hm_c hc0 hfeas hC₀ hmin
  have hc0_le := const_le_expectedLoss_of_le H hA1 hc2 hm_c hc0 hc_low u_lam_psi
  have hnn : 0 ≤ (lam / 2) * ‖u_lam_psi‖ ^ 2 := by positivity
  rw [hV.2]; exact div_le_div_of_nonneg_right (by linarith) hψ.le

/-- **Appendix B, Lemma 7 (line 1012)**:
expected squared constraint violation of $\mathbf{u}^{\lambda, \psi}$ vanishes as
$\psi \to \infty$ for any continuous constraints $g_q$. -/
theorem lemma7_tendsto_constraintViolation_zero {c : DecisionVec T r → FullData X W → ℝ}
    {g : Fin Q → DecisionVec T r → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C C₀ lam : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hc2 : Assumption2 c C) (hm_c : ∀ v, Measurable (fun z ↦ c v z))
    (hc0 : Integrable (fun z ↦ c 0 z) μ) (hlam : 0 < lam)
    (hg_cont : ∀ q, Continuous (g q))
    {u_hat : ProductRKHS H r} (hfeas : ∀ z, IsVecFeasible g (evalDecision H u_hat z))
    (hC₀ : ∀ z, c (evalDecision H u_hat z) z ≤ C₀) {u_lam_psi : ℝ → ProductRKHS H r}
    (hmin : ∀ ψ, 0 < ψ →
      IsMinOn (regExpectedLoss H (penalizedLoss c g ψ) μ lam) Set.univ (u_lam_psi ψ)) :
    Tendsto (fun ψ : ℝ ↦ ∫ z, constraintViolation g (evalDecision H (u_lam_psi ψ) z) ∂μ)
      atTop (𝓝 0) := by
  let K : ℝ := C₀ + (lam / 2) * ‖u_hat‖ ^ 2 - (expectedLoss H c μ 0 - (κ * C) ^ 2 / (2 * lam))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun ψ : ℝ ↦ K / ψ) atTop (𝓝 0))
    (Filter.Eventually.of_forall fun ψ ↦
      integral_nonneg fun z ↦ constraintViolation_nonneg g (evalDecision H (u_lam_psi ψ) z)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ψ hψ
  exact lemma7_constraintViolation_le H hA1 hc2 hm_c hc0 hlam hψ hg_cont hfeas hC₀ (hmin ψ hψ)

end Lemma7

section Corollary2

variable {X : Type*} {T Q : ℕ} {W : Fin T → Type*}
  [TopologicalSpace X] [CompactSpace X] [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)]
  [MeasurableSpace X] [∀ t, MeasurableSpace (W t)] [OpensMeasurableSpace (FullData X W)]
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

/-- **Appendix C, Corollary 2a (line 1049)**:
for any tolerance $\delta > 0$, for all sufficiently large penalty parameters $\psi$ and all
sufficiently large sample sizes $M + 1$, the expected squared constraint violation of Algorithm 2's
solution $\mathbf{u}^*_{\mathcal{S}, \psi}$ is strictly less than $\delta$. -/
theorem corollary2a_constraintViolation_eventually_lt
    {c : DecisionVec T r → FullData X W → ℝ} {g : Fin Q → DecisionVec T r → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C_c c₀ C₀ P₁ P₂ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hc2 : Assumption2 c C_c)
    (hm_c : ∀ v, Measurable (fun z ↦ c v z)) (hc0 : Integrable (fun z ↦ c 0 z) μ)
    (hc_low : ∀ v z, c₀ ≤ c v z) {u_hat : ProductRKHS H r}
    (hfeas : ∀ z, IsVecFeasible g (evalDecision H u_hat z))
    (hC₀ : ∀ z, c (evalDecision H u_hat z) z ≤ C₀)
    {C_pen : ℝ → ℝ}
    (hp2 : ∀ ψ, 0 < ψ → Assumption2 (penalizedLoss c g ψ) (C_pen ψ))
    (hp3 : ∀ ψ, 0 < ψ → Assumption3 (penalizedLoss c g ψ))
    (hm_p : ∀ ψ, 0 < ψ → ∀ v, Measurable (fun z ↦ penalizedLoss c g ψ v z))
    (hp0 : ∀ ψ, 0 < ψ → Integrable (fun z ↦ penalizedLoss c g ψ 0 z) μ)
    (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) (lam : ℕ → ℝ) (hlam_pos : ∀ N, 0 < lam N)
    (hlam_zero : Tendsto lam atTop (𝓝 0))
    (hlam_sqrt : Tendsto (fun N : ℕ ↦ lam (N + 1) * √(N + 1 : ℝ)) atTop atTop) :
    ∀ δ > 0, ∀ᶠ ψ : ℝ in atTop, ∀ᶠ M : ℕ in atTop,
      let η : ℝ := P₁ / √(M + 1 : ℝ)
      (∫ S, (∫ z, constraintViolation g (evalDecision H
            (smokEmpiricalMin H (penalizedLoss c g ψ) (lam (M + 1)) (fun _ ↦ η)
              (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H) S) z) ∂μ)
          ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) < δ := by
  intro δ hδ
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  have hE_hat_le : expectedLoss H c μ u_hat ≤ C₀ := by
    rw [expectedLoss_def]; exact (integral_mono
      (integrable_loss_evalDecision H hκ hk_cont hk_bdd hc2 hm_c hc0 u_hat)
      (integrable_const C₀) hC₀).trans_eq (by simp [Measure.real_def])
  have hc₀_le_C₀ : 0 ≤ C₀ - c₀ := by
    linarith [const_le_expectedLoss_of_le H hA1 hc2 hm_c hc0 hc_low u_hat]
  filter_upwards [eventually_ge_atTop (max 1 ((C₀ - c₀ + 1) / (δ / 2)))] with ψ hψ_ge
  have hψ : 0 < ψ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hψ_ge)
  have hCpen_nn : 0 ≤ C_pen ψ := ((assumption2_iff _ (C_pen ψ)).mp (hp2 ψ hψ)).1
  have hgap_ψ : (C₀ - c₀) / ψ < δ / 2 := (div_lt_iff₀ hψ).mpr
    (by linarith [(div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hψ_ge)])
  have hlow_ψ : ∀ u : ProductRKHS H r, c₀ ≤ expectedLoss H (penalizedLoss c g ψ) μ u :=
    const_le_expectedLoss_of_le H hA1 (hp2 ψ hψ) (hm_p ψ hψ) (hp0 ψ hψ)
      fun v z ↦ (hc_low _ z).trans (le_penalizedLoss c g hψ.le _ z)
  rcases eventually_smok_schedule (P₁ := P₁) hlam_zero hlam_sqrt with
    ⟨hlam_ev1, hsqrt_ev, _⟩
  let K_ψ : ℝ := (expectedLoss H (penalizedLoss c g ψ) μ 0 - c₀) / P₁ ^ 2 +
    2 * P₂ * κ * C_pen ψ + 8 * κ ^ 2 * (C_pen ψ) ^ 2 + 2 * P₂ * κ * C_pen ψ + P₂ ^ 2 * P₁ ^ 2 +
    2 * rademacherConst T r * κ ^ 2 * (C_pen ψ) ^ 2 / P₁
  filter_upwards [hlam_ev1,
    eventually_smok_norm_lt hlam_zero (s := ‖u_hat‖ ^ 2) (b := ψ * (δ / 4)) (by positivity),
    hsqrt_ev,
    eventually_smok_rate_lt hlam_sqrt (K := K_ψ) (P₁ := P₁) (b := ψ * (δ / 4)) (by positivity)]
    with M hlam1 hlam_hat hsqrt_M hrate_M
  let η : ℝ := P₁ / √(M + 1 : ℝ)
  let P := Measure.pi (fun _ : Fin (M + 1) ↦ μ)
  let u_S : (Fin (M + 1) → FullData X W) → ProductRKHS H r :=
    smokEmpiricalMin H (penalizedLoss c g ψ) (lam (M + 1)) (fun _ ↦ η) (fun _ ↦ P₂ * η ^ 2)
      (smokZeroInit H)
  obtain ⟨hη, hη_lam, h0_norm⟩ := smok_eta_schedule_step H hκ hCpen_nn hP₁ (hlam_pos (M + 1)) hlam1
    hsqrt_M
  obtain ⟨u_lam, hu_lam_min⟩ := (existsUnique_isMinOn_regExpectedLoss H hA1 (hp2 ψ hψ) (hp3 ψ hψ)
    (hm_p ψ hψ) (hp0 ψ hψ) (hlam_pos (M + 1))).exists
  have hbd := theorem2_convergence_rate_bddBelow (M := M) H hA1 (hp2 ψ hψ) (hp3 ψ hψ)
    (hm_p ψ hψ) (hp0 ψ hψ) (hlam_pos (M + 1)) hlam1 hP₁ hP₂ hη_lam hlow_ψ hu_lam_min
  have hreg_hat : regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) u_lam ≤
      C₀ + (lam (M + 1) / 2) * ‖u_hat‖ ^ 2 := by
    rw [regExpectedLoss_def]
    exact expectedLoss_penalized_hat_le H hA1 hc2 hm_c hc0 hfeas hC₀ hu_lam_min
  have hu_S_int_p := integrable_expectedLoss_smokEmpiricalMin (M := M) H hA1 (hp2 ψ hψ)
    (hm_p ψ hψ) (hp0 ψ hψ) (hp2 ψ hψ) (hp3 ψ hψ) (hm_p ψ hψ) (hlam_pos (M + 1)) hη.le hη_lam
    h0_norm (lam := lam (M + 1)) (P₂ := P₂)
  have hu_S_meas_V :
      Measurable (fun S ↦ ∫ z, constraintViolation g (evalDecision H (u_S S) z) ∂μ) :=
    measurable_comp_smokEmpiricalMin H hA1 (hp2 ψ hψ) (hp3 ψ hψ) (hm_p ψ hψ)
      (lam (M + 1)) (fun _ ↦ η) (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H)
      (expectedLoss_constraintViolation_continuous H hA1 hc2 hm_c hc0 hψ (hp2 ψ hψ) (hm_p ψ hψ)
        (hp0 ψ hψ))
  have hV_pt : ∀ S, ∫ z, constraintViolation g (evalDecision H (u_S S) z) ∂μ ≤
      (regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) (u_S S) - c₀) / ψ := fun S ↦ by
    have hV_S := (integrable_constraintViolation_evalDecision H hA1 hc2 hm_c hc0 hψ (hp2 ψ hψ)
      (hm_p ψ hψ) (hp0 ψ hψ) (u_S S)).2
    have hlow_c := const_le_expectedLoss_of_le H hA1 hc2 hm_c hc0 hc_low (u_S S)
    have hnn_reg : 0 ≤ (lam (M + 1) / 2) * ‖u_S S‖ ^ 2 :=
      mul_nonneg (div_nonneg (hlam_pos (M + 1)).le zero_le_two) (sq_nonneg _)
    rw [hV_S]; refine div_le_div_of_nonneg_right ?_ hψ.le; rw [regExpectedLoss_def]; linarith
  have hint_sub : Integrable
      (fun S ↦ (regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) (u_S S) - c₀) / ψ) P := by
    have h1 : Integrable
        (fun S ↦ regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) (u_S S) - c₀) P :=
      hu_S_int_p.sub (integrable_const c₀)
    exact h1.div_const ψ
  have hint_V : Integrable (fun S ↦ ∫ z, constraintViolation g (evalDecision H (u_S S) z) ∂μ) P :=
    Integrable.mono' hint_sub hu_S_meas_V.aestronglyMeasurable (ae_of_all P fun S ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z ↦
        constraintViolation_nonneg g _)]; exact hV_pt S)
  have hint_mono := integral_mono hint_V hint_sub hV_pt
  have hrhs_eq : (∫ S, (regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) (u_S S) - c₀) / ψ
        ∂P) =
      ((∫ S, (regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) (u_S S) -
          regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) u_lam) ∂P) +
        (regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) u_lam - c₀)) / ψ := by
    rw [integral_div]; congr 1
    have hsplit : (fun S ↦ regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) (u_S S) - c₀) =
        fun S ↦ (regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) (u_S S) -
            regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) u_lam) +
          (regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) u_lam - c₀) :=
      funext fun _ ↦ by ring
    have hint1 : Integrable (fun S ↦
        regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) (u_S S) -
          regExpectedLoss H (penalizedLoss c g ψ) μ (lam (M + 1)) u_lam) P :=
      hu_S_int_p.sub (integrable_const _)
    rw [hsplit, integral_add hint1 (integrable_const _), integral_const]
    simp [P, Measure.real_def]
  rw [hrhs_eq] at hint_mono
  have hC₀_lt : C₀ - c₀ < ψ * (δ / 2) := ((div_lt_iff₀ hψ).mp hgap_ψ).trans_eq (mul_comm _ _)
  exact hint_mono.trans_lt ((div_lt_iff₀ hψ).mpr (by linarith [hbd.trans_lt hrate_M]))

/-- **Appendix C, Corollary 2a (Limit Form)**:
if $L_V(\psi)$ is the $M \to \infty$ limit of expected constraint violation at penalty $\psi$,
then $L_V(\psi) \to 0$ as $\psi \to \infty$. -/
theorem corollary2a_constraintViolation_tendsto_zero
    {c : DecisionVec T r → FullData X W → ℝ} {g : Fin Q → DecisionVec T r → ℝ}
    {μ : Measure (FullData X W)} [IsProbabilityMeasure μ] {κ C_c c₀ C₀ P₁ P₂ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) (hc2 : Assumption2 c C_c)
    (hm_c : ∀ v, Measurable (fun z ↦ c v z)) (hc0 : Integrable (fun z ↦ c 0 z) μ)
    (hc_low : ∀ v z, c₀ ≤ c v z) {u_hat : ProductRKHS H r}
    (hfeas : ∀ z, IsVecFeasible g (evalDecision H u_hat z))
    (hC₀ : ∀ z, c (evalDecision H u_hat z) z ≤ C₀)
    {C_pen : ℝ → ℝ}
    (hp2 : ∀ ψ, 0 < ψ → Assumption2 (penalizedLoss c g ψ) (C_pen ψ))
    (hp3 : ∀ ψ, 0 < ψ → Assumption3 (penalizedLoss c g ψ))
    (hm_p : ∀ ψ, 0 < ψ → ∀ v, Measurable (fun z ↦ penalizedLoss c g ψ v z))
    (hp0 : ∀ ψ, 0 < ψ → Integrable (fun z ↦ penalizedLoss c g ψ 0 z) μ)
    (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) (lam : ℕ → ℝ) (hlam_pos : ∀ N, 0 < lam N)
    (hlam_zero : Tendsto lam atTop (𝓝 0))
    (hlam_sqrt : Tendsto (fun N : ℕ ↦ lam (N + 1) * √(N + 1 : ℝ)) atTop atTop)
    (L_V : ℝ → ℝ)
    (hLV : ∀ ψ, 0 < ψ → Tendsto (fun M : ℕ ↦
        let η : ℝ := P₁ / √(M + 1 : ℝ)
        ∫ S, (∫ z, constraintViolation g (evalDecision H
            (smokEmpiricalMin H (penalizedLoss c g ψ) (lam (M + 1)) (fun _ ↦ η)
              (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H) S) z) ∂μ)
          ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) atTop (𝓝 (L_V ψ))) :
    Tendsto L_V atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  have hev := corollary2a_constraintViolation_eventually_lt H hA1 hc2 hm_c hc0 hc_low hfeas hC₀
    hp2 hp3 hm_p hp0 hP₁ hP₂ lam hlam_pos hlam_zero hlam_sqrt (δ / 2) (half_pos hδ)
  obtain ⟨ψ₀, hψ₀⟩ := Filter.eventually_atTop.mp (hev.and (eventually_gt_atTop (0 : ℝ)))
  refine ⟨ψ₀, fun ψ hψ ↦ ?_⟩; rcases hψ₀ ψ hψ with ⟨hM_ev, hψ_pos⟩
  have hLV_le : L_V ψ ≤ δ / 2 :=
    le_of_tendsto (hLV ψ hψ_pos) (by filter_upwards [hM_ev] with M hM; exact hM.le)
  have hLV_nn : 0 ≤ L_V ψ := ge_of_tendsto (hLV ψ hψ_pos) (Filter.Eventually.of_forall fun M ↦
    integral_nonneg fun S ↦ integral_nonneg fun z ↦ constraintViolation_nonneg g _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hLV_nn]; linarith

/-- **Appendix C, Corollary 2b (line 1050)**:
for every $\psi > 0$, Algorithm 2 applied to the penalized loss $c^\psi$ converges in $L_1$ to the
optimal penalized augmented-rule cost $E^\psi(\mathbf{u}^\psi)$ over $\mathcal{F}$. -/
theorem corollary2b_penalized_l1_convergence {c : DecisionVec T r → FullData X W → ℝ}
    {g : Fin Q → DecisionVec T r → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C_pen P₁ P₂ ψ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hp2 : Assumption2 (penalizedLoss c g ψ) C_pen) (hp3 : Assumption3 (penalizedLoss c g ψ))
    (hm_p : ∀ v, Measurable (fun z ↦ penalizedLoss c g ψ v z))
    (hp0 : Integrable (fun z ↦ penalizedLoss c g ψ 0 z) μ)
    (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) (uPsi : AugmentedRule X W r)
    (huPsi : IsMinOn (uncondExpectedCost (penalizedLoss c g ψ) μ) Set.univ uPsi)
    (lam : ℕ → ℝ) (hlam_pos : ∀ N, 0 < lam N) (hlam_zero : Tendsto lam atTop (𝓝 0))
    (hlam_sqrt : Tendsto (fun N : ℕ ↦ lam (N + 1) * √(N + 1 : ℝ)) atTop atTop) :
    Tendsto (fun M : ℕ ↦
        let η : ℝ := P₁ / √(M + 1 : ℝ)
        ∫ S, |expectedLoss H (penalizedLoss c g ψ) μ
            (smokEmpiricalMin H (penalizedLoss c g ψ) (lam (M + 1)) (fun _ ↦ η)
              (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H) S) -
            uncondExpectedCost (penalizedLoss c g ψ) μ uPsi|
          ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ))
      atTop (𝓝 0) :=
  corollary1_l1_convergence H hA1 hp2 hp3 hm_p hp0 hP₁ hP₂ uPsi huPsi lam hlam_pos hlam_zero
    hlam_sqrt

/-- **Appendix C, Corollary 2c (line 1051)**:
for every $\psi > 0$, the expected unpenalized cost $\mathbb{E}[E(\mathbf{u}^*_{\mathcal{S},
\psi})]$ is asymptotically bounded above by the constrained optimum $E(\mathbf{u}^*)$ over
feasible rules in $\mathcal{F}$ (expressed both as `∀ δ > 0, ∀ᶠ M, 𝔼[E(u^*_{S,ψ})] ≤ E(u^*) + δ`
and as `Tendsto (fun M ↦ max 0 (𝔼[E(u^*_{S,ψ})] - E(u^*))) atTop (𝓝 0)`). -/
theorem corollary2c_expected_cost_asymptotic_le {c : DecisionVec T r → FullData X W → ℝ}
    {g : Fin Q → DecisionVec T r → ℝ} {μ : Measure (FullData X W)} [IsProbabilityMeasure μ]
    {κ C_c C_pen P₁ P₂ ψ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ)
    (hc2 : Assumption2 c C_c) (hm_c : ∀ v, Measurable (fun z ↦ c v z))
    (hc0 : Integrable (fun z ↦ c 0 z) μ) (hψ : 0 < ψ)
    (hp2 : Assumption2 (penalizedLoss c g ψ) C_pen) (hp3 : Assumption3 (penalizedLoss c g ψ))
    (hm_p : ∀ v, Measurable (fun z ↦ penalizedLoss c g ψ v z))
    (hp0 : Integrable (fun z ↦ penalizedLoss c g ψ 0 z) μ)
    (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) (uStar : AugmentedRule X W r)
    (hStar_feas : IsRuleFeasible g uStar) (uPsi : AugmentedRule X W r)
    (huPsi : IsMinOn (uncondExpectedCost (penalizedLoss c g ψ) μ) Set.univ uPsi)
    (lam : ℕ → ℝ) (hlam_pos : ∀ N, 0 < lam N) (hlam_zero : Tendsto lam atTop (𝓝 0))
    (hlam_sqrt : Tendsto (fun N : ℕ ↦ lam (N + 1) * √(N + 1 : ℝ)) atTop atTop) :
    (∀ δ > 0, ∀ᶠ M : ℕ in atTop,
      let η : ℝ := P₁ / √(M + 1 : ℝ)
      (∫ S, expectedLoss H c μ
          (smokEmpiricalMin H (penalizedLoss c g ψ) (lam (M + 1)) (fun _ ↦ η)
            (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H) S)
        ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤ uncondExpectedCost c μ uStar + δ) ∧
    Tendsto (fun M : ℕ ↦
        let η : ℝ := P₁ / √(M + 1 : ℝ)
        max 0 ((∫ S, expectedLoss H c μ
            (smokEmpiricalMin H (penalizedLoss c g ψ) (lam (M + 1)) (fun _ ↦ η)
              (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H) S)
          ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) - uncondExpectedCost c μ uStar))
      atTop (𝓝 0) := by
  rcases (assumption1_iff (X := X) (W := W) H κ).mp hA1 with ⟨hκ, hk_cont, _, hk_bdd⟩
  have hp_nn : 0 ≤ C_pen := ((assumption2_iff _ C_pen).mp hp2).1
  have hPsi_le :
      uncondExpectedCost (penalizedLoss c g ψ) μ uPsi ≤ uncondExpectedCost c μ uStar := by
    refine (huPsi (Set.mem_univ uStar)).trans_eq ?_
    rw [uncondExpectedCost_def, uncondExpectedCost_def]
    exact integral_congr_ae (ae_of_all _ fun z ↦
      penalizedLoss_eq_of_isVecFeasible ((isRuleFeasible_iff g uStar).mp hStar_feas z) z)
  have hl1 := corollary2b_penalized_l1_convergence H hA1 hp2 hp3 hm_p hp0 hP₁ hP₂ uPsi huPsi lam
    hlam_pos hlam_zero hlam_sqrt
  rcases eventually_smok_schedule (P₁ := P₁) hlam_zero hlam_sqrt with ⟨hlam_ev1, hsqrt_ev, _⟩
  have hbound_ev : ∀ᶠ M : ℕ in atTop,
      let η : ℝ := P₁ / √(M + 1 : ℝ)
      (∫ S, expectedLoss H c μ
          (smokEmpiricalMin H (penalizedLoss c g ψ) (lam (M + 1)) (fun _ ↦ η)
            (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H) S)
        ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) - uncondExpectedCost c μ uStar ≤
      ∫ S, |expectedLoss H (penalizedLoss c g ψ) μ
          (smokEmpiricalMin H (penalizedLoss c g ψ) (lam (M + 1)) (fun _ ↦ η)
            (fun _ ↦ P₂ * η ^ 2) (smokZeroInit H) S) -
          uncondExpectedCost (penalizedLoss c g ψ) μ uPsi|
        ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ) := by
    filter_upwards [hlam_ev1, hsqrt_ev] with M hlam1 hsqrt_M
    let η : ℝ := P₁ / √(M + 1 : ℝ)
    let P := Measure.pi (fun _ : Fin (M + 1) ↦ μ)
    let u_S : (Fin (M + 1) → FullData X W) → ProductRKHS H r :=
      smokEmpiricalMin H (penalizedLoss c g ψ) (lam (M + 1)) (fun _ ↦ η) (fun _ ↦ P₂ * η ^ 2)
        (smokZeroInit H)
    obtain ⟨hη, hη_lam, h0_norm⟩ := smok_eta_schedule_step H hκ hp_nn hP₁ (hlam_pos (M + 1)) hlam1
      hsqrt_M
    have hu_S_int_c : Integrable (fun S ↦ expectedLoss H c μ (u_S S)) P := by
      simpa only [regExpectedLoss_def, zero_div, zero_mul, add_zero] using
        integrable_expectedLoss_smokEmpiricalMin (M := M) H hA1 hc2 hm_c hc0 hp2 hp3 hm_p
          (hlam_pos (M + 1)) hη.le hη_lam h0_norm (lam := 0) (P₂ := P₂)
    have hu_S_int_p : Integrable (fun S ↦ expectedLoss H (penalizedLoss c g ψ) μ (u_S S)) P := by
      simpa only [regExpectedLoss_def, zero_div, zero_mul, add_zero] using
        integrable_expectedLoss_smokEmpiricalMin (M := M) H hA1 hp2 hm_p hp0 hp2 hp3 hm_p
          (hlam_pos (M + 1)) hη.le hη_lam h0_norm (lam := 0) (P₂ := P₂)
    have hc_le_p : ∀ u : ProductRKHS H r,
        expectedLoss H c μ u ≤ expectedLoss H (penalizedLoss c g ψ) μ u := fun u ↦ by
      rw [expectedLoss_def, expectedLoss_def]
      exact integral_mono (integrable_loss_evalDecision H hκ hk_cont hk_bdd hc2 hm_c hc0 u)
        (integrable_loss_evalDecision H hκ hk_cont hk_bdd hp2 hm_p hp0 u)
        fun z ↦ le_penalizedLoss c g hψ.le _ z
    have hpt_le : ∀ S, expectedLoss H c μ (u_S S) - uncondExpectedCost c μ uStar ≤
        |expectedLoss H (penalizedLoss c g ψ) μ (u_S S) -
          uncondExpectedCost (penalizedLoss c g ψ) μ uPsi| := fun S ↦ by
      linarith [hc_le_p (u_S S), le_abs_self (expectedLoss H (penalizedLoss c g ψ) μ (u_S S) -
        uncondExpectedCost (penalizedLoss c g ψ) μ uPsi)]
    have hint_lhs : Integrable (fun S ↦ expectedLoss H c μ (u_S S) -
        uncondExpectedCost c μ uStar) P := hu_S_int_c.sub (integrable_const _)
    have hint_rhs : Integrable (fun S ↦ |expectedLoss H (penalizedLoss c g ψ) μ (u_S S) -
        uncondExpectedCost (penalizedLoss c g ψ) μ uPsi|) P :=
      (hu_S_int_p.sub (integrable_const _)).abs
    have hint_mono := integral_mono hint_lhs hint_rhs hpt_le
    rw [integral_sub hu_S_int_c (integrable_const _), integral_const] at hint_mono
    simpa [P, Measure.real_def] using hint_mono
  refine ⟨fun δ hδ ↦ ?_, ?_⟩
  · filter_upwards [hbound_ev, hl1.eventually (gt_mem_nhds hδ)] with M hbd hl1_M
    dsimp only at hbd hl1_M; linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl1
      (Filter.Eventually.of_forall fun _ ↦ le_max_left _ _) ?_
    filter_upwards [hbound_ev] with M hbd
    exact max_le (integral_nonneg fun _ ↦ abs_nonneg _) hbd

end Corollary2

end Papers.arxiv_2303_06515
