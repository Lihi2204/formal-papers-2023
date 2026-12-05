module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio D Palomo, Jamol Pender, "Overlap
   Times in the $GI^B/GI/\infty$ Queue", arXiv:2302.07410, https://arxiv.org/abs/2302.07410v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07410/README.md.
-/

public import Papers.arxiv_2302_07410.Defs

import Papers.arxiv_2302_07410.TupleHelpers

/-!
# Shared-Batch Multi-Batch $k$-Tuple Overlap Times in $GI^{\mathcal{B}}/GI/\infty$ and
$GI^{\mathcal{B}}/M/\infty$

Multi-batch $k$-tuple overlap formulas ($k = m + 1$, $n_1 < \dots < n_k$) when all batches share
a single (possibly random) batch size $\mathcal{B} \sim \mu_B$ independent of the inter-arrival
and service processes (`IsSharedBatchGIInfQueue`). Without assuming independence across batches,
the batch-size expectation pulls outside the $k$-fold product, validating the literal
single-$\mathcal{B}$
formulas of equations (22) and (23) for arbitrary positive batch-size distributions $\mu_B$.

## Main declarations

- `Papers.arxiv_2302_07410.sharedBatchFirstTupleOverlap_prob_gt`: upper-tail distribution for
  first-of-each-batch $k$-tuple overlap under a shared random batch size $\mathcal{B}$.
- `Papers.arxiv_2302_07410.sharedBatchFirstTupleOverlap_prob_gt_exp`,
  `Papers.arxiv_2302_07410.sharedBatchFirstTupleOverlap_integral_exp`: exponential-service
  upper-tail and mean overlap formulas (literal equations (22) and (23)).
- `Papers.arxiv_2302_07410.sharedBatchLastTupleOverlap_prob_gt`,
  `Papers.arxiv_2302_07410.sharedBatchLastTupleOverlap_prob_gt_exp`: upper-tail distributions
  for last-of-each-batch $k$-tuple overlap under general and exponential service times.

## Source correspondence

Corresponds to Section , Subsections `First of Each Batch`
(`main.tex:445-497`, eqs. (21)–(23)) and `Last of Each Batch` (`main.tex:501-539`, eqs. (24)–(25)),
in the shared-batch interpretation $\mathcal{B}$ (`IsSharedBatchGIInfQueue`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2302_07410

section Helpers

private lemma IsSharedBatchGIInfQueue.cond_service_prod_prob {Ω : Type*} [MeasurableSpace Ω]
    {μA μS : Measure ℝ} {μB : Measure ℕ} {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    {B : Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : IsSharedBatchGIInfQueue μA μS μB ξ S B P) {m : ℕ} {idx : Fin (m + 1) → ℕ}
    (hidx : StrictMono idx) {F : (b : ℕ) → (Fin b → ℝ) → ℝ} (hF : ∀ b, Measurable (F b))
    {u : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ} (hu : ∀ i, Measurable (u i))
    {φ : ℕ → ℝ → ℝ} (hφ_meas : ∀ b, Measurable (φ b))
    (hφ_nonneg : ∀ b x, 0 ≤ φ b x) (hφ_le_one : ∀ b x, φ b x ≤ 1)
    (hφ : ∀ (i : Fin (m + 1)) (b : ℕ) (x : ℝ), 1 ≤ b →
      P.real {ω | x < F b (fun j : Fin b ↦ S (idx i) j.1 ω)} = φ b x) :
    P {ω | ∀ i : Fin (m + 1), u i (fun r ↦ arrivalTime ξ (idx r) ω) <
        F (B ω) (fun j : Fin (B ω) ↦ S (idx i) j.1 ω)} =
      ∫⁻ ω, ENNReal.ofReal (∏ i : Fin (m + 1),
        φ (B ω) (u i (fun r ↦ arrivalTime ξ (idx r) ω))) ∂P := by
  let W : Ω → (Fin (m + 1) → ℝ) × ℕ := fun ω ↦ (fun i ↦ arrivalTime ξ (idx i) ω, B ω)
  let U : Ω → (ℕ × ℕ → ℝ) := fun ω p ↦ S p.1 p.2 ω
  have hW_meas : Measurable W :=
    (Measurable.of_eval fun i ↦ measurable_arrivalTime hQ.measurable_interarrival (idx i)).prodMk
      hQ.measurable_batch
  have hU_meas : Measurable U := Measurable.of_eval fun p ↦ hQ.measurable_service p.1 p.2
  have hWU_indep : IndepFun W U P := by
    let ψ₁ : (ℕ → ℝ) × ℕ → (Fin (m + 1) → ℝ) × ℕ :=
      fun q ↦ (fun i ↦ ∑ r ∈ range (idx i), q.1 r, q.2)
    have hψ₁ : Measurable ψ₁ :=
      (Measurable.of_eval fun i ↦ Finset.measurable_sum (range (idx i)) fun r _ ↦
        (measurable_pi_apply r).comp measurable_fst).prodMk measurable_snd
    have hcomp := hQ.indepFun_processes.comp hψ₁ measurable_id
    have hWeq : (ψ₁ ∘ fun ω ↦ (fun n ↦ ξ n ω, B ω)) = W := by
      ext ω <;> simp [W, ψ₁, arrivalTime_def]
    rwa [hWeq] at hcomp
  let E : Set (((Fin (m + 1) → ℝ) × ℕ) × (ℕ × ℕ → ℝ)) :=
    {q | ∀ i : Fin (m + 1), u i q.1.1 < F q.1.2 (fun j : Fin q.1.2 ↦ q.2 (idx i, j.1))}
  have hE : MeasurableSet E := by
    have hEq : E = ⋂ i : Fin (m + 1), ⋃ b : ℕ,
        ({q : ((Fin (m + 1) → ℝ) × ℕ) × (ℕ × ℕ → ℝ) | q.1.2 = b} ∩
          {q | u i q.1.1 < F b (fun j : Fin b ↦ q.2 (idx i, j.1))}) := by
      ext q; simp only [E, mem_iInter, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun h i ↦ ⟨q.1.2, rfl, h i⟩, fun h i ↦ ?_⟩
      rcases h i with ⟨b, hb, hi⟩; rw [hb]; exact hi
    rw [hEq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun b ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const
    · exact measurableSet_lt ((hu i).comp (measurable_fst.comp measurable_fst))
        ((hF b).comp (Measurable.of_eval fun j ↦
          (measurable_pi_apply (idx i, j.1)).comp measurable_snd))
  have hsec_eq : ∀ ω, (P.map U).real {v | (W ω, v) ∈ E} =
      ∏ i : Fin (m + 1), φ (B ω) (u i (W ω).1) := by
    intro ω
    let b : ℕ := B ω
    let Y : Fin (m + 1) → Ω → ℝ := fun i ω' ↦ F b (fun j : Fin b ↦ S (idx i) j.1 ω')
    let κ := Σ _ : Fin (m + 1), Fin b
    have hinj : Function.Injective (fun p : κ ↦ (idx p.1, p.2.1)) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; simp only [Prod.mk.injEq] at h
      have hi : i₁ = i₂ := hidx.injective h.1; subst hi
      exact Sigma.ext rfl (heq_of_eq (Fin.ext h.2))
    have hY_iindep : iIndepFun Y P := iIndepFun_sigma_eval (hQ.iIndepFun_service.precomp hinj)
      (fun p : κ ↦ hQ.measurable_service (idx p.1) p.2.1) (fun _ ↦ hF b)
    have hY_meas : ∀ i, Measurable (Y i) :=
      fun i ↦ (hF b).comp (Measurable.of_eval fun j ↦ hQ.measurable_service (idx i) j.1)
    have hpre_eq : U ⁻¹' {v | (W ω, v) ∈ E} =
        (fun ω' i ↦ Y i ω') ⁻¹' (Set.univ.pi fun i ↦ Ioi (u i (W ω).1)) := by
      ext ω'; simp [E, U, Y, b, W]
    have hsec_m : MeasurableSet {v | (W ω, v) ∈ E} :=
      hE.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.real, Measure.map_apply hU_meas hsec_m, hpre_eq,
      ← Measure.map_apply (Measurable.of_eval hY_meas) (.univ_pi fun _ ↦ measurableSet_Ioi),
      hY_iindep.map_fun_eq_pi_map fun i ↦ (hY_meas i).aemeasurable,
      Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.map_apply (hY_meas i) measurableSet_Ioi]
    exact hφ i b (u i (W ω).1) (hQ.batch_pos ω)
  let g : Ω → ℝ := fun ω ↦ ∏ i : Fin (m + 1), φ (B ω) (u i (W ω).1)
  have hg_meas : Measurable g := by
    refine Finset.measurable_prod _ fun i _ s hs ↦ ?_
    have heq : (fun ω ↦ φ (B ω) (u i (W ω).1)) ⁻¹' s =
        ⋃ b : ℕ, ({ω | B ω = b} ∩ {ω | φ b (u i (W ω).1) ∈ s}) := by
      ext ω; simp only [Set.mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨B ω, rfl, h⟩, fun ⟨b, hb, h⟩ ↦ hb ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun b ↦
      (hQ.measurable_batch (measurableSet_singleton b)).inter
        (((hφ_meas b).comp ((hu i).comp (measurable_fst.comp hW_meas))) hs)
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ Finset.prod_nonneg fun i _ ↦ hφ_nonneg _ _
  have hg_int : Integrable g P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hg_nn ω)]
      exact Finset.prod_le_one₀ (fun i _ ↦ hφ_nonneg _ _) (fun i _ ↦ hφ_le_one _ _))
  have hev : {ω | ∀ i : Fin (m + 1), u i (fun r ↦ arrivalTime ξ (idx r) ω) <
      F (B ω) (fun j : Fin (B ω) ↦ S (idx i) j.1 ω)} =
      {ω | (W ω, U ω) ∈ E} := rfl
  rw [hev, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real,
    indepFun_measureReal_setOf_pair hW_meas hU_meas hWU_indep hE]
  simp_rw [hsec_eq]
  exact ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn)

private lemma IsSharedBatchGIInfQueue.batchStat_tupleOverlap_prob_gt {Ω : Type*}
    [MeasurableSpace Ω] {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : IsSharedBatchGIInfQueue μA μS μB ξ S B P) {m : ℕ} {idx : Fin (m + 1) → ℕ}
    (hidx : StrictMono idx) {F : (b : ℕ) → (Fin b → ℝ) → ℝ} (hF : ∀ b, Measurable (F b))
    {BStat : ℕ → (Ω → ℕ) → Ω → ℝ}
    (hBStat_eq : ∀ n (B' : Ω → ℕ) ω, BStat n B' ω = F (B' ω) (fun j : Fin (B' ω) ↦ S n j.1 ω))
    {φ : ℕ → ℝ → ℝ} (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_nonneg : ∀ b x, 0 ≤ φ b x) (hφ_le_one : ∀ b x, φ b x ≤ 1)
    (hφ : ∀ n (b : ℕ) x, 1 ≤ b → P.real {ω | x < BStat n (fun _ ↦ b) ω} = φ b x)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < tupleOverlap
      (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ BStat (idx i) B) ω} =
      ∫ ω, ∫ b, (∏ i : Fin (m + 1),
        φ b (t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i) ω))) ∂μB ∂P := by
  let u : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i a ↦ t + (a (Fin.last m) - a i)
  have hu : ∀ i, Measurable (u i) := fun i ↦ measurable_const.add
    ((measurable_pi_apply (Fin.last m)).sub (measurable_pi_apply i))
  have hcond := hQ.cond_service_prod_prob hidx hF hu (φ := φ)
    (fun b ↦ hφ_meas.comp (measurable_const.prodMk measurable_id))
    hφ_nonneg hφ_le_one fun i b x hb ↦ by
      have heq : {ω | x < F b (fun j : Fin b ↦ S (idx i) j.1 ω)} =
          {ω | x < BStat (idx i) (fun _ ↦ b) ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, hBStat_eq (idx i) (fun _ ↦ b) ω]
      rw [heq]; exact hφ (idx i) b x hb
  have hev : {ω | t < tupleOverlap
      (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ BStat (idx i) B) ω} =
      {ω | ∀ i : Fin (m + 1), u i (fun r ↦ arrivalTime ξ (idx r) ω) <
        F (B ω) (fun j : Fin (B ω) ↦ S (idx i) j.1 ω)} := by
    ext ω; simp only [Set.mem_ofPred_eq, u]; rw [tupleOverlap_gt_iff ht ω]
    exact forall_congr' fun i ↦ by rw [hBStat_eq (idx i) B ω]
  let X : Ω → (Fin (m + 1) → ℝ) := fun ω i ↦ arrivalTime ξ (idx i) ω
  let g : (Fin (m + 1) → ℝ) → ℕ → ℝ := fun a b ↦ ∏ i : Fin (m + 1), φ b (u i a)
  have hX_meas : Measurable X :=
    Measurable.of_eval fun i ↦ measurable_arrivalTime hQ.measurable_interarrival (idx i)
  have hg_meas : Measurable (Function.uncurry g) := by
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    exact hφ_meas.comp (measurable_snd.prodMk ((hu i).comp measurable_fst))
  have hg_bound : ∀ p : (Fin (m + 1) → ℝ) × ℕ, ‖g p.1 p.2‖ ≤ 1 := fun p ↦ by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hφ_nonneg _ _)]
    exact Finset.prod_le_one₀ (fun i _ ↦ hφ_nonneg _ _) (fun i _ ↦ hφ_le_one _ _)
  have hXB_indep : IndepFun X B P := by
    let Φ : (ℕ → ℝ) → (Fin (m + 1) → ℝ) := fun f i ↦ ∑ r ∈ range (idx i), f r
    have hcomp := hQ.indepFun_interarrival_batch.comp
      (Measurable.of_eval fun i ↦ Finset.measurable_sum (range (idx i)) fun r _ ↦
        measurable_pi_apply r)
      measurable_id
    have hXeq : (Φ ∘ fun ω n ↦ ξ n ω) = X := by ext ω i; simp [X, Φ, arrivalTime_def]
    exact hXeq ▸ hcomp
  have hg_nn : ∀ ω, 0 ≤ g (X ω) (B ω) := fun ω ↦ Finset.prod_nonneg fun i _ ↦ hφ_nonneg _ _
  have hg_int : Integrable (fun ω ↦ g (X ω) (B ω)) P := Integrable.of_bound
    (hg_meas.comp (hX_meas.prodMk hQ.measurable_batch)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ hg_bound (X ω, B ω))
  rw [Measure.real, hev, hcond, ← ofReal_integral_eq_lintegral_ofReal hg_int
      (Filter.Eventually.of_forall hg_nn), ENNReal.toReal_ofReal (integral_nonneg hg_nn),
    indepFun_integral_uncurry hX_meas hQ.measurable_batch hXB_indep hg_meas hg_bound,
    hQ.hasLaw_batch.map_eq]

end Helpers

/-! ### 1. First-of-Each-Batch $k$-Tuple Overlap Tail Distribution -/

/-- **Theorem (`\ref{batch_first_tuple}`, equation (21), shared random batch size $\mathcal{B}$)**:
For $k = m + 1$ ordered batches $n_1 < n_2 < \dots < n_k$ sharing a single random batch size
$\mathcal{B} \sim \mu_B$, the upper-tail probability of the first-of-each-batch $k$-tuple overlap
time is
$$\mathbb{P}(O_{n_1, \dots, n_k} > t) =
  \mathbb{E}\left[\int \prod_{i=1}^k \overline{G}(t + A_{n_k} - A_{n_i})^b \, d\mu_B(b)\right].$$ -/
theorem sharedBatchFirstTupleOverlap_prob_gt {Ω : Type*} [MeasurableSpace Ω]
    {μA μS : Measure ℝ} {μB : Measure ℕ} {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    {B : Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : IsSharedBatchGIInfQueue μA μS μB ξ S B P) {m : ℕ} {idx : Fin (m + 1) → ℕ}
    (hidx : StrictMono idx) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < batchFirstTupleOverlap
      (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) (fun _ ↦ B) ω} =
      ∫ ω, ∫ b, (∏ i : Fin (m + 1), (survivalFun μS
        (t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i) ω))) ^ b) ∂μB ∂P := by
  have hφ_meas : Measurable (Function.uncurry fun b : ℕ ↦ fun x : ℝ ↦ (survivalFun μS x) ^ b) :=
    ((measurable_survivalFun μS).comp measurable_snd).pow measurable_fst
  have hφ : ∀ n (b : ℕ) x, 1 ≤ b →
      P.real {ω | x < batchMin (S n) (fun _ ↦ b) ω} = (survivalFun μS x) ^ b := fun n b x hb ↦ by
    simp_rw [batchMin_eq_finInf]
    exact prob_lt_finInf_service hQ.measurable_service hQ.hasLaw_service
      hQ.iIndepFun_service n b hb x
  simp_rw [batchFirstTupleOverlap_apply]
  exact hQ.batchStat_tupleOverlap_prob_gt hidx measurable_finInf
    (fun n B' ω ↦ batchMin_eq_finInf (S n) B' ω) hφ_meas
    (fun b x ↦ pow_nonneg (survivalFun_nonneg μS x) b)
    (fun b x ↦ pow_le_one₀ (survivalFun_nonneg μS x) (survivalFun_le_one μS x)) hφ ht

/-! ### 2. $GI^{\mathcal{B}}/M/\infty$ First-of-Each-Batch Tail and Mean Overlap Formulas -/

/-- **Corollary (equation (22), literal single-$\mathcal{B}$ form)**: In the
$GI^{\mathcal{B}}/M/\infty$ queue with exponential service rate $\mu > 0$ and shared random batch
size $\mathcal{B} \sim \mu_B$, the first-of-each-batch $k$-tuple overlap tail distribution is
$$\mathbb{P}(O_{n_1, \dots, n_k} > t) =
  \mathbb{E}\left[e^{-\mu k t \mathcal{B}}
    \prod_{i=1}^{k-1} e^{-\mu \mathcal{B}(A_{n_k} - A_{n_i})}\right].$$ -/
theorem sharedBatchFirstTupleOverlap_prob_gt_exp {Ω : Type*} [MeasurableSpace Ω]
    {μA : Measure ℝ} {μB : Measure ℕ} {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    {B : Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {mu : ℝ} (hmu : 0 < mu) (hQ : IsSharedBatchGIInfQueue μA (expMeasure mu) μB ξ S B P)
    {m : ℕ} {idx : Fin (m + 1) → ℕ} (hidx : StrictMono idx) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < batchFirstTupleOverlap
      (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) (fun _ ↦ B) ω} =
      ∫ ω, ∫ b, Real.exp (-(mu * (m + 1) * t * b)) *
        (∏ i : Fin m, Real.exp (-(mu * b *
          (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i.castSucc) ω)))) ∂μB ∂P := by
  rw [sharedBatchFirstTupleOverlap_prob_gt hQ hidx ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_))
  have hsurv : ∀ i : Fin (m + 1),
      (survivalFun (expMeasure mu)
        (t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i) ω))) ^ b =
      Real.exp (-(mu *
        (t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i) ω)) * b)) := fun i ↦ by
    have hnn := add_nonneg ht (arrivalTime_sub_nonneg_of_le hQ.interarrival_nonneg
      (hidx.monotone (Fin.le_last i)) ω)
    rw [survivalFun_expMeasure_of_nonneg hmu hnn, neg_mul, ← Real.exp_nat_mul]; congr 1; ring
  simp_rw [hsurv, Fin.prod_univ_castSucc, sub_self, add_zero]
  have hsplit : ∀ i : Fin m,
      Real.exp (-(mu * (t + (arrivalTime ξ (idx (Fin.last m)) ω -
        arrivalTime ξ (idx i.castSucc) ω)) * b)) =
      Real.exp (-(mu * t * b)) * Real.exp (-(mu * b *
        (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i.castSucc) ω))) := fun i ↦ by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul]
  rw [mul_right_comm, ← Real.exp_add]; congr 1; congr 1; ring

/-- **Corollary (equation (23), literal single-$\mathcal{B}$ form)**: In the
$GI^{\mathcal{B}}/M/\infty$ queue with exponential service rate $\mu > 0$ and shared random batch
size $\mathcal{B} \sim \mu_B$, the expected first-of-each-batch $k$-tuple overlap time is
$$\mathbb{E}[O_{n_1, \dots, n_k}] =
  \frac{1}{\mu k} \mathbb{E}\left[\mathcal{B}^{-1}
    \prod_{i=1}^{k-1} e^{-\mu \mathcal{B}(A_{n_k} - A_{n_i})}\right].$$ -/
theorem sharedBatchFirstTupleOverlap_integral_exp {Ω : Type*} [MeasurableSpace Ω]
    {μA : Measure ℝ} {μB : Measure ℕ} {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    {B : Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {mu : ℝ} (hmu : 0 < mu) (hQ : IsSharedBatchGIInfQueue μA (expMeasure mu) μB ξ S B P)
    {m : ℕ} {idx : Fin (m + 1) → ℕ} (hidx : StrictMono idx) :
    ∫ ω, batchFirstTupleOverlap
      (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) (fun _ ↦ B) ω ∂P =
      (1 / (mu * (m + 1))) * ∫ ω, ∫ b, (b : ℝ)⁻¹ *
        (∏ i : Fin m, Real.exp (-(mu * b *
          (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i.castSucc) ω)))) ∂μB ∂P := by
  have hμ_prob : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  let Z : Ω → ℝ := batchFirstTupleOverlap
    (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) (fun _ ↦ B)
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω ↦ by
    dsimp only [Z]; rw [batchFirstTupleOverlap_apply]; exact tupleOverlap_nonneg _ _ ω
  have hZ_meas : Measurable Z := by
    dsimp only [Z]; rw [batchFirstTupleOverlap_def]
    exact measurable_tupleOverlap
      (fun i ↦ measurable_arrivalTime hQ.measurable_interarrival (idx i))
      (fun i ↦ measurable_batchMin (hQ.measurable_service (idx i)) hQ.measurable_batch)
  have hZ_le_S : ∀ ω, Z ω ≤ S (idx (Fin.last m)) 0 ω := by
    intro ω; dsimp only [Z]; rw [batchFirstTupleOverlap_apply, tupleOverlap_apply, max_le_iff]
    refine ⟨?_, hQ.service_nonneg (idx (Fin.last m)) 0 ω⟩
    have hinf_le := Finset.inf'_le (s := (Finset.univ : Finset (Fin (m + 1))))
      (fun i : Fin (m + 1) ↦
        departureTime (arrivalTime ξ (idx i)) (batchMin (S (idx i)) B) ω)
      (Finset.mem_univ (Fin.last m))
    rw [departureTime_apply] at hinf_le
    have hb := hQ.batch_pos ω
    have hmin_le : batchMin (S (idx (Fin.last m))) B ω ≤ S (idx (Fin.last m)) 0 ω := by
      rw [batchMin_of_pos _ hb]
      exact Finset.inf'_le (fun r ↦ S (idx (Fin.last m)) r ω) (Finset.mem_range.mpr hb)
    linarith
  have hS_int : Integrable (S (idx (Fin.last m)) 0) P :=
    integrable_expMeasure_service hmu (hQ.measurable_service (idx (Fin.last m)) 0)
      (hQ.hasLaw_service (idx (Fin.last m)) 0) (hQ.service_nonneg (idx (Fin.last m)) 0)
  have hZ_int : Integrable Z P := hS_int.mono' hZ_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hZ_nn ω)]; exact hZ_le_S ω)
  let Φ : Ω → ℝ := fun ω ↦ ∏ i : Fin m, Real.exp (-(mu * (B ω : ℝ) *
    (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i.castSucc) ω)))
  let C : Ω → ℝ := fun ω ↦ mu * (m + 1 : ℝ) * (B ω : ℝ)
  have hC_pos : ∀ ω, 0 < C ω := fun ω ↦
    mul_pos (mul_pos hmu (by positivity)) (Nat.cast_pos.mpr (hQ.batch_pos ω))
  have hΦ_meas : Measurable Φ := Finset.measurable_prod _ fun i _ ↦ Real.measurable_exp.comp
    (((measurable_const.mul (measurable_from_top.comp hQ.measurable_batch)).mul
      ((measurable_arrivalTime hQ.measurable_interarrival (idx (Fin.last m))).sub
        (measurable_arrivalTime hQ.measurable_interarrival (idx i.castSucc)))).neg)
  have hC_meas : Measurable C :=
    measurable_const.mul (measurable_from_top.comp hQ.measurable_batch)
  have hΦ_nn : ∀ ω, 0 ≤ Φ ω := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _
  have hΦ_le : ∀ ω, Φ ω ≤ 1 := fun ω ↦
    prod_exp_neg_le_one Finset.univ _ fun i _ ↦ mul_nonneg (mul_nonneg hmu.le (Nat.cast_nonneg _))
      (arrivalTime_sub_nonneg_of_le hQ.interarrival_nonneg
        (hidx.monotone (Fin.le_last i.castSucc)) ω)
  have htail_cond : ∀ t : ℝ, 0 ≤ t →
      P {ω | t < Z ω} = ∫⁻ ω, ENNReal.ofReal (Real.exp (-(C ω * t)) * Φ ω) ∂P := by
    intro t ht
    let u : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i a ↦ t + (a (Fin.last m) - a i)
    have hu : ∀ i, Measurable (u i) := fun i ↦ measurable_const.add
      ((measurable_pi_apply (Fin.last m)).sub (measurable_pi_apply i))
    have hcond := hQ.cond_service_prod_prob hidx measurable_finInf hu
      (fun b ↦ (measurable_survivalFun (expMeasure mu)).pow_const b)
      (fun b x ↦ pow_nonneg (survivalFun_nonneg _ x) b)
      (fun b x ↦ pow_le_one₀ (survivalFun_nonneg _ x) (survivalFun_le_one _ x))
      (fun i b x hb ↦ prob_lt_finInf_service hQ.measurable_service hQ.hasLaw_service
        hQ.iIndepFun_service (idx i) b hb x)
    have hev : {ω | t < Z ω} =
        {ω | ∀ i : Fin (m + 1), u i (fun r ↦ arrivalTime ξ (idx r) ω) <
          finInf (B ω) (fun j : Fin (B ω) ↦ S (idx i) j.1 ω)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Z, batchFirstTupleOverlap_apply, u]
      rw [tupleOverlap_gt_iff ht ω]
      exact forall_congr' fun i ↦ by rw [batchMin_eq_finInf (S (idx i)) B ω]
    rw [hev, hcond]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only; congr 1
    have hfac : ∀ i : Fin (m + 1),
        (survivalFun (expMeasure mu) (u i (fun r ↦ arrivalTime ξ (idx r) ω))) ^ B ω =
        Real.exp (-(mu * (B ω : ℝ) *
          (t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i) ω)))) := by
      intro i
      have hnn : 0 ≤ t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i) ω) :=
        add_nonneg ht (arrivalTime_sub_nonneg_of_le hQ.interarrival_nonneg
          (hidx.monotone (Fin.le_last i)) ω)
      simp only [u, survivalFun_expMeasure_of_nonneg hmu hnn, neg_mul, ← Real.exp_nat_mul]
      congr 1; ring
    simp_rw [hfac, Fin.prod_univ_castSucc, sub_self, add_zero]
    have hsplit : ∀ i : Fin m,
        Real.exp (-(mu * (B ω : ℝ) *
          (t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i.castSucc) ω)))) =
        Real.exp (-(mu * (B ω : ℝ) * t)) *
          Real.exp (-(mu * (B ω : ℝ) *
            (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i.castSucc) ω))) := fun i ↦ by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul, ← Real.exp_sum]
    rw [mul_right_comm, ← Real.exp_add]; congr 1
    · congr 1; dsimp only [C]; ring
    · dsimp only [Φ]; rw [Real.exp_sum]
  have hB_int : Integrable (fun ω ↦ (B ω : ℝ)⁻¹ * Φ ω) P := Integrable.of_bound
    ((measurable_from_top.comp hQ.measurable_batch).inv.mul hΦ_meas).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      have hinv : (B ω : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (hQ.batch_pos ω))
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hΦ_nn ω))]
      nlinarith [hΦ_nn ω, hΦ_le ω])
  have hrew_prod : ∀ ω : Ω,
      (C ω)⁻¹ * Φ ω = (1 / (mu * (m + 1))) * ((B ω : ℝ)⁻¹ * Φ ω) := fun ω ↦ by
    dsimp only [C]; rw [mul_inv, one_div, mul_assoc]
  have hB_int' : Integrable (fun ω ↦ (C ω)⁻¹ * Φ ω) P := by
    have h := hB_int.const_mul (1 / (mu * (m + 1))); convert h using 1; ext ω; exact hrew_prod ω
  rw [integral_eq_integral_inv_mul_of_exp_tail hZ_meas hZ_nn hZ_int hC_meas hC_pos
    hΦ_meas hΦ_nn hB_int' htail_cond]
  simp_rw [hrew_prod]; rw [integral_const_mul]; congr 1
  let X : Ω → (Fin (m + 1) → ℝ) := fun ω i ↦ arrivalTime ξ (idx i) ω
  let g : (Fin (m + 1) → ℝ) → ℕ → ℝ := fun a b ↦
    (b : ℝ)⁻¹ * ∏ i : Fin m, Real.exp (-(mu * b * max (a (Fin.last m) - a i.castSucc) 0))
  have hX_meas : Measurable X :=
    Measurable.of_eval fun i ↦ measurable_arrivalTime hQ.measurable_interarrival (idx i)
  have hXB_indep : IndepFun X B P := by
    let ψ : (ℕ → ℝ) → (Fin (m + 1) → ℝ) := fun f i ↦ ∑ r ∈ range (idx i), f r
    have hψ : Measurable ψ := Measurable.of_eval fun i ↦
      Finset.measurable_sum (range (idx i)) fun r _ ↦ measurable_pi_apply r
    have hcomp := hQ.indepFun_interarrival_batch.comp hψ measurable_id
    have hXeq : (ψ ∘ fun ω n ↦ ξ n ω) = X := by ext ω i; simp [X, ψ, arrivalTime_def]
    exact hXeq ▸ hcomp
  have hg_meas : Measurable (Function.uncurry g) := by
    refine ((measurable_from_top.comp measurable_snd).inv).mul ?_
    refine Finset.measurable_prod _ fun i _ ↦ Real.measurable_exp.comp ?_
    refine ((measurable_const.mul (measurable_from_top.comp measurable_snd)).mul ?_).neg
    exact (((measurable_pi_apply (Fin.last m)).comp measurable_fst).sub
      ((measurable_pi_apply i.castSucc).comp measurable_fst)).max measurable_const
  have hg_bound : ∀ p : (Fin (m + 1) → ℝ) × ℕ, ‖g p.1 p.2‖ ≤ 1 := by
    intro p; rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
    · simp [g, h0]
    · have hnn : 0 ≤ g p.1 p.2 := mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      have hinv : (p.2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hpos)
      have hprod_le : (∏ i : Fin m,
          Real.exp (-(mu * p.2 * max (p.1 (Fin.last m) - p.1 i.castSucc) 0))) ≤ 1 :=
        prod_exp_neg_le_one Finset.univ _ fun _ _ ↦ by positivity
      nlinarith [Finset.prod_nonneg (s := Finset.univ)
        (fun (i : Fin m) _ ↦ Real.exp_nonneg
          (-(mu * (p.2 : ℝ) * max (p.1 (Fin.last m) - p.1 i.castSucc) 0)))]
  have hmax_eq : ∀ ω (i : Fin m),
      max (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i.castSucc) ω) 0 =
        arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i.castSucc) ω := fun ω i ↦
    max_eq_left (arrivalTime_sub_nonneg_of_le hQ.interarrival_nonneg
      (hidx.monotone (Fin.le_last i.castSucc)) ω)
  have hleft_eq : (∫ ω, (B ω : ℝ)⁻¹ * Φ ω ∂P) = ∫ ω, g (X ω) (B ω) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [g, X, Φ]; simp_rw [hmax_eq])
  rw [hleft_eq, indepFun_integral_uncurry hX_meas hQ.measurable_batch hXB_indep hg_meas hg_bound,
    hQ.hasLaw_batch.map_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ integral_congr_ae
    (Filter.Eventually.of_forall fun b ↦ by dsimp only [g, X]; simp_rw [hmax_eq]))

/-! ### 3. Last-of-Each-Batch $k$-Tuple Overlap Tail Distributions -/

/-- **Theorem (`\ref{batch_last_tuple}`, equation (24), shared random batch size $\mathcal{B}$)**:
For $k = m + 1$ ordered batches $n_1 < n_2 < \dots < n_k$ sharing a single random batch size
$\mathcal{B} \sim \mu_B$, the upper-tail probability of the last-of-each-batch $k$-tuple overlap
time is
$$\mathbb{P}(O_{n_1, \dots, n_k} > t) =
  \mathbb{E}\left[\int \prod_{i=1}^k \left(1 - G(t + A_{n_k} - A_{n_i})^b\right) \,
    d\mu_B(b)\right].$$ -/
theorem sharedBatchLastTupleOverlap_prob_gt {Ω : Type*} [MeasurableSpace Ω]
    {μA μS : Measure ℝ} {μB : Measure ℕ} {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    {B : Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : IsSharedBatchGIInfQueue μA μS μB ξ S B P) {m : ℕ} {idx : Fin (m + 1) → ℕ}
    (hidx : StrictMono idx) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < batchLastTupleOverlap
      (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) (fun _ ↦ B) ω} =
      ∫ ω, ∫ b, (∏ i : Fin (m + 1), (1 - (cdf μS
        (t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i) ω))) ^ b)) ∂μB ∂P := by
  have hφ_meas : Measurable (Function.uncurry fun b : ℕ ↦ fun x : ℝ ↦ 1 - (cdf μS x) ^ b) :=
    measurable_const.sub (((monotone_cdf μS).measurable.comp measurable_snd).pow measurable_fst)
  have hφ : ∀ n (b : ℕ) x, 1 ≤ b →
      P.real {ω | x < batchMax (S n) (fun _ ↦ b) ω} = 1 - (cdf μS x) ^ b := fun n b x hb ↦ by
    simp_rw [batchMax_eq_finSup]
    exact prob_lt_finSup_service hQ.measurable_service hQ.hasLaw_service
      hQ.iIndepFun_service n b hb x
  simp_rw [batchLastTupleOverlap_apply]
  exact hQ.batchStat_tupleOverlap_prob_gt hidx measurable_finSup
    (fun n B' ω ↦ batchMax_eq_finSup (S n) B' ω) hφ_meas
    (fun b x ↦ sub_nonneg.mpr (pow_le_one₀ (cdf_nonneg μS x) (cdf_le_one μS x)))
    (fun b x ↦ by linarith [pow_nonneg (cdf_nonneg μS x) b]) hφ ht

/-- **Corollary (equation (25), shared random batch size $\mathcal{B}$)**: In the
$GI^{\mathcal{B}}/M/\infty$ queue with exponential service rate $\mu > 0$ and shared random batch
size $\mathcal{B} \sim \mu_B$, the last-of-each-batch $k$-tuple overlap tail distribution is
$$\mathbb{P}(O_{n_1, \dots, n_k} > t) =
  \mathbb{E}\left[\prod_{i=1}^k \left(1 -
    (1 - e^{-\mu(t + A_{n_k} - A_{n_i})})^{\mathcal{B}}\right)\right].$$ -/
theorem sharedBatchLastTupleOverlap_prob_gt_exp {Ω : Type*} [MeasurableSpace Ω]
    {μA : Measure ℝ} {μB : Measure ℕ} {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    {B : Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {mu : ℝ} (hmu : 0 < mu) (hQ : IsSharedBatchGIInfQueue μA (expMeasure mu) μB ξ S B P)
    {m : ℕ} {idx : Fin (m + 1) → ℕ} (hidx : StrictMono idx) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < batchLastTupleOverlap
      (fun i ↦ arrivalTime ξ (idx i)) (fun i ↦ S (idx i)) (fun _ ↦ B) ω} =
      ∫ ω, ∫ b, (∏ i : Fin (m + 1), (1 - (1 - Real.exp (-(mu *
        (t + (arrivalTime ξ (idx (Fin.last m)) ω - arrivalTime ξ (idx i) ω))))) ^ b)) ∂μB ∂P := by
  rw [sharedBatchLastTupleOverlap_prob_gt hQ hidx ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    integral_congr_ae (Filter.Eventually.of_forall fun b ↦
      Finset.prod_congr rfl fun i _ ↦ ?_))
  rw [cdf_expMeasure_gap hQ.interarrival_nonneg hmu hidx ht i ω]

end Papers.arxiv_2302_07410
