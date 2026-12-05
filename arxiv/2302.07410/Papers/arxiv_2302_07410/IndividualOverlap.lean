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
public import TauCeti.MeasureTheory.Group.Convolution.Power

import TauCeti.Probability.Density

/-!
# Individual Customer Overlap Times in the $GI^B/GI/\infty$ Queue

This module formalizes the transient and steady-state tail distributions of pairwise overlap
times $O_{(j,n),(\ell,n+k)}$ between individual customers in the infinite-server batch-arrival
queue $GI^B/GI/\infty$.

## Main declarations

- `Papers.arxiv_2302_07410.hasLaw_arrivalTime_sub`: the cumulative inter-arrival increment
  $A_{n+k} - A_n$ has law equal to the $k$-fold additive convolution power of the inter-arrival
  distribution $\mu_A$.
- `Papers.arxiv_2302_07410.probReal_lt_of_indepFun`: Fubini conditioning formula
  $\mathbb{P}(f(X) < Y) = \int \overline{F}_Y(f(x))\,d\mathbb{P}_X(x)$ for independent random
  variables $X, Y$.
- `Papers.arxiv_2302_07410.probReal_pairOverlap_self_gt`,
  `Papers.arxiv_2302_07410.probReal_pairOverlap_sameBatch_gt`,
  `Papers.arxiv_2302_07410.probReal_pairOverlap_diffBatch_gt`,
  `Papers.arxiv_2302_07410.probReal_pairOverlap_diffBatch_gt_of_density`,
  `Papers.arxiv_2302_07410.probReal_pairOverlap_gt_piecewise`,
  `Papers.arxiv_2302_07410.tendsto_probReal_pairOverlap_gt`: exact and steady-state tail
  probabilities for pairwise individual customer overlap times.

## Source correspondence

Corresponds to Section , Theorem `\ref{thm1}` (`main.tex:154-169`,
equation (7)) of `main.tex` (`arXiv:2302.07410`).

## Formalization notes

Theorem `\ref{thm1}` (`main.tex:162`) states the $k > 0$ branch with the side condition
$j \neq \ell$, though in the $GI^B/GI/\infty$ model with $k > 0$ the customers $(j,n)$ and
$(\ell,n+k)$ belong to distinct batches and have independent service times for all $j, \ell$;
we prove the $k > 0$ formula for arbitrary $j, \ell$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators MeasureTheory

namespace Papers.arxiv_2302_07410

/-! ### 0. Private Measurability and Independence Helpers -/

section Helpers

private lemma iIndepFun_option_interarrival_service {Ω : Type*} [MeasurableSpace Ω]
    {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ} {P : Measure Ω}
    (hq : IsGIBInfQueue μA μS μB ξ S B P) {ΔA : Ω → ℝ}
    (hΔA_indep : IndepFun ΔA (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) P) :
    iIndepFun (fun o : Option (ℕ × ℕ) ↦ Option.elim o ΔA (fun p ↦ S p.1 p.2)) P := by
  let W : Option (ℕ × ℕ) → Ω → ℝ := fun o ↦ Option.elim o ΔA (fun p ↦ S p.1 p.2)
  change iIndepFun W P
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  let T' : Finset (ℕ × ℕ) := T.preimage Option.some fun _ _ _ _ h ↦ Option.some.inj h
  have hT'_mem : ∀ p : ℕ × ℕ, p ∈ T' ↔ some p ∈ T := fun _ ↦ Finset.mem_preimage
  have hsets' : ∀ p ∈ T', MeasurableSet (sets (some p)) :=
    fun p hp ↦ hsets (some p) ((hT'_mem p).mp hp)
  have hprod_eq : ∏ p ∈ T', P ((fun ω ↦ S p.1 p.2 ω) ⁻¹' sets (some p)) =
      ∏ i ∈ T.erase none, P (W i ⁻¹' sets i) := by
    refine Finset.prod_bij (fun p _ ↦ some p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Option.some.inj h)
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · exact Finset.mem_erase.mpr ⟨Option.some_ne_none p, (hT'_mem p).mp hp⟩
    · rcases Finset.mem_erase.mp hi with ⟨hne, hiT⟩
      cases i with
      | none => exact absurd rfl hne
      | some p => exact ⟨p, (hT'_mem p).mpr hiT, rfl⟩
  by_cases hnone : none ∈ T
  · have hinter : (⋂ i ∈ T, W i ⁻¹' sets i) =
        (ΔA ⁻¹' sets none) ∩
          ((fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) ⁻¹' Set.pi (↑T') (fun p ↦ sets (some p))) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
        hT'_mem]
      refine ⟨fun h ↦ ⟨h none hnone, fun p hp ↦ h (some p) hp⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
      cases i with
      | none => exact h1
      | some p => exact h2 p hi
    have hpi :
        ((fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) ⁻¹' Set.pi (↑T') (fun p ↦ sets (some p))) =
          ⋂ p ∈ T', (fun ω ↦ S p.1 p.2 ω) ⁻¹' sets (some p) := by
      ext ω
      simp
    rw [hinter, hΔA_indep.measure_inter_preimage_eq_mul _ _ (hsets none hnone)
      (MeasurableSet.pi T'.countable_toSet hsets'), hpi,
      hq.iIndepFun_service.measure_inter_preimage_eq_mul T' hsets', hprod_eq,
      ← Finset.mul_prod_erase T _ hnone]
    rfl
  · have hinter : (⋂ i ∈ T, W i ⁻¹' sets i) =
        ⋂ p ∈ T', (fun ω ↦ S p.1 p.2 ω) ⁻¹' sets (some p) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, hT'_mem]
      refine ⟨fun h p hp ↦ h (some p) hp, fun h i hi ↦ ?_⟩
      cases i with
      | none => exact absurd hi hnone
      | some p => exact h p hi
    have herase : T.erase none = T := Finset.erase_eq_of_notMem hnone
    rw [hinter, hq.iIndepFun_service.measure_inter_preimage_eq_mul T' hsets', hprod_eq, herase,
      ← Finset.prod_coe_sort]

end Helpers

/-! ### 1. Inter-Arrival Convolution Law and Fubini Conditioning Identity -/

section Conditioning

/-- In a $GI^B/GI/\infty$ queue, the elapsed time $A_{n+k} - A_n = \sum_{i=n}^{n+k-1} \xi_i$
between batch $n$ and batch $n+k$ has law equal to the $k$-fold additive convolution power
$\mu_A^{*k}$ of the inter-arrival distribution $\mu_A$. -/
theorem hasLaw_arrivalTime_sub {Ω : Type*} [MeasurableSpace Ω]
    {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hq : IsGIBInfQueue μA μS μB ξ S B P) (n k : ℕ) :
    HasLaw (fun ω ↦ arrivalTime ξ (n + k) ω - arrivalTime ξ n ω) (μA.convolutionPower k) P := by
  have hμA : IsProbabilityMeasure μA :=
    (hq.hasLaw_interarrival 0).isProbabilityMeasure_iff.mp ‹IsProbabilityMeasure P›
  suffices h : HasLaw (fun ω ↦ ∑ i ∈ Finset.Ico n (n + k), ξ i ω) (μA.convolutionPower k) P by
    refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact arrivalTime_add_sub_eq_sum ξ n k ω
  induction k with
  | zero =>
    rw [Measure.convolutionPower_zero]
    refine hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp
  | succ k ih =>
    rw [Measure.convolutionPower_succ]
    have ih' : HasLaw (∑ i ∈ Finset.Ico n (n + k), ξ i) (μA.convolutionPower k) P := by
      convert ih using 1
      ext ω
      simp
    have hindep : IndepFun (∑ i ∈ Finset.Ico n (n + k), ξ i) (ξ (n + k)) P :=
      hq.iIndepFun_interarrival.indepFun_finsetSum_of_notMem hq.measurable_interarrival
        (s := Finset.Ico n (n + k)) (i := n + k) (by simp)
    have hsum := hindep.hasLaw_add ih' (hq.hasLaw_interarrival (n + k))
    refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Finset.sum_apply, ← Nat.add_assoc,
      Finset.sum_Ico_succ_top (Nat.le_add_right n k)]

/-- Conditioning formula for independent random variables: if $X$ and $Y$ are independent under
a probability measure $P$, $Y$ has law $\mu_Y$, and $f$ is measurable, then
$\mathbb{P}(f(X) < Y) = \int \overline{F}_Y(f(x))\,d\mathbb{P}_X(x)$. -/
theorem probReal_lt_of_indepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → ℝ} {μY : Measure ℝ} {f : α → ℝ}
    (hXY : IndepFun X Y P) (hX : Measurable X)
    (hμY : HasLaw Y μY P) (hf : Measurable f) :
    P.real {ω | f (X ω) < Y ω} = ∫ x, survivalFun μY (f x) ∂(P.map X) := by
  have hμY_prob : IsProbabilityMeasure μY :=
    hμY.isProbabilityMeasure_iff.mp ‹IsProbabilityMeasure P›
  have hXlaw : HasLaw X (P.map X) P := hasLaw_map hX.aemeasurable
  have hPX_prob : IsProbabilityMeasure (P.map X) :=
    hXlaw.isProbabilityMeasure_iff.mp ‹IsProbabilityMeasure P›
  let E : Set (α × ℝ) := {p : α × ℝ | f p.1 < p.2}
  have hE : MeasurableSet E := measurableSet_lt (hf.comp measurable_fst) measurable_snd
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) ((P.map X).prod μY) P :=
    hXY.hasLaw_prod hXlaw hμY
  rw [hprod.measureReal_eq (p := fun q : α × ℝ ↦ f q.1 < q.2) hE,
    measureReal_def, Measure.prod_apply hE]
  have hsec : ∀ x : α, μY (Prod.mk x ⁻¹' E) = ENNReal.ofReal (survivalFun μY (f x)) := by
    intro x
    have hpre : Prod.mk x ⁻¹' E = Set.Ioi (f x) := rfl
    rw [hpre, @survivalFun_eq_measureReal_Ioi μY hμY_prob (f x), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μY (Set.Ioi (f x)))]
  simp_rw [hsec]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ survivalFun_nonneg μY (f x))
    ((measurable_survivalFun μY).comp hf).aestronglyMeasurable]

end Conditioning

/-! ### 2. Pairwise Overlap Tail Distribution for Individual Customers -/

section IndividualOverlap

/-- Self-overlap tail distribution ($k = 0, j = \ell$): for $t \ge 0$, the self-overlap time
$O_{(j,n),(j,n)}$ equals $S_{(j,n)}$, so $\mathbb{P}(O_{(j,n),(j,n)} > t) = \overline{G}(t)$. -/
theorem probReal_pairOverlap_self_gt {Ω : Type*} [MeasurableSpace Ω]
    {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hq : IsGIBInfQueue μA μS μB ξ S B P)
    (n j : ℕ) (t : ℝ) :
    P.real {ω | t < pairOverlap (arrivalTime ξ n) (S n j) (arrivalTime ξ n) (S n j) ω} =
      survivalFun μS t := by
  have hμS : IsProbabilityMeasure μS :=
    (hq.hasLaw_service n j).isProbabilityMeasure_iff.mp ‹IsProbabilityMeasure P›
  have hset :
      {ω | t < pairOverlap (arrivalTime ξ n) (S n j) (arrivalTime ξ n) (S n j) ω} =
        {ω | t < S n j ω} := by
    ext ω
    dsimp only [Set.mem_ofPred_eq]
    rw [pairOverlap_self_of_nonneg (hq.service_nonneg n j ω)]
  rw [hset, (hq.hasLaw_service n j).measureReal_eq (p := fun x : ℝ ↦ t < x) measurableSet_Ioi]
  exact (@survivalFun_eq_measureReal_Ioi μS hμS t).symm

/-- Same-batch distinct-customer overlap tail distribution ($k = 0, j \neq \ell$): for $t \ge 0$,
$\mathbb{P}(O_{(j,n),(\ell,n)} > t) = \overline{G}(t)^2$. -/
theorem probReal_pairOverlap_sameBatch_gt {Ω : Type*} [MeasurableSpace Ω]
    {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hq : IsGIBInfQueue μA μS μB ξ S B P)
    (n : ℕ) {j l : ℕ} (hjl : j ≠ l) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < pairOverlap (arrivalTime ξ n) (S n j) (arrivalTime ξ n) (S n l) ω} =
      (survivalFun μS t) ^ 2 := by
  have hμS : IsProbabilityMeasure μS :=
    (hq.hasLaw_service n j).isProbabilityMeasure_iff.mp ‹IsProbabilityMeasure P›
  have hset :
      {ω | t < pairOverlap (arrivalTime ξ n) (S n j) (arrivalTime ξ n) (S n l) ω} =
        {ω | t < S n j ω ∧ t < S n l ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, pairOverlap_gt_iff ht (hq.service_nonneg n l ω), sub_self,
      add_zero]
  have hindep : IndepFun (S n j) (S n l) P :=
    hq.iIndepFun_service.indepFun (show (n, j) ≠ (n, l) by simp [hjl])
  have hprod : HasLaw (fun ω ↦ (S n j ω, S n l ω)) (μS.prod μS) P :=
    hindep.hasLaw_prod (hq.hasLaw_service n j) (hq.hasLaw_service n l)
  rw [hset, hprod.measureReal_eq (p := fun q : ℝ × ℝ ↦ t < q.1 ∧ t < q.2)
    (measurableSet_Ioi.prod measurableSet_Ioi)]
  change (μS.prod μS).real (Set.Ioi t ×ˢ Set.Ioi t) = (survivalFun μS t) ^ 2
  rw [measureReal_prod_prod, ← @survivalFun_eq_measureReal_Ioi μS hμS t, sq]

/-- Cross-batch individual customer overlap tail distribution ($k > 0$, for all $j, \ell$):
for $t \ge 0$, $\mathbb{P}(O_{(j,n),(\ell,n+k)} > t)$ equals
$\overline{G}(t) \int \overline{G}(t + x)\,d\mu_A^{*k}(x)$. -/
theorem probReal_pairOverlap_diffBatch_gt {Ω : Type*} [MeasurableSpace Ω]
    {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hq : IsGIBInfQueue μA μS μB ξ S B P)
    (n : ℕ) {k : ℕ} (hk : 0 < k) (j l : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < pairOverlap (arrivalTime ξ n) (S n j)
      (arrivalTime ξ (n + k)) (S (n + k) l) ω} =
      survivalFun μS t * ∫ x, survivalFun μS (t + x) ∂(μA.convolutionPower k) := by
  have hμS : IsProbabilityMeasure μS :=
    (hq.hasLaw_service n j).isProbabilityMeasure_iff.mp ‹IsProbabilityMeasure P›
  let ΔA : Ω → ℝ := fun ω ↦ arrivalTime ξ (n + k) ω - arrivalTime ξ n ω
  have hmΔA : Measurable ΔA :=
    (measurable_arrivalTime hq.measurable_interarrival (n + k)).sub
      (measurable_arrivalTime hq.measurable_interarrival n)
  have hΔA_eq : ΔA = (fun u : ℕ → ℝ ↦ ∑ i ∈ Finset.Ico n (n + k), u i) ∘ (fun ω m ↦ ξ m ω) := by
    ext ω
    exact arrivalTime_add_sub_eq_sum ξ n k ω
  have hξ_S : IndepFun (fun ω m ↦ ξ m ω) (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) P :=
    hq.indepFun_processes.comp measurable_fst measurable_id
  have hΔA_S : IndepFun ΔA (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) P := by
    rw [hΔA_eq]
    exact hξ_S.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_id
  let W : Option (ℕ × ℕ) → Ω → ℝ := fun o ↦ Option.elim o ΔA (fun p ↦ S p.1 p.2)
  have hW : iIndepFun W P := iIndepFun_option_interarrival_service hq hΔA_S
  have hW_meas : ∀ o, Measurable (W o) := by
    intro o
    cases o with
    | none => exact hmΔA
    | some p => exact hq.measurable_service p.1 p.2
  have hpair_indep : IndepFun (fun ω ↦ (ΔA ω, S n j ω)) (S (n + k) l) P :=
    hW.indepFun_prodMk hW_meas none (some (n, j)) (some (n + k, l))
      (by simp) (by simp [hk.ne'])
  have hΔA_Snj : IndepFun ΔA (S n j) P :=
    hW.indepFun (show none ≠ some (n, j) by simp)
  let E : Set ((ℝ × ℝ) × ℝ) := {p : ℝ × ℝ | t + p.1 < p.2} ×ˢ Set.Ioi t
  have hEm : MeasurableSet E :=
    (measurableSet_lt (measurable_const.add measurable_fst) measurable_snd).prod measurableSet_Ioi
  have hset :
      {ω | t < pairOverlap (arrivalTime ξ n) (S n j)
        (arrivalTime ξ (n + k)) (S (n + k) l) ω} =
        {ω | t + ΔA ω < S n j ω ∧ t < S (n + k) l ω} := by
    ext ω
    exact pairOverlap_gt_iff ht (hq.service_nonneg (n + k) l ω)
  have hprod :
      HasLaw (fun ω ↦ ((ΔA ω, S n j ω), S (n + k) l ω))
        ((P.map (fun ω ↦ (ΔA ω, S n j ω))).prod μS) P :=
    hpair_indep.hasLaw_prod
      (hasLaw_map (hmΔA.prodMk (hq.measurable_service n j)).aemeasurable)
      (hq.hasLaw_service (n + k) l)
  have hfirst :
      (P.map (fun ω ↦ (ΔA ω, S n j ω))).real {p : ℝ × ℝ | t + p.1 < p.2} =
        P.real {ω | t + ΔA ω < S n j ω} :=
    map_measureReal_apply (hmΔA.prodMk (hq.measurable_service n j))
      (measurableSet_lt (measurable_const.add measurable_fst) measurable_snd)
  rw [hset, hprod.measureReal_eq (p := fun q : (ℝ × ℝ) × ℝ ↦ t + q.1.1 < q.1.2 ∧ t < q.2) hEm]
  change ((P.map (fun ω ↦ (ΔA ω, S n j ω))).prod μS).real
    ({p : ℝ × ℝ | t + p.1 < p.2} ×ˢ Set.Ioi t) = _
  rw [measureReal_prod_prod, hfirst,
    probReal_lt_of_indepFun hΔA_Snj hmΔA
      (hq.hasLaw_service n j) (f := fun x : ℝ ↦ t + x) (measurable_const.add measurable_id),
    (hasLaw_arrivalTime_sub hq n k).map_eq,
    ← @survivalFun_eq_measureReal_Ioi μS hμS t, mul_comm]

/-- Density specialization of `probReal_pairOverlap_diffBatch_gt` when $\mu_A^{*k}$ has density
$h_k(x)$ on $(0, \infty)$: $\mathbb{P}(O_{(j,n),(\ell,n+k)} > t)$ equals
$\overline{G}(t) \int_0^\infty \overline{G}(t + x) h_k(x)\,dx$. -/
theorem probReal_pairOverlap_diffBatch_gt_of_density {Ω : Type*} [MeasurableSpace Ω]
    {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hq : IsGIBInfQueue μA μS μB ξ S B P)
    (n : ℕ) {k : ℕ} (hk_pos : 0 < k) (j l : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {hk : ℝ → ℝ} (hhk_meas : Measurable hk) (hhk_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ hk x)
    (hconv : μA.convolutionPower k =
      (volume.restrict (Set.Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (hk x)) :
    P.real {ω | t < pairOverlap (arrivalTime ξ n) (S n j)
      (arrivalTime ξ (n + k)) (S (n + k) l) ω} =
      survivalFun μS t * ∫ x in Set.Ioi (0 : ℝ), survivalFun μS (t + x) * hk x := by
  rw [probReal_pairOverlap_diffBatch_gt hq n hk_pos j l ht, hconv,
    TauCeti.Probability.integral_withDensity_ofReal hhk_meas.aemeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi hhk_nonneg)]
  simp_rw [smul_eq_mul, mul_comm (hk _)]

/-- Complete piecewise tail distribution of the pairwise individual overlap time
$O_{(j,n),(\ell,n+k)}$ in the $GI^B/GI/\infty$ queue (Theorem 1, equation (7)). -/
theorem probReal_pairOverlap_gt_piecewise {Ω : Type*} [MeasurableSpace Ω]
    {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hq : IsGIBInfQueue μA μS μB ξ S B P)
    (n j k l : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < pairOverlap (arrivalTime ξ n) (S n j)
      (arrivalTime ξ (n + k)) (S (n + k) l) ω} =
      if k = 0 then
        if j = l then survivalFun μS t else (survivalFun μS t) ^ 2
      else
        survivalFun μS t * ∫ x, survivalFun μS (t + x) ∂(μA.convolutionPower k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [↓reduceIte, Nat.add_zero]
    by_cases hjl : j = l
    · subst hjl
      simp only [↓reduceIte]
      exact probReal_pairOverlap_self_gt hq n j t
    · simp only [hjl, ↓reduceIte]
      exact probReal_pairOverlap_sameBatch_gt hq n hjl ht
  · simp only [hk.ne', ↓reduceIte]
    exact probReal_pairOverlap_diffBatch_gt hq n hk j l ht

/-- Steady-state limit $n \to \infty$ of the pairwise individual overlap tail probability
$\mathbb{P}(O_{(j,n),(\ell,n+k)} > t)$ in the $GI^B/GI/\infty$ queue (Theorem 1). -/
theorem tendsto_probReal_pairOverlap_gt {Ω : Type*} [MeasurableSpace Ω]
    {μA μS : Measure ℝ} {μB : Measure ℕ}
    {ξ : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ} {B : ℕ → Ω → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hq : IsGIBInfQueue μA μS μB ξ S B P)
    (j k l : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto
      (fun n ↦ P.real {ω | t < pairOverlap (arrivalTime ξ n) (S n j)
        (arrivalTime ξ (n + k)) (S (n + k) l) ω})
      atTop
      (𝓝 (if k = 0 then
        if j = l then survivalFun μS t else (survivalFun μS t) ^ 2
      else
        survivalFun μS t * ∫ x, survivalFun μS (t + x) ∂(μA.convolutionPower k))) :=
  tendsto_const_nhds.congr fun n ↦ (probReal_pairOverlap_gt_piecewise hq n j k l ht).symm

end IndividualOverlap

end Papers.arxiv_2302_07410
