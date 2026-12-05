module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Arya, Bharath K. Sriperumbudur,
   "Kernel $ε$-Greedy for Multi-Armed Bandits with Covariates", arXiv:2306.17329,
   https://arxiv.org/abs/2306.17329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17329.SequentialFiltration

/-!
# Operator Continuity and Filtration Measurability for the Online IPWKR Process

This module establishes global continuity of positive empirical covariance operators and their
Tikhonov resolvents, together with prefix $\mathcal{F}_k$-measurability and strong measurability
for the adaptive online IPWKR processes under `IsMABCFiltration` from Sections 2.2 and 3.2 of
Arya and Sriperumbudur, *Kernel $\epsilon$-Greedy for Multi-Armed Bandits with Covariates*, under
standard Lean axioms.

## Main declarations

* `feat_measurable_of_continuous`, `continuous_rankOne_self`, `resolventOp_sub_resolventOp`,
  `norm_resolventOp_sub_resolventOp_le`: feature measurability for continuous kernels, continuity
  of $u \mapsto u \otimes u$, and global $\lambda^{-2}$-Lipschitz continuity of positive resolvents.
* `nonnegEmpiricalCovOp`, `continuous_resolventOp_nonnegEmpiricalCovOp_apply`: globally
  positive-semidefinite empirical covariance parametrization and joint continuity of the Tikhonov
  resolvent application map.
* `IsMABCFiltration.measurable_ipwWeight_stepArm`, `IsMABCFiltration.measurable_ipwWeight`,
  `IsMABCFiltration.measurable_banditReward`,
  `IsMABCFiltration.stronglyMeasurable_empiricalCovOp_prefix`,
  `IsMABCFiltration.stronglyMeasurable_covDeviationOp_prefix`,
  `IsMABCFiltration.stronglyMeasurable_ipwNoiseVec_prefix`,
  `IsMABCFiltration.stronglyMeasurable_ipwkrEstimator_prefix`: $\mathcal{F}_k$-measurability and
  strong measurability of all prefix online IPWKR quantities.

## Source correspondence

* Section 2.2 and Section 3.2:
  `feat_measurable_of_continuous`, `IsMABCFiltration.measurable_ipwWeight`,
  `IsMABCFiltration.stronglyMeasurable_ipwkrEstimator_prefix`.
-/

public section

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory ContinuousLinearMap
  InnerProductSpace Set
open scoped InnerProductSpace RealInnerProductSpace InnerProduct ENNReal NNReal

namespace Papers.arxiv_2306_17329

/-! ### 1. Operator continuity and positive resolvent Lipschitz calculus -/

section ContinuityAndMeasurability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For continuous feature maps on a Borel space, every $f \in \mathcal{H}$ is measurable. -/
theorem feat_measurable_of_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [RKHS ℝ H X ℝ]
    (hCont : Continuous (rkhsFeature H (X := X))) :
    ∀ f : H, Measurable (fun x : X ↦ f x) := fun f ↦ by
  have heq : (fun x : X ↦ f x) = (fun x : X ↦ ⟪f, rkhsFeature H x⟫_ℝ) := by
    ext x; exact (inner_rkhsFeature f x).symm
  rw [heq]
  exact (continuous_const.inner hCont).measurable

omit [CompleteSpace H] in
/-- Continuity of the symmetric rank-one operator map $u \mapsto u \otimes u$ in `H →L[ℝ] H`. -/
theorem continuous_rankOne_self : Continuous (fun u : H ↦ rankOne ℝ u u) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  set M : ℝ := 2 * ‖u₀‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu1 : ‖u - u₀‖ < 1 := hu.trans_le (min_le_left _ _)
  have huε : ‖u - u₀‖ < ε / M := hu.trans_le (min_le_right _ _)
  have hu_le : ‖u‖ ≤ ‖u₀‖ + 1 := by
    calc ‖u‖ = ‖(u - u₀) + u₀‖ := by abel_nf
      _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖u₀‖ := add_le_add hu1.le le_rfl
      _ = ‖u₀‖ + 1 := add_comm _ _
  have hdiff : rankOne ℝ u u - rankOne ℝ u₀ u₀ =
      rankOne ℝ (u - u₀) u + rankOne ℝ u₀ (u - u₀) := by
    ext z; simp only [sub_apply, add_apply, rankOne_apply, inner_sub_left]; module
  calc ‖rankOne ℝ u u - rankOne ℝ u₀ u₀‖
      ≤ ‖rankOne ℝ (u - u₀) u‖ + ‖rankOne ℝ u₀ (u - u₀)‖ := by rw [hdiff]; exact norm_add_le _ _
    _ = ‖u - u₀‖ * ‖u‖ + ‖u₀‖ * ‖u - u₀‖ := by rw [norm_rankOne, norm_rankOne]
    _ ≤ ‖u - u₀‖ * (‖u₀‖ + 1) + ‖u₀‖ * ‖u - u₀‖ := by gcongr
    _ = M * ‖u - u₀‖ := by dsimp [M]; ring
    _ < M * (ε / M) := mul_lt_mul_of_pos_left huε hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Resolvent identity $(S + \lambda I)^{-1} - (T + \lambda I)^{-1} =
(S + \lambda I)^{-1} (T - S) (T + \lambda I)^{-1}$ for positive operators $S, T$ and $\lambda > 0$.
-/
theorem resolventOp_sub_resolventOp {S T : H →L[ℝ] H} (hS : 0 ≤ S) (hT : 0 ≤ T) {lam : ℝ}
    (hlam : 0 < lam) :
    resolventOp S lam - resolventOp T lam =
      resolventOp S lam ∘L (T - S) ∘L resolventOp T lam := by
  have hsub : T - S = regOp T lam - regOp S lam := by
    ext x; simp only [sub_apply, regOp_apply]; abel
  have hL : (resolventOp S lam ∘L regOp T lam - resolventOp S lam ∘L regOp S lam) ∘L
      resolventOp T lam = resolventOp S lam - resolventOp T lam := by
    calc (resolventOp S lam ∘L regOp T lam - resolventOp S lam ∘L regOp S lam) ∘L
          resolventOp T lam
        = resolventOp S lam ∘L (regOp T lam ∘L resolventOp T lam) -
            (resolventOp S lam ∘L regOp S lam) ∘L resolventOp T lam := by
          ext x; simp
      _ = resolventOp S lam ∘L 1 - 1 ∘L resolventOp T lam := by
          rw [regOp_comp_resolventOp hT hlam, resolventOp_comp_regOp hS hlam]
      _ = resolventOp S lam - resolventOp T lam := by ext x; simp
  rw [hsub, ← hL]
  ext x; simp

/-- Lipschitz bound $\| (S + \lambda I)^{-1} - (T + \lambda I)^{-1} \| \le \lambda^{-2} \|S - T\|$
for positive operators $S, T$ and $\lambda > 0$. -/
theorem norm_resolventOp_sub_resolventOp_le {S T : H →L[ℝ] H} (hS : 0 ≤ S) (hT : 0 ≤ T)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖resolventOp S lam - resolventOp T lam‖ ≤ ‖S - T‖ / lam ^ 2 := by
  rw [resolventOp_sub_resolventOp hS hT hlam]
  have hS_norm := norm_resolventOp_le hS hlam
  have hT_norm := norm_resolventOp_le hT hlam
  calc ‖resolventOp S lam ∘L (T - S) ∘L resolventOp T lam‖
      ≤ ‖resolventOp S lam‖ * ‖(T - S) ∘L resolventOp T lam‖ := opNorm_comp_le _ _
    _ ≤ ‖resolventOp S lam‖ * (‖T - S‖ * ‖resolventOp T lam‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (1 / lam) * (‖S - T‖ * (1 / lam)) := by
        rw [norm_sub_rev]
        exact mul_le_mul hS_norm (mul_le_mul_of_nonneg_left hT_norm (norm_nonneg _))
          (by positivity) (by positivity)
    _ = ‖S - T‖ / lam ^ 2 := by ring

/-- Globally positive-semidefinite empirical covariance parametrization clamping weights by
$\max(c_s, 0)$. -/
noncomputable def nonnegEmpiricalCovOp {t : ℕ} (v : Fin t → H) (c : Fin t → ℝ) : H →L[ℝ] H :=
  (1 / (t : ℝ)) • ∑ s : Fin t, max (c s) 0 • rankOne ℝ (v s) (v s)

omit [CompleteSpace H] in
theorem nonnegEmpiricalCovOp_def {t : ℕ} (v : Fin t → H) (c : Fin t → ℝ) :
    nonnegEmpiricalCovOp v c =
      (1 / (t : ℝ)) • ∑ s : Fin t, max (c s) 0 • rankOne ℝ (v s) (v s) := by rfl

theorem nonnegEmpiricalCovOp_nonneg {t : ℕ} (v : Fin t → H) (c : Fin t → ℝ) :
    (0 : H →L[ℝ] H) ≤ nonnegEmpiricalCovOp v c := by
  rw [nonnegEmpiricalCovOp_def]
  exact smul_nonneg (by positivity)
    (Finset.sum_nonneg fun s _ ↦ smul_nonneg (le_max_right _ _) (rankOne_self_nonneg _))

theorem nonnegEmpiricalCovOp_rkhsFeature_eq {X : Type*} [RKHS ℝ H X ℝ] {t : ℕ}
    (X_cov : Fin t → X) {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s) :
    nonnegEmpiricalCovOp (fun s ↦ rkhsFeature H (X_cov s)) w = empiricalCovOp H X_cov w := by
  rw [nonnegEmpiricalCovOp_def, empiricalCovOp_def]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [max_eq_left (hw s)]

omit [CompleteSpace H] in
theorem continuous_nonnegEmpiricalCovOp {t : ℕ} :
    Continuous (fun p : (Fin t → H) × (Fin t → ℝ) ↦ nonnegEmpiricalCovOp p.1 p.2) := by
  have hsum : ∀ F : Finset (Fin t), Continuous (fun p : (Fin t → H) × (Fin t → ℝ) ↦
      ∑ s ∈ F, max (p.2 s) 0 • rankOne ℝ (p.1 s) (p.1 s)) := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a F ha ih =>
      simp_rw [Finset.sum_insert ha]
      have h1 : Continuous (fun p : (Fin t → H) × (Fin t → ℝ) ↦ max (p.2 a) 0) :=
        ((continuous_apply a).comp continuous_snd).max continuous_const
      have h2 : Continuous (fun p : (Fin t → H) × (Fin t → ℝ) ↦ rankOne ℝ (p.1 a) (p.1 a)) :=
        continuous_rankOne_self.comp ((continuous_apply a).comp continuous_fst)
      exact (h1.smul h2).add ih
  have heq : (fun p : (Fin t → H) × (Fin t → ℝ) ↦ nonnegEmpiricalCovOp p.1 p.2) =
      fun p ↦ (1 / (t : ℝ)) • ∑ s : Fin t, max (p.2 s) 0 • rankOne ℝ (p.1 s) (p.1 s) := by
    ext p z; simp [nonnegEmpiricalCovOp_def]
  rw [heq]
  exact (continuous_const (y := (1 / (t : ℝ)))).smul (hsum Finset.univ)

theorem continuous_resolventOp_nonnegEmpiricalCovOp {t : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun p : (Fin t → H) × (Fin t → ℝ) ↦
      resolventOp (nonnegEmpiricalCovOp p.1 p.2) lam) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((continuous_nonnegEmpiricalCovOp (H := H) (t := t)).continuousAt (x := p₀)) (ε * lam ^ 2)
    (by positivity)
  filter_upwards [Metric.ball_mem_nhds p₀ hδ_pos] with p hp
  have hp_lt : dist (nonnegEmpiricalCovOp p.1 p.2) (nonnegEmpiricalCovOp p₀.1 p₀.2) <
      ε * lam ^ 2 := hδ (Metric.mem_ball.mp hp)
  rw [dist_eq_norm] at hp_lt ⊢
  calc ‖resolventOp (nonnegEmpiricalCovOp p.1 p.2) lam -
          resolventOp (nonnegEmpiricalCovOp p₀.1 p₀.2) lam‖
      ≤ ‖nonnegEmpiricalCovOp p.1 p.2 - nonnegEmpiricalCovOp p₀.1 p₀.2‖ / lam ^ 2 :=
        norm_resolventOp_sub_resolventOp_le
          (nonnegEmpiricalCovOp_nonneg _ _) (nonnegEmpiricalCovOp_nonneg _ _) hlam
    _ < (ε * lam ^ 2) / lam ^ 2 := div_lt_div_of_pos_right hp_lt (sq_pos_of_pos hlam)
    _ = ε := mul_div_cancel_right₀ ε (sq_pos_of_pos hlam).ne'

theorem continuous_resolventOp_nonnegEmpiricalCovOp_apply {t : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun p : ((Fin t → H) × (Fin t → ℝ)) × H ↦
      resolventOp (nonnegEmpiricalCovOp p.1.1 p.1.2) lam p.2) :=
  ((continuous_resolventOp_nonnegEmpiricalCovOp hlam).comp continuous_fst).clm_apply continuous_snd

private theorem stronglyMeasurable_fin_pi {Ω α : Type*} {m : MeasurableSpace Ω}
    [TopologicalSpace α] [AddCommMonoid α] [ContinuousAdd α] {k : ℕ}
    {f : Fin k → Ω → α} (hf : ∀ s : Fin k, StronglyMeasurable[m] (f s)) :
    StronglyMeasurable[m] (fun ω (s : Fin k) ↦ f s ω) := by
  classical
  have heq : (fun ω (s : Fin k) ↦ f s ω) = fun ω ↦ ∑ s : Fin k, Pi.single s (f s ω) := by
    ext ω t
    simp only [Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_eq_single t
      (fun s _ hst ↦ by
        split_ifs with h'
        · exact absurd h'.symm hst
        · rfl)
      (fun hmem ↦ absurd (Finset.mem_univ t) hmem)]
    simp
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun s _ ↦
    (continuous_single s).comp_stronglyMeasurable (hf s)

omit [CompleteSpace H] in
theorem filtration_succ_castLE_le {Ω : Type*} [m₀ : MeasurableSpace Ω] {T k : ℕ}
    (ℱ : Filtration (Fin (T + 1)) m₀) (hk : k ≤ T) (s : Fin k) :
    ℱ (Fin.castLE hk s).succ ≤ ℱ ⟨k, Nat.lt_succ_of_le hk⟩ :=
  ℱ.mono (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt s.isLt))

omit [CompleteSpace H] in
theorem filtration_prefix_le_castSucc {Ω : Type*} [m₀ : MeasurableSpace Ω] {T k : ℕ}
    (ℱ : Filtration (Fin (T + 1)) m₀) {r : Fin T} (hkr : k ≤ (r : ℕ)) :
    ℱ ⟨k, Nat.lt_succ_of_le (hkr.trans r.isLt.le)⟩ ≤ ℱ r.castSucc :=
  ℱ.mono (Fin.le_iff_val_le_val.mpr hkr)

/-! ### 2. Prefix $\mathcal{F}_k$-measurability of online IPWKR processes -/

section FiltrationMeasurability

variable {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X] [RKHS ℝ H X ℝ]
variable {L T : ℕ} {μ : Measure Ω} {ℱ : Filtration (Fin (T + 1)) m₀}
variable {X_cov : Fin T → Ω → X} {π : Fin T → Ω → Fin L → ℝ} {aHat : Fin T → Ω → Fin L}
variable {e : Fin T → Ω → ℝ} {SigmaCov : H →L[ℝ] H} {σSq : ℝ}

theorem IsMABCFiltration.ipwWeight_nonneg
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq)
    (s : Fin T) (i : Fin L) (ω : Ω) :
    0 ≤ ipwWeight (π s ω) (aHat s ω) i :=
  Papers.arxiv_2306_17329.ipwWeight_nonneg (h.propensity_pos s i ω).le (aHat s ω)

theorem IsMABCFiltration.measurable_ipwWeight_stepArm
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq) (s : Fin T) (i : Fin L) :
    Measurable[stepArmSigmaAlg ℱ X_cov aHat s] (fun ω ↦ ipwWeight (π s ω) (aHat s ω) i) := by
  have hpi : Measurable[stepArmSigmaAlg ℱ X_cov aHat s] (fun ω ↦ 1 / π s ω i) :=
    ((h.propensity_measurable s i).mono (stepCovSigmaAlg_le_stepArmSigmaAlg ℱ X_cov aHat s)
      le_rfl).const_div 1
  have ha : Measurable[stepArmSigmaAlg ℱ X_cov aHat s] (aHat s) :=
    measurable_arm_stepArmSigmaAlg ℱ X_cov aHat s
  have hset : MeasurableSet[stepArmSigmaAlg ℱ X_cov aHat s] {ω | aHat s ω = i} :=
    ha (MeasurableSet.singleton i)
  simpa only [ipwWeight_def] using Measurable.ite hset hpi measurable_const

theorem IsMABCFiltration.measurable_ipwWeight
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq) (s : Fin T) (i : Fin L) :
    Measurable[ℱ s.succ] (fun ω ↦ ipwWeight (π s ω) (aHat s ω) i) :=
  (h.measurable_ipwWeight_stepArm s i).mono
    (stepArmSigmaAlg_le_filtration_succ ℱ (h.cov_measurable s) (h.arm_measurable s)) le_rfl

theorem IsMABCFiltration.measurable_banditReward
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq) (f : Fin L → H) (s : Fin T) :
    Measurable[ℱ s.succ] (fun ω ↦ banditReward f (X_cov s ω) (aHat s ω) (e s ω)) := by
  have heq : (fun ω ↦ banditReward f (X_cov s ω) (aHat s ω) (e s ω)) =
      (fun ω ↦ (∑ a : Fin L, if aHat s ω = a then f a (X_cov s ω) else 0) + e s ω) := by
    ext ω
    rw [banditReward_def]
    congr 1
    rw [Finset.sum_eq_single (aHat s ω)
      (fun a _ ha ↦ by
        split_ifs with h'
        · exact absurd h'.symm ha
        · rfl)
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simp
  rw [heq]
  refine (Finset.measurable_sum Finset.univ fun a _ ↦ ?_).add (h.noise_measurable s)
  exact Measurable.ite ((h.arm_measurable s) (MeasurableSet.singleton a))
    ((h.feat_measurable (f a)).comp (h.cov_measurable s)) measurable_const

theorem IsMABCFiltration.stronglyMeasurable_empiricalCovOp_prefix [SeparableSpace H]
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq) {k : ℕ} (hk : k ≤ T) (i : Fin L) :
    StronglyMeasurable[ℱ ⟨k, Nat.lt_succ_of_le hk⟩] (fun ω ↦ empiricalCovOp H
      (prefixFin hk (fun s ω' ↦ X_cov s ω') · ω)
      (fun s ↦ ipwWeight (π (Fin.castLE hk s) ω) (aHat (Fin.castLE hk s) ω) i)) := by
  have hm : ∀ s : Fin k, ℱ (Fin.castLE hk s).succ ≤ ℱ ⟨k, Nat.lt_succ_of_le hk⟩ := fun s ↦
    filtration_succ_castLE_le ℱ hk s
  simp_rw [empiricalCovOp_def, prefixFin_apply]
  refine StronglyMeasurable.const_smul (f := fun ω ↦ ∑ s : Fin k,
      ipwWeight (π (Fin.castLE hk s) ω) (aHat (Fin.castLE hk s) ω) i •
        rankOne ℝ (rkhsFeature H (X_cov (Fin.castLE hk s) ω))
          (rkhsFeature H (X_cov (Fin.castLE hk s) ω)))
    (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin k)) fun s _ ↦ ?_)
    (1 / (k : ℝ))
  have hw := ((h.measurable_ipwWeight (Fin.castLE hk s) i).mono (hm s) le_rfl).stronglyMeasurable
  have hx := stronglyMeasurable_rkhsFeature h.feat_measurable
    ((h.cov_measurable (Fin.castLE hk s)).mono (hm s) le_rfl)
  exact hw.smul (continuous_rankOne_self.comp_stronglyMeasurable hx)

theorem IsMABCFiltration.stronglyMeasurable_covDeviationOp_prefix [SeparableSpace H]
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq) {k : ℕ} (hk : k ≤ T) (i : Fin L)
    (lam : ℝ) :
    StronglyMeasurable[ℱ ⟨k, Nat.lt_succ_of_le hk⟩] (fun ω ↦ covDeviationOp
      (empiricalCovOp H (prefixFin hk (fun s ω' ↦ X_cov s ω') · ω)
        (fun s ↦ ipwWeight (π (Fin.castLE hk s) ω) (aHat (Fin.castLE hk s) ω) i))
      SigmaCov lam) := by
  have hcont : Continuous (fun T : H →L[ℝ] H ↦ covDeviationOp T SigmaCov lam) := by
    simp_rw [covDeviationOp_def]
    exact continuous_const.clm_comp ((continuous_const.sub continuous_id).clm_comp continuous_const)
  exact hcont.comp_stronglyMeasurable (h.stronglyMeasurable_empiricalCovOp_prefix hk i)

theorem IsMABCFiltration.stronglyMeasurable_ipwNoiseVec_prefix [SeparableSpace H]
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq) {k : ℕ} (hk : k ≤ T) (i : Fin L) :
    StronglyMeasurable[ℱ ⟨k, Nat.lt_succ_of_le hk⟩] (fun ω ↦ ipwNoiseVec H
      (prefixFin hk (fun s ω' ↦ X_cov s ω') · ω)
      (fun s ↦ ipwWeight (π (Fin.castLE hk s) ω) (aHat (Fin.castLE hk s) ω) i)
      (prefixFin hk (fun s ω' ↦ e s ω') · ω)) := by
  have hm : ∀ s : Fin k, ℱ (Fin.castLE hk s).succ ≤ ℱ ⟨k, Nat.lt_succ_of_le hk⟩ := fun s ↦
    filtration_succ_castLE_le ℱ hk s
  simp_rw [ipwNoiseVec_def, prefixFin_apply]
  refine StronglyMeasurable.const_smul
    (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin k)) fun s _ ↦ ?_) _
  have hw := ((h.measurable_ipwWeight (Fin.castLE hk s) i).mono (hm s) le_rfl).stronglyMeasurable
  have he := ((h.noise_measurable (Fin.castLE hk s)).mono (hm s) le_rfl).stronglyMeasurable
  have hx := stronglyMeasurable_rkhsFeature h.feat_measurable
    ((h.cov_measurable (Fin.castLE hk s)).mono (hm s) le_rfl)
  exact (hw.mul he).smul hx

theorem IsMABCFiltration.stronglyMeasurable_ipwkrEstimator_prefix [SeparableSpace H]
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq) {k : ℕ} (hk : k ≤ T) (i : Fin L)
    (Y : Fin T → Ω → ℝ) (hY : ∀ s : Fin T, Measurable[ℱ s.succ] (Y s)) {lam : ℝ}
    (hlam : 0 < lam) :
    StronglyMeasurable[ℱ ⟨k, Nat.lt_succ_of_le hk⟩] (fun ω ↦ ipwkrEstimator H
      (prefixFin hk (fun s ω' ↦ X_cov s ω') · ω)
      (fun s ↦ ipwWeight (π (Fin.castLE hk s) ω) (aHat (Fin.castLE hk s) ω) i)
      (prefixFin hk (fun s ω' ↦ Y s ω') · ω) lam) := by
  have hm : ∀ s : Fin k, ℱ (Fin.castLE hk s).succ ≤ ℱ ⟨k, Nat.lt_succ_of_le hk⟩ := fun s ↦
    filtration_succ_castLE_le ℱ hk s
  have hv : StronglyMeasurable[ℱ ⟨k, Nat.lt_succ_of_le hk⟩]
      (fun ω (s : Fin k) ↦ rkhsFeature H (X_cov (Fin.castLE hk s) ω)) :=
    stronglyMeasurable_fin_pi fun s ↦ stronglyMeasurable_rkhsFeature h.feat_measurable
      ((h.cov_measurable (Fin.castLE hk s)).mono (hm s) le_rfl)
  have hw : StronglyMeasurable[ℱ ⟨k, Nat.lt_succ_of_le hk⟩]
      (fun ω (s : Fin k) ↦ ipwWeight (π (Fin.castLE hk s) ω) (aHat (Fin.castLE hk s) ω) i) :=
    stronglyMeasurable_fin_pi fun s ↦
      ((h.measurable_ipwWeight (Fin.castLE hk s) i).mono (hm s) le_rfl).stronglyMeasurable
  have hsig : StronglyMeasurable[ℱ ⟨k, Nat.lt_succ_of_le hk⟩] (fun ω ↦ ipwSignalVec H
      (prefixFin hk (fun s ω' ↦ X_cov s ω') · ω)
      (fun s ↦ ipwWeight (π (Fin.castLE hk s) ω) (aHat (Fin.castLE hk s) ω) i)
      (prefixFin hk (fun s ω' ↦ Y s ω') · ω)) := by
    simp_rw [ipwSignalVec_def, prefixFin_apply]
    refine StronglyMeasurable.const_smul
      (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin k)) fun s _ ↦ ?_) _
    have hws := ((h.measurable_ipwWeight (Fin.castLE hk s) i).mono (hm s) le_rfl).stronglyMeasurable
    have hYs := ((hY (Fin.castLE hk s)).mono (hm s) le_rfl).stronglyMeasurable
    have hxs := stronglyMeasurable_rkhsFeature h.feat_measurable
      ((h.cov_measurable (Fin.castLE hk s)).mono (hm s) le_rfl)
    exact (hws.mul hYs).smul hxs
  have hcomp := (continuous_resolventOp_nonnegEmpiricalCovOp_apply hlam).comp_stronglyMeasurable
    ((hv.prodMk hw).prodMk hsig)
  have heq : (fun ω ↦ resolventOp (nonnegEmpiricalCovOp
      (fun s : Fin k ↦ rkhsFeature H (X_cov (Fin.castLE hk s) ω))
      (fun s : Fin k ↦ ipwWeight (π (Fin.castLE hk s) ω) (aHat (Fin.castLE hk s) ω) i)) lam
      (ipwSignalVec H (prefixFin hk (fun s ω' ↦ X_cov s ω') · ω)
        (fun s ↦ ipwWeight (π (Fin.castLE hk s) ω) (aHat (Fin.castLE hk s) ω) i)
        (prefixFin hk (fun s ω' ↦ Y s ω') · ω))) =
      fun ω ↦ ipwkrEstimator H (prefixFin hk (fun s ω' ↦ X_cov s ω') · ω)
        (fun s ↦ ipwWeight (π (Fin.castLE hk s) ω) (aHat (Fin.castLE hk s) ω) i)
        (prefixFin hk (fun s ω' ↦ Y s ω') · ω) lam := by
    ext ω
    rw [ipwkrEstimator_def]
    have hne := nonnegEmpiricalCovOp_rkhsFeature_eq (H := H)
      (fun s ↦ X_cov (Fin.castLE hk s) ω)
      (w := fun s ↦ ipwWeight (π (Fin.castLE hk s) ω) (aHat (Fin.castLE hk s) ω) i)
      fun s ↦ h.ipwWeight_nonneg (Fin.castLE hk s) i ω
    have hpre : (fun s : Fin k ↦ X_cov (Fin.castLE hk s) ω) =
        (prefixFin hk (fun s ω' ↦ X_cov s ω') · ω) := by
      ext s; rw [prefixFin_apply]
    rw [hpre] at hne
    rw [hne]
  rwa [← heq]

end FiltrationMeasurability

end ContinuityAndMeasurability

end Papers.arxiv_2306_17329
