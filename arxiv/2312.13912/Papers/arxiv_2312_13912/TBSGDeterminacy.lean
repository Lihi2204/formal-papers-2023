module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Ehsan Kafshdar
   Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić, "Solving Long-run Average Reward
   Robust MDPs via Stochastic Games", arXiv:2312.13912, https://arxiv.org/abs/2312.13912.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13912.TBSGBlackwell
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.Convergence

/-!
# Long-Run Average Determinacy of TBSGs, Blackwell Optimality, and Multichain Bellman LP

This module proves:
* Strong law of large numbers for bounded martingale differences along TBSG trajectories
  (`martingale_diff_cesaro_ae_tendsto_zero`),
* Long-run average superharmonic and subharmonic Bellman verification theorems via Doob's
  submartingale convergence theorem (`tbsgValLimAvgFrom_ge_of_bellman`,
  `tbsgValLimAvgFrom_le_of_bellman`),
* **Theorem 1** (`\label{thm:determinacy}` of `arXiv:2312.13912`): pure positional determinacy
  for finite TBSGs under both long-run average and discounted-sum objectives
  (`tbsg_limAvg_pure_positional_determinacy`, `tbsg_pure_positional_determinacy`),
* Strong Blackwell optimality for long-run average TBSGs (`tbsg_blackwell_optimality`),
* Fixed-player MDP games (`fixMaxTBSG`, `fixMinTBSG`) and exact multichain Bellman linear
  inequality characterizations for both `≥ v` and `< v` thresholds.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2312_13912

section CesaroAndMartingale

/-- Cesàro mean of a convergent real sequence converges to the same limit. -/
theorem tendsto_cesaro_of_tendsto {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (1 / ((N : ℝ) + 1)) * ∑ i ∈ Finset.range (N + 1), u i)
      atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hu (ε / 2) (half_pos hε)
  let C : ℝ := ∑ i ∈ Finset.range K, |u i - L|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max K M, fun N hN ↦ ?_⟩
  have hNK : K ≤ N := le_trans (le_max_left _ _) hN
  have hNM : M ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  have hdiff :
      (1 / ((N : ℝ) + 1)) * (∑ i ∈ Finset.range (N + 1), u i) - L =
        (1 / ((N : ℝ) + 1)) * ∑ i ∈ Finset.range (N + 1), (u i - L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp [hN1.ne']
  rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hN1)]
  have hsplit :
      ∑ i ∈ Finset.range (N + 1), |u i - L| =
        C + ∑ i ∈ Finset.Ico K (N + 1), |u i - L| := by
    have hK_le : K ≤ N + 1 := Nat.le_succ_of_le hNK
    rw [← Finset.sum_range_add_sum_Ico _ hK_le]
  have htail :
      ∑ i ∈ Finset.Ico K (N + 1), |u i - L| ≤ ((N : ℝ) + 1) * (ε / 2) := by
    calc
      ∑ i ∈ Finset.Ico K (N + 1), |u i - L|
        ≤ ∑ _i ∈ Finset.Ico K (N + 1), (ε / 2) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have := hK i (Finset.mem_Ico.mp hi).1
            rw [Real.dist_eq] at this
            exact this.le
      _ = ((Finset.Ico K (N + 1)).card : ℝ) * (ε / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) + 1) * (ε / 2) := by
            gcongr
            have hcard : (Finset.Ico K (N + 1)).card ≤ N + 1 := by
              rw [Nat.card_Ico]; omega
            exact_mod_cast hcard
  have hC_lt : C / ((N : ℝ) + 1) < ε / 2 := by
    rw [div_lt_iff₀ hN1]
    have hM_le : (M : ℝ) < (N : ℝ) + 1 := by
      have : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNM
      linarith
    have h1 : 2 * C / ε < (N : ℝ) + 1 := lt_trans hM hM_le
    have h2 : 2 * C < ((N : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  calc
    1 / ((N : ℝ) + 1) * |∑ i ∈ Finset.range (N + 1), (u i - L)|
      ≤ 1 / ((N : ℝ) + 1) * ∑ i ∈ Finset.range (N + 1), |u i - L| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = C / ((N : ℝ) + 1) +
          (1 / ((N : ℝ) + 1)) * ∑ i ∈ Finset.Ico K (N + 1), |u i - L| := by
          rw [hsplit, mul_add, one_div_mul_eq_div]
    _ ≤ C / ((N : ℝ) + 1) + (1 / ((N : ℝ) + 1)) * (((N : ℝ) + 1) * (ε / 2)) := by
          gcongr
    _ = C / ((N : ℝ) + 1) + ε / 2 := by field_simp [hN1.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

private lemma le_liminf_of_le_tendsto {u v : ℕ → ℝ} {L : ℝ} {B : ℝ}
    (huv : ∀ N, v N ≤ u N) (huB : ∀ N, u N ≤ B) (hv : Tendsto v atTop (𝓝 L)) :
    L ≤ Filter.liminf u atTop := by
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop u :=
    ⟨B, fun a ha ↦ by
      rw [Filter.eventually_map] at ha
      obtain ⟨n, hn⟩ := ha.exists
      exact le_trans hn (huB n)⟩
  have hle : Filter.liminf v atTop ≤ Filter.liminf u atTop :=
    Filter.liminf_le_liminf (Eventually.of_forall huv) hv.isBoundedUnder_ge hcob
  rwa [hv.liminf_eq] at hle

private lemma liminf_le_of_le_tendsto {u v : ℕ → ℝ} {L : ℝ} {B : ℝ}
    (huv : ∀ N, u N ≤ v N) (huB : ∀ N, B ≤ u N) (hv : Tendsto v atTop (𝓝 L)) :
    Filter.liminf u atTop ≤ L := by
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop v :=
    hv.isBoundedUnder_le.isCoboundedUnder_ge
  have hle : Filter.liminf u atTop ≤ Filter.liminf v atTop :=
    Filter.liminf_le_liminf (Eventually.of_forall huv)
      ⟨B, Filter.eventually_map.mpr (Eventually.of_forall huB)⟩ hcob
  rwa [hv.liminf_eq] at hle

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Set-integral form of one-step conditional expectation on `Filtration.piLE n` for TBSGs. -/
theorem setIntegral_tbsg_state_succ (G : TBSG S A) (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G)
    (n : ℕ) (v : S → ℝ) {E : Set (ℕ → Discrete (S × A))}
    (hE : MeasurableSet[Filtration.piLE n] E) :
    ∫ τ in E, v (τ (n + 1)).val.1 ∂(tbsgTrajMeasureFrom G s₀ σ π) =
      ∫ τ in E, ∑ s' : S, pmfToReal (G.trans (τ n).val.1 (τ n).val.2) s' * v s'
        ∂(tbsgTrajMeasureFrom G s₀ σ π) := by
  have h := setIntegral_trajMeasureOfStep_succ
    (init := PMF.map (fun a ↦ (s₀, a)) (tbsgActionDist G σ π [] s₀))
    (step := fun h sa ↦ PMF.bind (G.trans sa.1 sa.2) fun s' ↦
      PMF.map (fun a' ↦ (s', a')) (tbsgActionDist G σ π (h ++ [sa]) s'))
    n (fun p : S × A ↦ v p.1) hE
  rw [tbsgTrajMeasureFrom_eq, h]
  congr 1; ext τ
  let d := G.trans (τ n).val.1 (τ n).val.2
  let q := fun s' : S ↦ tbsgActionDist G σ π
    (prefixHist (Preorder.frestrictLe n τ) ++ [(τ n).val]) s'
  rw [prefixLast_frestrictLe]
  change ∑ y : S × A, pmfToReal (PMF.bind d fun s' ↦ PMF.map (fun a' ↦ (s', a')) (q s')) y * v y.1 =
    ∑ s' : S, pmfToReal d s' * v s'
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have hbind : ∀ a' : A,
      (PMF.bind d fun s'' ↦ PMF.map (fun a'' ↦ (s'', a'')) (q s'')) (s', a') =
        d s' * q s' a' := by
    intro a'
    rw [PMF.bind_apply, tsum_eq_single s']
    · rw [PMF.map_apply, tsum_eq_single a']
      · simp
      · intro b hb; simp [hb.symm]
    · intro s'' hs''
      suffices h0 : (PMF.map (fun a'' ↦ (s'', a'')) (q s'')) (s', a') = 0 by
        rw [h0, mul_zero]
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro a''
      split_ifs with heq
      · exact absurd (congrArg Prod.fst heq).symm hs''
      · rfl
  simp_rw [pmfToReal_eq, hbind, ENNReal.toReal_mul, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hq1 : ∑ a' : A, (q s' a').toReal = 1 := by
    simpa only [pmfToReal_eq] using sum_pmfToReal (q s')
  rw [hq1, one_mul]

/-- Strong law of large numbers for bounded one-step martingale differences along any TBSG
trajectory measure:
`(1 / (N + 1)) * ∑_{k=0}^N (h(S_{k+1}) - ∑_{s'} δ(S_k, A_k)(s') h(s')) → 0` a.e. -/
theorem martingale_diff_cesaro_ae_tendsto_zero (G : TBSG S A) (s₀ : S)
    (σ : MaxPolicy G) (π : MinPolicy G) (h : S → ℝ) :
    ∀ᵐ τ ∂(tbsgTrajMeasureFrom G s₀ σ π),
      Tendsto (fun N : ℕ ↦
        (1 / ((N : ℝ) + 1)) * ∑ k ∈ Finset.range (N + 1),
          (h (τ (k + 1)).val.1 -
            ∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s'))
        atTop (𝓝 0) := by
  classical
  let μ := tbsgTrajMeasureFrom G s₀ σ π
  let D : ℕ → (ℕ → Discrete (S × A)) → ℝ := fun k τ ↦
    h (τ (k + 1)).val.1 - ∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s'
  let H : ℝ := Finset.univ.sup' ⟨s₀, Finset.mem_univ _⟩ (fun s ↦ |h s|)
  have hH : 0 ≤ H := le_trans (abs_nonneg _)
    (Finset.le_sup' (f := fun s ↦ |h s|) (Finset.mem_univ s₀))
  have hD_bdd : ∀ k τ, |D k τ| ≤ 2 * H := by
    intro k τ
    have h1 : |h (τ (k + 1)).val.1| ≤ H :=
      Finset.le_sup' (f := fun s ↦ |h s|) (Finset.mem_univ _)
    have h2 : |∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s'| ≤ H := by
      calc
        |∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s'|
          ≤ ∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * H := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              gcongr with s'
              rw [abs_mul, abs_of_nonneg (pmfToReal_nonneg _ _)]
              gcongr
              · exact pmfToReal_nonneg _ _
              · exact Finset.le_sup' (f := fun s ↦ |h s|) (Finset.mem_univ s')
        _ = H := by rw [← Finset.sum_mul, sum_pmfToReal, one_mul]
    calc
      |D k τ| ≤ |h (τ (k + 1)).val.1| +
          |∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s'| := abs_sub _ _
      _ ≤ H + H := add_le_add h1 h2
      _ = 2 * H := by ring
  have hD_meas : ∀ k, Measurable (D k) := fun k ↦
    ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦ h d.val.1)).comp
      (measurable_pi_apply (k + 1))).sub
      ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦
        ∑ s' : S, pmfToReal (G.trans d.val.1 d.val.2) s' * h s')).comp
        (measurable_pi_apply k))
  have hD_int : ∀ k, Integrable (D k) μ := fun k ↦
    Integrable.of_bound (hD_meas k).aestronglyMeasurable (2 * H)
      (Eventually.of_forall fun τ ↦ by rw [Real.norm_eq_abs]; exact hD_bdd k τ)
  have hD_zero_set : ∀ k (E : Set (ℕ → Discrete (S × A))),
      MeasurableSet[Filtration.piLE k] E → ∫ τ in E, D k τ ∂μ = 0 := by
    intro k E hE
    have h1 : IntegrableOn (fun τ ↦ h (τ (k + 1)).val.1) E μ :=
      (Integrable.of_bound
        ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦ h d.val.1)).comp
          (measurable_pi_apply (k + 1))).aestronglyMeasurable
        H (Eventually.of_forall fun τ ↦ by
          simpa [Real.norm_eq_abs] using
            Finset.le_sup' (f := fun s ↦ |h s|) (Finset.mem_univ (τ (k + 1)).val.1))).integrableOn
    have h2 : IntegrableOn (fun τ ↦
        ∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s') E μ :=
      (Integrable.of_bound
        ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦
          ∑ s' : S, pmfToReal (G.trans d.val.1 d.val.2) s' * h s')).comp
          (measurable_pi_apply k)).aestronglyMeasurable
        H (Eventually.of_forall fun τ ↦ by
          rw [Real.norm_eq_abs]
          calc
            |∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s'|
              ≤ ∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * H := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                  gcongr with s'
                  rw [abs_mul, abs_of_nonneg (pmfToReal_nonneg _ _)]
                  gcongr
                  · exact pmfToReal_nonneg _ _
                  · exact Finset.le_sup' (f := fun s ↦ |h s|) (Finset.mem_univ s')
            _ = H := by rw [← Finset.sum_mul, sum_pmfToReal, one_mul])).integrableOn
    rw [show (fun τ ↦ D k τ) = (fun τ ↦ h (τ (k + 1)).val.1 -
      ∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s') from rfl,
      integral_sub h1 h2, setIntegral_tbsg_state_succ G s₀ σ π k h hE, sub_self]
  -- Orthogonality: for `j < k`, `∫ D j * D k = 0` by partitioning into `k`-prefix cylinders
  have horth : ∀ {j k : ℕ}, j < k → ∫ τ, D j τ * D k τ ∂μ = 0 := by
    intro j k hjk
    let cyl : (Fin (k + 1) → S × A) → Set (ℕ → Discrete (S × A)) :=
      fun x ↦ {τ | ∀ i : Fin (k + 1), (τ i.1).val = x i}
    have hcyl_meas_piLE : ∀ x, MeasurableSet[Filtration.piLE k] (cyl x) := by
      intro x
      rw [Filtration.piLE_eq_comap_frestrictLe]
      refine ⟨{f : Π _ : Finset.Iic k, Discrete (S × A) |
        ∀ i : Fin (k + 1), (f ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).val = x i},
        MeasurableSet.of_discrete, ?_⟩
      ext τ; rfl
    have hcyl_meas : ∀ x, MeasurableSet (cyl x) :=
      fun x ↦ Filtration.le _ _ _ (hcyl_meas_piLE x)
    have hcyl_disj : Set.Pairwise (↑(Finset.univ : Finset (Fin (k + 1) → S × A)))
        (Function.onFun Disjoint cyl) := by
      intro x _ y _ hxy
      rw [Function.onFun, Set.disjoint_left]
      intro τ hτx hτy
      apply hxy
      funext i
      exact (hτx i).symm.trans (hτy i)
    have hcyl_union : (⋃ x ∈ (Finset.univ : Finset (Fin (k + 1) → S × A)), cyl x) = Set.univ := by
      ext τ
      simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨fun i ↦ (τ i.1).val, fun _ ↦ rfl⟩
    have hint_prod : Integrable (fun τ ↦ D j τ * D k τ) μ :=
      Integrable.of_bound ((hD_meas j).mul (hD_meas k)).aestronglyMeasurable ((2 * H) * (2 * H))
        (Eventually.of_forall fun τ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hD_bdd j τ) (hD_bdd k τ) (abs_nonneg _) (by positivity))
    rw [← setIntegral_univ, ← hcyl_union,
      integral_biUnion_finset Finset.univ (fun x _ ↦ hcyl_meas x) hcyl_disj
        (fun x _ ↦ hint_prod.integrableOn)]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    let c : ℝ := h (x ⟨j + 1, by omega⟩).1 -
      ∑ s' : S, pmfToReal (G.trans (x ⟨j, by omega⟩).1 (x ⟨j, by omega⟩).2) s' * h s'
    have hconst : Set.EqOn (fun τ ↦ D j τ * D k τ) (fun τ ↦ c * D k τ) (cyl x) := by
      intro τ hτ
      have hj0 := hτ ⟨j, by omega⟩
      have hj1 := hτ ⟨j + 1, by omega⟩
      simp only [D, c, hj0, hj1]
    rw [setIntegral_congr_fun (hcyl_meas x) hconst, integral_const_mul,
      hD_zero_set k (cyl x) (hcyl_meas_piLE x), mul_zero]
  -- L² bound on partial sums `S m τ = ∑ k ∈ range m, D k τ`
  let Ssum : ℕ → (ℕ → Discrete (S × A)) → ℝ := fun m τ ↦ ∑ k ∈ Finset.range m, D k τ
  have hS_meas : ∀ m, Measurable (Ssum m) :=
    fun m ↦ Finset.measurable_sum _ fun k _ ↦ hD_meas k
  have hL2 : ∀ m : ℕ, ∫ τ, (Ssum m τ) ^ 2 ∂μ ≤ (m : ℝ) * (2 * H) ^ 2 := by
    intro m
    induction m with
    | zero => simp [Ssum]
    | succ m ih =>
      have hS_bdd : ∀ τ, |Ssum m τ| ≤ (m : ℝ) * (2 * H) := fun τ ↦ by
        calc
          |Ssum m τ| ≤ ∑ k ∈ Finset.range m, |D k τ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range m, (2 * H) := Finset.sum_le_sum fun k _ ↦ hD_bdd k τ
          _ = (m : ℝ) * (2 * H) := by simp [Finset.sum_const, nsmul_eq_mul]
      have hS2_int : Integrable (fun τ ↦ (Ssum m τ) ^ 2) μ :=
        Integrable.of_bound ((hS_meas m).pow_const 2).aestronglyMeasurable
          (((m : ℝ) * (2 * H)) ^ 2) (Eventually.of_forall fun τ ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hS_bdd τ) 2)
      have hD2_int : Integrable (fun τ ↦ (D m τ) ^ 2) μ :=
        Integrable.of_bound ((hD_meas m).pow_const 2).aestronglyMeasurable
          ((2 * H) ^ 2) (Eventually.of_forall fun τ ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd m τ) 2)
      have hSD_int : Integrable (fun τ ↦ 2 * (Ssum m τ * D m τ)) μ :=
        (Integrable.of_bound ((hS_meas m).mul (hD_meas m)).aestronglyMeasurable
          (((m : ℝ) * (2 * H)) * (2 * H)) (Eventually.of_forall fun τ ↦ by
            simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
            exact mul_le_mul (hS_bdd τ) (hD_bdd m τ) (abs_nonneg _) (by positivity))).const_mul 2
      have hexp : (fun τ ↦ (Ssum (m + 1) τ) ^ 2) =
          (fun τ ↦ (Ssum m τ) ^ 2 + 2 * (Ssum m τ * D m τ) + (D m τ) ^ 2) := by
        ext τ
        simp only [Ssum, Finset.sum_range_succ]
        ring
      have hcross : ∫ τ, Ssum m τ * D m τ ∂μ = 0 := by
        have hsum_eq : (fun τ ↦ Ssum m τ * D m τ) =
            (fun τ ↦ ∑ j ∈ Finset.range m, D j τ * D m τ) := by
          ext τ; simp [Ssum, Finset.sum_mul]
        rw [hsum_eq]
        have hlin : ∀ t : Finset ℕ, (∀ j ∈ t, j < m) →
            ∫ τ, ∑ j ∈ t, D j τ * D m τ ∂μ = 0 := by
          intro t ht
          induction t using Finset.induction_on with
          | empty => simp
          | insert j s hj ihs =>
            simp_rw [Finset.sum_insert hj]
            have hintj : Integrable (fun τ ↦ D j τ * D m τ) μ :=
              Integrable.of_bound ((hD_meas j).mul (hD_meas m)).aestronglyMeasurable
                ((2 * H) * (2 * H)) (Eventually.of_forall fun τ ↦ by
                  simp only [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul (hD_bdd j τ) (hD_bdd m τ) (abs_nonneg _) (by positivity))
            have hints : Integrable (fun τ ↦ ∑ i ∈ s, D i τ * D m τ) μ :=
              Integrable.of_bound
                (Finset.measurable_sum _ fun i _ ↦ (hD_meas i).mul (hD_meas m)).aestronglyMeasurable
                ((s.card : ℝ) * ((2 * H) * (2 * H))) (Eventually.of_forall fun τ ↦ by
                  rw [Real.norm_eq_abs]
                  calc
                    |∑ i ∈ s, D i τ * D m τ| ≤ ∑ i ∈ s, |D i τ * D m τ| :=
                      Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _i ∈ s, (2 * H) * (2 * H) := Finset.sum_le_sum fun i _ ↦ by
                        rw [abs_mul]
                        exact mul_le_mul (hD_bdd i τ) (hD_bdd m τ) (abs_nonneg _) (by positivity)
                    _ = (s.card : ℝ) * ((2 * H) * (2 * H)) := by simp)
            rw [integral_add hintj hints,
              horth (ht j (Finset.mem_insert_self j s)),
              ihs fun i hi ↦ ht i (Finset.mem_insert_of_mem hi), zero_add]
        exact hlin (Finset.range m) fun j hj ↦ Finset.mem_range.mp hj
      have hD2_le : ∫ τ, (D m τ) ^ 2 ∂μ ≤ (2 * H) ^ 2 := by
        calc
          ∫ τ, (D m τ) ^ 2 ∂μ ≤ ∫ _τ, (2 * H) ^ 2 ∂μ :=
            integral_mono hD2_int (integrable_const _) fun τ ↦ by
              have h1 := hD_bdd m τ
              have h2 : |D m τ| ^ 2 ≤ (2 * H) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
              simpa [sq_abs] using h2
          _ = (2 * H) ^ 2 := by simp
      have hS2SD : Integrable (fun τ ↦ (Ssum m τ) ^ 2 + 2 * (Ssum m τ * D m τ)) μ :=
        hS2_int.add hSD_int
      rw [hexp, integral_add hS2SD hD2_int, integral_add hS2_int hSD_int,
        integral_const_mul, hcross, mul_zero, add_zero]
      push_cast
      linarith
  -- Subsequence `m ↦ m ^ 2`: `∑' m, (Ssum (m^2) τ / (m^2 + 1))^2 < ∞` a.e.
  let F : ℕ → (ℕ → Discrete (S × A)) → ℝ≥0∞ :=
    fun m τ ↦ ENNReal.ofReal ((Ssum (m ^ 2) τ / ((m : ℝ) ^ 2 + 1)) ^ 2)
  have hF_meas : ∀ m, Measurable (F m) :=
    fun m ↦ ENNReal.measurable_ofReal.comp (((hS_meas (m ^ 2)).div_const _).pow_const 2)
  have hF_lintegral : ∀ m : ℕ,
      ∫⁻ τ, F m τ ∂μ ≤ ENNReal.ofReal ((2 * H) ^ 2 / ((m : ℝ) ^ 2 + 1)) := by
    intro m
    have hpos : (0 : ℝ) < (m : ℝ) ^ 2 + 1 := by positivity
    have hInt : Integrable (fun τ ↦ (Ssum (m ^ 2) τ / ((m : ℝ) ^ 2 + 1)) ^ 2) μ := by
      have hbdd : ∀ τ, |(Ssum (m ^ 2) τ / ((m : ℝ) ^ 2 + 1)) ^ 2| ≤
          (((m ^ 2 : ℕ) : ℝ) * (2 * H)) ^ 2 := fun τ ↦ by
        rw [abs_pow, abs_div, abs_of_pos hpos]
        have h1 : |Ssum (m ^ 2) τ| ≤ ((m ^ 2 : ℕ) : ℝ) * (2 * H) := by
          calc
            |Ssum (m ^ 2) τ| ≤ ∑ k ∈ Finset.range (m ^ 2), |D k τ| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range (m ^ 2), (2 * H) := Finset.sum_le_sum fun k _ ↦ hD_bdd k τ
            _ = ((m ^ 2 : ℕ) : ℝ) * (2 * H) := by simp
        have h2 : |Ssum (m ^ 2) τ| / ((m : ℝ) ^ 2 + 1) ≤ |Ssum (m ^ 2) τ| :=
          div_le_self (abs_nonneg _) (by nlinarith)
        exact pow_le_pow_left₀ (by positivity) (h2.trans h1) 2
      exact Integrable.of_bound
        (((hS_meas (m ^ 2)).div_const _).pow_const 2).aestronglyMeasurable _
        (Eventually.of_forall fun τ ↦ by rw [Real.norm_eq_abs]; exact hbdd τ)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hdiv : (fun τ ↦ (Ssum (m ^ 2) τ / ((m : ℝ) ^ 2 + 1)) ^ 2) =
        (fun τ ↦ (1 / ((m : ℝ) ^ 2 + 1) ^ 2) * (Ssum (m ^ 2) τ) ^ 2) := by
      ext τ; rw [div_pow, one_div_mul_eq_div]
    rw [hdiv, integral_const_mul]
    have hle := hL2 (m ^ 2)
    have hm_cast : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
    rw [hm_cast] at hle
    calc
      1 / ((m : ℝ) ^ 2 + 1) ^ 2 * ∫ τ, (Ssum (m ^ 2) τ) ^ 2 ∂μ
        ≤ 1 / ((m : ℝ) ^ 2 + 1) ^ 2 * ((m : ℝ) ^ 2 * (2 * H) ^ 2) := by gcongr
      _ ≤ 1 / ((m : ℝ) ^ 2 + 1) ^ 2 * (((m : ℝ) ^ 2 + 1) * (2 * H) ^ 2) := by
          gcongr; linarith
      _ = (2 * H) ^ 2 / ((m : ℝ) ^ 2 + 1) := by field_simp [hpos.ne']
  have htsum_ne_top : ∫⁻ τ, ∑' m : ℕ, F m τ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun m ↦ (hF_meas m).aemeasurable]
    have hsumm : Summable (fun m : ℕ ↦ (2 * H) ^ 2 / ((m : ℝ) ^ 2 + 1)) := by
      have hp : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
      refine (hp.mul_left (2 * (2 * H) ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      have h1 : (0 : ℝ) < (m : ℝ) ^ 2 + 1 := by positivity
      have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
      rw [mul_one_div, div_le_div_iff₀ h1 h2]
      push_cast
      have hsq : ((m : ℝ) + 1) ^ 2 ≤ 2 * ((m : ℝ) ^ 2 + 1) := by nlinarith [sq_nonneg ((m : ℝ) - 1)]
      have hH2 : 0 ≤ (2 * H) ^ 2 := sq_nonneg _
      nlinarith
    have hle : ∑' m : ℕ, ∫⁻ τ, F m τ ∂μ ≤
        ∑' m : ℕ, ENNReal.ofReal ((2 * H) ^ 2 / ((m : ℝ) ^ 2 + 1)) :=
      tsum_le_tsum hF_lintegral
    have hfin : ∑' m : ℕ, ENNReal.ofReal ((2 * H) ^ 2 / ((m : ℝ) ^ 2 + 1)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle
  have htsum_meas : Measurable (fun τ ↦ ∑' m : ℕ, F m τ) := by
    simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun m _ ↦ hF_meas m
  have hae_fin : ∀ᵐ τ ∂μ, ∑' m : ℕ, F m τ < ⊤ :=
    ae_lt_top htsum_meas htsum_ne_top
  filter_upwards [hae_fin] with τ hτ
  -- From `∑' m, F m τ < ⊤`, deduce `Ssum (m^2) τ / (m^2 + 1) → 0`
  have hsubseq : Tendsto (fun m : ℕ ↦ |Ssum (m ^ 2) τ| / ((m : ℝ) ^ 2 + 1)) atTop (𝓝 0) := by
    have hsumm_real : Summable (fun m : ℕ ↦ (Ssum (m ^ 2) τ / ((m : ℝ) ^ 2 + 1)) ^ 2) :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ by
        have h1 : ENNReal.ofReal (∑ m ∈ s, (Ssum (m ^ 2) τ / ((m : ℝ) ^ 2 + 1)) ^ 2) ≤
            ∑' m : ℕ, F m τ := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
          exact sum_le_tsum s
        exact (ENNReal.ofReal_le_iff_le_toReal hτ.ne).mp h1
    have hsq0 : Tendsto (fun m : ℕ ↦ (Ssum (m ^ 2) τ / ((m : ℝ) ^ 2 + 1)) ^ 2) atTop (𝓝 0) :=
      hsumm_real.tendsto_atTop_zero
    have hsqrt0 : Tendsto (fun m : ℕ ↦ Real.sqrt ((Ssum (m ^ 2) τ / ((m : ℝ) ^ 2 + 1)) ^ 2))
        atTop (𝓝 0) := by
      have hc : Tendsto (Real.sqrt ∘ fun m : ℕ ↦ (Ssum (m ^ 2) τ / ((m : ℝ) ^ 2 + 1)) ^ 2)
          atTop (𝓝 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0).comp hsq0
      exact hc
    refine hsqrt0.congr fun m ↦ ?_
    have hmpos : (0 : ℝ) < (m : ℝ) ^ 2 + 1 := by positivity
    rw [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hmpos]
  -- Interpolate every `N` using `m = Nat.sqrt (N + 1)`
  have hsqrt_tendsto : Tendsto (fun N : ℕ ↦ Nat.sqrt (N + 1)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b ^ 2, fun N hN ↦ (Nat.le_sqrt).mpr (by nlinarith)⟩
  have h1 : Tendsto (fun N : ℕ ↦
      |Ssum ((Nat.sqrt (N + 1)) ^ 2) τ| / (((Nat.sqrt (N + 1) : ℕ) : ℝ) ^ 2 + 1))
      atTop (𝓝 0) := hsubseq.comp hsqrt_tendsto
  have h2 : Tendsto (fun N : ℕ ↦ (8 * H) / ((Nat.sqrt (N + 1) : ℝ) + 1)) atTop (𝓝 0) := by
    have hcast : Tendsto (fun N : ℕ ↦ (Nat.sqrt (N + 1) : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hsqrt_tendsto).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hcast
  have hsum0 : Tendsto (fun N : ℕ ↦
      2 * (|Ssum ((Nat.sqrt (N + 1)) ^ 2) τ| / (((Nat.sqrt (N + 1) : ℕ) : ℝ) ^ 2 + 1)) +
        (8 * H) / ((Nat.sqrt (N + 1) : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (h1.const_mul 2).add h2
  refine squeeze_zero_norm (fun N ↦ ?_) hsum0
  set m := Nat.sqrt (N + 1)
  have hm_ge1 : 1 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hm2_le : m ^ 2 ≤ N + 1 := by simpa only [sq] using Nat.sqrt_le (N + 1)
  have hlt_succ : N + 1 < (m + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt (N + 1)
  have hgap : (N + 1) - m ^ 2 ≤ 2 * m := by
    have : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    omega
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 + 1 := by positivity
  have hsplit_S : Ssum (N + 1) τ =
      Ssum (m ^ 2) τ + ∑ k ∈ Finset.Ico (m ^ 2) (N + 1), D k τ := by
    simp only [Ssum]
    exact (Finset.sum_range_add_sum_Ico _ hm2_le).symm
  have htail_abs : |∑ k ∈ Finset.Ico (m ^ 2) (N + 1), D k τ| ≤ (2 * (m : ℝ)) * (2 * H) := by
    calc
      |∑ k ∈ Finset.Ico (m ^ 2) (N + 1), D k τ|
        ≤ ∑ k ∈ Finset.Ico (m ^ 2) (N + 1), |D k τ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ico (m ^ 2) (N + 1), (2 * H) := Finset.sum_le_sum fun k _ ↦ hD_bdd k τ
      _ = ((Finset.Ico (m ^ 2) (N + 1)).card : ℝ) * (2 * H) := by simp
      _ ≤ (2 * (m : ℝ)) * (2 * H) := by
          gcongr
          rw [Nat.card_Ico]
          exact_mod_cast hgap
  have hratio1 : ((m : ℝ) ^ 2 + 1) / ((N : ℝ) + 1) ≤ 2 := by
    rw [div_le_iff₀ hN1]
    have h1' : (m : ℝ) ^ 2 ≤ (N : ℝ) + 1 := by exact_mod_cast hm2_le
    have h2' : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
    linarith
  have hratio2 : (4 * (m : ℝ) * H) / ((N : ℝ) + 1) ≤ (8 * H) / ((m : ℝ) + 1) := by
    rw [div_le_div_iff₀ hN1 (by positivity)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    have h1' : (m : ℝ) ^ 2 ≤ (N : ℝ) + 1 := by exact_mod_cast hm2_le
    have h48 : 4 * (m : ℝ) * ((m : ℝ) + 1) ≤ 8 * ((N : ℝ) + 1) := by nlinarith
    calc
      4 * (m : ℝ) * H * ((m : ℝ) + 1) = H * (4 * (m : ℝ) * ((m : ℝ) + 1)) := by ring
      _ ≤ H * (8 * ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left h48 hH
      _ = 8 * H * ((N : ℝ) + 1) := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hN1), one_div_mul_eq_div]
  change |Ssum (N + 1) τ| / ((N : ℝ) + 1) ≤ _
  calc
    |Ssum (N + 1) τ| / ((N : ℝ) + 1)
      ≤ (|Ssum (m ^ 2) τ| + |∑ k ∈ Finset.Ico (m ^ 2) (N + 1), D k τ|) / ((N : ℝ) + 1) := by
          gcongr; rw [hsplit_S]; exact abs_add_le _ _
    _ = |Ssum (m ^ 2) τ| / ((N : ℝ) + 1) +
          |∑ k ∈ Finset.Ico (m ^ 2) (N + 1), D k τ| / ((N : ℝ) + 1) := add_div _ _ _
    _ ≤ (|Ssum (m ^ 2) τ| / ((m : ℝ) ^ 2 + 1)) * (((m : ℝ) ^ 2 + 1) / ((N : ℝ) + 1)) +
          ((2 * (m : ℝ)) * (2 * H)) / ((N : ℝ) + 1) := by
          gcongr
          · rw [div_mul_div_cancel₀ hm2_pos.ne']
    _ ≤ (|Ssum (m ^ 2) τ| / ((m : ℝ) ^ 2 + 1)) * 2 + (4 * (m : ℝ) * H) / ((N : ℝ) + 1) := by
          have : (2 * (m : ℝ)) * (2 * H) = 4 * (m : ℝ) * H := by ring
          rw [this]
          gcongr
    _ ≤ 2 * (|Ssum (m ^ 2) τ| / ((m : ℝ) ^ 2 + 1)) + (8 * H) / ((m : ℝ) + 1) := by
          linarith

end CesaroAndMartingale

section LongRunBellman

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma tbsg_submartingale_of_le (G : TBSG S A) (s₀ : S)
    (σ : MaxPolicy G) (π : MinPolicy G) (f : S → ℝ)
    (hf : ∀ (h : List (S × A)) (s : S) (a : A),
      a ∈ (tbsgActionDist G σ π h s).support →
        f s ≤ ∑ s' : S, pmfToReal (G.trans s a) s' * f s') :
    Submartingale (fun n (τ : ℕ → Discrete (S × A)) ↦ f (τ n).val.1)
      Filtration.piLE (tbsgTrajMeasureFrom G s₀ σ π) := by
  let μ := tbsgTrajMeasureFrom G s₀ σ π
  let F := Finset.univ.sup' ⟨s₀, Finset.mem_univ _⟩ (fun s ↦ |f s|)
  have hadp : StronglyAdapted Filtration.piLE
      (fun n (τ : ℕ → Discrete (S × A)) ↦ f (τ n).val.1) := by
    intro n
    dsimp only
    have hcomp : (fun τ : ℕ → Discrete (S × A) ↦ f (τ n).val.1) =
        (fun g : (Π _ : Finset.Iic n, Discrete (S × A)) ↦
          f (g ⟨n, Finset.mem_Iic.mpr le_rfl⟩).val.1) ∘
          Preorder.frestrictLe (π := fun _ : ℕ ↦ Discrete (S × A)) n := rfl
    rw [hcomp]
    refine ((Measurable.of_discrete).comp ?_).stronglyMeasurable
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact comap_measurable _
  have hint : ∀ n, Integrable (fun τ : ℕ → Discrete (S × A) ↦ f (τ n).val.1) μ := fun n ↦
    Integrable.of_bound
      ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦ f d.val.1)).comp
        (measurable_pi_apply n)).aestronglyMeasurable
      F (Eventually.of_forall fun τ ↦ by
        simpa [Real.norm_eq_abs] using
          Finset.le_sup' (f := fun s ↦ |f s|) (Finset.mem_univ (τ n).val.1))
  refine submartingale_of_setIntegral_le_succ hadp hint fun n E hE ↦ ?_
  rw [setIntegral_tbsg_state_succ G s₀ σ π n f hE]
  have hae : ∀ᵐ τ ∂(μ.restrict E),
      f (τ n).val.1 ≤ ∑ s' : S, pmfToReal (G.trans (τ n).val.1 (τ n).val.2) s' * f s' :=
    ae_restrict_of_ae ((ae_tbsg_mem_support G s₀ σ π).mono fun τ hτ ↦ hf _ _ _ (hτ n))
  have hint_rhs : IntegrableOn (fun τ : ℕ → Discrete (S × A) ↦
      ∑ s' : S, pmfToReal (G.trans (τ n).val.1 (τ n).val.2) s' * f s') E μ :=
    (Integrable.of_bound
      ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦
        ∑ s' : S, pmfToReal (G.trans d.val.1 d.val.2) s' * f s')).comp
        (measurable_pi_apply n)).aestronglyMeasurable
      F (Eventually.of_forall fun τ ↦ by
        rw [Real.norm_eq_abs]
        calc
          |∑ s' : S, pmfToReal (G.trans (τ n).val.1 (τ n).val.2) s' * f s'|
            ≤ ∑ s' : S, pmfToReal (G.trans (τ n).val.1 (τ n).val.2) s' * F := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                gcongr with s'
                rw [abs_mul, abs_of_nonneg (pmfToReal_nonneg _ _)]
                gcongr
                · exact pmfToReal_nonneg _ _
                · exact Finset.le_sup' (f := fun s ↦ |f s|) (Finset.mem_univ s')
          _ = F := by rw [← Finset.sum_mul, sum_pmfToReal, one_mul])).integrableOn
  exact integral_mono_ae (hint n).integrableOn hint_rhs hae

private lemma eLpNorm_state_bdd (G : TBSG S A) (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G)
    (f : S → ℝ) :
    ⨆ n, eLpNorm (fun τ : ℕ → Discrete (S × A) ↦ f (τ n).val.1) 1
      (tbsgTrajMeasureFrom G s₀ σ π) < ∞ := by
  let B := Finset.univ.sup' ⟨s₀, Finset.mem_univ _⟩ (fun s ↦ |f s|)
  refine lt_of_le_of_lt (ciSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := B))
  have hmeas : AEStronglyMeasurable (fun τ : ℕ → Discrete (S × A) ↦ f (τ n).val.1)
      (tbsgTrajMeasureFrom G s₀ σ π) :=
    ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦ f d.val.1)).comp
      (measurable_pi_apply n)).aestronglyMeasurable
  have h1 := eLpNorm_le_of_ae_bound (μ := tbsgTrajMeasureFrom G s₀ σ π) (p := 1) (C := B) hmeas
    (Eventually.of_forall fun τ ↦ by
      simpa [Real.norm_eq_abs] using
        Finset.le_sup' (f := fun s ↦ |f s|) (Finset.mem_univ (τ n).val.1))
  simpa using h1

private lemma bellman_telescope_tendsto (G : TBSG S A) (s₀ : S) (g h : S → ℝ)
    (τ : ℕ → Discrete (S × A)) {Lval : ℝ}
    (hlim : Tendsto (fun n ↦ g (τ n).val.1) atTop (𝓝 Lval))
    (hmart : Tendsto (fun N : ℕ ↦
      (1 / ((N : ℝ) + 1)) * ∑ k ∈ Finset.range (N + 1),
        (h (τ (k + 1)).val.1 -
          ∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s')) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦
      (1 / ((N : ℝ) + 1)) * (∑ k ∈ Finset.range (N + 1), g (τ k).val.1) +
        (h (τ 0).val.1 - h (τ (N + 1)).val.1) / ((N : ℝ) + 1) +
        (1 / ((N : ℝ) + 1)) * ∑ k ∈ Finset.range (N + 1),
          (h (τ (k + 1)).val.1 -
            ∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s'))
      atTop (𝓝 Lval) := by
  let B_h : ℝ := Finset.univ.sup' ⟨s₀, Finset.mem_univ _⟩ (fun s ↦ |h s|)
  have hBh : 0 ≤ B_h := le_trans (abs_nonneg _)
    (Finset.le_sup' (f := fun s ↦ |h s|) (Finset.mem_univ s₀))
  have h1 := tendsto_cesaro_of_tendsto hlim
  have h2 : Tendsto (fun N : ℕ ↦ (h (τ 0).val.1 - h (τ (N + 1)).val.1) / ((N : ℝ) + 1))
      atTop (𝓝 0) := by
    have hzero : Tendsto (fun N : ℕ ↦ (2 * B_h) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm (fun N ↦ ?_) hzero
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hNpos]
    gcongr
    have ha1 : |h (τ 0).val.1| ≤ B_h :=
      Finset.le_sup' (f := fun s ↦ |h s|) (Finset.mem_univ _)
    have ha2 : |h (τ (N + 1)).val.1| ≤ B_h :=
      Finset.le_sup' (f := fun s ↦ |h s|) (Finset.mem_univ _)
    linarith [abs_sub (h (τ 0).val.1) (h (τ (N + 1)).val.1)]
  simpa only [add_zero] using (h1.add h2).add hmart

private lemma sum_sub_succ_telescope (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (f k - f (k + 1)) = f 0 - f (N + 1) := by
  induction N with
  | zero => simp
  | succ k ihk => rw [Finset.sum_range_succ, ihk]; ring

/-- **Long-run average lower bound from multichain Bellman inequalities**:
if `g, h : S → ℝ` satisfy `g s ≤ P_{s,a} g` and `g s + h s ≤ r(s, a) + P_{s,a} h` on all
supported actions of `(σ, π)`, then `g s₀ ≤ tbsgValLimAvgFrom G s₀ σ π`. -/
theorem tbsgValLimAvgFrom_ge_of_bellman (G : TBSG S A) (s₀ : S)
    (σ : MaxPolicy G) (π : MinPolicy G) (g h : S → ℝ)
    (hg : ∀ (hist : List (S × A)) (s : S) (a : A),
      a ∈ (tbsgActionDist G σ π hist s).support →
        g s ≤ ∑ s' : S, pmfToReal (G.trans s a) s' * g s')
    (hh : ∀ (hist : List (S × A)) (s : S) (a : A),
      a ∈ (tbsgActionDist G σ π hist s).support →
        g s + h s ≤ G.reward s a + ∑ s' : S, pmfToReal (G.trans s a) s' * h s') :
    g s₀ ≤ tbsgValLimAvgFrom G s₀ σ π := by
  have _ : Nonempty (S × A) := ⟨(s₀, (G.avail_nonempty s₀).choose)⟩
  let μ := tbsgTrajMeasureFrom G s₀ σ π
  let B_g : ℝ := Finset.univ.sup' ⟨s₀, Finset.mem_univ _⟩ (fun s ↦ |g s|)
  have hsub : Submartingale (fun n (τ : ℕ → Discrete (S × A)) ↦ g (τ n).val.1)
      Filtration.piLE μ := tbsg_submartingale_of_le G s₀ σ π g hg
  let L := Filtration.piLE.limitProcess (fun n (τ : ℕ → Discrete (S × A)) ↦ g (τ n).val.1) μ
  have hae_lim : ∀ᵐ τ ∂μ, Tendsto (fun n ↦ g (τ n).val.1) atTop (𝓝 (L τ)) :=
    hsub.ae_tendsto_limitProcess (eLpNorm_state_bdd G s₀ σ π g)
  have hae_le : ∀ᵐ τ ∂μ, L τ ≤ limAvgPayoff (Function.uncurry G.reward) τ := by
    filter_upwards [hae_lim, martingale_diff_cesaro_ae_tendsto_zero G s₀ σ π h,
      ae_tbsg_mem_support G s₀ σ π] with τ hτ_lim hτ_mart hτ_supp
    have htele : ∀ N : ℕ,
        (1 / ((N : ℝ) + 1)) * (∑ k ∈ Finset.range (N + 1), g (τ k).val.1) +
          (h (τ 0).val.1 - h (τ (N + 1)).val.1) / ((N : ℝ) + 1) +
          (1 / ((N : ℝ) + 1)) * ∑ k ∈ Finset.range (N + 1),
            (h (τ (k + 1)).val.1 -
              ∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s') ≤
          cesaroAvg (Function.uncurry G.reward) τ N := by
      intro N
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hsum_le :
          (∑ k ∈ Finset.range (N + 1), g (τ k).val.1) +
            (h (τ 0).val.1 - h (τ (N + 1)).val.1) +
            (∑ k ∈ Finset.range (N + 1),
              (h (τ (k + 1)).val.1 -
                ∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s')) ≤
            ∑ k ∈ Finset.range (N + 1), G.reward (τ k).val.1 (τ k).val.2 := by
        rw [← sum_sub_succ_telescope (fun k ↦ h (τ k).val.1) N,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hstep := hh _ _ _ (hτ_supp k)
        linarith
      rw [cesaroAvg_eq]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hN1).le
      have hdist : ∀ a b c : ℝ,
          (1 / ((N : ℝ) + 1)) * (a + b + c) =
            (1 / ((N : ℝ) + 1)) * a + b / ((N : ℝ) + 1) + (1 / ((N : ℝ) + 1)) * c :=
        fun _ _ _ ↦ by ring
      rw [hdist] at hmul
      simpa [Function.uncurry] using hmul
    rw [limAvgPayoff_eq]
    exact le_liminf_of_le_tendsto htele
      (fun N ↦ (abs_le.mp (abs_cesaroAvg_le (Function.uncurry G.reward) τ N)).2)
      (bellman_telescope_tendsto G s₀ g h τ hτ_lim hτ_mart)
  have hDCT : Tendsto (fun n ↦ ∫ τ, g (τ n).val.1 ∂μ) atTop (𝓝 (∫ τ, L τ ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B_g)
      (fun n ↦ ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦ g d.val.1)).comp
        (measurable_pi_apply n)).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ Eventually.of_forall fun τ ↦ by
        simpa [Real.norm_eq_abs] using
          Finset.le_sup' (f := fun s ↦ |g s|) (Finset.mem_univ (τ n).val.1))
      hae_lim
  have hg_le_L : g s₀ ≤ ∫ τ, L τ ∂μ := ge_of_tendsto hDCT (Eventually.of_forall fun n ↦ by
    have h0 : ∫ τ, g (τ 0).val.1 ∂μ = g s₀ := by
      have hi := integral_tbsg_zero G s₀ σ π (fun p : S × A ↦ g p.1)
      dsimp only at hi
      rw [hi, ← Finset.sum_mul, sum_pmfToReal, one_mul]
    rw [← h0]
    simpa [Measure.restrict_univ] using hsub.setIntegral_le (Nat.zero_le n) MeasurableSet.univ)
  have hint_L : Integrable L μ := Integrable.of_bound
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦ g d.val.1)).comp
        (measurable_pi_apply n)).aestronglyMeasurable) hae_lim)
    B_g (hae_lim.mono fun τ hτ ↦ by
      rw [Real.norm_eq_abs]
      exact le_of_tendsto hτ.abs (Eventually.of_forall fun n ↦
        Finset.le_sup' (f := fun s ↦ |g s|) (Finset.mem_univ (τ n).val.1)))
  have hint_limAvg : Integrable (fun τ ↦ limAvgPayoff (Function.uncurry G.reward) τ) μ :=
    Integrable.of_bound
      (measurable_limAvgPayoff (Function.uncurry G.reward)).aestronglyMeasurable
      (rewardBound (Function.uncurry G.reward))
      (Eventually.of_forall fun τ ↦ by
        rw [Real.norm_eq_abs]; exact abs_limAvgPayoff_le (Function.uncurry G.reward) τ)
  rw [tbsgValLimAvgFrom_eq_integral]
  exact hg_le_L.trans (integral_mono_ae hint_L hint_limAvg hae_le)

/-- **Long-run average upper bound from multichain Bellman inequalities**:
if `g, h : S → ℝ` satisfy `P_{s,a} g ≤ g s` and `r(s, a) + P_{s,a} h ≤ g s + h s` on all
supported actions of `(σ, π)`, then `tbsgValLimAvgFrom G s₀ σ π ≤ g s₀`. -/
theorem tbsgValLimAvgFrom_le_of_bellman (G : TBSG S A) (s₀ : S)
    (σ : MaxPolicy G) (π : MinPolicy G) (g h : S → ℝ)
    (hg : ∀ (hist : List (S × A)) (s : S) (a : A),
      a ∈ (tbsgActionDist G σ π hist s).support →
        ∑ s' : S, pmfToReal (G.trans s a) s' * g s' ≤ g s)
    (hh : ∀ (hist : List (S × A)) (s : S) (a : A),
      a ∈ (tbsgActionDist G σ π hist s).support →
        G.reward s a + ∑ s' : S, pmfToReal (G.trans s a) s' * h s' ≤ g s + h s) :
    tbsgValLimAvgFrom G s₀ σ π ≤ g s₀ := by
  have _ : Nonempty (S × A) := ⟨(s₀, (G.avail_nonempty s₀).choose)⟩
  let μ := tbsgTrajMeasureFrom G s₀ σ π
  let B_g : ℝ := Finset.univ.sup' ⟨s₀, Finset.mem_univ _⟩ (fun s ↦ |g s|)
  have hsub : Submartingale (fun n (τ : ℕ → Discrete (S × A)) ↦ -g (τ n).val.1)
      Filtration.piLE μ :=
    tbsg_submartingale_of_le G s₀ σ π (fun s ↦ -g s) fun hist s a ha ↦ by
      have := hg hist s a ha
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith
  let Lneg := Filtration.piLE.limitProcess (fun n (τ : ℕ → Discrete (S × A)) ↦ -g (τ n).val.1) μ
  let L : (ℕ → Discrete (S × A)) → ℝ := fun τ ↦ -Lneg τ
  have hae_lim : ∀ᵐ τ ∂μ, Tendsto (fun n ↦ g (τ n).val.1) atTop (𝓝 (L τ)) :=
    (hsub.ae_tendsto_limitProcess (eLpNorm_state_bdd G s₀ σ π (fun s ↦ -g s))).mono
      fun τ hτ ↦ by simpa [L] using hτ.neg
  have hae_le : ∀ᵐ τ ∂μ, limAvgPayoff (Function.uncurry G.reward) τ ≤ L τ := by
    filter_upwards [hae_lim, martingale_diff_cesaro_ae_tendsto_zero G s₀ σ π h,
      ae_tbsg_mem_support G s₀ σ π] with τ hτ_lim hτ_mart hτ_supp
    have htele : ∀ N,
        cesaroAvg (Function.uncurry G.reward) τ N ≤
          (1 / ((N : ℝ) + 1)) * (∑ k ∈ Finset.range (N + 1), g (τ k).val.1) +
            (h (τ 0).val.1 - h (τ (N + 1)).val.1) / ((N : ℝ) + 1) +
            (1 / ((N : ℝ) + 1)) * ∑ k ∈ Finset.range (N + 1),
              (h (τ (k + 1)).val.1 -
                ∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s') := by
      intro N
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hsum_le :
          ∑ k ∈ Finset.range (N + 1), G.reward (τ k).val.1 (τ k).val.2 ≤
            (∑ k ∈ Finset.range (N + 1), g (τ k).val.1) +
              (h (τ 0).val.1 - h (τ (N + 1)).val.1) +
              (∑ k ∈ Finset.range (N + 1),
                (h (τ (k + 1)).val.1 -
                  ∑ s' : S, pmfToReal (G.trans (τ k).val.1 (τ k).val.2) s' * h s')) := by
        rw [← sum_sub_succ_telescope (fun k ↦ h (τ k).val.1) N,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hstep := hh _ _ _ (hτ_supp k)
        linarith
      rw [cesaroAvg_eq]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hN1).le
      have hdist : ∀ a b c : ℝ,
          (1 / ((N : ℝ) + 1)) * (a + b + c) =
            (1 / ((N : ℝ) + 1)) * a + b / ((N : ℝ) + 1) + (1 / ((N : ℝ) + 1)) * c :=
        fun _ _ _ ↦ by ring
      rw [hdist] at hmul
      simpa [Function.uncurry] using hmul
    rw [limAvgPayoff_eq]
    exact liminf_le_of_le_tendsto htele
      (fun N ↦ (abs_le.mp (abs_cesaroAvg_le (Function.uncurry G.reward) τ N)).1)
      (bellman_telescope_tendsto G s₀ g h τ hτ_lim hτ_mart)
  have hDCT : Tendsto (fun n ↦ ∫ τ, g (τ n).val.1 ∂μ) atTop (𝓝 (∫ τ, L τ ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B_g)
      (fun n ↦ ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦ g d.val.1)).comp
        (measurable_pi_apply n)).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ Eventually.of_forall fun τ ↦ by
        simpa [Real.norm_eq_abs] using
          Finset.le_sup' (f := fun s ↦ |g s|) (Finset.mem_univ (τ n).val.1))
      hae_lim
  have hL_le_g : ∫ τ, L τ ∂μ ≤ g s₀ := le_of_tendsto hDCT (Eventually.of_forall fun n ↦ by
    have h0 : ∫ τ, g (τ 0).val.1 ∂μ = g s₀ := by
      have hi := integral_tbsg_zero G s₀ σ π (fun p : S × A ↦ g p.1)
      dsimp only at hi
      rw [hi, ← Finset.sum_mul, sum_pmfToReal, one_mul]
    have hset := hsub.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    simp only [Measure.restrict_univ, integral_neg] at hset
    linarith)
  have hint_L : Integrable L μ := Integrable.of_bound
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ ((Measurable.of_discrete (f := fun d : Discrete (S × A) ↦ g d.val.1)).comp
        (measurable_pi_apply n)).aestronglyMeasurable) hae_lim)
    B_g (hae_lim.mono fun τ hτ ↦ by
      rw [Real.norm_eq_abs]
      exact le_of_tendsto hτ.abs (Eventually.of_forall fun n ↦
        Finset.le_sup' (f := fun s ↦ |g s|) (Finset.mem_univ (τ n).val.1)))
  have hint_limAvg : Integrable (fun τ ↦ limAvgPayoff (Function.uncurry G.reward) τ) μ :=
    Integrable.of_bound
      (measurable_limAvgPayoff (Function.uncurry G.reward)).aestronglyMeasurable
      (rewardBound (Function.uncurry G.reward))
      (Eventually.of_forall fun τ ↦ by
        rw [Real.norm_eq_abs]; exact abs_limAvgPayoff_le (Function.uncurry G.reward) τ)
  rw [tbsgValLimAvgFrom_eq_integral]
  exact (integral_mono_ae hint_limAvg hint_L hae_le).trans hL_le_g

end LongRunBellman

section DeterminacyAndBlackwell

variable {S A : Type*} [Fintype S] [Fintype A]

/-- State-wise optimal long-run average value `Val*(G, s) = sup_σ inf_π Val(G, s, σ, π)`. -/
noncomputable def tbsgLimAvgValue (G : TBSG S A) (s : S) : ℝ :=
  ⨆ σ : MaxPolicy G, ⨅ π : MinPolicy G, tbsgValLimAvgFrom G s σ π

/-- At `G.init`, `tbsgLimAvgValue G G.init = tbsgOptValLimAvg G`. -/
theorem tbsgLimAvgValue_init (G : TBSG S A) :
    tbsgLimAvgValue G G.init = tbsgOptValLimAvg G := by
  rw [tbsgLimAvgValue, tbsgOptValLimAvg_eq_iSup]
  simp_rw [tbsgValLimAvg_eq_from]

/-- Given a Blackwell-optimal pure positional pair `(σ*, π*)`, its Abelian limit
`g s = lim_{γ ↗ 1} (1 - γ) * v_γ(σ*, π*)(s)` equals the exact long-run average saddle-point value
from every state `s`, and `(σ*, π*)` is a long-run average saddle point against ALL
history-dependent opponents. -/
theorem tbsg_limAvg_saddle_of_blackwell (G : TBSG S A)
    {γ₀ : ℝ} (hγ₀0 : 0 ≤ γ₀) (hγ₀1 : γ₀ < 1)
    (σs : PurePosMaxPolicy G) (πs : PurePosMinPolicy G)
    (hopt : ∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1), γ₀ < γ →
      ∀ s, tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy =
        tbsgDiscValue G hγ0 hγ1 s) :
    (∀ s, Tendsto (fun γ : ℝ ↦ (1 - γ) * tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy)
      (𝓝[<] 1) (𝓝 (tbsgLimAvgValue G s))) ∧
    (∀ (s : S) (π : MinPolicy G),
      tbsgLimAvgValue G s ≤ tbsgValLimAvgFrom G s σs.toMaxPolicy π) ∧
    (∀ (s : S) (σ : MaxPolicy G),
      tbsgValLimAvgFrom G s σ πs.toMinPolicy ≤ tbsgLimAvgValue G s) := by
  have _ : Nonempty A := ⟨(G.avail_nonempty G.init).choose⟩
  have _ : Nonempty (S × A) := ⟨(G.init, (G.avail_nonempty G.init).choose)⟩
  obtain ⟨g, h, hg_lim, hmax, hσ, hmin, hπ⟩ :=
    exists_multichain_bellman_tbsg G hγ₀0 hγ₀1 σs πs hopt
  have hσ_ge : ∀ (s : S) (π : MinPolicy G), g s ≤ tbsgValLimAvgFrom G s σs.toMaxPolicy π := by
    intro s π
    refine tbsgValLimAvgFrom_ge_of_bellman G s σs.toMaxPolicy π g h ?_ ?_
    · intro hist s' a ha
      cases hs' : G.isMax s' with
      | true =>
        rw [tbsgActionDist_of_isMax G _ π hist s' hs', PurePosMaxPolicy.toMaxPolicy_choose,
          PMF.support_pure, Set.mem_singleton_iff] at ha
        subst ha
        exact (hσ s' hs').1.ge
      | false =>
        rw [tbsgActionDist_of_isMin G _ π hist s' hs'] at ha
        exact (hmin s' a hs' (π.support_subset hist s' hs' ha)).1
    · intro hist s' a ha
      cases hs' : G.isMax s' with
      | true =>
        rw [tbsgActionDist_of_isMax G _ π hist s' hs', PurePosMaxPolicy.toMaxPolicy_choose,
          PMF.support_pure, Set.mem_singleton_iff] at ha
        subst ha
        exact (hσ s' hs').2.ge
      | false =>
        rw [tbsgActionDist_of_isMin G _ π hist s' hs'] at ha
        exact (hmin s' a hs' (π.support_subset hist s' hs' ha)).2
  have hπ_le : ∀ (s : S) (σ : MaxPolicy G), tbsgValLimAvgFrom G s σ πs.toMinPolicy ≤ g s := by
    intro s σ
    refine tbsgValLimAvgFrom_le_of_bellman G s σ πs.toMinPolicy g h ?_ ?_
    · intro hist s' a ha
      cases hs' : G.isMax s' with
      | true =>
        rw [tbsgActionDist_of_isMax G σ _ hist s' hs'] at ha
        exact (hmax s' a hs' (σ.support_subset hist s' hs' ha)).1
      | false =>
        rw [tbsgActionDist_of_isMin G σ _ hist s' hs', PurePosMinPolicy.toMinPolicy_choose,
          PMF.support_pure, Set.mem_singleton_iff] at ha
        subst ha
        exact (hπ s' hs').1.le
    · intro hist s' a ha
      cases hs' : G.isMax s' with
      | true =>
        rw [tbsgActionDist_of_isMax G σ _ hist s' hs'] at ha
        exact (hmax s' a hs' (σ.support_subset hist s' hs' ha)).2
      | false =>
        rw [tbsgActionDist_of_isMin G σ _ hist s' hs', PurePosMinPolicy.toMinPolicy_choose,
          PMF.support_pure, Set.mem_singleton_iff] at ha
        subst ha
        exact (hπ s' hs').2.le
  have hval_eq : ∀ s, tbsgLimAvgValue G s = g s := by
    intro s
    let B := rewardBound (Function.uncurry G.reward)
    have hbdd_lo : ∀ σ : MaxPolicy G,
        BddBelow (Set.range fun π : MinPolicy G ↦ tbsgValLimAvgFrom G s σ π) :=
      fun σ ↦ ⟨-B, Set.forall_mem_range.mpr fun π ↦
        (abs_le.mp (abs_tbsgValLimAvgFrom_le G s σ π)).1⟩
    apply le_antisymm
    · exact ciSup_le fun σ ↦ (ciInf_le (hbdd_lo σ) πs.toMinPolicy).trans (hπ_le s σ)
    · have h1 : g s ≤ ⨅ π : MinPolicy G, tbsgValLimAvgFrom G s σs.toMaxPolicy π :=
        le_ciInf (hσ_ge s)
      exact h1.trans (le_ciSup ⟨B, Set.forall_mem_range.mpr fun σ ↦
        (ciInf_le (hbdd_lo σ) πs.toMinPolicy).trans
          (abs_le.mp (abs_tbsgValLimAvgFrom_le G s σ πs.toMinPolicy)).2⟩
        σs.toMaxPolicy)
  refine ⟨fun s ↦ (hval_eq s).symm ▸ hg_lim s,
    fun s π ↦ (hval_eq s).symm ▸ hσ_ge s π,
    fun s σ ↦ (hval_eq s).symm ▸ hπ_le s σ⟩

/-- **Theorem 1 (Long-run average pure positional determinacy)** (`arXiv:2312.13912`, lines
243–251): for any finite TBSG `G`, there exist pure positional
policies `(σ*, π*)` achieving `tbsgLimAvgValue G` from every state against all history-dependent
opponents, and all five long-run average minimax expressions coincide. -/
theorem tbsg_limAvg_pure_positional_determinacy (G : TBSG S A) :
    ∃ (σs : PurePosMaxPolicy G) (πs : PurePosMinPolicy G),
      (∀ (s : S) (π : MinPolicy G),
        tbsgLimAvgValue G s ≤ tbsgValLimAvgFrom G s σs.toMaxPolicy π) ∧
      (∀ (s : S) (σ : MaxPolicy G),
        tbsgValLimAvgFrom G s σ πs.toMinPolicy ≤ tbsgLimAvgValue G s) ∧
      tbsgOptValLimAvg G = (⨅ π : MinPolicy G, ⨆ σ : MaxPolicy G, tbsgValLimAvg G σ π) ∧
      tbsgOptValLimAvg G =
        (⨆ σ : PurePosMaxPolicy G, ⨅ π : PurePosMinPolicy G,
          tbsgValLimAvg G σ.toMaxPolicy π.toMinPolicy) ∧
      tbsgOptValLimAvg G =
        (⨅ π : PurePosMinPolicy G, ⨆ σ : PurePosMaxPolicy G,
          tbsgValLimAvg G σ.toMaxPolicy π.toMinPolicy) := by
  have _ : Nonempty A := ⟨(G.avail_nonempty G.init).choose⟩
  have _ : Nonempty (S × A) := ⟨(G.init, (G.avail_nonempty G.init).choose)⟩
  obtain ⟨γ₀, hγ₀0, hγ₀1, σs, πs, hopt, _⟩ := exists_blackwell_gamma_tbsg G
  obtain ⟨_, hσs, hπs⟩ :=
    tbsg_limAvg_saddle_of_blackwell G hγ₀0 hγ₀1 σs πs fun γ h0 h1 hlo ↦ (hopt γ h0 h1 hlo).1
  have hσs0 : ∀ π : MinPolicy G, tbsgOptValLimAvg G ≤ tbsgValLimAvg G σs.toMaxPolicy π :=
    fun π ↦ by rw [tbsgValLimAvg_eq_from, ← tbsgLimAvgValue_init]; exact hσs G.init π
  have hπs0 : ∀ σ : MaxPolicy G, tbsgValLimAvg G σ πs.toMinPolicy ≤ tbsgOptValLimAvg G :=
    fun σ ↦ by rw [tbsgValLimAvg_eq_from, ← tbsgLimAvgValue_init]; exact hπs G.init σ
  let B := rewardBound (Function.uncurry G.reward)
  have hbdd_val : ∀ σ π, |tbsgValLimAvg G σ π| ≤ B := fun σ π ↦ by
    rw [tbsgValLimAvg_eq_from]; exact abs_tbsgValLimAvgFrom_le G G.init σ π
  have hbdd_hi : ∀ π, BddAbove (Set.range fun σ : MaxPolicy G ↦ tbsgValLimAvg G σ π) :=
    fun π ↦ ⟨B, Set.forall_mem_range.mpr fun σ ↦ (abs_le.mp (hbdd_val σ π)).2⟩
  have hinf_sup :
      (⨅ π : MinPolicy G, ⨆ σ : MaxPolicy G, tbsgValLimAvg G σ π) = tbsgOptValLimAvg G := by
    apply le_antisymm
    · exact (ciInf_le ⟨-B, Set.forall_mem_range.mpr fun π ↦
        (abs_le.mp (hbdd_val σs.toMaxPolicy π)).1.trans (le_ciSup (hbdd_hi π) σs.toMaxPolicy)⟩
        πs.toMinPolicy).trans (ciSup_le hπs0)
    · exact le_ciInf fun π ↦ (hσs0 π).trans (le_ciSup (hbdd_hi π) σs.toMaxPolicy)
  have hmax_min :
      (⨆ σ : PurePosMaxPolicy G, ⨅ π : PurePosMinPolicy G,
        tbsgValLimAvg G σ.toMaxPolicy π.toMinPolicy) = tbsgOptValLimAvg G := by
    apply le_antisymm
    · exact ciSup_le fun σ ↦
        (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) πs).trans (hπs0 σ.toMaxPolicy)
    · have h1 : tbsgOptValLimAvg G ≤ ⨅ π : PurePosMinPolicy G,
          tbsgValLimAvg G σs.toMaxPolicy π.toMinPolicy :=
        le_ciInf fun π ↦ hσs0 π.toMinPolicy
      exact h1.trans (le_ciSup (f := fun σ : PurePosMaxPolicy G ↦
        ⨅ π : PurePosMinPolicy G, tbsgValLimAvg G σ.toMaxPolicy π.toMinPolicy)
        (Set.Finite.bddAbove (Set.finite_range _)) σs)
  have hmin_max :
      (⨅ π : PurePosMinPolicy G, ⨆ σ : PurePosMaxPolicy G,
        tbsgValLimAvg G σ.toMaxPolicy π.toMinPolicy) = tbsgOptValLimAvg G := by
    apply le_antisymm
    · exact (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) πs).trans
        (ciSup_le fun σ ↦ hπs0 σ.toMaxPolicy)
    · exact le_ciInf fun π ↦
        (hσs0 π.toMinPolicy).trans
          (le_ciSup (f := fun σ : PurePosMaxPolicy G ↦
            tbsgValLimAvg G σ.toMaxPolicy π.toMinPolicy)
            (Set.Finite.bddAbove (Set.finite_range _)) σs)
  exact ⟨σs, πs, hσs, hπs, hinf_sup.symm, hmax_min.symm, hmin_max.symm⟩

/-- **Theorem 1** (`arXiv:2312.13912`, Section 3.1, lines 243–251):
every finite TBSG `G` is pure positionally determined for BOTH long-run average and discounted-sum
objectives (`0 ≤ γ < 1`). -/
theorem tbsg_pure_positional_determinacy (G : TBSG S A) :
    (∃ (σs : PurePosMaxPolicy G) (πs : PurePosMinPolicy G),
      (∀ (s : S) (π : MinPolicy G),
        tbsgLimAvgValue G s ≤ tbsgValLimAvgFrom G s σs.toMaxPolicy π) ∧
      (∀ (s : S) (σ : MaxPolicy G),
        tbsgValLimAvgFrom G s σ πs.toMinPolicy ≤ tbsgLimAvgValue G s) ∧
      tbsgOptValLimAvg G = (⨅ π : MinPolicy G, ⨆ σ : MaxPolicy G, tbsgValLimAvg G σ π) ∧
      tbsgOptValLimAvg G =
        (⨆ σ : PurePosMaxPolicy G, ⨅ π : PurePosMinPolicy G,
          tbsgValLimAvg G σ.toMaxPolicy π.toMinPolicy) ∧
      tbsgOptValLimAvg G =
        (⨅ π : PurePosMinPolicy G, ⨆ σ : PurePosMaxPolicy G,
          tbsgValLimAvg G σ.toMaxPolicy π.toMinPolicy)) ∧
    (∀ {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1),
      ∃ (σs : PurePosMaxPolicy G) (πs : PurePosMinPolicy G),
        (∀ (s : S) (π : MinPolicy G),
          tbsgDiscValue G hγ0 hγ1 s ≤ tbsgValDiscFrom G γ s σs.toMaxPolicy π) ∧
        (∀ (s : S) (σ : MaxPolicy G),
          tbsgValDiscFrom G γ s σ πs.toMinPolicy ≤ tbsgDiscValue G hγ0 hγ1 s) ∧
        tbsgOptValDisc G γ = tbsgDiscValue G hγ0 hγ1 G.init ∧
        tbsgOptValDisc G γ = (⨅ π : MinPolicy G, ⨆ σ : MaxPolicy G, tbsgValDisc G γ σ π) ∧
        tbsgOptValDisc G γ =
          (⨆ σ : PurePosMaxPolicy G, ⨅ π : PurePosMinPolicy G,
            tbsgValDisc G γ σ.toMaxPolicy π.toMinPolicy) ∧
        tbsgOptValDisc G γ =
          (⨅ π : PurePosMinPolicy G, ⨆ σ : PurePosMaxPolicy G,
            tbsgValDisc G γ σ.toMaxPolicy π.toMinPolicy)) :=
  ⟨tbsg_limAvg_pure_positional_determinacy G,
    fun hγ0 hγ1 ↦ tbsg_disc_pure_positional_determinacy G hγ0 hγ1⟩

/-- **Strong Blackwell Optimality for Long-Run Average TBSGs**: there exists a threshold
`γ₀ ∈ [0, 1)` such that for ANY discount factor `γ ∈ (γ₀, 1)`, ANY pure positional pair `(σ, π)`
that is `γ`-optimal from every state is also long-run average optimal against ALL history-dependent
opponents from every state! -/
theorem tbsg_blackwell_optimality (G : TBSG S A) :
    ∃ γ₀ : ℝ, 0 ≤ γ₀ ∧ γ₀ < 1 ∧
      ∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1), γ₀ < γ →
        ∀ (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G),
          (∀ s, tbsgValDiscFrom G γ s σ.toMaxPolicy π.toMinPolicy =
            tbsgDiscValue G hγ0 hγ1 s) →
          (∀ (s : S) (π' : MinPolicy G),
            tbsgLimAvgValue G s ≤ tbsgValLimAvgFrom G s σ.toMaxPolicy π') ∧
          (∀ (s : S) (σ' : MaxPolicy G),
            tbsgValLimAvgFrom G s σ' π.toMinPolicy ≤ tbsgLimAvgValue G s) := by
  obtain ⟨γ₀, hγ₀0, hγ₀1, _, _, _, hall⟩ := exists_blackwell_gamma_tbsg G
  refine ⟨γ₀, hγ₀0, hγ₀1, fun γ hγ0 hγ1 hγlo σ π hval ↦ ?_⟩
  have hopt_all : ∀ (γ' : ℝ) (h0 : 0 ≤ γ') (h1 : γ' < 1), γ₀ < γ' →
      ∀ s, tbsgValDiscFrom G γ' s σ.toMaxPolicy π.toMinPolicy =
        tbsgDiscValue G h0 h1 s :=
    hall σ π γ hγ0 hγ1 hγlo hval
  obtain ⟨_, hσ, hπ⟩ := tbsg_limAvg_saddle_of_blackwell G hγ₀0 hγ₀1 σ π hopt_all
  exact ⟨hσ, hπ⟩

end DeterminacyAndBlackwell

section FixedPlayerAndBellmanLP

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Restrict a TBSG `G` by fixing Max's pure positional policy `σ` (yielding a 1-player Min MDP
represented as a TBSG where every Max state has singleton available action `{σ.act s hs}`). -/
@[expose] def fixMaxTBSG (G : TBSG S A) (σ : PurePosMaxPolicy G) : TBSG S A where
  isMax := G.isMax
  avail s := if hs : G.isMax s = true then {σ.act s hs} else G.avail s
  avail_nonempty s := by
    split_ifs
    · exact Finset.singleton_nonempty _
    · exact G.avail_nonempty s
  trans := G.trans
  reward := G.reward
  init := G.init

/-- Restrict a TBSG `G` by fixing Min's pure positional policy `π` (yielding a 1-player Max MDP
represented as a TBSG where every Min state has singleton available action `{π.act s hs}`). -/
@[expose] def fixMinTBSG (G : TBSG S A) (π : PurePosMinPolicy G) : TBSG S A where
  isMax := G.isMax
  avail s := if hs : G.isMax s = false then {π.act s hs} else G.avail s
  avail_nonempty s := by
    split_ifs
    · exact Finset.singleton_nonempty _
    · exact G.avail_nonempty s
  trans := G.trans
  reward := G.reward
  init := G.init

/-- Available actions of `fixMaxTBSG G σ` at a Max state form the singleton `{σ.act s hs}`. -/
lemma fixMaxTBSG_avail_max (G : TBSG S A) (σ : PurePosMaxPolicy G) (s : S)
    (hs : G.isMax s = true) : (fixMaxTBSG G σ).avail s = {σ.act s hs} := by
  simp [fixMaxTBSG, hs]

/-- Available actions of `fixMaxTBSG G σ` at a Min state coincide with `G.avail s`. -/
lemma fixMaxTBSG_avail_min (G : TBSG S A) (σ : PurePosMaxPolicy G) (s : S)
    (hs : G.isMax s = false) : (fixMaxTBSG G σ).avail s = G.avail s := by
  simp [fixMaxTBSG, hs]

/-- Available actions of `fixMinTBSG G π` at a Max state coincide with `G.avail s`. -/
lemma fixMinTBSG_avail_max (G : TBSG S A) (π : PurePosMinPolicy G) (s : S)
    (hs : G.isMax s = true) : (fixMinTBSG G π).avail s = G.avail s := by
  simp [fixMinTBSG, hs]

/-- Available actions of `fixMinTBSG G π` at a Min state form the singleton `{π.act s hs}`. -/
lemma fixMinTBSG_avail_min (G : TBSG S A) (π : PurePosMinPolicy G) (s : S)
    (hs : G.isMax s = false) : (fixMinTBSG G π).avail s = {π.act s hs} := by
  simp [fixMinTBSG, hs]

private lemma fixMaxTBSG_maxPolicy_unique (G : TBSG S A) (σ : PurePosMaxPolicy G)
    (σ' : MaxPolicy (fixMaxTBSG G σ)) (h : List (S × A)) (s : S) (hs : G.isMax s = true) :
    σ'.choose h s hs = PMF.pure (σ.act s hs) := by
  ext a
  have hsub : (σ'.choose h s hs).support ⊆ {σ.act s hs} := by
    intro b hb
    have hmem := σ'.support_subset h s hs hb
    rw [fixMaxTBSG_avail_max G σ s hs] at hmem
    simpa only [Finset.coe_singleton, Set.mem_singleton_iff] using hmem
  by_cases ha : a = σ.act s hs
  · subst ha
    have h1 : ∑' b : A, σ'.choose h s hs b = 1 := (σ'.choose h s hs).tsum_coe
    rw [tsum_eq_single (σ.act s hs)] at h1
    · simpa [PMF.pure_apply] using h1
    · intro b hb
      exact (PMF.apply_eq_zero_iff _ _).mpr fun hmem ↦ hb (hsub hmem)
  · rw [PMF.pure_apply_of_ne _ _ ha]
    exact (PMF.apply_eq_zero_iff _ _).mpr fun hmem ↦ ha (hsub hmem)

private lemma fixMinTBSG_minPolicy_unique (G : TBSG S A) (π : PurePosMinPolicy G)
    (π' : MinPolicy (fixMinTBSG G π)) (h : List (S × A)) (s : S) (hs : G.isMax s = false) :
    π'.choose h s hs = PMF.pure (π.act s hs) := by
  ext a
  have hsub : (π'.choose h s hs).support ⊆ {π.act s hs} := by
    intro b hb
    have hmem := π'.support_subset h s hs hb
    rw [fixMinTBSG_avail_min G π s hs] at hmem
    simpa only [Finset.coe_singleton, Set.mem_singleton_iff] using hmem
  by_cases ha : a = π.act s hs
  · subst ha
    have h1 : ∑' b : A, π'.choose h s hs b = 1 := (π'.choose h s hs).tsum_coe
    rw [tsum_eq_single (π.act s hs)] at h1
    · simpa [PMF.pure_apply] using h1
    · intro b hb
      exact (PMF.apply_eq_zero_iff _ _).mpr fun hmem ↦ hb (hsub hmem)
  · rw [PMF.pure_apply_of_ne _ _ ha]
    exact (PMF.apply_eq_zero_iff _ _).mpr fun hmem ↦ ha (hsub hmem)

/-- Fixing Max's policy `σ` preserves every trajectory value against Min policies. -/
theorem tbsgValLimAvgFrom_fixMax (G : TBSG S A) (σ : PurePosMaxPolicy G)
    (s : S) (σ' : MaxPolicy (fixMaxTBSG G σ)) (π : MinPolicy G) :
    tbsgValLimAvgFrom (fixMaxTBSG G σ) s σ'
      ⟨π.choose, fun h s' hs' a ha ↦ by
        rw [fixMaxTBSG_avail_min G σ s' hs']; exact π.support_subset h s' hs' ha⟩ =
      tbsgValLimAvgFrom G s σ.toMaxPolicy π := by
  let π' : MinPolicy (fixMaxTBSG G σ) :=
    ⟨π.choose, fun h s' hs' a ha ↦ by
      rw [fixMaxTBSG_avail_min G σ s' hs']; exact π.support_subset h s' hs' ha⟩
  have hact : ∀ hist s',
      tbsgActionDist (fixMaxTBSG G σ) σ' π' hist s' =
        tbsgActionDist G σ.toMaxPolicy π hist s' := by
    intro hist s'
    cases hs' : G.isMax s' with
    | true =>
      rw [tbsgActionDist_of_isMax (fixMaxTBSG G σ) σ' π' hist s' hs',
        tbsgActionDist_of_isMax G σ.toMaxPolicy π hist s' hs',
        PurePosMaxPolicy.toMaxPolicy_choose,
        fixMaxTBSG_maxPolicy_unique G σ σ' hist s' hs']
    | false =>
      rw [tbsgActionDist_of_isMin (fixMaxTBSG G σ) σ' π' hist s' hs',
        tbsgActionDist_of_isMin G σ.toMaxPolicy π hist s' hs']
  rw [tbsgValLimAvgFrom_eq_integral, tbsgValLimAvgFrom_eq_integral]
  have hμ : tbsgTrajMeasureFrom (fixMaxTBSG G σ) s σ' π' =
      tbsgTrajMeasureFrom G s σ.toMaxPolicy π := by
    rw [tbsgTrajMeasureFrom_eq, tbsgTrajMeasureFrom_eq]
    simp_rw [hact]; rfl
  rw [hμ]; rfl

/-- Fixing Min's policy `π` preserves every trajectory value against Max policies. -/
theorem tbsgValLimAvgFrom_fixMin (G : TBSG S A) (π : PurePosMinPolicy G)
    (s : S) (σ : MaxPolicy G) (π' : MinPolicy (fixMinTBSG G π)) :
    tbsgValLimAvgFrom (fixMinTBSG G π) s
      ⟨σ.choose, fun h s' hs' a ha ↦ by
        rw [fixMinTBSG_avail_max G π s' hs']; exact σ.support_subset h s' hs' ha⟩ π' =
      tbsgValLimAvgFrom G s σ π.toMinPolicy := by
  let σ' : MaxPolicy (fixMinTBSG G π) :=
    ⟨σ.choose, fun h s' hs' a ha ↦ by
      rw [fixMinTBSG_avail_max G π s' hs']; exact σ.support_subset h s' hs' ha⟩
  have hact : ∀ hist s',
      tbsgActionDist (fixMinTBSG G π) σ' π' hist s' =
        tbsgActionDist G σ π.toMinPolicy hist s' := by
    intro hist s'
    cases hs' : G.isMax s' with
    | true =>
      rw [tbsgActionDist_of_isMax (fixMinTBSG G π) σ' π' hist s' hs',
        tbsgActionDist_of_isMax G σ π.toMinPolicy hist s' hs']
    | false =>
      rw [tbsgActionDist_of_isMin (fixMinTBSG G π) σ' π' hist s' hs',
        tbsgActionDist_of_isMin G σ π.toMinPolicy hist s' hs',
        PurePosMinPolicy.toMinPolicy_choose,
        fixMinTBSG_minPolicy_unique G π π' hist s' hs']
  rw [tbsgValLimAvgFrom_eq_integral, tbsgValLimAvgFrom_eq_integral]
  have hμ : tbsgTrajMeasureFrom (fixMinTBSG G π) s σ' π' =
      tbsgTrajMeasureFrom G s σ π.toMinPolicy := by
    rw [tbsgTrajMeasureFrom_eq, tbsgTrajMeasureFrom_eq]
    simp_rw [hact]; rfl
  rw [hμ]; rfl

/-- The minimax value of `fixMaxTBSG G σ` equals `inf_π Val(G, s, σ, π)`. -/
theorem tbsgLimAvgValue_fixMax (G : TBSG S A) (σ : PurePosMaxPolicy G) (s : S) :
    tbsgLimAvgValue (fixMaxTBSG G σ) s =
      ⨅ π : MinPolicy G, tbsgValLimAvgFrom G s σ.toMaxPolicy π := by
  have _ : Nonempty A := ⟨(G.avail_nonempty G.init).choose⟩
  have _ : Nonempty (S × A) := ⟨(G.init, (G.avail_nonempty G.init).choose)⟩
  let toFix : MinPolicy G → MinPolicy (fixMaxTBSG G σ) := fun π ↦
    ⟨π.choose, fun h s' hs' a ha ↦ by
      rw [fixMaxTBSG_avail_min G σ s' hs']; exact π.support_subset h s' hs' ha⟩
  let fromFix : MinPolicy (fixMaxTBSG G σ) → MinPolicy G := fun π ↦
    ⟨π.choose, fun h s' hs' a ha ↦ by
      have := π.support_subset h s' hs' ha
      rwa [fixMaxTBSG_avail_min G σ s' hs'] at this⟩
  have hB : ∀ σ' : MaxPolicy (fixMaxTBSG G σ),
      ⨅ π' : MinPolicy (fixMaxTBSG G σ), tbsgValLimAvgFrom (fixMaxTBSG G σ) s σ' π' =
        ⨅ π : MinPolicy G, tbsgValLimAvgFrom G s σ.toMaxPolicy π := by
    intro σ'
    let B := rewardBound (Function.uncurry G.reward)
    have hbdd1 : BddBelow (Set.range fun π' : MinPolicy (fixMaxTBSG G σ) ↦
        tbsgValLimAvgFrom (fixMaxTBSG G σ) s σ' π') :=
      ⟨-B, Set.forall_mem_range.mpr fun π' ↦
        (abs_le.mp (abs_tbsgValLimAvgFrom_le (fixMaxTBSG G σ) s σ' π')).1⟩
    have hbdd2 : BddBelow (Set.range fun π : MinPolicy G ↦
        tbsgValLimAvgFrom G s σ.toMaxPolicy π) :=
      ⟨-B, Set.forall_mem_range.mpr fun π ↦
        (abs_le.mp (abs_tbsgValLimAvgFrom_le G s σ.toMaxPolicy π)).1⟩
    apply le_antisymm
    · refine le_ciInf fun π ↦ (ciInf_le hbdd1 (toFix π)).trans_eq ?_
      exact tbsgValLimAvgFrom_fixMax G σ s σ' π
    · refine le_ciInf fun π' ↦ (ciInf_le hbdd2 (fromFix π')).trans_eq ?_
      exact (tbsgValLimAvgFrom_fixMax G σ s σ' (fromFix π')).symm
  unfold tbsgLimAvgValue
  simp_rw [hB]
  exact ciSup_const

/-- The minimax value of `fixMinTBSG G π` equals `sup_σ Val(G, s, σ, π)`. -/
theorem tbsgLimAvgValue_fixMin (G : TBSG S A) (π : PurePosMinPolicy G) (s : S) :
    tbsgLimAvgValue (fixMinTBSG G π) s =
      ⨆ σ : MaxPolicy G, tbsgValLimAvgFrom G s σ π.toMinPolicy := by
  have _ : Nonempty A := ⟨(G.avail_nonempty G.init).choose⟩
  have _ : Nonempty (S × A) := ⟨(G.init, (G.avail_nonempty G.init).choose)⟩
  let toFix : MaxPolicy G → MaxPolicy (fixMinTBSG G π) := fun σ ↦
    ⟨σ.choose, fun h s' hs' a ha ↦ by
      rw [fixMinTBSG_avail_max G π s' hs']; exact σ.support_subset h s' hs' ha⟩
  let fromFix : MaxPolicy (fixMinTBSG G π) → MaxPolicy G := fun σ ↦
    ⟨σ.choose, fun h s' hs' a ha ↦ by
      have := σ.support_subset h s' hs' ha
      rwa [fixMinTBSG_avail_max G π s' hs'] at this⟩
  have hB : ∀ σ' : MaxPolicy (fixMinTBSG G π),
      ⨅ π' : MinPolicy (fixMinTBSG G π), tbsgValLimAvgFrom (fixMinTBSG G π) s σ' π' =
        tbsgValLimAvgFrom G s (fromFix σ') π.toMinPolicy := by
    intro σ'
    have hconst : ∀ π' : MinPolicy (fixMinTBSG G π),
        tbsgValLimAvgFrom (fixMinTBSG G π) s σ' π' =
          tbsgValLimAvgFrom G s (fromFix σ') π.toMinPolicy :=
      fun π' ↦ tbsgValLimAvgFrom_fixMin G π s (fromFix σ') π'
    simp_rw [hconst]
    exact ciInf_const
  unfold tbsgLimAvgValue
  simp_rw [hB]
  let B := rewardBound (Function.uncurry G.reward)
  have hbdd1 : BddAbove (Set.range fun σ' : MaxPolicy (fixMinTBSG G π) ↦
      tbsgValLimAvgFrom G s (fromFix σ') π.toMinPolicy) :=
    ⟨B, Set.forall_mem_range.mpr fun σ' ↦
      (abs_le.mp (abs_tbsgValLimAvgFrom_le G s (fromFix σ') π.toMinPolicy)).2⟩
  have hbdd2 : BddAbove (Set.range fun σ : MaxPolicy G ↦
      tbsgValLimAvgFrom G s σ π.toMinPolicy) :=
    ⟨B, Set.forall_mem_range.mpr fun σ ↦
      (abs_le.mp (abs_tbsgValLimAvgFrom_le G s σ π.toMinPolicy)).2⟩
  apply le_antisymm
  · exact ciSup_le fun σ' ↦ le_ciSup hbdd2 (fromFix σ')
  · exact ciSup_le fun σ ↦ le_ciSup hbdd1 (toFix σ)

/-- **Exact Multichain Bellman LP Characterization (`NP` side)**:
for any pure positional Max policy `σ` and threshold `v : ℝ`,
`(∀ π, v ≤ Val(G, σ, π))` holds if and only if there exist gain and bias vectors `g, h : S → ℝ`
with `v ≤ g G.init` satisfying the multichain Bellman lower inequalities along `σ` and all Min
actions. -/
theorem forall_min_tbsgValLimAvg_ge_iff_exists_bellman (G : TBSG S A)
    (σ : PurePosMaxPolicy G) (v : ℝ) :
    (∀ π : MinPolicy G, v ≤ tbsgValLimAvg G σ.toMaxPolicy π) ↔
      ∃ g h : S → ℝ,
        v ≤ g G.init ∧
        (∀ s (hs : G.isMax s = true),
          g s ≤ (∑ s' : S, pmfToReal (G.trans s (σ.act s hs)) s' * g s') ∧
          g s + h s ≤ G.reward s (σ.act s hs) +
            ∑ s' : S, pmfToReal (G.trans s (σ.act s hs)) s' * h s') ∧
        (∀ s b, G.isMax s = false → b ∈ G.avail s →
          g s ≤ (∑ s' : S, pmfToReal (G.trans s b) s' * g s') ∧
          g s + h s ≤ G.reward s b + ∑ s' : S, pmfToReal (G.trans s b) s' * h s') := by
  constructor
  · intro hge
    let Gσ := fixMaxTBSG G σ
    obtain ⟨γ₀, hγ₀0, hγ₀1, σ₁, π₁, hopt, _⟩ := exists_blackwell_gamma_tbsg Gσ
    obtain ⟨g, h, hg_lim, _, hσ₁, hmin₁, _⟩ :=
      exists_multichain_bellman_tbsg Gσ hγ₀0 hγ₀1 σ₁ π₁ fun γ h0 h1 hlo ↦ (hopt γ h0 h1 hlo).1
    obtain ⟨hlim_val, _, _⟩ :=
      tbsg_limAvg_saddle_of_blackwell Gσ hγ₀0 hγ₀1 σ₁ π₁ fun γ h0 h1 hlo ↦ (hopt γ h0 h1 hlo).1
    have hg_eq : g G.init = tbsgLimAvgValue Gσ G.init :=
      tendsto_nhds_unique (hg_lim G.init) (hlim_val G.init)
    have hv_le : v ≤ g G.init := by
      rw [hg_eq, tbsgLimAvgValue_fixMax]
      exact le_ciInf fun π ↦ by rw [← tbsgValLimAvg_eq_from]; exact hge π
    refine ⟨g, h, hv_le, ?_, ?_⟩
    · intro s hs
      have hact : σ₁.act s hs = σ.act s hs := by
        have hmem := σ₁.mem_avail s hs
        rwa [fixMaxTBSG_avail_max G σ s hs, Finset.mem_singleton] at hmem
      have h1 := hσ₁ s hs
      rw [hact] at h1
      exact ⟨h1.1.ge, h1.2.ge⟩
    · intro s b hs hb
      have hb' : b ∈ Gσ.avail s := by rwa [fixMaxTBSG_avail_min G σ s hs]
      exact hmin₁ s b hs hb'
  · rintro ⟨g, h, hv, hmax, hmin⟩ π
    rw [tbsgValLimAvg_eq_from]
    refine hv.trans (tbsgValLimAvgFrom_ge_of_bellman G G.init σ.toMaxPolicy π g h ?_ ?_)
    · intro hist s a ha
      cases hs : G.isMax s with
      | true =>
        rw [tbsgActionDist_of_isMax G _ π hist s hs, PurePosMaxPolicy.toMaxPolicy_choose,
          PMF.support_pure, Set.mem_singleton_iff] at ha
        subst ha
        exact (hmax s hs).1
      | false =>
        rw [tbsgActionDist_of_isMin G _ π hist s hs] at ha
        exact (hmin s a hs (π.support_subset hist s hs ha)).1
    · intro hist s a ha
      cases hs : G.isMax s with
      | true =>
        rw [tbsgActionDist_of_isMax G _ π hist s hs, PurePosMaxPolicy.toMaxPolicy_choose,
          PMF.support_pure, Set.mem_singleton_iff] at ha
        subst ha
        exact (hmax s hs).2
      | false =>
        rw [tbsgActionDist_of_isMin G _ π hist s hs] at ha
        exact (hmin s a hs (π.support_subset hist s hs ha)).2

/-- **Exact Multichain Bellman LP Characterization (`coNP` side, strict `< v` threshold)**:
for any pure positional Min policy `π` and threshold `v : ℝ`,
`(⨆ σ, Val(G, σ, π) < v)` holds if and only if there exist gain and bias vectors `g, h : S → ℝ`
with `g G.init < v` satisfying the multichain Bellman upper inequalities along all Max actions and
`π`. -/
theorem iSup_max_tbsgValLimAvg_lt_iff_exists_bellman (G : TBSG S A)
    (π : PurePosMinPolicy G) (v : ℝ) :
    (⨆ σ : MaxPolicy G, tbsgValLimAvg G σ π.toMinPolicy) < v ↔
      ∃ g h : S → ℝ,
        g G.init < v ∧
        (∀ s a, G.isMax s = true → a ∈ G.avail s →
          (∑ s' : S, pmfToReal (G.trans s a) s' * g s') ≤ g s ∧
          G.reward s a + ∑ s' : S, pmfToReal (G.trans s a) s' * h s' ≤ g s + h s) ∧
        (∀ s (hs : G.isMax s = false),
          (∑ s' : S, pmfToReal (G.trans s (π.act s hs)) s' * g s') ≤ g s ∧
          G.reward s (π.act s hs) +
            ∑ s' : S, pmfToReal (G.trans s (π.act s hs)) s' * h s' ≤ g s + h s) := by
  constructor
  · intro hlt
    let Gπ := fixMinTBSG G π
    obtain ⟨γ₀, hγ₀0, hγ₀1, σ₁, π₁, hopt, _⟩ := exists_blackwell_gamma_tbsg Gπ
    obtain ⟨g, h, hg_lim, hmax₁, _, _, hπ₁⟩ :=
      exists_multichain_bellman_tbsg Gπ hγ₀0 hγ₀1 σ₁ π₁ fun γ h0 h1 hlo ↦ (hopt γ h0 h1 hlo).1
    obtain ⟨hlim_val, _, _⟩ :=
      tbsg_limAvg_saddle_of_blackwell Gπ hγ₀0 hγ₀1 σ₁ π₁ fun γ h0 h1 hlo ↦ (hopt γ h0 h1 hlo).1
    have hg_eq : g G.init = tbsgLimAvgValue Gπ G.init :=
      tendsto_nhds_unique (hg_lim G.init) (hlim_val G.init)
    have hglt : g G.init < v := by
      rw [hg_eq, tbsgLimAvgValue_fixMin]
      simpa only [tbsgValLimAvg_eq_from] using hlt
    refine ⟨g, h, hglt, ?_, ?_⟩
    · intro s a hs ha
      have ha' : a ∈ Gπ.avail s := by rwa [fixMinTBSG_avail_max G π s hs]
      exact hmax₁ s a hs ha'
    · intro s hs
      have hact : π₁.act s hs = π.act s hs := by
        have hmem := π₁.mem_avail s hs
        rwa [fixMinTBSG_avail_min G π s hs, Finset.mem_singleton] at hmem
      have h1 := hπ₁ s hs
      rw [hact] at h1
      exact ⟨h1.1.le, h1.2.le⟩
  · rintro ⟨g, h, hglt, hmax, hmin⟩
    have hle : ∀ σ : MaxPolicy G, tbsgValLimAvg G σ π.toMinPolicy ≤ g G.init := fun σ ↦ by
      rw [tbsgValLimAvg_eq_from]
      refine tbsgValLimAvgFrom_le_of_bellman G G.init σ π.toMinPolicy g h ?_ ?_
      · intro hist s a ha
        cases hs : G.isMax s with
        | true =>
          rw [tbsgActionDist_of_isMax G σ _ hist s hs] at ha
          exact (hmax s a hs (σ.support_subset hist s hs ha)).1
        | false =>
          rw [tbsgActionDist_of_isMin G σ _ hist s hs, PurePosMinPolicy.toMinPolicy_choose,
            PMF.support_pure, Set.mem_singleton_iff] at ha
          subst ha
          exact (hmin s hs).1
      · intro hist s a ha
        cases hs : G.isMax s with
        | true =>
          rw [tbsgActionDist_of_isMax G σ _ hist s hs] at ha
          exact (hmax s a hs (σ.support_subset hist s hs ha)).2
        | false =>
          rw [tbsgActionDist_of_isMin G σ _ hist s hs, PurePosMinPolicy.toMinPolicy_choose,
            PMF.support_pure, Set.mem_singleton_iff] at ha
          subst ha
          exact (hmin s hs).2
    exact (ciSup_le hle).trans_lt hglt

/-- **Global TBSG Long-Run Average Threshold Equivalence (`≥ v`)**:
`v ≤ tbsgOptValLimAvg G` iff there exist pure positional `σ` and multichain Bellman `(g, h)`. -/
theorem tbsgOptValLimAvg_ge_iff_exists_bellman (G : TBSG S A) (v : ℝ) :
    v ≤ tbsgOptValLimAvg G ↔
      ∃ (σ : PurePosMaxPolicy G) (g h : S → ℝ),
        v ≤ g G.init ∧
        (∀ s (hs : G.isMax s = true),
          g s ≤ (∑ s' : S, pmfToReal (G.trans s (σ.act s hs)) s' * g s') ∧
          g s + h s ≤ G.reward s (σ.act s hs) +
            ∑ s' : S, pmfToReal (G.trans s (σ.act s hs)) s' * h s') ∧
        (∀ s b, G.isMax s = false → b ∈ G.avail s →
          g s ≤ (∑ s' : S, pmfToReal (G.trans s b) s' * g s') ∧
          g s + h s ≤ G.reward s b + ∑ s' : S, pmfToReal (G.trans s b) s' * h s') := by
  obtain ⟨σs, πs, hσs, hπs, _, _, _⟩ := tbsg_limAvg_pure_positional_determinacy G
  constructor
  · intro hv
    refine ⟨σs, (forall_min_tbsgValLimAvg_ge_iff_exists_bellman G σs v).mp fun π ↦ ?_⟩
    rw [tbsgValLimAvg_eq_from]
    exact hv.trans (by rw [← tbsgLimAvgValue_init]; exact hσs G.init π)
  · rintro ⟨σ, g, h, hv, hmax, hmin⟩
    have hall := (forall_min_tbsgValLimAvg_ge_iff_exists_bellman G σ v).mpr ⟨g, h, hv, hmax, hmin⟩
    have h1 := hall πs.toMinPolicy
    rw [tbsgValLimAvg_eq_from] at h1
    exact h1.trans (by rw [← tbsgLimAvgValue_init]; exact hπs G.init σ.toMaxPolicy)

/-- **Global TBSG Long-Run Average Threshold Equivalence (`< v`)**:
`tbsgOptValLimAvg G < v` iff there exist pure positional `π` and multichain Bellman `(g, h)`. -/
theorem tbsgOptValLimAvg_lt_iff_exists_bellman (G : TBSG S A) (v : ℝ) :
    tbsgOptValLimAvg G < v ↔
      ∃ (π : PurePosMinPolicy G) (g h : S → ℝ),
        g G.init < v ∧
        (∀ s a, G.isMax s = true → a ∈ G.avail s →
          (∑ s' : S, pmfToReal (G.trans s a) s' * g s') ≤ g s ∧
          G.reward s a + ∑ s' : S, pmfToReal (G.trans s a) s' * h s' ≤ g s + h s) ∧
        (∀ s (hs : G.isMax s = false),
          (∑ s' : S, pmfToReal (G.trans s (π.act s hs)) s' * g s') ≤ g s ∧
          G.reward s (π.act s hs) +
            ∑ s' : S, pmfToReal (G.trans s (π.act s hs)) s' * h s' ≤ g s + h s) := by
  obtain ⟨σs, πs, hσs, hπs, _, _, _⟩ := tbsg_limAvg_pure_positional_determinacy G
  constructor
  · intro hlt
    refine ⟨πs, (iSup_max_tbsgValLimAvg_lt_iff_exists_bellman G πs v).mp ?_⟩
    exact (ciSup_le fun σ ↦ by
      rw [tbsgValLimAvg_eq_from, ← tbsgLimAvgValue_init]; exact hπs G.init σ).trans_lt hlt
  · rintro ⟨π, g, h, hglt, hmax, hmin⟩
    have hsup := (iSup_max_tbsgValLimAvg_lt_iff_exists_bellman G π v).mpr ⟨g, h, hglt, hmax, hmin⟩
    have _ : Nonempty A := ⟨(G.avail_nonempty G.init).choose⟩
    have _ : Nonempty (S × A) := ⟨(G.init, (G.avail_nonempty G.init).choose)⟩
    let B := rewardBound (Function.uncurry G.reward)
    have hbdd : BddAbove (Set.range fun σ : MaxPolicy G ↦ tbsgValLimAvg G σ π.toMinPolicy) :=
      ⟨B, Set.forall_mem_range.mpr fun σ ↦ by
        rw [tbsgValLimAvg_eq_from]; exact (abs_le.mp (abs_tbsgValLimAvgFrom_le G G.init σ _)).2⟩
    have hle : tbsgOptValLimAvg G ≤ tbsgValLimAvg G σs.toMaxPolicy π.toMinPolicy := by
      rw [tbsgValLimAvg_eq_from, ← tbsgLimAvgValue_init]; exact hσs G.init π.toMinPolicy
    exact (hle.trans (le_ciSup hbdd σs.toMaxPolicy)).trans_lt hsup

end FixedPlayerAndBellmanLP

end Papers.arxiv_2312_13912
