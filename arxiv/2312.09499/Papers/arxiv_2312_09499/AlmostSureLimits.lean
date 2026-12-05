module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyu Li, Zhongquan Tan, "The limit
   theorems on extreme order statistics and partial sums of i.i.d. random variables",
   arXiv:2312.09499v1, https://arxiv.org/abs/2312.09499v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09499.AlmostSureAux
public import Papers.arxiv_2312_09499.Defs
public import Papers.arxiv_2312_09499.WeakCoupling

/-!
# Covariance Bounds and Almost-Sure Logarithmic Limit Machinery (Theorem 3.1)

Deterministic logarithmic Cesàro convergence, single- and multi-level indicator covariance
bounds via block order-statistic comparisons and partial-sum anti-concentration, harmonic
double-sum variance bounds, and almost-sure logarithmic limit assembly for Theorem 3.1
(`\label{eq2.3}` and `\label{eq2.4}`) of Li and Tan (`arXiv:2312.09499`).

## Main declarations

- `Papers.«arxiv-2312.09499».tendsto_log_harmonic_sum_of_tendsto`: deterministic logarithmic
  Cesàro convergence `(1 / log N) ∑_{n=1}^N (u n / n) → L` whenever `u n → L`.
- `Papers.«arxiv-2312.09499».abs_cov_indicator_kthMax_sum_le`,
  `Papers.«arxiv-2312.09499».abs_cov_indicator_multilevel_sum_le`: covariance bounds
  `|Cov(1_{A_m}, 1_{A_n})| ≤ R₁ + R₂ + R₃` for single-level and multi-level events.
- `Papers.«arxiv-2312.09499».tendsto_ae_log_avg_kthMax_sum_of_tendsto`,
  `Papers.«arxiv-2312.09499».tendsto_ae_log_avg_k_largest_sum_of_tendsto`: almost-sure
  logarithmic Cesàro convergence (`\label{eq2.3}` and `\label{eq2.4}` in Theorem 3.1).

## Source correspondence

- `main.tex` (`arXiv:2312.09499`, Section 3, lines 456–576):
  - Theorem 3.1 (`\label{eq2.3}`, `\label{eq2.4}`, lines 456–472) & covariance decomposition
    (`R₁ + R₂ + R₃`, lines 531–561) & variance/Cesàro assembly (lines 518–576).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2312_09499

/-! ### 1. Deterministic Harmonic and Logarithmic Cesàro Convergence -/

private lemma one_div_le_log_sub_pred {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpred_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
  have hexp : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (-((1 : ℝ) / (n : ℝ))) := by
    rw [hcast, sub_div, div_self hn_pos.ne']
    linarith [Real.add_one_le_exp (-((1 : ℝ) / (n : ℝ)))]
  have hlog := (Real.log_le_iff_le_exp (div_pos hpred_pos hn_pos)).mpr hexp
  rw [Real.log_div hpred_pos.ne' hn_pos.ne'] at hlog; linarith

private lemma log_succ_sub_le_one_div {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsucc_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hlog := Real.log_le_sub_one_of_pos (div_pos hsucc_pos hn_pos)
  rw [Real.log_div hsucc_pos.ne' hn_pos.ne', hcast, add_div, div_self hn_pos.ne'] at hlog
  rw [hcast]; linarith

private lemma sum_Icc_one_div_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · simp
    · have hunion : Finset.Icc 1 N ∪ {N + 1} = Finset.Icc 1 (N + 1) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [← hunion, Finset.sum_union (by simp), Finset.sum_singleton]
      have hstep := one_div_le_log_sub_pred (by omega : 2 ≤ N + 1)
      have hpred : (N + 1 - 1 : ℕ) = N := by omega
      rw [hpred] at hstep; linarith [ih hN0]

private lemma log_succ_le_sum_Icc_one_div {N : ℕ} (hN : 1 ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
      have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num; linarith
    · have hunion : Finset.Icc 1 N ∪ {N + 1} = Finset.Icc 1 (N + 1) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [← hunion, Finset.sum_union (by simp), Finset.sum_singleton]
      have hstep := log_succ_sub_le_one_div (by omega : 1 ≤ N + 1)
      linarith [ih hN0]

private lemma tendsto_sum_Icc_one_div_div_log :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hinv)
    ((eventually_ge_atTop 2).mono fun N hN ↦ ?_)
    ((eventually_ge_atTop 2).mono fun N hN ↦ ?_)
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    rw [one_le_div hlog_pos]
    exact (Real.log_le_log hN_pos (by exact_mod_cast Nat.le_succ N)).trans
      (log_succ_le_sum_Icc_one_div (by omega))
  · have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    rw [div_le_iff₀ hlog_pos]
    calc ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)
        ≤ 1 + Real.log (N : ℝ) := sum_Icc_one_div_le_one_add_log (by omega)
      _ = (1 + (Real.log (N : ℝ))⁻¹) * Real.log (N : ℝ) := by field_simp [hlog_pos.ne']; ring

/-- Deterministic logarithmic Cesàro convergence: if `u : ℕ → ℝ` converges to `L`, then
`(1 / Real.log (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * u n` converges to `L` as
`N → ∞`. -/
theorem tendsto_log_harmonic_sum_of_tendsto {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (1 / Real.log (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * u n)
      atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hu) (ε / 4) (by linarith)
  let M₁ : ℕ := max N₁ 1
  let C₁ : ℝ := ∑ n ∈ Finset.Icc 1 M₁, (1 / (n : ℝ)) * |u n - L|
  let H : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hv_lim : Tendsto (fun N : ℕ ↦
      C₁ / Real.log (N : ℝ) + (ε / 4) * (H N / Real.log (N : ℝ)) +
        |L| * |H N / Real.log (N : ℝ) - 1|)
      atTop (𝓝 (0 + (ε / 4) * 1 + |L| * |1 - 1|)) :=
    ((tendsto_const_nhds.div_atTop hlog_top).add
      (tendsto_sum_Icc_one_div_div_log.const_mul (ε / 4))).add
      (((tendsto_sum_Icc_one_div_div_log.sub_const 1).abs).const_mul |L|)
  have hv_lim' : Tendsto (fun N : ℕ ↦
      C₁ / Real.log (N : ℝ) + (ε / 4) * (H N / Real.log (N : ℝ)) +
        |L| * |H N / Real.log (N : ℝ) - 1|) atTop (𝓝 (ε / 4)) := by
    simpa using hv_lim
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((hv_lim'.eventually_lt_const (by linarith : ε / 4 < ε)).and (eventually_ge_atTop (max M₁ 2)))
  refine ⟨K, fun N hN ↦ ?_⟩
  obtain ⟨hv_lt, hN_ge⟩ := hK N hN
  have hM₁_le : M₁ ≤ N := le_trans (le_max_left M₁ 2) hN_ge
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (le_trans (le_max_right M₁ 2) hN_ge : 2 ≤ N))
  have hdecomp : (1 / Real.log (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * u n - L =
      (1 / Real.log (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * (u n - L) +
        L * (H N / Real.log (N : ℝ) - 1) := by
    have hsum_sub : ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * u n =
        (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * (u n - L)) + L * H N := by
      dsimp only [H]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsum_sub]; field_simp [hlog_pos.ne']; ring
  have hsplit : ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * (u n - L) =
      (∑ n ∈ Finset.Icc 1 M₁, (1 / (n : ℝ)) * (u n - L)) +
        ∑ n ∈ Finset.Ioc M₁ N, (1 / (n : ℝ)) * (u n - L) := by
    have hunion : Finset.Icc 1 M₁ ∪ Finset.Ioc M₁ N = Finset.Icc 1 N := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← hunion, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      not_lt.mpr (Finset.mem_Icc.mp hx1).2 (Finset.mem_Ioc.mp hx2).1)]
  have hhead : |∑ n ∈ Finset.Icc 1 M₁, (1 / (n : ℝ)) * (u n - L)| ≤ C₁ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity)])
  have htail : |∑ n ∈ Finset.Ioc M₁ N, (1 / (n : ℝ)) * (u n - L)| ≤ (ε / 4) * H N := by
    calc |∑ n ∈ Finset.Ioc M₁ N, (1 / (n : ℝ)) * (u n - L)|
        ≤ ∑ n ∈ Finset.Ioc M₁ N, (1 / (n : ℝ)) * (ε / 4) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            have hu_lt := hN₁ n (le_trans (le_max_left N₁ 1) (le_of_lt (Finset.mem_Ioc.mp hn).1))
            rw [Real.dist_eq] at hu_lt
            exact mul_le_mul_of_nonneg_left hu_lt.le (by positivity))
      _ = (ε / 4) * ∑ n ∈ Finset.Ioc M₁ N, (1 : ℝ) / (n : ℝ) := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ (ε / 4) * H N := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ by
            have hx' := Finset.mem_Ioc.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, hx'.2⟩)
          fun _ _ _ ↦ by positivity) (by positivity)
  have h1 : |(1 / Real.log (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * (u n - L)| ≤
      C₁ / Real.log (N : ℝ) + (ε / 4) * (H N / Real.log (N : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hlog_pos.le), hsplit]
    exact ((mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hhead htail))
      (one_div_nonneg.mpr hlog_pos.le))).trans_eq (by ring)
  rw [Real.dist_eq, hdecomp]
  exact ((abs_add_le _ _).trans (add_le_add h1 (by rw [abs_mul]))).trans_lt hv_lt

/-! ### 2. Covariance Bounds for Joint Order-Statistic and Partial-Sum Indicators -/

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s'))
      (integrable_finset_sum_real μ s' f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def topKSet {n : ℕ} (k : ℕ) (y : Fin n → ℝ ×ₗ ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun r : Fin n ↦ (Finset.univ.filter (fun s : Fin n ↦ y r < y s)).card < k)

private lemma mem_topKSet_comp_perm {n : ℕ} (k : ℕ) (y : Fin n → ℝ ×ₗ ℝ)
    (σ : Equiv.Perm (Fin n)) (idx : Fin n) :
    idx ∈ topKSet k (y ∘ σ) ↔ σ idx ∈ topKSet k y := by
  simp only [topKSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  rw [Finset.card_equiv σ (t := Finset.univ.filter (fun s : Fin n ↦ y (σ idx) < y s)) (fun _ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and])]

private lemma card_filter_ge_fin (n a : ℕ) (han : a ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.1)).card = n - a := by
  let g : Fin (n - a) → Fin n := fun d ↦ ⟨a + d.1, by omega⟩
  have hginj : Function.Injective g := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
  have himg : Finset.univ.image g = Finset.univ.filter (fun j : Fin n ↦ a ≤ j.1) := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨by rintro ⟨d, rfl⟩; dsimp [g]; omega,
      fun hj ↦ ⟨⟨j.1 - a, by omega⟩, Fin.ext (by dsimp [g]; omega)⟩⟩
  rw [← himg, Finset.card_image_of_injective _ hginj, Finset.card_fin]

private lemma card_topKSet_of_injective {n k : ℕ} (hkn : k ≤ n) {y : Fin n → ℝ ×ₗ ℝ}
    (hy : Function.Injective y) : (topKSet k y).card = k := by
  let τ : Equiv.Perm (Fin n) := Tuple.sort y
  have hstrict : StrictMono (y ∘ τ) :=
    (Tuple.monotone_sort y).strictMono_of_injective (hy.comp τ.injective)
  have hcard_sort : (topKSet k y).card =
      (Finset.univ.filter (fun j : Fin n ↦ n - k ≤ j.1)).card := by
    refine (Finset.card_equiv τ (t := topKSet k y) fun j ↦ ?_).symm
    simp only [topKSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hgt : (Finset.univ.filter (fun s : Fin n ↦ y (τ j) < y s)).card =
        (Finset.univ.filter (fun l : Fin n ↦ j < l)).card :=
      (Finset.card_equiv τ (t := Finset.univ.filter (fun s : Fin n ↦ y (τ j) < y s)) fun l ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hstrict.lt_iff_lt (a := j) (b := l)).symm).symm
    have hgt_eq : (Finset.univ.filter (fun l : Fin n ↦ j < l)).card =
        (Finset.univ.filter (fun l : Fin n ↦ j.1 + 1 ≤ l.1)).card := by
      congr 1
    rw [hgt, hgt_eq, card_filter_ge_fin n (j.1 + 1) (by omega)]
    have hj_lt : j.1 < n := j.2; omega
  rw [hcard_sort, card_filter_ge_fin n (n - k) (by omega)]; omega

private def uniformIoc : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

private instance instIsProbabilityMeasureUniformIoc : IsProbabilityMeasure uniformIoc :=
  ⟨by rw [uniformIoc, Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩

private def tieBreakerProdMeasure (n : ℕ) (μ : Measure ℝ) :
    Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (Measure.pi (fun _ : Fin n ↦ μ)).prod (Measure.pi (fun _ : Fin n ↦ uniformIoc))

private instance instIsProbabilityMeasureTieBreakerProdMeasure (n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (tieBreakerProdMeasure n μ) := by
  dsimp only [tieBreakerProdMeasure]; infer_instance

private lemma uniformIoc_pi_injective_ae (n : ℕ) :
    ∀ᵐ u ∂(Measure.pi (fun _ : Fin n ↦ uniformIoc)), Function.Injective u := by
  have hU_null : NullSingletonClass uniformIoc := ⟨fun _ ↦ by simp [uniformIoc]⟩
  let P_U : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ uniformIoc)
  have hpair : ∀ i j : Fin n, i ≠ j → ∀ᵐ u ∂P_U, u i ≠ u j := fun i j hij ↦ by
    have hmap_ij : P_U.map (fun u : Fin n → ℝ ↦ (u i, u j)) = uniformIoc.prod uniformIoc := by
      rw [((iIndepFun_pi (fun _ ↦ aemeasurable_id)).indepFun hij).map_prod_eq_prod_map_map
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,
        (measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ j).map_eq]
    have hpre : P_U {u : Fin n → ℝ | u i = u j} = 0 := by
      change P_U ((fun u : Fin n → ℝ ↦ (u i, u j)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0
      rw [← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
        (measurableSet_eq_fun measurable_fst measurable_snd), hmap_ij,
        Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      simp
    exact ae_iff.mpr (by simpa [ne_eq, not_not] using hpre)
  have hall : ∀ᵐ u ∂P_U, ∀ i j : Fin n, i ≠ j → u i ≠ u j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h ↦ absurd hij h
      · exact (hpair i j hij).mono fun _ h _ ↦ h
  filter_upwards [hall] with u hu i j heq
  by_contra hne; exact hu i j hne heq

private def topKEvent {n : ℕ} (k : ℕ) (idx : Fin n) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | idx ∈ topKSet k (fun r : Fin n ↦ toLex (p.1 r, p.2 r))}

private lemma measurableSet_topKEvent {n : ℕ} (k : ℕ) (idx : Fin n) :
    MeasurableSet (topKEvent k idx) := by
  have heq : topKEvent k idx =
      {p : (Fin n → ℝ) × (Fin n → ℝ) |
        (∑ s : Fin n, if p.1 idx < p.1 s ∨ (p.1 idx = p.1 s ∧ p.2 idx < p.2 s)
          then (1 : ℕ) else 0) < k} := by
    ext p; simp only [topKEvent, topKSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Prod.Lex.lt_iff, ofLex_toLex, Finset.sum_boole, Nat.cast_id]
  rw [heq]
  refine measurableSet_lt (Finset.measurable_fun_sum Finset.univ fun s _ ↦ ?_) measurable_const
  exact measurable_const.ite
    ((measurableSet_lt ((measurable_pi_apply idx).comp measurable_fst)
        ((measurable_pi_apply s).comp measurable_fst)).union
      ((measurableSet_eq_fun ((measurable_pi_apply idx).comp measurable_fst)
          ((measurable_pi_apply s).comp measurable_fst)).inter
        (measurableSet_lt ((measurable_pi_apply idx).comp measurable_snd)
          ((measurable_pi_apply s).comp measurable_snd))))
    measurable_const

private lemma topKEvent_prob_eq_div {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (idx : Fin n) :
    (tieBreakerProdMeasure n μ).real (topKEvent k idx) = (k : ℝ) / (n : ℝ) := by
  have htopEv_meas : ∀ r : Fin n, MeasurableSet (topKEvent k r) := measurableSet_topKEvent k
  have hinj_ae : ∀ᵐ p ∂(tieBreakerProdMeasure n μ), Function.Injective p.2 :=
    (measurePreserving_snd (μ := Measure.pi (fun _ : Fin n ↦ μ))
      (ν := Measure.pi (fun _ : Fin n ↦ uniformIoc))).quasiMeasurePreserving.ae
      (uniformIoc_pi_injective_ae n)
  have hperm_inv : ∀ (σ : Equiv.Perm (Fin n)) (r : Fin n),
      (tieBreakerProdMeasure n μ).real (topKEvent k (σ r)) =
        (tieBreakerProdMeasure n μ).real (topKEvent k r) := by
    intro σ r
    let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
    have hmp : MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (e p.1, e p.2))
        (tieBreakerProdMeasure n μ) (tieBreakerProdMeasure n μ) :=
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ).prod
        (measurePreserving_piCongrLeft (fun _ : Fin n ↦ uniformIoc) σ)
    have he_comp : ∀ z : Fin n → ℝ, e z = z ∘ σ.symm := fun z ↦ by
      ext s; simpa [e, MeasurableEquiv.coe_piCongrLeft] using
        Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ ℝ) σ z (σ.symm s)
    have hpre : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (e p.1, e p.2)) ⁻¹'
        topKEvent k (σ r) = topKEvent k r := by
      ext p; simp only [Set.mem_preimage, topKEvent, Set.mem_ofPred_eq, he_comp]
      change σ r ∈ topKSet k ((fun s : Fin n ↦ toLex (p.1 s, p.2 s)) ∘ σ.symm) ↔
        r ∈ topKSet k (fun s : Fin n ↦ toLex (p.1 s, p.2 s))
      rw [mem_topKSet_comp_perm, Equiv.symm_apply_apply]
    rw [← hpre, hmp.measureReal_preimage (htopEv_meas (σ r)).nullMeasurableSet]
  have hsum : ∑ r : Fin n, (tieBreakerProdMeasure n μ).real (topKEvent k r) = (k : ℝ) := by
    rw [Finset.sum_congr rfl fun r _ ↦ (integral_indicator_one (htopEv_meas r)).symm]
    change ∑ r : Fin n,
      ∫ p, (topKEvent k r).indicator (fun _ ↦ (1 : ℝ)) p ∂tieBreakerProdMeasure n μ = (k : ℝ)
    rw [← integral_finset_sum_real (tieBreakerProdMeasure n μ) Finset.univ _ fun r _ ↦
      (integrable_const (1 : ℝ)).indicator (htopEv_meas r)]
    have hae : (fun p ↦ ∑ r : Fin n, (topKEvent k r).indicator (fun _ ↦ (1 : ℝ)) p)
        =ᵐ[tieBreakerProdMeasure n μ] fun _ ↦ (k : ℝ) := by
      filter_upwards [hinj_ae] with p hp
      have hlex_inj : Function.Injective (fun r : Fin n ↦ toLex (p.1 r, p.2 r)) :=
        fun _ _ h ↦ hp (Prod.ext_iff.mp (toLex.injective h)).2
      have hsum_card : ∑ r : Fin n, (topKEvent k r).indicator (fun _ ↦ (1 : ℝ)) p =
          ((topKSet k (fun r : Fin n ↦ toLex (p.1 r, p.2 r))).card : ℝ) := by
        simp only [topKEvent, Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole,
          Finset.filter_univ_mem]
      rw [hsum_card, card_topKSet_of_injective hkn hlex_inj]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hconst : ∑ r : Fin n, (tieBreakerProdMeasure n μ).real (topKEvent k r) =
      (n : ℝ) * (tieBreakerProdMeasure n μ).real (topKEvent k idx) := by
    have hall : ∀ r : Fin n, (tieBreakerProdMeasure n μ).real (topKEvent k r) =
        (tieBreakerProdMeasure n μ).real (topKEvent k idx) := fun r ↦ by
      simpa using hperm_inv (Equiv.swap idx r) idx
    simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [hconst] at hsum; exact (eq_div_iff hn_pos.ne').mpr (by linarith)

/-- Block-maximum comparison bound valid for all `1 ≤ m`, `1 ≤ j`, and `m + j ≤ n` (without
requiring `j ≤ m`): `P(M_{m,n}^{(j)} < M_m^{(1)}) ≤ j * m / n`. -/
private lemma kthMaxRange_lt_kthMax_one_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {m n j : ℕ}
    (hm1 : 1 ≤ m) (hj1 : 1 ≤ j) (hmjn : m + j ≤ n) :
    P.real {ω | kthMaxRange X m n j ω < kthMax X m 1 ω} ≤ (j : ℝ) * (m : ℝ) / (n : ℝ) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hμ_prob : IsProbabilityMeasure μ := ((h.hasLaw 0).isProbabilityMeasure_iff).mp ‹_›
  have hX_map : P.map (fun ω (r : Fin n) ↦ X r.1 ω) = Measure.pi (fun _ : Fin n ↦ μ) := by
    have hind_fin : iIndepFun (fun (r : Fin n) ω ↦ X r.1 ω) P :=
      h.indep.precomp (g := fun r : Fin n ↦ r.1) (fun _ _ h ↦ Fin.ext h)
    rw [hind_fin.map_fun_eq_pi_map (fun r : Fin n ↦ (h.measurable r.1).aemeasurable)]
    congr 1; funext r; exact (h.hasLaw r.1).map_eq
  let E_pi : Set (Fin n → ℝ) := {x : Fin n → ℝ |
    kthMaxRange (fun i _ ↦ if hi : i < n then x ⟨i, hi⟩ else 0) m n j () <
      kthMax (fun i _ ↦ if hi : i < n then x ⟨i, hi⟩ else 0) m 1 ()}
  have hE_pi_meas : MeasurableSet E_pi := by
    dsimp only [E_pi]
    have hm1' : Measurable (fun x : Fin n → ℝ ↦
        kthMaxRange (fun i _ ↦ if hi : i < n then x ⟨i, hi⟩ else 0) m n j ()) := by
      simp only [kthMaxRange_def, hj1, show j ≤ n - m by omega, and_self, ↓reduceDIte]
      refine (TauCeti.measurable_orderStatistic _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
      have hi : m + i.1 < n := by omega
      simp only [hi, ↓reduceDIte]; exact measurable_pi_apply _
    have hm2' : Measurable (fun x : Fin n → ℝ ↦
        kthMax (fun i _ ↦ if hi : i < n then x ⟨i, hi⟩ else 0) m 1 ()) := by
      simp only [kthMax_def, le_rfl, hm1, and_self, ↓reduceDIte]
      refine (TauCeti.measurable_orderStatistic _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
      have hi : i.1 < n := by omega
      simp only [hi, ↓reduceDIte]; exact measurable_pi_apply _
    exact measurableSet_lt hm1' hm2'
  have hQ_pull : P.real {ω | kthMaxRange X m n j ω < kthMax X m 1 ω} =
      (tieBreakerProdMeasure n μ).real (Prod.fst ⁻¹' E_pi) := by
    have hmp_X : MeasurePreserving (fun ω (r : Fin n) ↦ X r.1 ω) P
        (Measure.pi (fun _ : Fin n ↦ μ)) :=
      ⟨measurable_pi_iff.mpr fun r ↦ h.measurable r.1, hX_map⟩
    have hpre1 : (fun ω (r : Fin n) ↦ X r.1 ω) ⁻¹' E_pi =
        {ω | kthMaxRange X m n j ω < kthMax X m 1 ω} := by
      ext ω; simp only [Set.mem_preimage, E_pi, Set.mem_ofPred_eq,
        kthMaxRange_def, kthMax_def, le_rfl, hm1, hj1, show j ≤ n - m by omega, and_self,
        ↓reduceDIte]
      have heq1 : (fun i : Fin (n - m) ↦
          if hi : m + i.1 < n then X (⟨m + i.1, hi⟩ : Fin n).1 ω else 0) =
          fun i : Fin (n - m) ↦ X (m + i.1) ω := by
        ext i; dsimp only; rw [dite_eq_left (by omega)]
      have heq2 : (fun i : Fin m ↦ if hi : i.1 < n then X (⟨i.1, hi⟩ : Fin n).1 ω else 0) =
          fun i : Fin m ↦ X i.1 ω := by
        ext i; dsimp only; rw [dite_eq_left (by omega)]
      rw [heq1, heq2]
    dsimp only [tieBreakerProdMeasure]
    rw [← hpre1, hmp_X.measureReal_preimage hE_pi_meas.nullMeasurableSet,
      (measurePreserving_fst (μ := Measure.pi (fun _ : Fin n ↦ μ))
        (ν := Measure.pi (fun _ : Fin n ↦ uniformIoc))).measureReal_preimage
        hE_pi_meas.nullMeasurableSet]
  rw [hQ_pull]
  have hsub : Prod.fst ⁻¹' E_pi ⊆ ⋃ i : Fin m, topKEvent j ⟨i.1, by omega⟩ := by
    intro p hp
    rw [Set.mem_preimage] at hp; dsimp only [E_pi, Set.mem_ofPred_eq] at hp
    let Y : ℕ → Unit → ℝ := fun i _ ↦ if hi : i < n then p.1 ⟨i, hi⟩ else 0
    let y : Fin n → ℝ ×ₗ ℝ := fun r ↦ toLex (Y r.1 (), p.2 r)
    have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    obtain ⟨imax, _, himax⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Fin m)) (fun i : Fin m ↦ y ⟨i.1, by omega⟩) hm_ne
    have himax_ge : ∀ i : Fin m, Y i.1 () ≤ Y imax.1 () := fun i ↦ by
      rcases Prod.Lex.le_iff.mp (himax i (Finset.mem_univ i)) with hlt1 | ⟨heq1, _⟩
      · exact hlt1.le
      · exact heq1.le
    have hmax1_le : kthMax Y m 1 () ≤ Y imax.1 () := by
      rw [kthMax_le_iff_card_gt_le Y le_rfl hm1 (Y imax.1 ()) ()]
      have hemp : Finset.univ.filter (fun i : Fin m ↦ Y imax.1 () < Y i.1 ()) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]; exact himax_ge i
      rw [hemp, Finset.card_empty]
    have himax_gt : kthMaxRange Y m n j () < Y imax.1 () := lt_of_lt_of_le hp hmax1_le
    let G_set := Finset.univ.filter (fun r : Fin n ↦ y ⟨imax.1, by omega⟩ < y r)
    have hrm_of : ∀ r ∈ G_set, m ≤ r.1 := fun r hr ↦ by
      by_contra hlt_m
      exact not_lt.mpr (himax ⟨r.1, not_le.mp hlt_m⟩ (Finset.mem_univ _))
        (Finset.mem_filter.mp hr).2
    have hG_card : G_set.card ≤ j - 1 := by
      have hsub_card : G_set.card ≤ (Finset.univ.filter
          (fun s : Fin (n - m) ↦ kthMaxRange Y m n j () < Y (m + s.1) ())).card := by
        refine Finset.card_le_card_of_injOn (fun r ↦ (⟨r.1 - m, by omega⟩ : Fin (n - m)))
          (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
        · have hyr : y ⟨imax.1, by omega⟩ < y r := (Finset.mem_filter.mp hr).2
          have hrm := hrm_of r hr
          have hYr : kthMaxRange Y m n j () < Y r.1 () := by
            rcases Prod.Lex.lt_iff.mp hyr with hlt1 | ⟨heq1, _⟩
            · exact lt_trans himax_gt hlt1
            · have heq1' : Y imax.1 () = Y r.1 () := heq1; rwa [← heq1']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp; rwa [show m + (r.1 - m) = r.1 by omega]⟩
        · have hrm₁ := hrm_of r₁ hr₁; have hrm₂ := hrm_of r₂ hr₂
          have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)
      exact hsub_card.trans ((kthMaxRange_le_iff_card_gt_le Y hj1 (by omega : j ≤ n - m)
        (kthMaxRange Y m n j ()) ()).mp le_rfl)
    refine Set.mem_iUnion.mpr ⟨imax, ?_⟩
    have hY_eq : (fun r : Fin n ↦ toLex (p.1 r, p.2 r)) = y := by ext r; simp [y, Y]
    rw [topKEvent, Set.mem_ofPred_eq, hY_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change G_set.card < j; omega⟩
  refine ((measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)).trans_eq ?_
  calc ∑ i : Fin m, (tieBreakerProdMeasure n μ).real (topKEvent j ⟨i.1, by omega⟩)
      = ∑ _ : Fin m, (j : ℝ) / (n : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦
          topKEvent_prob_eq_div (by omega : 0 < n) (by omega : j ≤ n) μ _
    _ = (j : ℝ) * (m : ℝ) / (n : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma kthMaxRange_le_kthMax {Ω : Type*} (X : ℕ → Ω → ℝ) {m n j : ℕ}
    (hj1 : 1 ≤ j) (hmjn : m + j ≤ n) (ω : Ω) :
    kthMaxRange X m n j ω ≤ kthMax X n j ω := by
  rw [kthMaxRange_le_iff_card_gt_le X hj1 (by omega : j ≤ n - m) _ ω]
  have hle_cnt : (Finset.univ.filter (fun i : Fin (n - m) ↦ kthMax X n j ω < X (m + i.1) ω)).card ≤
      (Finset.univ.filter (fun i : Fin n ↦ kthMax X n j ω < X i.1 ω)).card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin (n - m) ↦ (⟨m + i.1, by omega⟩ : Fin n))
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  exact hle_cnt.trans ((kthMax_le_iff_card_gt_le X hj1 (by omega : j ≤ n) _ ω).mp le_rfl)

private lemma card_filter_range_eq_fin (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range m).filter P).card = (Finset.univ.filter (fun i : Fin m ↦ P i.1)).card := by
  refine Finset.card_bij (fun i hi ↦ (⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩ :
      Fin m)) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro _ _ _ _ h; exact congrArg Fin.val h
  · intro s hs; exact ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr s.2,
      (Finset.mem_filter.mp hs).2⟩, Fin.ext rfl⟩

private lemma kthMaxRange_lt_kthMax_one_of_le_of_not_le {Ω : Type*} (X : ℕ → Ω → ℝ)
    {m n j : ℕ} (hm1 : 1 ≤ m) (hj1 : 1 ≤ j) (hmjn : m + j ≤ n) {u : ℝ} {ω : Ω}
    (h1 : kthMaxRange X m n j ω ≤ u) (h2 : ¬ kthMax X n j ω ≤ u) :
    kthMaxRange X m n j ω < kthMax X m 1 ω := by
  have hcnt_ico : ((Finset.Ico m n).filter (fun i : ℕ ↦ u < X i ω)).card ≤ j - 1 := by
    have hbij : ((Finset.Ico m n).filter (fun i : ℕ ↦ u < X i ω)).card =
        (Finset.univ.filter (fun i : Fin (n - m) ↦ u < X (m + i.1) ω)).card := by
      refine Finset.card_bij (fun i hi ↦
        (⟨i - m, by have := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1; omega⟩ : Fin (n - m)))
        ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [show m + (i - m) = i by omega]; exact hi.2
      · intro i₁ hi₁ i₂ hi₂ h
        have hi₁' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi₁).1).1
        have hi₂' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi₂).1).1
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact ⟨m + s.1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hs⟩,
          Fin.ext (by dsimp only; omega)⟩
    rw [hbij]
    exact (kthMaxRange_le_iff_card_gt_le X hj1 (by omega : j ≤ n - m) u ω).mp h1
  have hcnt_n : j ≤ ((Finset.range n).filter (fun i : ℕ ↦ u < X i ω)).card := by
    rw [card_filter_range_eq_fin]; by_contra hlt
    exact h2 ((kthMax_le_iff_card_gt_le X hj1 (by omega : j ≤ n) u ω).mpr (by omega))
  have hcnt_split : ((Finset.range n).filter (fun i : ℕ ↦ u < X i ω)).card =
      ((Finset.range m).filter (fun i : ℕ ↦ u < X i ω)).card +
        ((Finset.Ico m n).filter (fun i : ℕ ↦ u < X i ω)).card := by
    have hunion : Finset.range m ∪ Finset.Ico m n = Finset.range n := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [← hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hcnt_m : 1 ≤ ((Finset.range m).filter (fun i : ℕ ↦ u < X i ω)).card := by omega
  have hu_lt_max1 : u < kthMax X m 1 ω := by
    by_contra hle
    have hcard0 := (kthMax_le_iff_card_gt_le X le_rfl hm1 u ω).mp (not_lt.mp hle)
    rw [card_filter_range_eq_fin] at hcnt_m; omega
  exact lt_of_le_of_lt h1 hu_lt_max1

private lemma integral_partialSum_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) (m : ℕ) :
    ∫ ω, partialSum X m ω ^ 2 ∂P = (m : ℝ) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hprod_int : ∀ i j : ℕ, Integrable (fun ω ↦ X i ω * X j ω) P := fun i j ↦
    ((h.memLp_two_of_nat i).integrable_mul (h.memLp_two_of_nat j))
  have hexp : ∀ ω : Ω, partialSum X m ω ^ 2 =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, X i ω * X j ω := fun ω ↦ by
    rw [partialSum_def, sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finset_sum_real P (Finset.range m) _ fun i _ ↦
    integrable_finset_sum_real P (Finset.range m) _ fun j _ ↦ hprod_int i j]
  have hinner : ∀ i ∈ Finset.range m,
      ∫ ω, ∑ j ∈ Finset.range m, X i ω * X j ω ∂P = (1 : ℝ) := fun i hi ↦ by
    rw [integral_finset_sum_real P (Finset.range m) _ fun j _ ↦ hprod_int i j,
      Finset.sum_eq_single i]
    · simpa [sq] using h.integral_sq_eq_one_of_nat i
    · intro j _ hji
      rw [(h.indep.indepFun hji.symm).integral_fun_mul_eq_mul_integral
        (h.measurable i).aestronglyMeasurable (h.measurable j).aestronglyMeasurable,
        h.integral_eq_zero_of_nat i, zero_mul]
    · intro hni; exact absurd hi hni
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma two_rpow_le_two {p : ℝ} (hp : p ≤ 1) : (2 : ℝ) ^ p ≤ 2 :=
  (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp).trans_eq (Real.rpow_one 2)

private lemma prob_abs_partialSumRange_sub_le_abs_partialSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) :
    ∃ C_r2 : ℝ, 0 < C_r2 ∧ ∀ (k m n : ℕ) (y : ℝ), 1 ≤ k → 1 ≤ m → m + k ≤ n →
      P.real {ω | |partialSumRange X m n ω - y * Real.sqrt (n : ℝ)| ≤ |partialSum X m ω|} ≤
        C_r2 * (((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) + (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨C₀, hC₀_pos, hanti⟩ := prob_abs_partialSumRange_sub_le h
  refine ⟨2 * (1 + C₀), by positivity, fun k m n y hk hm hmkn ↦ ?_⟩
  let r : ℕ := n - m
  have hr : 1 ≤ r := by omega
  have hmr : m + r = n := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hhalf : 2 * m ≤ n
  · let δ : ℝ := ((m : ℝ) / (r : ℝ)) ^ (1 / 3 : ℝ)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hm_pos hr_pos) _
    have hsub_union :
        {ω | |partialSumRange X m n ω - y * Real.sqrt (n : ℝ)| ≤ |partialSum X m ω|} ⊆
          {ω | δ * Real.sqrt (r : ℝ) < |partialSum X m ω|} ∪
            {ω | |partialSumRange X m (m + r) ω - y * Real.sqrt (n : ℝ)| ≤
              δ * Real.sqrt (r : ℝ)} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases hgt : δ * Real.sqrt (r : ℝ) < |partialSum X m ω|
      · exact Or.inl hgt
      · refine Or.inr ?_; rw [hmr]; exact hω.trans (not_lt.mp hgt)
    have hcheb : P.real {ω | δ * Real.sqrt (r : ℝ) < |partialSum X m ω|} ≤
        ((m : ℝ) / (r : ℝ)) ^ (1 / 3 : ℝ) := by
      let ε : ℝ := (δ * Real.sqrt (r : ℝ)) ^ 2
      have hε_pos : 0 < ε := by positivity
      have hsub_sq : {ω | δ * Real.sqrt (r : ℝ) < |partialSum X m ω|} ⊆
          {ω | ε ≤ partialSum X m ω ^ 2} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hω.le 2
      have hint_sq : Integrable (fun ω ↦ partialSum X m ω ^ 2) P := by
        have hexp : (fun ω ↦ partialSum X m ω ^ 2) =
            fun ω ↦ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, X i ω * X j ω := by
          ext ω; rw [partialSum_def, sq, Finset.sum_mul_sum]
        rw [hexp]
        exact integrable_finset_sum_real P (Finset.range m) _ fun i _ ↦
          integrable_finset_sum_real P (Finset.range m) _ fun j _ ↦
            (h.memLp_two_of_nat i).integrable_mul (h.memLp_two_of_nat j)
      have hmarkov : ε * P.real {ω | δ * Real.sqrt (r : ℝ) < |partialSum X m ω|} ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub_sq) hε_pos.le).trans
          ((mul_meas_ge_le_integral_of_nonneg
            (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq ε).trans_eq
            (integral_partialSum_sq_eq h m))
      have hε_eq : ε = ((m : ℝ) / (r : ℝ)) ^ (2 / 3 : ℝ) * (r : ℝ) := by
        dsimp only [ε, δ]
        rw [mul_pow, Real.sq_sqrt hr_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul (div_nonneg hm_pos.le hr_pos.le)]; norm_num
      refine ((le_div_iff₀' hε_pos).mpr hmarkov).trans_eq ?_
      rw [hε_eq, div_eq_iff (mul_ne_zero (Real.rpow_pos_of_pos (div_pos hm_pos hr_pos) _).ne'
        hr_pos.ne')]
      calc (m : ℝ) = ((m : ℝ) / (r : ℝ)) * (r : ℝ) := by field_simp
        _ = (((m : ℝ) / (r : ℝ)) ^ (1 / 3 : ℝ) * ((m : ℝ) / (r : ℝ)) ^ (2 / 3 : ℝ)) * (r : ℝ) := by
            rw [← Real.rpow_add (div_pos hm_pos hr_pos)]; norm_num
        _ = ((m : ℝ) / (r : ℝ)) ^ (1 / 3 : ℝ) *
              (((m : ℝ) / (r : ℝ)) ^ (2 / 3 : ℝ) * (r : ℝ)) := by ring
    have hsqrt_δ : Real.sqrt δ = ((m : ℝ) / (r : ℝ)) ^ (1 / 6 : ℝ) := by
      dsimp only [δ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hm_pos.le hr_pos.le)]
      norm_num
    have hmr_le_one : (m : ℝ) / (r : ℝ) ≤ 1 := by
      rw [div_le_one hr_pos]; exact_mod_cast (by omega : m ≤ r)
    have hmr_le_two : (m : ℝ) / (r : ℝ) ≤ 2 * ((m : ℝ) / (n : ℝ)) := by
      have hn_le_2r : (n : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * r)
      field_simp; nlinarith
    have hterm_16 : ((m : ℝ) / (r : ℝ)) ^ (1 / 6 : ℝ) ≤
        2 * ((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) :=
      (Real.rpow_le_rpow (div_nonneg hm_pos.le hr_pos.le) hmr_le_two (by norm_num)).trans
        ((Real.mul_rpow (by norm_num) (div_nonneg hm_pos.le hn_pos.le)).trans_le
          (mul_le_mul_of_nonneg_right (two_rpow_le_two (by norm_num))
            (Real.rpow_nonneg (div_nonneg hm_pos.le hn_pos.le) _)))
    have hterm_13 : ((m : ℝ) / (r : ℝ)) ^ (1 / 3 : ℝ) ≤
        2 * ((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_ge (div_pos hm_pos hr_pos) hmr_le_one
        (by norm_num : (1 / 6 : ℝ) ≤ 1 / 3)).trans hterm_16
    have hterm_r14 : (r : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hn_le_2r : (n : ℝ) / 2 ≤ (r : ℝ) := by
        have h1 : (n : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * r)
        linarith
      calc (r : ℝ) ^ (-(1 / 4 : ℝ))
          ≤ ((n : ℝ) / 2) ^ (-(1 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hn_le_2r (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hn_pos.le (by positivity),
              ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num)]; norm_num; ring
        _ ≤ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (two_rpow_le_two (by norm_num))
              (Real.rpow_nonneg hn_pos.le _)
    calc P.real {ω | |partialSumRange X m n ω - y * Real.sqrt (n : ℝ)| ≤ |partialSum X m ω|}
        ≤ P.real {ω | δ * Real.sqrt (r : ℝ) < |partialSum X m ω|} +
            P.real {ω | |partialSumRange X m (m + r) ω - y * Real.sqrt (n : ℝ)| ≤
              δ * Real.sqrt (r : ℝ)} :=
          (measureReal_mono hsub_union).trans (measureReal_union_le _ _)
      _ ≤ ((m : ℝ) / (r : ℝ)) ^ (1 / 3 : ℝ) +
            C₀ * (Real.sqrt δ + (r : ℝ) ^ (-(1 / 4 : ℝ))) :=
          add_le_add hcheb (hanti m r hr (y * Real.sqrt (n : ℝ)) δ hδ_pos)
      _ ≤ 2 * ((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) +
            C₀ * (2 * ((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) + 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
          rw [hsqrt_δ]; gcongr
      _ ≤ 2 * (1 + C₀) * (((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) + (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
          nlinarith [Real.rpow_nonneg hn_pos.le (-(1 / 4 : ℝ))]
  · have hprob_le1 : P.real
        {ω | |partialSumRange X m n ω - y * Real.sqrt (n : ℝ)| ≤ |partialSum X m ω|} ≤ 1 := by
      rw [← probReal_univ (μ := P)]; exact measureReal_mono (Set.subset_univ _)
    have hmn_ge_half : (1 / 2 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hn_pos]
      have hn_lt : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * m)
      linarith
    have h2_ge : (1 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (1 / 6 : ℝ) := by
      have hmul : ((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = 1 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      by_contra hlt
      have hpow6 : ((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) < (1 / 2 : ℝ) ^ (6 : ℕ) :=
        pow_lt_pow_left₀ (by linarith) (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      rw [hmul] at hpow6; norm_num at hpow6
    have h1_le : (1 : ℝ) ≤ 2 * ((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) :=
      h2_ge.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by norm_num) hmn_ge_half (by norm_num)) (by norm_num))
    calc P.real {ω | |partialSumRange X m n ω - y * Real.sqrt (n : ℝ)| ≤ |partialSum X m ω|}
        ≤ 1 := hprob_le1
      _ ≤ 2 * ((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) := h1_le
      _ ≤ 2 * (1 + C₀) * (((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) + (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
          nlinarith [Real.rpow_nonneg (div_nonneg hm_pos.le hn_pos.le) (1 / 6 : ℝ),
            Real.rpow_nonneg hn_pos.le (-(1 / 4 : ℝ))]

private lemma abs_measureReal_sub_le_sdiff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (E F : Set Ω) :
    |P.real E - P.real F| ≤ P.real (E \ F) + P.real (F \ E) := by
  have h1 : P.real E ≤ P.real F + P.real (E \ F) :=
    (measureReal_mono fun ω hωE ↦ (em (ω ∈ F)).elim Or.inl fun hωF ↦ Or.inr ⟨hωE, hωF⟩).trans
      (measureReal_union_le _ _)
  have h2 : P.real F ≤ P.real E + P.real (F \ E) :=
    (measureReal_mono fun ω hωF ↦ (em (ω ∈ E)).elim Or.inl fun hωE ↦ Or.inr ⟨hωF, hωE⟩).trans
      (measureReal_union_le _ _)
  rw [abs_le]; constructor <;>
    linarith [measureReal_nonneg (μ := P) (s := E \ F), measureReal_nonneg (μ := P) (s := F \ E)]

private lemma abs_prob_inter_sub_mul_le_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B B₁ C : Set Ω}
    (hind : P.real (A ∩ C) = P.real A * P.real C) :
    |P.real (A ∩ B) - P.real A * P.real B| ≤
      2 * (P.real (B \ B₁) + P.real (B₁ \ B) + P.real (B₁ \ C) + P.real (C \ B₁)) := by
  have hdiff_sdiff : ∀ E F : Set Ω, P.real (E \ F) ≤ P.real (E \ B₁) + P.real (B₁ \ F) :=
    fun E F ↦ (measureReal_mono fun ω hω ↦
      (em (ω ∈ B₁)).elim (fun hB₁ ↦ Or.inr ⟨hB₁, hω.2⟩) (fun hB₁ ↦ Or.inl ⟨hω.1, hB₁⟩)).trans
      (measureReal_union_le _ _)
  have habs_inter : |P.real (A ∩ B) - P.real (A ∩ C)| ≤ P.real (B \ C) + P.real (C \ B) :=
    (abs_measureReal_sub_le_sdiff (A ∩ B) (A ∩ C)).trans (add_le_add
      (measureReal_mono fun _ h ↦ ⟨h.1.2, fun hC ↦ h.2 ⟨h.1.1, hC⟩⟩)
      (measureReal_mono fun _ h ↦ ⟨h.1.2, fun hB ↦ h.2 ⟨h.1.1, hB⟩⟩))
  have hPA1 : P.real A ≤ 1 := by
    rw [← probReal_univ (μ := P)]; exact measureReal_mono (Set.subset_univ _)
  have hmul_le : |P.real A * (P.real C - P.real B)| ≤ P.real (B \ C) + P.real (C \ B) := by
    rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    nlinarith [abs_measureReal_sub_le_sdiff (P := P) C B, abs_nonneg (P.real C - P.real B)]
  rw [show P.real (A ∩ B) - P.real A * P.real B =
    (P.real (A ∩ B) - P.real (A ∩ C)) + P.real A * (P.real C - P.real B) by rw [hind]; ring]
  have htri := (abs_add_le _ _).trans (add_le_add habs_inter hmul_le)
  linarith [hdiff_sdiff B C, hdiff_sdiff C B]

private lemma measurable_kthMax {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, Measurable (X i)) (r l : ℕ) : Measurable (kthMax X r l) := by
  change Measurable fun ω ↦ kthMax X r l ω; simp_rw [kthMax_def]; split_ifs with hl
  · exact (TauCeti.measurable_orderStatistic _).comp (measurable_pi_iff.mpr fun i ↦ hX i.1)
  · exact measurable_const

private lemma measurable_kthMaxRange {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, Measurable (X i)) (m n l : ℕ) : Measurable (kthMaxRange X m n l) := by
  change Measurable fun ω ↦ kthMaxRange X m n l ω; simp_rw [kthMaxRange_def]; split_ifs with hl
  · exact (TauCeti.measurable_orderStatistic _).comp (measurable_pi_iff.mpr fun i ↦ hX (m + i.1))
  · exact measurable_const

private lemma measurableSet_forall_le_and_le {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ} (hf : ∀ j : ι, Measurable (f j)) (c : ι → ℝ)
    {g : α → ℝ} (hg : Measurable g) (y : ℝ) :
    MeasurableSet {ω | (∀ j : ι, f j ω ≤ c j) ∧ g ω ≤ y} := by
  rw [show {ω | (∀ j : ι, f j ω ≤ c j) ∧ g ω ≤ y} =
      (⋂ j : ι, {ω | f j ω ≤ c j}) ∩ {ω | g ω ≤ y} by ext ω; simp]
  exact (MeasurableSet.iInter fun j ↦ measurableSet_le (hf j) measurable_const).inter
    (measurableSet_le hg measurable_const)

private lemma prob_inter_eq_mul_of_block_preimage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {m n : ℕ}
    {E_A : Set (Finset.range m → ℝ)} (hEA : MeasurableSet E_A)
    {E_C : Set (Finset.Ico m n → ℝ)} (hEC : MeasurableSet E_C) :
    P.real (((fun ω (i : Finset.range m) ↦ X i.1 ω) ⁻¹' E_A) ∩
      ((fun ω (j : Finset.Ico m n) ↦ X j.1 ω) ⁻¹' E_C)) =
      P.real ((fun ω (i : Finset.range m) ↦ X i.1 ω) ⁻¹' E_A) *
        P.real ((fun ω (j : Finset.Ico m n) ↦ X j.1 ω) ⁻¹' E_C) := by
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  have hfin := h.indep.indepFun_finset (Finset.range m) (Finset.Ico m n) hdisj h.measurable
  rw [Measure.real_def, Measure.real_def, Measure.real_def,
    hfin.measure_inter_preimage_eq_mul _ _ hEA hEC, ENNReal.toReal_mul]

private theorem abs_cov_indicator_orderStat_family_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {ι : Type} [Fintype ι] (k : ℕ), 1 ≤ k →
      ∀ (rk : ι → ℕ), (∀ j : ι, 1 ≤ rk j ∧ rk j ≤ k) →
      ∀ (u : ℕ → ι → ℝ) (y : ℝ) (m n : ℕ), 1 ≤ m → m + k ≤ n →
      let A : ℕ → Set Ω := fun r ↦
        {ω | (∀ j : ι, kthMax X r (rk j) ω ≤ u r j) ∧
          partialSum X r ω / Real.sqrt (r : ℝ) ≤ y}
      |P.real (A m ∩ A n) - P.real (A m) * P.real (A n)| ≤
        2 * (Fintype.card ι : ℝ) * (k : ℝ) * (m : ℝ) / (n : ℝ) +
          C₂ * (((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) + (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨C_r2, hC_r2_pos, hR2_bound⟩ := prob_abs_partialSumRange_sub_le_abs_partialSum h
  refine ⟨4 * C_r2, by positivity, fun {ι} _ k hk rk hrk u y m n hm hmkn ↦ ?_⟩
  let A : ℕ → Set Ω := fun r ↦
    {ω | (∀ j : ι, kthMax X r (rk j) ω ≤ u r j) ∧ partialSum X r ω / Real.sqrt (r : ℝ) ≤ y}
  let B₁ : Set Ω := {ω | (∀ j : ι, kthMaxRange X m n (rk j) ω ≤ u n j) ∧
    partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}
  let C : Set Ω := {ω | (∀ j : ι, kthMaxRange X m n (rk j) ω ≤ u n j) ∧
    partialSumRange X m n ω / Real.sqrt (n : ℝ) ≤ y}
  have hmeas_dite : ∀ (s : Finset ℕ) (i : ℕ),
      Measurable (fun z : s → ℝ ↦ if hi : i ∈ s then z ⟨i, hi⟩ else 0) := fun s i ↦ by
    by_cases hi : i ∈ s
    · simpa [dite_eq_left hi] using measurable_pi_apply (⟨i, hi⟩ : s)
    · simp [dite_eq_right hi]
  have hind_AC : P.real (A m ∩ C) = P.real (A m) * P.real C := by
    let Y_A : ℕ → (Finset.range m → ℝ) → ℝ := fun i z ↦
      if hi : i ∈ Finset.range m then z ⟨i, hi⟩ else 0
    let Y_C : ℕ → (Finset.Ico m n → ℝ) → ℝ := fun i z ↦
      if hi : i ∈ Finset.Ico m n then z ⟨i, hi⟩ else 0
    let E_A : Set (Finset.range m → ℝ) := {z |
      (∀ j : ι, kthMax Y_A m (rk j) z ≤ u m j) ∧
        (∑ i : Finset.range m, z i) / Real.sqrt (m : ℝ) ≤ y}
    let E_C : Set (Finset.Ico m n → ℝ) := {z |
      (∀ j : ι, kthMaxRange Y_C m n (rk j) z ≤ u n j) ∧
        (∑ i : Finset.Ico m n, z i) / Real.sqrt (n : ℝ) ≤ y}
    have hEA_meas : MeasurableSet E_A := measurableSet_forall_le_and_le
      (fun j ↦ measurable_kthMax (hmeas_dite (Finset.range m)) m (rk j)) (u m)
      ((Finset.measurable_fun_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _) y
    have hEC_meas : MeasurableSet E_C := measurableSet_forall_le_and_le
      (fun j ↦ measurable_kthMaxRange (hmeas_dite (Finset.Ico m n)) m n (rk j)) (u n)
      ((Finset.measurable_fun_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _) y
    have hpre_A : A m = (fun ω (i : Finset.range m) ↦ X i.1 ω) ⁻¹' E_A := by
      ext ω; simp only [A, E_A, Set.mem_preimage, Set.mem_ofPred_eq]
      have hsum_eq : (∑ i : Finset.range m, X i.1 ω) = partialSum X m ω := by
        rw [partialSum_def, ← Finset.sum_coe_sort (Finset.range m)]
      have hk_eq : ∀ j : ι,
          kthMax Y_A m (rk j) (fun i : Finset.range m ↦ X i.1 ω) = kthMax X m (rk j) ω := fun j ↦ by
        simp only [kthMax_def]; split_ifs with hj
        · congr 1; ext i; dsimp only [Y_A]; rw [dite_eq_left (Finset.mem_range.mpr i.2)]
        · rfl
      simp_rw [hsum_eq, hk_eq]
    have hpre_C : C = (fun ω (j : Finset.Ico m n) ↦ X j.1 ω) ⁻¹' E_C := by
      ext ω; simp only [C, E_C, Set.mem_preimage, Set.mem_ofPred_eq]
      have hsum_eq : (∑ i : Finset.Ico m n, X i.1 ω) = partialSumRange X m n ω := by
        rw [partialSumRange_def, ← Finset.sum_coe_sort (Finset.Ico m n)]
      have hk_eq : ∀ j : ι,
          kthMaxRange Y_C m n (rk j) (fun i : Finset.Ico m n ↦ X i.1 ω) =
            kthMaxRange X m n (rk j) ω := fun j ↦ by
        simp only [kthMaxRange_def]; split_ifs with hj
        · congr 1; ext i; dsimp only [Y_C]
          rw [dite_eq_left (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
        · rfl
      simp_rw [hsum_eq, hk_eq]
    rw [hpre_A, hpre_C]
    exact prob_inter_eq_mul_of_block_preimage h hEA_meas hEC_meas
  have hdecomp := abs_prob_inter_sub_mul_le_of_indep (B := A n) (B₁ := B₁) hind_AC
  have hB_diff_B₁ : A n \ B₁ = ∅ := by
    ext ω; dsimp only [A, B₁]
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hAn, hS⟩, hnot⟩
    exact hnot ⟨fun j ↦ (kthMaxRange_le_kthMax X (hrk j).1
      (by have := (hrk j).2; omega) ω).trans (hAn j), hS⟩
  have hB₁_diff_B_sub : B₁ \ A n ⊆
      ⋃ j : ι, {ω | kthMaxRange X m n (rk j) ω < kthMax X m 1 ω} := by
    intro ω hω; dsimp only [B₁, A] at hω; simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hω
    have hnot_all : ¬ ∀ j : ι, kthMax X n (rk j) ω ≤ u n j := fun hall ↦ hω.2 ⟨hall, hω.1.2⟩
    push Not at hnot_all; obtain ⟨j, hj_gt⟩ := hnot_all
    exact Set.mem_iUnion.mpr ⟨j, kthMaxRange_lt_kthMax_one_of_le_of_not_le X hm (hrk j).1
      (by have := (hrk j).2; omega) (hω.1.1 j) (not_le.mpr hj_gt)⟩
  have hR1 : 2 * (P.real (A n \ B₁) + P.real (B₁ \ A n)) ≤
      2 * (Fintype.card ι : ℝ) * (k : ℝ) * (m : ℝ) / (n : ℝ) := by
    rw [hB_diff_B₁, measureReal_empty, zero_add]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_j : ∑ j : ι, (rk j : ℝ) * (m : ℝ) / (n : ℝ) ≤
        (Fintype.card ι : ℝ) * (k : ℝ) * (m : ℝ) / (n : ℝ) :=
      (Finset.sum_le_sum (g := fun _ : ι ↦ (k : ℝ) * (m : ℝ) / (n : ℝ))
        fun j _ ↦ by gcongr; exact (hrk j).2).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
    have hle1 : P.real (B₁ \ A n) ≤ (Fintype.card ι : ℝ) * (k : ℝ) * (m : ℝ) / (n : ℝ) :=
      (measureReal_mono hB₁_diff_B_sub).trans ((measureReal_iUnion_fintype_le _).trans
        ((Finset.sum_le_sum fun j _ ↦ kthMaxRange_lt_kthMax_one_prob_le h hm (hrk j).1
          (by have := (hrk j).2; omega)).trans hsum_j))
    linarith [show 2 * (Fintype.card ι : ℝ) * (k : ℝ) * (m : ℝ) / (n : ℝ) =
      2 * ((Fintype.card ι : ℝ) * (k : ℝ) * (m : ℝ) / (n : ℝ)) by ring]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hB₁_diff_C_sub : B₁ \ C ⊆
      {ω | |partialSumRange X m n ω - y * Real.sqrt (n : ℝ)| ≤ |partialSum X m ω|} := by
    intro ω hω; dsimp only [B₁, C] at hω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_le] at hω ⊢
    have h1 := (div_le_iff₀ hsqrt_pos).mp hω.1.2
    have h2 := (lt_div_iff₀ hsqrt_pos).mp (hω.2 hω.1.1)
    rw [partialSum_eq_add_partialSumRange X (by omega : m ≤ n)] at h1
    rw [abs_sub_le_iff]; constructor <;>
      linarith [neg_abs_le (partialSum X m ω), le_abs_self (partialSum X m ω)]
  have hC_diff_B₁_sub : C \ B₁ ⊆
      {ω | |partialSumRange X m n ω - y * Real.sqrt (n : ℝ)| ≤ |partialSum X m ω|} := by
    intro ω hω; dsimp only [C, B₁] at hω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_le] at hω ⊢
    have h1 := (div_le_iff₀ hsqrt_pos).mp hω.1.2
    have h2 := (lt_div_iff₀ hsqrt_pos).mp (hω.2 hω.1.1)
    rw [partialSum_eq_add_partialSumRange X (by omega : m ≤ n)] at h2
    rw [abs_sub_le_iff]; constructor <;>
      linarith [neg_abs_le (partialSum X m ω), le_abs_self (partialSum X m ω)]
  have hR2 : 2 * (P.real (B₁ \ C) + P.real (C \ B₁)) ≤
      (4 * C_r2) * (((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) + (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
    have hbound := hR2_bound k m n y hk hm hmkn
    have h1 := measureReal_mono (μ := P) hB₁_diff_C_sub
    have h2 := measureReal_mono (μ := P) hC_diff_B₁_sub
    nlinarith
  linarith

/-- Multilevel covariance bound in the proof of Theorem 3.1 (`\label{eq2.4}`): under
`IsStandardIIDMaxDomain P X μ G a b`, there exists `C₂ > 0` such that for all `k ≥ 1`,
thresholds `u : ℕ → Fin k → ℝ`, `y : ℝ`, `1 ≤ m`, and `m + k ≤ n`, the indicator covariance of
`A r = {ω | (∀ j : Fin k, kthMax X r (j.1 + 1) ω ≤ u r j) ∧
  partialSum X r ω / Real.sqrt (r : ℝ) ≤ y}` satisfies
`|P.real (A m ∩ A n) - P.real (A m) * P.real (A n)| ≤
  2 * k ^ 2 * m / n + C₂ * ((m / n) ^ (1 / 6) + n ^ (-1 / 4))`. -/
theorem abs_cov_indicator_multilevel_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (u : ℕ → Fin k → ℝ) (y : ℝ) (m n : ℕ),
      1 ≤ m → m + k ≤ n →
      let A : ℕ → Set Ω := fun r ↦
        {ω | (∀ j : Fin k, kthMax X r (j.1 + 1) ω ≤ u r j) ∧
          partialSum X r ω / Real.sqrt (r : ℝ) ≤ y}
      |P.real (A m ∩ A n) - P.real (A m) * P.real (A n)| ≤
        2 * (k : ℝ) ^ 2 * (m : ℝ) / (n : ℝ) +
          C₂ * (((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) + (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C₂, hC₂, hgen⟩ := abs_cov_indicator_orderStat_family_sum_le h
  refine ⟨C₂, hC₂, fun k hk u y m n hm hmkn ↦ ?_⟩
  have h1 := hgen (ι := Fin k) k hk (fun j : Fin k ↦ j.1 + 1) (fun j ↦ ⟨by omega, by omega⟩)
    u y m n hm hmkn
  simpa only [Fintype.card_fin, sq, mul_assoc] using h1

/-- Single-level covariance bound in the proof of Theorem 3.1 (`\label{eq2.3}`): under
`IsStandardIIDMaxDomain P X μ G a b`, there exists `C₂ > 0` such that for all `k ≥ 1`,
thresholds `u : ℕ → ℝ`, `y : ℝ`, `1 ≤ m`, and `m + k ≤ n`, the indicator covariance of
`A r = {ω | kthMax X r k ω ≤ u r ∧ partialSum X r ω / Real.sqrt (r : ℝ) ≤ y}` satisfies
`|P.real (A m ∩ A n) - P.real (A m) * P.real (A n)| ≤
  2 * k * m / n + C₂ * ((m / n) ^ (1 / 6) + n ^ (-1 / 4))`. -/
theorem abs_cov_indicator_kthMax_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (u : ℕ → ℝ) (y : ℝ) (m n : ℕ),
      1 ≤ m → m + k ≤ n →
      let A : ℕ → Set Ω := fun r ↦
        {ω | kthMax X r k ω ≤ u r ∧ partialSum X r ω / Real.sqrt (r : ℝ) ≤ y}
      |P.real (A m ∩ A n) - P.real (A m) * P.real (A n)| ≤
        2 * (k : ℝ) * (m : ℝ) / (n : ℝ) +
          C₂ * (((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) + (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C₂, hC₂, hgen⟩ := abs_cov_indicator_orderStat_family_sum_le h
  refine ⟨C₂, hC₂, fun k hk u y m n hm hmkn ↦ ?_⟩
  have hA_eq : ∀ r : ℕ, {ω | (∀ _ : Unit, kthMax X r k ω ≤ u r) ∧
      partialSum X r ω / Real.sqrt (r : ℝ) ≤ y} =
      {ω | kthMax X r k ω ≤ u r ∧ partialSum X r ω / Real.sqrt (r : ℝ) ≤ y} := fun _ ↦ by
    ext ω; simp
  simpa only [Fintype.card_unit, Nat.cast_one, mul_one, hA_eq] using
    hgen (ι := Unit) k hk (fun _ : Unit ↦ k) (fun _ ↦ ⟨hk, le_rfl⟩) (fun r _ ↦ u r) y m n hm hmkn

/-! ### 3. Harmonic Double-Sum Bound and Almost-Sure Convergence Assembly -/

private lemma Icc_one_union_succ (N : ℕ) : Finset.Icc 1 N ∪ {N + 1} = Finset.Icc 1 (N + 1) := by
  ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega

private lemma Ico_one_eq_Icc_pred (n : ℕ) : Finset.Ico 1 n = Finset.Icc 1 (n - 1) := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

private lemma sum_Icc_one_div_sq_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  have hstep : ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 - 1 / (M : ℝ) := by
    intro M hM; induction M with
    | zero => omega
    | succ M ihM =>
      rcases Nat.eq_zero_or_pos M with rfl | hM0
      · simp; norm_num
      · rw [← Icc_one_union_succ, Finset.sum_union (by simp), Finset.sum_singleton]
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
        have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
        have hdiff : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
          have hid : 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) =
              1 / ((M : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
            rw [hcast]; field_simp [hM_pos.ne', (show (M : ℝ) + 1 ≠ 0 by linarith)]; ring
          rw [hid]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by rw [hcast]; nlinarith)
        linarith [ihM hM0]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · linarith [hstep N hN, one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)]

private lemma sum_Ico_rpow_neg_five_sixths_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Ico 1 n, (m : ℝ) ^ (-(5 / 6 : ℝ)) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ (-(5 / 6 : ℝ)) ≤ 6 * ((m : ℝ) ^ (1 / 6 : ℝ) - ((m - 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) := by
    intro m hm; rcases eq_or_lt_of_le hm with rfl | hlt
    · simp
    · have hpred_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt_real : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m - 1 < m)
      have hderiv : ∀ x ∈ Set.Icc ((m - 1 : ℕ) : ℝ) (m : ℝ),
          HasDerivAt (fun t : ℝ ↦ t ^ (1 / 6 : ℝ)) ((1 / 6 : ℝ) * x ^ (1 / 6 - 1 : ℝ)) x :=
        fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hpred_pos hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 / 6 : ℝ))
        (fun x ↦ (1 / 6 : ℝ) * x ^ (1 / 6 - 1 : ℝ)) hlt_real
        (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
      have hsub1 : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
      rw [hsub1, div_one, show (1 / 6 - 1 : ℝ) = -(5 / 6 : ℝ) by norm_num] at hslope
      have hc_le : (m : ℝ) ^ (-(5 / 6 : ℝ)) ≤ c ^ (-(5 / 6 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans hpred_pos hc.1) hc.2.le (by norm_num)
      linarith
  have hIcc : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(5 / 6 : ℝ)) ≤
      6 * (M : ℝ) ^ (1 / 6 : ℝ) := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      rw [← Icc_one_union_succ, Finset.sum_union (by simp), Finset.sum_singleton]
      have hs := hstep (M + 1) (by omega)
      rw [show (M + 1 - 1 : ℕ) = M by omega] at hs; linarith
  rw [Ico_one_eq_Icc_pred]
  have hle_n : ((n - 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : n - 1 ≤ n)) (by norm_num)
  linarith [hIcc (n - 1)]

private lemma sum_Ico_one_div_le_five_rpow_quarter {n : ℕ} (hn : 2 ≤ n) :
    ∑ m ∈ Finset.Ico 1 n, (1 : ℝ) / (m : ℝ) ≤ 5 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  rw [Ico_one_eq_Icc_pred]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpred_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_le : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hpred_pos (by exact_mod_cast (by omega : n - 1 ≤ n))
  have hlog_quarter : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hn_pos] at hl; linarith
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  linarith [sum_Icc_one_div_le_one_add_log (by omega : 1 ≤ n - 1)]

private lemma half_le_log_of_two_le {N : ℕ} (hN : 2 ≤ N) : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ (N : ℝ) := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]
  exact (Real.le_log_iff_exp_le (by positivity)).mpr hexp

private lemma sum_Icc_sum_Ioc_eq_sum_Icc_sum_Ico (N : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ioc m N, g m n =
      ∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Ico 1 n, g m n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← Icc_one_union_succ, Finset.sum_union (by simp), Finset.sum_singleton,
      Finset.Ioc_self, Finset.sum_empty, add_zero]
    have hinner : ∀ m ∈ Finset.Icc 1 N,
        (∑ n ∈ Finset.Ioc m (N + 1), g m n) = (∑ n ∈ Finset.Ioc m N, g m n) + g m (N + 1) := by
      intro m hm; have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
      have hu : Finset.Ioc m N ∪ {N + 1} = Finset.Ioc m (N + 1) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [← hu, Finset.sum_union (by simp), Finset.sum_singleton]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ih]
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · simp
    · have hu2 : Finset.Icc 2 N ∪ {N + 1} = Finset.Icc 2 (N + 1) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
      have hico : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [← hu2, Finset.sum_union (by simp), Finset.sum_singleton, hico]

private lemma sq_sum_Icc_eq_diag_add_two_mul_offdiag (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, f n) ^ 2 =
      (∑ n ∈ Finset.Icc 1 N, f n ^ 2) +
        2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ioc m N, f m * f n := by
  rw [sq, Finset.sum_mul_sum]
  have hsplit_inner : ∀ m ∈ Finset.Icc 1 N,
      (∑ n ∈ Finset.Icc 1 N, f m * f n) =
        (∑ n ∈ Finset.Ico 1 m, f m * f n) + f m ^ 2 + (∑ n ∈ Finset.Ioc m N, f m * f n) := by
    intro m hm; obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    have hu1 : Finset.Ico 1 m ∪ {m} = Finset.Icc 1 m := by
      ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton, Finset.mem_Icc]
      omega
    have hu2 : Finset.Icc 1 m ∪ Finset.Ioc m N = Finset.Icc 1 N := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← hu2, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      not_lt.mpr (Finset.mem_Icc.mp hx1).2 (Finset.mem_Ioc.mp hx2).1),
      ← hu1, Finset.sum_union (by simp), Finset.sum_singleton, sq]
  rw [Finset.sum_congr rfl hsplit_inner]; simp_rw [Finset.sum_add_distrib]
  have h1_empty : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ico 1 m, f m * f n) =
      ∑ m ∈ Finset.Icc 2 N, ∑ n ∈ Finset.Ico 1 m, f m * f n := by
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · simp
    · have hu : {1} ∪ Finset.Icc 2 N = Finset.Icc 1 N := by
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
      rw [← hu, Finset.sum_union (by simp), Finset.sum_singleton]; simp
  have hswap : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ico 1 m, f m * f n) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ioc m N, f m * f n := by
    rw [h1_empty, sum_Icc_sum_Ioc_eq_sum_Icc_sum_Ico]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  linarith

private lemma integral_centered_indicator_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    ∫ ω, (E.indicator (fun _ ↦ (1 : ℝ)) ω - P.real E) *
      (F.indicator (fun _ ↦ (1 : ℝ)) ω - P.real F) ∂P =
      P.real (E ∩ F) - P.real E * P.real F := by
  have hE_int : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hE
  have hF_int : Integrable (F.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hF
  have hEF_int : Integrable ((E ∩ F).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hE.inter hF)
  let f₁ : Ω → ℝ := fun ω ↦ (E ∩ F).indicator (fun _ ↦ (1 : ℝ)) ω -
    P.real F * E.indicator (fun _ ↦ (1 : ℝ)) ω
  let f₂ : Ω → ℝ := fun ω ↦ P.real E * F.indicator (fun _ ↦ (1 : ℝ)) ω - P.real E * P.real F
  have hexp_fn : (fun ω ↦ (E.indicator (fun _ ↦ (1 : ℝ)) ω - P.real E) *
      (F.indicator (fun _ ↦ (1 : ℝ)) ω - P.real F)) = fun ω ↦ f₁ ω - f₂ ω := by
    ext ω; dsimp only [f₁, f₂]
    by_cases hωE : ω ∈ E <;> by_cases hωF : ω ∈ F <;> simp [hωE, hωF] <;> ring
  rw [hexp_fn, integral_sub (f := f₁) (g := f₂) (hEF_int.sub (hE_int.const_mul _))
    ((hF_int.const_mul _).sub (integrable_const _))]
  dsimp only [f₁, f₂]
  rw [integral_sub hEF_int (hE_int.const_mul _),
    integral_sub (hF_int.const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_indicator_const (1 : ℝ) (hE.inter hF),
    integral_indicator_const (1 : ℝ) hE, integral_indicator_const (1 : ℝ) hF,
    integral_const, probReal_univ]
  simp only [smul_eq_mul, mul_one]; ring

private lemma abs_prob_inter_sub_mul_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (E F : Set Ω) :
    |P.real (E ∩ F) - P.real E * P.real F| ≤ 1 := by
  have hle1 : ∀ S : Set Ω, P.real S ≤ 1 := fun S ↦ by
    rw [← probReal_univ (μ := P)]; exact measureReal_mono (Set.subset_univ _)
  rw [abs_le]; constructor <;>
    nlinarith [hle1 (E ∩ F), hle1 E, hle1 F, measureReal_nonneg (μ := P) (s := E ∩ F),
      measureReal_nonneg (μ := P) (s := E), measureReal_nonneg (μ := P) (s := F)]

private lemma rpow_neg_one_mul_rpow_eq {x p : ℝ} (hx : 0 < x) :
    x ^ (-1 : ℝ) * x ^ p = x ^ (p - 1) := by
  rw [← Real.rpow_add hx]; ring_nf

private theorem tendsto_ae_log_avg_of_cov_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hA : ∀ n : ℕ, MeasurableSet (A n)) {k : ℕ} (hk : 1 ≤ k)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hcov : ∀ m n : ℕ, 1 ≤ m → m + k ≤ n →
      |P.real (A m ∩ A n) - P.real (A m) * P.real (A n)| ≤
        K₁ * ((m : ℝ) / (n : ℝ)) +
          K₂ * (((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) + (n : ℝ) ^ (-(1 / 4 : ℝ))))
    {L : ℝ} (hlim : Tendsto (fun n : ℕ ↦ P.real (A n)) atTop (𝓝 L)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (1 / Real.log (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * (A n).indicator (fun _ ↦ (1 : ℝ)) ω)
      atTop (𝓝 L) := by
  let ξ : ℕ → Ω → ℝ := fun n ω ↦ (A n).indicator (fun _ ↦ (1 : ℝ)) ω
  let η : ℕ → Ω → ℝ := fun n ω ↦ ξ n ω - ∫ ω', ξ n ω' ∂P
  have hξ_meas : ∀ n : ℕ, Measurable (ξ n) := fun n ↦ measurable_const.indicator (hA n)
  have hξ_bd : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, |ξ n ω| ≤ 1 := fun n _ ↦
    Eventually.of_forall fun ω ↦ by dsimp only [ξ]; by_cases hω : ω ∈ A n <;> simp [hω]
  have hη_mean : ∀ n : ℕ, ∫ ω', ξ n ω' ∂P = P.real (A n) := fun n ↦ integral_indicator_one (hA n)
  have hη_bd : ∀ (n : ℕ) (ω : Ω), |η n ω| ≤ 1 := fun n ω ↦ by
    dsimp only [η, ξ]; rw [hη_mean n]
    have hp0 : 0 ≤ P.real (A n) := measureReal_nonneg
    have hp1 : P.real (A n) ≤ 1 := by
      rw [← probReal_univ (μ := P)]; exact measureReal_mono (Set.subset_univ _)
    by_cases hω : ω ∈ A n <;> simp [hω, abs_le] <;> linarith
  have hη_int : ∀ n : ℕ, Integrable (η n) P := fun n ↦
    (integrable_const (1 : ℝ)).indicator (hA n) |>.sub (integrable_const _)
  have hη_prod_int : ∀ m n : ℕ, Integrable (fun ω ↦ η m ω * η n ω) P := fun m n ↦
    (hη_int n).bdd_mul (hη_int m).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hη_bd m ω)
  have hη_cov : ∀ m n : ℕ,
      ∫ ω, η m ω * η n ω ∂P = P.real (A m ∩ A n) - P.real (A m) * P.real (A n) := fun m n ↦ by
    have heq : (fun ω ↦ η m ω * η n ω) = fun ω ↦
        ((A m).indicator (fun _ ↦ (1 : ℝ)) ω - P.real (A m)) *
          ((A n).indicator (fun _ ↦ (1 : ℝ)) ω - P.real (A n)) := by
      ext ω; simp only [η, hη_mean, ξ]
    rw [heq]; exact integral_centered_indicator_mul (hA m) (hA n)
  let C_var : ℝ := 4 + 8 * (k : ℝ) + 2 * K₁ + 22 * K₂
  have hC_var_pos : 0 < C_var := by dsimp only [C_var]; positivity
  have hvar_log : ∀ N : ℕ, 2 ≤ N →
      ∫ ω, (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * η n ω) ^ 2 ∂P ≤ C_var * Real.log (N : ℝ) := by
    intro N hN2
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
    have hhalf_log := half_le_log_of_two_le hN2
    have hexp_sq : (fun ω ↦ (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * η n ω) ^ 2) =
        fun ω ↦ (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ) ^ 2) * η n ω ^ 2) +
          2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ioc m N,
            (1 / ((m : ℝ) * (n : ℝ))) * (η m ω * η n ω) := by
      ext ω; rw [sq_sum_Icc_eq_diag_add_two_mul_offdiag N (fun n ↦ (1 / (n : ℝ)) * η n ω)]
      congr 1
      · exact Finset.sum_congr rfl fun n _ ↦ by ring
      · congr 1; exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    have hdiag_int :
        Integrable (fun ω ↦ ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ) ^ 2) * η n ω ^ 2) P :=
      integrable_finset_sum_real P (Finset.Icc 1 N) _ fun n _ ↦ by
        simpa only [sq] using (hη_prod_int n n).const_mul _
    have hoff_int : Integrable (fun ω ↦ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ioc m N,
        (1 / ((m : ℝ) * (n : ℝ))) * (η m ω * η n ω)) P :=
      integrable_finset_sum_real P (Finset.Icc 1 N) _ fun m _ ↦
        integrable_finset_sum_real P (Finset.Ioc m N) _ fun n _ ↦ (hη_prod_int m n).const_mul _
    have hL1 :
        ∫ ω, ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ) ^ 2) * η n ω ^ 2 ∂P ≤ 4 * Real.log (N : ℝ) := by
      rw [integral_finset_sum_real P (Finset.Icc 1 N) _ fun n _ ↦ by
        simpa only [sq] using (hη_prod_int n n).const_mul _]
      calc ∑ n ∈ Finset.Icc 1 N, ∫ ω, (1 / (n : ℝ) ^ 2) * η n ω ^ 2 ∂P
          ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum fun n _ ↦ by
              rw [integral_const_mul]
              have hsq_le : ∫ ω, η n ω ^ 2 ∂P ≤ 1 :=
                (integral_mono_ae (by simpa only [sq] using hη_prod_int n n)
                  (integrable_const (1 : ℝ)) (Eventually.of_forall fun ω ↦ by
                    simpa only [sq_abs, one_pow] using
                      pow_le_pow_left₀ (abs_nonneg _) (hη_bd n ω) 2)).trans_eq (by simp)
              nlinarith [one_div_nonneg.mpr (sq_nonneg (n : ℝ))]
        _ ≤ 2 := sum_Icc_one_div_sq_le_two N
        _ ≤ 4 * Real.log (N : ℝ) := by linarith
    let farTerm : ℕ → ℕ → ℝ := fun n m ↦
      K₁ * (1 / (n : ℝ) ^ 2) +
        K₂ * ((n : ℝ) ^ (-(7 / 6 : ℝ)) * (m : ℝ) ^ (-(5 / 6 : ℝ))) +
        K₂ * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * (1 / (m : ℝ)))
    have hL2 : ∫ ω, ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ioc m N,
        (1 / ((m : ℝ) * (n : ℝ))) * (η m ω * η n ω) ∂P ≤
        (4 * (k : ℝ) + K₁ + 11 * K₂) * Real.log (N : ℝ) := by
      rw [integral_finset_sum_real P (Finset.Icc 1 N) _ fun m _ ↦
        integrable_finset_sum_real P (Finset.Ioc m N) _ fun n _ ↦ (hη_prod_int m n).const_mul _]
      simp_rw [integral_finset_sum_real P (Finset.Ioc _ N) _ fun n _ ↦
        (hη_prod_int _ n).const_mul _, integral_const_mul, hη_cov]
      have hswap_abs : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ioc m N,
          (1 / ((m : ℝ) * (n : ℝ))) * (P.real (A m ∩ A n) - P.real (A m) * P.real (A n)) ≤
          ∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Ico 1 n,
            (1 / ((m : ℝ) * (n : ℝ))) * |P.real (A m ∩ A n) - P.real (A m) * P.real (A n)| := by
        rw [← sum_Icc_sum_Ioc_eq_sum_Icc_sum_Ico]
        exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      have hsplit_far_near : ∀ n ∈ Finset.Icc 2 N,
          (∑ m ∈ Finset.Ico 1 n, (1 / ((m : ℝ) * (n : ℝ))) *
            |P.real (A m ∩ A n) - P.real (A m) * P.real (A n)|) ≤
            (∑ m ∈ Finset.Ico 1 n, farTerm n m) +
              ∑ m ∈ (Finset.Ico 1 n).filter (fun m : ℕ ↦ n < m + k), (1 : ℝ) / (m : ℝ) ^ 2 := by
        intro n hn; obtain ⟨hn2, _⟩ := Finset.mem_Icc.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 n) (fun m : ℕ ↦ n < m + k),
          add_comm]
        refine add_le_add ?_ ?_
        · refine (Finset.sum_le_sum fun m hm ↦ ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm_ico _ ↦ by
              have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm_ico).1
              have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
              dsimp only [farTerm]; positivity)
          obtain ⟨hm_ico, hfar_not⟩ := Finset.mem_filter.mp hm
          obtain ⟨hm1, _⟩ := Finset.mem_Ico.mp hm_ico
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
          refine (mul_le_mul_of_nonneg_left (hcov m n hm1 (not_lt.mp hfar_not))
            (by positivity : 0 ≤ 1 / ((m : ℝ) * (n : ℝ)))).trans_eq ?_
          dsimp only [farTerm]
          have h1 : (1 / ((m : ℝ) * (n : ℝ))) * (K₁ * ((m : ℝ) / (n : ℝ))) =
              K₁ * (1 / (n : ℝ) ^ 2) := by field_simp
          have h2 : (1 / ((m : ℝ) * (n : ℝ))) * (K₂ * ((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ)) =
              K₂ * ((n : ℝ) ^ (-(7 / 6 : ℝ)) * (m : ℝ) ^ (-(5 / 6 : ℝ))) := by
            rw [Real.div_rpow hm_pos.le hn_pos.le,
              show (1 : ℝ) / ((m : ℝ) * (n : ℝ)) = (m : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-1 : ℝ) by
                rw [Real.rpow_neg_one, Real.rpow_neg_one]; field_simp,
              div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
            calc (m : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-1 : ℝ) *
                  (K₂ * ((m : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ))))
                = K₂ * (((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ))) *
                    ((m : ℝ) ^ (-1 : ℝ) * (m : ℝ) ^ (1 / 6 : ℝ))) := by ring
              _ = K₂ * ((n : ℝ) ^ (-(7 / 6 : ℝ)) * (m : ℝ) ^ (-(5 / 6 : ℝ))) := by
                  rw [rpow_neg_one_mul_rpow_eq hm_pos, rpow_neg_one_mul_rpow_eq hn_pos]; norm_num
          have h3 : (1 / ((m : ℝ) * (n : ℝ))) * (K₂ * (n : ℝ) ^ (-(1 / 4 : ℝ))) =
              K₂ * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * (1 / (m : ℝ))) := by
            calc (1 / ((m : ℝ) * (n : ℝ))) * (K₂ * (n : ℝ) ^ (-(1 / 4 : ℝ)))
                = K₂ * (((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) * (1 / (m : ℝ))) := by
                    rw [Real.rpow_neg_one]; field_simp
              _ = K₂ * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * (1 / (m : ℝ))) := by
                  rw [rpow_neg_one_mul_rpow_eq hn_pos]; norm_num
          linarith [show (1 / ((m : ℝ) * (n : ℝ))) * (K₁ * ((m : ℝ) / (n : ℝ)) +
            K₂ * (((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ) + (n : ℝ) ^ (-(1 / 4 : ℝ)))) =
            (1 / ((m : ℝ) * (n : ℝ))) * (K₁ * ((m : ℝ) / (n : ℝ))) +
            (1 / ((m : ℝ) * (n : ℝ))) * (K₂ * ((m : ℝ) / (n : ℝ)) ^ (1 / 6 : ℝ)) +
            (1 / ((m : ℝ) * (n : ℝ))) * (K₂ * (n : ℝ) ^ (-(1 / 4 : ℝ))) by ring]
        · refine Finset.sum_le_sum fun m hm ↦ ?_
          obtain ⟨hm1, hmn⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
          have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
          refine (mul_le_mul_of_nonneg_left (abs_prob_inter_sub_mul_le_one _ _)
            (by positivity)).trans ?_
          rw [mul_one]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      have hfar_sum : ∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Ico 1 n, farTerm n m ≤
          (K₁ + 11 * K₂) * Real.log (N : ℝ) := by
        have hinner_n : ∀ n ∈ Finset.Icc 2 N,
            (∑ m ∈ Finset.Ico 1 n, farTerm n m) ≤ (K₁ + 11 * K₂) * ((1 : ℝ) / (n : ℝ)) := by
          intro n hn; obtain ⟨hn2, _⟩ := Finset.mem_Icc.mp hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          dsimp only [farTerm]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 : (∑ _ ∈ Finset.Ico 1 n, (1 : ℝ) / (n : ℝ) ^ 2) ≤ (1 : ℝ) / (n : ℝ) := by
            simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            have hsub_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
            exact (mul_le_mul_of_nonneg_right hsub_le (by positivity)).trans_eq (by field_simp)
          have h2 : (n : ℝ) ^ (-(7 / 6 : ℝ)) *
              ∑ m ∈ Finset.Ico 1 n, (m : ℝ) ^ (-(5 / 6 : ℝ)) ≤ 6 * ((1 : ℝ) / (n : ℝ)) :=
            (mul_le_mul_of_nonneg_left (sum_Ico_rpow_neg_five_sixths_le (by omega))
              (Real.rpow_nonneg hn_pos.le _)).trans_eq (by
              rw [mul_left_comm, ← Real.rpow_add hn_pos]; norm_num; rw [Real.rpow_neg_one])
          have h3 : (n : ℝ) ^ (-(5 / 4 : ℝ)) *
              ∑ m ∈ Finset.Ico 1 n, (1 : ℝ) / (m : ℝ) ≤ 5 * ((1 : ℝ) / (n : ℝ)) :=
            (mul_le_mul_of_nonneg_left (sum_Ico_one_div_le_five_rpow_quarter hn2)
              (Real.rpow_nonneg hn_pos.le _)).trans_eq (by
              rw [mul_left_comm, ← Real.rpow_add hn_pos]; norm_num; rw [Real.rpow_neg_one])
          nlinarith
        calc ∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Ico 1 n, farTerm n m
            ≤ ∑ n ∈ Finset.Icc 2 N, (K₁ + 11 * K₂) * ((1 : ℝ) / (n : ℝ)) :=
              Finset.sum_le_sum hinner_n
          _ = (K₁ + 11 * K₂) * ∑ n ∈ Finset.Ioc 1 N, (1 : ℝ) / (n : ℝ) := by
              rw [← Finset.mul_sum]; congr 1
          _ ≤ (K₁ + 11 * K₂) * Real.log (N : ℝ) := by
              have hsub := sum_Icc_one_div_le_one_add_log (by omega : 1 ≤ N)
              have hu : {1} ∪ Finset.Ioc 1 N = Finset.Icc 1 N := by
                ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc,
                  Finset.mem_Icc]; omega
              rw [← hu, Finset.sum_union (by simp), Finset.sum_singleton, Nat.cast_one,
                div_one] at hsub
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hnear_sum : ∑ n ∈ Finset.Icc 2 N,
          ∑ m ∈ (Finset.Ico 1 n).filter (fun m : ℕ ↦ n < m + k), (1 : ℝ) / (m : ℝ) ^ 2 ≤
          4 * (k : ℝ) * Real.log (N : ℝ) := by
        rw [show (∑ n ∈ Finset.Icc 2 N,
            ∑ m ∈ (Finset.Ico 1 n).filter (fun m : ℕ ↦ n < m + k), (1 : ℝ) / (m : ℝ) ^ 2) =
            ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ioc m N,
              (if n < m + k then (1 : ℝ) / (m : ℝ) ^ 2 else 0) by
          rw [sum_Icc_sum_Ioc_eq_sum_Icc_sum_Ico]
          exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_filter _ _]
        have hinner_m : ∀ m ∈ Finset.Icc 1 N,
            (∑ n ∈ Finset.Ioc m N, (if n < m + k then (1 : ℝ) / (m : ℝ) ^ 2 else 0)) ≤
              (k : ℝ) * ((1 : ℝ) / (m : ℝ) ^ 2) := fun m _ ↦ by
          rw [← Finset.sum_filter]
          calc ∑ n ∈ (Finset.Ioc m N).filter (fun n : ℕ ↦ n < m + k), (1 : ℝ) / (m : ℝ) ^ 2
              ≤ ∑ _ ∈ Finset.Ioc m (m + k - 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
                  have h1 := Finset.mem_filter.mp hn
                  exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp h1.1).1, by omega⟩)
                  (fun _ _ _ ↦ by positivity)
            _ = (((m + k - 1) - m : ℕ) : ℝ) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
                simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
            _ ≤ (k : ℝ) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
                gcongr; exact_mod_cast (by omega : (m + k - 1) - m ≤ k)
        calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ioc m N,
              (if n < m + k then (1 : ℝ) / (m : ℝ) ^ 2 else 0)
            ≤ ∑ m ∈ Finset.Icc 1 N, (k : ℝ) * ((1 : ℝ) / (m : ℝ) ^ 2) := Finset.sum_le_sum hinner_m
          _ = (k : ℝ) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ (k : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_Icc_one_div_sq_le_two N) (by positivity)
          _ ≤ 4 * (k : ℝ) * Real.log (N : ℝ) := by nlinarith
      calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ioc m N,
            (1 / ((m : ℝ) * (n : ℝ))) * (P.real (A m ∩ A n) - P.real (A m) * P.real (A n))
          ≤ ∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Ico 1 n,
              (1 / ((m : ℝ) * (n : ℝ))) * |P.real (A m ∩ A n) - P.real (A m) * P.real (A n)| :=
            hswap_abs
        _ ≤ ∑ n ∈ Finset.Icc 2 N,
              ((∑ m ∈ Finset.Ico 1 n, farTerm n m) +
              ∑ m ∈ (Finset.Ico 1 n).filter (fun m : ℕ ↦ n < m + k), (1 : ℝ) / (m : ℝ) ^ 2) :=
            Finset.sum_le_sum hsplit_far_near
        _ = (∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Ico 1 n, farTerm n m) +
              ∑ n ∈ Finset.Icc 2 N,
                ∑ m ∈ (Finset.Ico 1 n).filter (fun m : ℕ ↦ n < m + k), (1 : ℝ) / (m : ℝ) ^ 2 :=
            Finset.sum_add_distrib
        _ ≤ (K₁ + 11 * K₂) * Real.log (N : ℝ) + 4 * (k : ℝ) * Real.log (N : ℝ) :=
            add_le_add hfar_sum hnear_sum
        _ = (4 * (k : ℝ) + K₁ + 11 * K₂) * Real.log (N : ℝ) := by ring
    rw [hexp_sq,
      integral_add (f := fun ω ↦ ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ) ^ 2) * η n ω ^ 2)
        (g := fun ω ↦ 2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ioc m N,
          (1 / ((m : ℝ) * (n : ℝ))) * (η m ω * η n ω)) hdiag_int (hoff_int.const_mul 2),
      integral_const_mul]
    nlinarith [show C_var * Real.log (N : ℝ) =
      4 * Real.log (N : ℝ) + 2 * ((4 * (k : ℝ) + K₁ + 11 * K₂) * Real.log (N : ℝ)) by
      dsimp only [C_var]; ring]
  have hvar_csaki : ∀ N : ℕ, 16 ≤ N →
      ∫ ω, (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * (ξ n ω - ∫ ω', ξ n ω' ∂P)) ^ 2 ∂P ≤
        (4 * C_var) * Real.log (N : ℝ) ^ 2 * Real.log (Real.log (N : ℝ)) ^ (-(1 + 1 : ℝ)) := by
    intro N hN16
    have hlogN_gt1 : 1 < Real.log (N : ℝ) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr
        (by have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
            linarith [Real.exp_one_lt_d9])
    have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlogN_gt1
    have hloglog_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
    have hloglog_sq : Real.log (Real.log (N : ℝ)) ^ 2 ≤ 4 * Real.log (N : ℝ) := by
      have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogN_pos)
      rw [Real.sqrt_eq_rpow, Real.log_rpow hlogN_pos, ← Real.sqrt_eq_rpow] at hl
      have hle : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by linarith
      exact (pow_le_pow_left₀ hloglog_pos.le hle 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hlogN_pos.le]; norm_num)
    have hlog_comp : Real.log (N : ℝ) ≤
        4 * Real.log (N : ℝ) ^ 2 * Real.log (Real.log (N : ℝ)) ^ (-(1 + 1 : ℝ)) := by
      rw [show -(1 + 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hloglog_pos.le,
        Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hloglog_pos 2)]
      nlinarith
    calc ∫ ω, (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * (ξ n ω - ∫ ω', ξ n ω' ∂P)) ^ 2 ∂P
        ≤ C_var * Real.log (N : ℝ) := hvar_log N (by omega)
      _ ≤ C_var * (4 * Real.log (N : ℝ) ^ 2 * Real.log (Real.log (N : ℝ)) ^ (-(1 + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_comp hC_var_pos.le
      _ = (4 * C_var) * Real.log (N : ℝ) ^ 2 *
            Real.log (Real.log (N : ℝ)) ^ (-(1 + 1 : ℝ)) := by ring
  have hcsaki := lemma_3_2_csaki_gonchigdanzan hξ_meas zero_lt_one hξ_bd
    (by positivity : 0 < 4 * C_var) zero_lt_one (N₀ := 16) hvar_csaki
  have hdet := tendsto_log_harmonic_sum_of_tendsto hlim
  filter_upwards [hcsaki] with ω hω
  have hsum_add : Tendsto (fun N : ℕ ↦
      ((1 / Real.log (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * (ξ n ω - ∫ ω', ξ n ω' ∂P)) +
      ((1 / Real.log (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * P.real (A n)))
      atTop (𝓝 (0 + L)) := hω.add hdet
  rw [zero_add] at hsum_add
  refine hsum_add.congr fun N ↦ ?_
  simp_rw [hη_mean]; dsimp only [ξ]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ by ring

private theorem tendsto_ae_log_avg_orderStat_family_sum_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {ι : Type} [Finite ι] {k : ℕ} (hk : 1 ≤ k)
    (rk : ι → ℕ) (hrk : ∀ j : ι, 1 ≤ rk j ∧ rk j ≤ k)
    (x : ι → ℝ) (y L : ℝ)
    (hlim : Tendsto (fun n : ℕ ↦ P.real {ω |
      (∀ j : ι, a n * (kthMax X n (rk j) ω - b n) ≤ x j) ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}) atTop (𝓝 L)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (1 / Real.log (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) *
          ({ω' | (∀ j : ι, a n * (kthMax X n (rk j) ω' - b n) ≤ x j) ∧
            partialSum X n ω' / Real.sqrt (n : ℝ) ≤ y}).indicator (fun _ ↦ (1 : ℝ)) ω)
      atTop (𝓝 L) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨_, _, ha_pos_inv, _⟩ := inMaxDomainOfAttractionAlong_iff.mp h.maxDomain
  obtain ⟨C₂, hC₂_pos, hcov⟩ := abs_cov_indicator_orderStat_family_sum_le h
  let u : ℕ → ι → ℝ := fun n j ↦ threshold a b n (x j)
  let A : ℕ → Set Ω := fun n ↦
    {ω | (∀ j : ι, kthMax X n (rk j) ω ≤ u n j) ∧ partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}
  have heq_set : ∀ n : ℕ, 1 ≤ n →
      {ω | (∀ j : ι, a n * (kthMax X n (rk j) ω - b n) ≤ x j) ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} = A n := fun n hn ↦ by
    have ha_pos : 0 < a n := inv_pos.mp (ha_pos_inv n hn)
    ext ω; simp only [A, u, Set.mem_ofPred_eq, mul_sub_le_iff_le_threshold ha_pos]
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    measurableSet_forall_le_and_le (fun j ↦ measurable_kthMax h.measurable n (rk j)) (u n)
      ((Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ h.measurable i).div_const _) y
  have hlim_A : Tendsto (fun n : ℕ ↦ P.real (A n)) atTop (𝓝 L) :=
    hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by rw [heq_set n hn])
  have hae_A := tendsto_ae_log_avg_of_cov_bound hA_meas hk
    (by positivity : 0 ≤ 2 * (Fintype.card ι : ℝ) * (k : ℝ)) hC₂_pos.le
    (fun m n hm hmkn ↦ (hcov k hk rk hrk u y m n hm hmkn).trans_eq (by ring)) hlim_A
  filter_upwards [hae_A] with ω hω
  refine hω.congr fun N ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [heq_set n (Finset.mem_Icc.mp hn).1]

/-- Almost-sure logarithmic Cesàro convergence for the joint `k` largest order statistics and
normalized partial sum (`\label{eq2.4}` in Theorem 3.1): whenever the joint probabilities
`P.real {ω | (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω - b n) ≤ x j) ∧
  partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}` converge to `L`, the logarithmic indicator average
converges to `L` `P`-almost surely. -/
theorem tendsto_ae_log_avg_k_largest_sum_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {k : ℕ} (hk : 1 ≤ k)
    (x : Fin k → ℝ) (y L : ℝ)
    (hlim : Tendsto (fun n : ℕ ↦ P.real {ω |
      (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω - b n) ≤ x j) ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}) atTop (𝓝 L)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (1 / Real.log (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) *
          ({ω' | (∀ j : Fin k, a n * (kthMax X n (j.1 + 1) ω' - b n) ≤ x j) ∧
            partialSum X n ω' / Real.sqrt (n : ℝ) ≤ y}).indicator (fun _ ↦ (1 : ℝ)) ω)
      atTop (𝓝 L) :=
  tendsto_ae_log_avg_orderStat_family_sum_of_tendsto h hk (fun j : Fin k ↦ j.1 + 1)
    (fun j ↦ ⟨by omega, by omega⟩) x y L hlim

/-- Almost-sure logarithmic Cesàro convergence for the `k`-th largest order statistic and
normalized partial sum (`\label{eq2.3}` in Theorem 3.1): whenever
`P.real {ω | a n * (kthMax X n k ω - b n) ≤ x ∧ partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} → L`,
the logarithmic indicator average converges to `L` `P`-almost surely. -/
theorem tendsto_ae_log_avg_kthMax_sum_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {k : ℕ} (hk : 1 ≤ k)
    (x y L : ℝ)
    (hlim : Tendsto (fun n : ℕ ↦ P.real {ω |
      a n * (kthMax X n k ω - b n) ≤ x ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}) atTop (𝓝 L)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (1 / Real.log (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) *
          ({ω' | a n * (kthMax X n k ω' - b n) ≤ x ∧
            partialSum X n ω' / Real.sqrt (n : ℝ) ≤ y}).indicator (fun _ ↦ (1 : ℝ)) ω)
      atTop (𝓝 L) := by
  have heq : ∀ n : ℕ, {ω | (∀ _ : Unit, a n * (kthMax X n k ω - b n) ≤ x) ∧
      partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} =
      {ω | a n * (kthMax X n k ω - b n) ≤ x ∧
        partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} := fun _ ↦ by ext ω; simp
  simpa only [heq] using tendsto_ae_log_avg_orderStat_family_sum_of_tendsto h hk (fun _ : Unit ↦ k)
    (fun _ ↦ ⟨hk, le_rfl⟩) (fun _ : Unit ↦ x) y L (by simpa only [heq] using hlim)

end Papers.arxiv_2312_09499
