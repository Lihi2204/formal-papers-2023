module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2310_07039.ConvergenceRate
public import Papers.arxiv_2310_07039.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2310_07039.TechnicalLemmas

/-!
# Online Learning: Asymptotic Pointwise Convergence (Section 4)

Asymptotic convergence in probability and in $p$-th moment ($p \ge 1$) for Lipschitz interpolation
predictors and worst-case feasible systems set envelopes in the causal online / non-linear
autoregressive exogenous (NARX) setting of Section 4 (Corollary 4.1 and its
worst-case bound remark).

## Main declarations

- `Papers.arxiv_2310_07039.prob_online_goodHit_badNoise_le`: stopped supermartingale tail
  bound for causal adapted hitting events and conditionally independent future noise.
- `Papers.arxiv_2310_07039.online_prob_convergence`,
  `Papers.arxiv_2310_07039.online_moment_convergence`: pointwise online convergence in
  probability and in $p$-th moment ($1 \le p$) for `lipschitzInterp`.
- `Papers.arxiv_2310_07039.altLipschitzCeiling_online_convergence`,
  `Papers.arxiv_2310_07039.altLipschitzFloor_online_convergence`: analogous online moment
  convergence for the worst-case upper and lower predictors.
- `Papers.arxiv_2310_07039.narxOutput`, `Papers.arxiv_2310_07039.narxState`: causal NARX
  state-output trajectory $y_n = f(x_n) + e_n$, $x_n = (y_{n-d_y}, \dots, y_{n-1}, u_{n-d_u},
  \dots, u_n)$.
- `Papers.arxiv_2310_07039.cor_online_narx`,
  `Papers.arxiv_2310_07039.cor_online_narx_altCeiling`,
  `Papers.arxiv_2310_07039.cor_online_narx_altFloor`: explicit NARX specialization
  (Corollary 4.1).

## Source correspondence

- Corollary 4.1 (`autosam.tex:479-512`): `online_prob_convergence`,
  `online_moment_convergence`, `altLipschitzCeiling_online_convergence`,
  `altLipschitzFloor_online_convergence`, `cor_online_narx`.

## Formalization Notes

Because $\lim_{n \to \infty} \sup_{f \in \overline{\mathrm{Lip}}(L^*, \mathfrak{d}, M^*)}$
$\mathbb{E}[\dots]$ fails when the horizon `n` precedes `f` inside `sup_f` (`Errata.lean`,
`cor_online_uniform_sup_counterexample`), theorems here quantify over each fixed
$f \in \overline{\mathrm{Lip}}(L^*, \mathfrak{d}, M^*)$ outside the `n → ∞` limit.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07039

/-! ### Stopped Supermartingale Bound for Adapted Hits and Future Noise -/

section OnlineSupermartingale

private def onlineHitCount {Ω : Type*} (A : ℕ → Set Ω) [∀ k, DecidablePred (· ∈ A k)]
    (k : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range k).filter fun i ↦ ω ∈ A i).card

private lemma onlineHitCount_zero {Ω : Type*} (A : ℕ → Set Ω) [∀ k, DecidablePred (· ∈ A k)]
    (ω : Ω) : onlineHitCount A 0 ω = 0 := by
  simp [onlineHitCount]

private lemma onlineHitCount_succ {Ω : Type*} (A : ℕ → Set Ω) [∀ k, DecidablePred (· ∈ A k)]
    (k : ℕ) (ω : Ω) :
    onlineHitCount A (k + 1) ω =
      if ω ∈ A k then onlineHitCount A k ω + 1 else onlineHitCount A k ω := by
  dsimp [onlineHitCount]
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_of_notMem fun hm ↦
      (lt_irrefl k) (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
  · rfl

private lemma measurable_onlineHitCount {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet[ℱ k] (A k))
    [∀ k, DecidablePred (· ∈ A k)] :
    ∀ m k : ℕ, m ≤ k → Measurable[ℱ k] (onlineHitCount A m)
  | 0, k, _ => by
    have heq : onlineHitCount A 0 = fun _ ↦ 0 := funext (onlineHitCount_zero A)
    rw [heq]
    exact measurable_const
  | m + 1, k, hmk => by
    have heq : onlineHitCount A (m + 1) =
        fun ω ↦ if ω ∈ A m then onlineHitCount A m ω + 1 else onlineHitCount A m ω :=
      funext (onlineHitCount_succ A m)
    rw [heq]
    have ih := measurable_onlineHitCount ℱ hA m k (by omega)
    have hAm : MeasurableSet[ℱ k] (A m) := ℱ.mono (by omega) _ (hA m)
    exact Measurable.ite hAm (measurable_from_top.comp ih) ih

private noncomputable def supermartingaleProcess {Ω : Type*} (A : ℕ → Set Ω)
    [∀ k, DecidablePred (· ∈ A k)] (e : ℕ → Ω → ℝ) (T : Set ℝ) (q : ℝ) (K : ℕ) :
    ℕ → Ω → ℝ
  | 0, _ => 1
  | k + 1, ω =>
    if onlineHitCount A k ω < K ∧ ω ∈ A k then
      supermartingaleProcess A e T q K k ω * (Tᶜ.indicator (fun _ ↦ (1 - q)⁻¹) (e k ω))
    else supermartingaleProcess A e T q K k ω

private lemma supermartingaleProcess_nonneg {Ω : Type*} (A : ℕ → Set Ω)
    [∀ k, DecidablePred (· ∈ A k)] (e : ℕ → Ω → ℝ) (T : Set ℝ) {q : ℝ} (hq : q < 1) (K : ℕ) :
    ∀ k ω, 0 ≤ supermartingaleProcess A e T q K k ω
  | 0, _ => zero_le_one
  | k + 1, ω => by
    dsimp [supermartingaleProcess]
    split_ifs
    · refine mul_nonneg (supermartingaleProcess_nonneg A e T hq K k ω) ?_
      exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (sub_nonneg.mpr hq.le)) _
    · exact supermartingaleProcess_nonneg A e T hq K k ω

private lemma supermartingaleProcess_le_pow {Ω : Type*} (A : ℕ → Set Ω)
    [∀ k, DecidablePred (· ∈ A k)] (e : ℕ → Ω → ℝ) (T : Set ℝ) {q : ℝ} (hq₀ : 0 ≤ q)
    (hq₁ : q < 1) (K : ℕ) :
    ∀ k ω, supermartingaleProcess A e T q K k ω ≤ (1 - q)⁻¹ ^ k
  | 0, _ => by simp [supermartingaleProcess]
  | k + 1, ω => by
    have hinv_ge : 1 ≤ (1 - q)⁻¹ := one_le_inv₀ (sub_pos.mpr hq₁) |>.mpr (by linarith)
    have hinv_nn : 0 ≤ (1 - q)⁻¹ := by linarith
    have ih := supermartingaleProcess_le_pow A e T hq₀ hq₁ K k ω
    dsimp [supermartingaleProcess]
    split_ifs
    · have hind : Tᶜ.indicator (fun _ ↦ (1 - q)⁻¹) (e k ω) ≤ (1 - q)⁻¹ := by
        by_cases hm : e k ω ∈ Tᶜ
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm]; exact hinv_nn
      calc
        supermartingaleProcess A e T q K k ω * Tᶜ.indicator (fun _ ↦ (1 - q)⁻¹) (e k ω)
            ≤ (1 - q)⁻¹ ^ k * (1 - q)⁻¹ := mul_le_mul ih hind
              (Set.indicator_nonneg (fun _ _ ↦ hinv_nn) _) (pow_nonneg hinv_nn k)
        _ = (1 - q)⁻¹ ^ (k + 1) := (pow_succ (1 - q)⁻¹ k).symm
    · calc
        supermartingaleProcess A e T q K k ω ≤ (1 - q)⁻¹ ^ k := ih
        _ = (1 - q)⁻¹ ^ k * 1 := (mul_one _).symm
        _ ≤ (1 - q)⁻¹ ^ k * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hinv_ge (pow_nonneg hinv_nn k)
        _ = (1 - q)⁻¹ ^ (k + 1) := (pow_succ (1 - q)⁻¹ k).symm

private lemma measurable_supermartingaleProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet[ℱ k] (A k))
    [∀ k, DecidablePred (· ∈ A k)] {e : ℕ → Ω → ℝ}
    (he : ∀ k, Measurable[ℱ (k + 1)] (e k)) {T : Set ℝ} (hT : MeasurableSet T)
    (q : ℝ) (K : ℕ) :
    ∀ k, Measurable[ℱ k] (supermartingaleProcess A e T q K k)
  | 0 => measurable_const
  | k + 1 => by
    have ih := (measurable_supermartingaleProcess ℱ hA he hT q K k).mono
      (ℱ.mono (Nat.le_succ k)) le_rfl
    have hhit := (measurable_onlineHitCount ℱ hA k k le_rfl).mono
      (ℱ.mono (Nat.le_succ k)) le_rfl
    have hG_hit : MeasurableSet[ℱ (k + 1)] {ω | onlineHitCount A k ω < K} :=
      hhit (measurableSet_lt measurable_id measurable_const)
    have hG_A : MeasurableSet[ℱ (k + 1)] (A k) := ℱ.mono (Nat.le_succ k) _ (hA k)
    have hG : MeasurableSet[ℱ (k + 1)] {ω | onlineHitCount A k ω < K ∧ ω ∈ A k} :=
      hG_hit.inter hG_A
    have hind : Measurable[ℱ (k + 1)] (fun ω ↦ Tᶜ.indicator (fun _ ↦ (1 - q)⁻¹) (e k ω)) :=
      (measurable_const.indicator hT.compl).comp (he k)
    change Measurable[ℱ (k + 1)] (fun ω ↦
      if onlineHitCount A k ω < K ∧ ω ∈ A k then
        supermartingaleProcess A e T q K k ω * Tᶜ.indicator (fun _ ↦ (1 - q)⁻¹) (e k ω)
      else supermartingaleProcess A e T q K k ω)
    exact Measurable.ite hG (ih.mul hind) ih

private lemma supermartingaleProcess_eq_pow_of_no_T {Ω : Type*} (A : ℕ → Set Ω)
    [∀ k, DecidablePred (· ∈ A k)] (e : ℕ → Ω → ℝ) (T : Set ℝ) (q : ℝ) (K : ℕ) :
    ∀ k ω, (∀ i ∈ (Finset.range k).filter fun j ↦ ω ∈ A j, e i ω ∉ T) →
      supermartingaleProcess A e T q K k ω = (1 - q)⁻¹ ^ min K (onlineHitCount A k ω)
  | 0, ω, _ => by simp [supermartingaleProcess, onlineHitCount_zero]
  | k + 1, ω, hno => by
    have hno_k : ∀ i ∈ (Finset.range k).filter fun j ↦ ω ∈ A j, e i ω ∉ T := fun i hi ↦
      hno i (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans
          (Nat.lt_succ_self k)), (Finset.mem_filter.mp hi).2⟩)
    have ih := supermartingaleProcess_eq_pow_of_no_T A e T q K k ω hno_k
    rw [onlineHitCount_succ]
    dsimp [supermartingaleProcess]
    by_cases hAk : ω ∈ A k
    · have hek : e k ω ∈ Tᶜ :=
        hno k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hAk⟩)
      by_cases hlt : onlineHitCount A k ω < K
      · simp only [hlt, hAk, and_self, ↓reduceIte, ih, Set.indicator_of_mem hek, ← pow_succ]
        congr 1
        omega
      · simp only [hlt, false_and, ↓reduceIte, hAk, ih]
        congr 1
        omega
    · simp only [hAk, and_false, ↓reduceIte, ih]

/-- **Stopped supermartingale bound for causal online learning**: if `ℱ` is a filtration, `A k`
is `ℱ k`-measurable, `e k` is `ℱ (k + 1)`-measurable and independent of `ℱ k`, and
`P(e k ∈ T) ≥ q ≥ 0`, then at any horizon `n`, the probability that `A` occurs at least `K` times
without `e i` ever hitting `T` at those occurrence times is at most `(1 - q) ^ K`. -/
lemma prob_online_goodHit_badNoise_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet[ℱ k] (A k))
    [∀ k, DecidablePred (· ∈ A k)]
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {T : Set ℝ} (hT : MeasurableSet T)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq_le : ∀ k, q ≤ P.real {ω | e k ω ∈ T})
    (n K : ℕ) :
    P.real {ω | K ≤ ((Finset.range n).filter fun i ↦ ω ∈ A i).card ∧
        ∀ i ∈ (Finset.range n).filter fun i ↦ ω ∈ A i, e i ω ∉ T} ≤
      (1 - q) ^ K := by
  have hq₁ : q ≤ 1 := (hq_le 0).trans measureReal_le_one
  rcases eq_or_lt_of_le hq₁ with rfl | hq_lt
  · rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · simp [measureReal_le_one]
    · have hsub : {ω | K ≤ ((Finset.range n).filter fun i ↦ ω ∈ A i).card ∧
          ∀ i ∈ (Finset.range n).filter fun i ↦ ω ∈ A i, e i ω ∉ T} ⊆
          ⋃ i ∈ Finset.range n, {ω | e i ω ∉ T} := by
        intro ω ⟨hK, hno⟩
        have hne : ((Finset.range n).filter fun i ↦ ω ∈ A i).Nonempty :=
          Finset.card_pos.mp (lt_of_lt_of_le hK_pos hK)
        obtain ⟨i, hi⟩ := hne
        exact Set.mem_iUnion₂.mpr ⟨i, (Finset.mem_filter.mp hi).1, hno i hi⟩
      have hzero : ∀ i, P.real {ω | e i ω ∉ T} = 0 := fun i ↦ by
        have hm : MeasurableSet {ω | e i ω ∈ T} := (he_meas i).mono (ℱ.le (i + 1)) le_rfl hT
        have hcomp : {ω | e i ω ∉ T} = {ω | e i ω ∈ T}ᶜ := rfl
        rw [hcomp, measureReal_compl hm, probReal_univ]
        have h1 : P.real {ω | e i ω ∈ T} = 1 := le_antisymm measureReal_le_one (hq_le i)
        linarith
      refine (measureReal_mono hsub (measure_ne_top P _)).trans ?_
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      simp [hzero]
  · let M := supermartingaleProcess A e T q K
    have hM_nn : ∀ k ω, 0 ≤ M k ω := supermartingaleProcess_nonneg A e T hq_lt K
    have hM_meas : ∀ k, Measurable[ℱ k] (M k) :=
      measurable_supermartingaleProcess ℱ hA he_meas hT q K
    have hM_int : ∀ k, Integrable (M k) P := fun k ↦ by
      refine Integrable.mono' (integrable_const ((1 - q)⁻¹ ^ k))
        ((hM_meas k).mono (ℱ.le k) le_rfl).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hM_nn k ω)]
      exact supermartingaleProcess_le_pow A e T hq₀ hq_lt K k ω
    have hM_step : ∀ k, ∫ ω, M (k + 1) ω ∂P ≤ ∫ ω, M k ω ∂P := fun k ↦ by
      let G : Set Ω := {ω | onlineHitCount A k ω < K ∧ ω ∈ A k}
      have hG_Fk : MeasurableSet[ℱ k] G :=
        ((measurable_onlineHitCount ℱ hA k k le_rfl)
          (measurableSet_lt measurable_id measurable_const)).inter (hA k)
      have hG : MeasurableSet G := ℱ.le k _ hG_Fk
      let g : Ω → ℝ := fun ω ↦ Tᶜ.indicator (fun _ ↦ (1 - q)⁻¹) (e k ω)
      have hg_comap : Measurable[MeasurableSpace.comap (e k) inferInstance] g :=
        (measurable_const.indicator hT.compl).comp (Measurable.of_comap_le le_rfl)
      have hg_m : Measurable g :=
        (measurable_const.indicator hT.compl).comp ((he_meas k).mono (ℱ.le (k + 1)) le_rfl)
      have hg_int : Integrable g P := by
        refine Integrable.mono' (integrable_const (1 - q)⁻¹) hg_m.aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        have hinv_nn : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hq_lt).le
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hinv_nn) _)]
        by_cases hm : e k ω ∈ Tᶜ <;> simp [hm, hinv_nn]
      let f_ind : Ω → ℝ := G.indicator (M k)
      have hf_Fk : Measurable[ℱ k] f_ind := (hM_meas k).indicator hG_Fk
      have hf_int : Integrable f_ind P := (hM_int k).indicator hG
      have hindep_fg : f_ind ⟂ᵢ[P] g := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le (he_indep k)
          (measurable_iff_comap_le.mp hf_Fk) (measurable_iff_comap_le.mp hg_comap)
      have hprod_int : ∫ ω, f_ind ω * g ω ∂P = (∫ ω, f_ind ω ∂P) * (∫ ω, g ω ∂P) :=
        hindep_fg.integral_fun_mul_eq_mul_integral
          hf_int.aestronglyMeasurable hg_int.aestronglyMeasurable
      have hg_exp : ∫ ω, g ω ∂P ≤ 1 := by
        have hcomp_eq : g = (e k ⁻¹' Tᶜ).indicator fun _ ↦ (1 - q)⁻¹ := by
          ext ω
          dsimp [g]
          by_cases h : e k ω ∈ T <;> simp [h]
        have hpre_meas : MeasurableSet (e k ⁻¹' Tᶜ) :=
          ((he_meas k).mono (ℱ.le (k + 1)) le_rfl) hT.compl
        have hT_meas : MeasurableSet {ω | e k ω ∈ T} :=
          ((he_meas k).mono (ℱ.le (k + 1)) le_rfl) hT
        have hcompl_eq : P.real (e k ⁻¹' Tᶜ) = 1 - P.real {ω | e k ω ∈ T} := by
          have heq : e k ⁻¹' Tᶜ = {ω | e k ω ∈ T}ᶜ := rfl
          rw [heq, measureReal_compl hT_meas, probReal_univ]
        rw [hcomp_eq, integral_indicator hpre_meas, setIntegral_const, smul_eq_mul,
          hcompl_eq, mul_comm]
        have h1sub : 0 < 1 - q := sub_pos.mpr hq_lt
        have hle : (1 - q)⁻¹ * (1 - P.real {ω | e k ω ∈ T}) ≤ (1 - q)⁻¹ * (1 - q) :=
          mul_le_mul_of_nonneg_left (by linarith [hq_le k]) (inv_nonneg.mpr h1sub.le)
        rwa [inv_mul_cancel₀ h1sub.ne'] at hle
      have hsplit : M (k + 1) = fun ω ↦ Gᶜ.indicator (M k) ω + f_ind ω * g ω := by
        ext ω
        dsimp [M, supermartingaleProcess, f_ind, g]
        by_cases hω : onlineHitCount A k ω < K ∧ ω ∈ A k
        · have hωG : ω ∈ G := hω
          simp [hω, hωG, Set.indicator_of_mem, Set.indicator_of_notMem]
        · have hωG : ω ∉ G := hω
          simp [hω, hωG, Set.indicator_of_mem, Set.indicator_of_notMem]
      have hGc_int : Integrable (Gᶜ.indicator (M k)) P := (hM_int k).indicator hG.compl
      have hfg_int : Integrable (fun ω ↦ f_ind ω * g ω) P :=
        hindep_fg.integrable_mul hf_int hg_int
      have hf_nn : 0 ≤ ∫ ω, f_ind ω ∂P :=
        integral_nonneg fun ω ↦ Set.indicator_nonneg (fun ω' _ ↦ hM_nn k ω') ω
      have hsum_eq : (fun ω ↦ Gᶜ.indicator (M k) ω + f_ind ω) = M k := by
        ext ω
        by_cases hω : ω ∈ G
        · simp [f_ind, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω),
            Set.indicator_of_mem hω]
        · simp [f_ind, Set.indicator_of_mem (Set.mem_compl hω), Set.indicator_of_notMem hω]
      calc
        ∫ ω, M (k + 1) ω ∂P
            = (∫ ω, Gᶜ.indicator (M k) ω ∂P) + ∫ ω, f_ind ω * g ω ∂P := by
              rw [hsplit, integral_add hGc_int hfg_int]
        _ = (∫ ω, Gᶜ.indicator (M k) ω ∂P) + (∫ ω, f_ind ω ∂P) * ∫ ω, g ω ∂P := by
              rw [hprod_int]
        _ ≤ (∫ ω, Gᶜ.indicator (M k) ω ∂P) + (∫ ω, f_ind ω ∂P) * 1 := by
              gcongr
        _ = ∫ ω, (Gᶜ.indicator (M k) ω + f_ind ω) ∂P := by
              rw [mul_one, ← integral_add hGc_int hf_int]
        _ = ∫ ω, M k ω ∂P := by rw [hsum_eq]
    have hM_le_one : ∫ ω, M n ω ∂P ≤ 1 := by
      have hdec : ∀ k, ∫ ω, M k ω ∂P ≤ ∫ ω, M 0 ω ∂P := by
        intro k
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact (hM_step k).trans ih
      calc
        ∫ ω, M n ω ∂P ≤ ∫ ω, M 0 ω ∂P := hdec n
        _ = 1 := by simp [M, supermartingaleProcess]
    let S : Set Ω := {ω | (1 - q)⁻¹ ^ K ≤ M n ω}
    have hS_meas : MeasurableSet S :=
      ((hM_meas n).mono (ℱ.le n) le_rfl) measurableSet_Ici
    have hE_sub_S : {ω | K ≤ ((Finset.range n).filter fun i ↦ ω ∈ A i).card ∧
        ∀ i ∈ (Finset.range n).filter fun i ↦ ω ∈ A i, e i ω ∉ T} ⊆ S := by
      intro ω ⟨hK, hno⟩
      change (1 - q)⁻¹ ^ K ≤ M n ω
      have heq := supermartingaleProcess_eq_pow_of_no_T A e T q K n ω hno
      change M n ω = (1 - q)⁻¹ ^ min K (onlineHitCount A n ω) at heq
      have hK' : K ≤ onlineHitCount A n ω := hK
      rw [heq, Nat.min_eq_left hK']
    have h1sub_pos : 0 < 1 - q := sub_pos.mpr hq_lt
    have hpow_pos : 0 < (1 - q)⁻¹ ^ K := pow_pos (inv_pos.mpr h1sub_pos) K
    have hmarkov : (1 - q)⁻¹ ^ K * P.real S ≤ ∫ ω, M n ω ∂P := by
      calc
        (1 - q)⁻¹ ^ K * P.real S = ∫ _ in S, (1 - q)⁻¹ ^ K ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in S, M n ω ∂P :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P S))
            (hM_int n).integrableOn hS_meas fun ω hω ↦ hω
        _ ≤ ∫ ω, M n ω ∂P :=
          setIntegral_le_integral (hM_int n) (ae_of_all _ (hM_nn n))
    have hS_le : P.real S ≤ (1 - q) ^ K := by
      have h1 : (1 - q)⁻¹ ^ K * P.real S ≤ 1 := hmarkov.trans hM_le_one
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg h1sub_pos.le K)
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h1sub_pos.ne', one_pow, one_mul, mul_one] at h2
      exact h2
    exact (measureReal_mono hE_sub_S (measure_ne_top P _)).trans hS_le

end OnlineSupermartingale

/-! ### Pointwise Online Convergence (Corollary 4.1) -/

section OnlineConvergence

private lemma integrable_sum_range_online {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ k, Integrable (f k) P) :
    ∀ n : ℕ, Integrable (fun ω ↦ ∑ k ∈ Finset.range n, f k ω) P
  | 0 => by simp
  | n + 1 => by
    have hadd : (fun ω ↦ ∑ k ∈ Finset.range (n + 1), f k ω) =
        (fun ω ↦ (∑ k ∈ Finset.range n, f k ω) + f n ω) :=
      funext fun ω ↦ Finset.sum_range_succ (fun k ↦ f k ω) n
    rw [hadd]
    exact (integrable_sum_range_online hf n).add (hf n)

private lemma integral_sum_range_online {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ k, Integrable (f k) P) :
    ∀ n : ℕ, ∫ ω, (∑ k ∈ Finset.range n, f k ω) ∂P = ∑ k ∈ Finset.range n, ∫ ω, f k ω ∂P
  | 0 => by simp
  | n + 1 => by
    simp only [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range_online hf n) (hf n), integral_sum_range_online hf n]

private lemma tendsto_sum_finset_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun n ↦ ∑ b ∈ insert a s, f b n) = fun n ↦ f a n + ∑ b ∈ s, f b n := by
      ext n
      exact Finset.sum_insert ha
    rw [hsum]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma sum_indicator_onlineHit_lt_le {Ω : Type*} (A : ℕ → Ω → Prop)
    [∀ k ω, Decidable (A k ω)] (K N : ℕ) (ω : Ω) :
    (∑ n ∈ Finset.range N,
        ({ω' | A (n + 1) ω' ∧ ((Finset.range (n + 1)).filter fun i ↦ A i ω').card < K}.indicator
          (fun _ ↦ (1 : ℝ)) ω)) ≤ K := by
  let S : Finset ℕ := (Finset.range N).filter fun n ↦
    A (n + 1) ω ∧ ((Finset.range (n + 1)).filter fun i ↦ A i ω).card < K
  have hsum : (∑ n ∈ Finset.range N,
      ({ω' | A (n + 1) ω' ∧ ((Finset.range (n + 1)).filter fun i ↦ A i ω').card < K}.indicator
        (fun _ ↦ (1 : ℝ)) ω)) = (S.card : ℝ) := by
    have hstep : ∀ n : ℕ,
        ({ω' | A (n + 1) ω' ∧ ((Finset.range (n + 1)).filter fun i ↦ A i ω').card < K}.indicator
          (fun _ ↦ (1 : ℝ)) ω) =
        if A (n + 1) ω ∧ ((Finset.range (n + 1)).filter fun i ↦ A i ω).card < K then 1 else 0 :=
      fun n ↦ Set.indicator_apply _ _ _
    simp_rw [hstep, Finset.sum_boole, S]
  rw [hsum]
  exact_mod_cast (by
    by_cases hS : S.Nonempty
    · let nMax := S.max' hS
      have hnMax_mem : nMax ∈ S := Finset.max'_mem S hS
      have hcard_lt : ((Finset.range (nMax + 1)).filter fun i ↦ A i ω).card < K :=
        (Finset.mem_filter.mp hnMax_mem).2.2
      let H := (Finset.range (nMax + 1)).filter fun i ↦ A i ω
      change H.card < K at hcard_lt
      have hinj : ∀ n ∈ S.erase nMax, n + 1 ∈ H := fun n hn ↦ by
        have hne : n ≠ nMax := (Finset.mem_erase.mp hn).1
        have hnS : n ∈ S := (Finset.mem_erase.mp hn).2
        have hle : n ≤ nMax := Finset.le_max' S n hnS
        have hlt : n < nMax := lt_of_le_of_ne hle hne
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hnS).2.1⟩
      have hcard_er : (S.erase nMax).card ≤ H.card :=
        Finset.card_le_card_of_injOn (fun n ↦ n + 1) hinj fun a _ b _ hab ↦ by
          dsimp at hab
          omega
      have hcard_S : S.card = (S.erase nMax).card + 1 :=
        (Finset.card_erase_add_one hnMax_mem).symm
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp : S.card ≤ K)

private lemma tendsto_prob_online_badVisit_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet[ℱ k] (A k))
    [∀ k, DecidablePred (· ∈ A k)] (K : ℕ) :
    Tendsto (fun n ↦ P.real {ω | ω ∈ A (n + 1) ∧
        ((Finset.range (n + 1)).filter fun i ↦ ω ∈ A i).card < K})
      atTop (𝓝 0) := by
  let E : ℕ → Set Ω := fun n ↦ A (n + 1) ∩ {ω | onlineHitCount A (n + 1) ω < K}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ by
    have h1 : MeasurableSet (A (n + 1)) := ℱ.le (n + 1) _ (hA (n + 1))
    have h2 : MeasurableSet {ω | onlineHitCount A (n + 1) ω < K} :=
      ((measurable_onlineHitCount ℱ hA (n + 1) (n + 1) le_rfl).mono (ℱ.le (n + 1)) le_rfl)
        (measurableSet_lt measurable_id measurable_const)
    exact h1.inter h2
  have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, P.real (E n) ≤ (K : ℝ) := fun N ↦ by
    have h_ind_eq : ∀ n, P.real (E n) = ∫ ω, (E n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := fun n ↦ by
      rw [integral_indicator (hE_meas n), setIntegral_const, smul_eq_mul, mul_one]
    simp_rw [h_ind_eq]
    rw [← integral_sum_range_online fun n ↦ (integrable_const (1 : ℝ)).indicator (hE_meas n)]
    calc
      ∫ ω, (∑ n ∈ Finset.range N, (E n).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P
          ≤ ∫ _, (K : ℝ) ∂P := by
            refine integral_mono
              (integrable_sum_range_online (fun n ↦ (integrable_const _).indicator (hE_meas n)) N)
              (integrable_const _) fun ω ↦ ?_
            exact sum_indicator_onlineHit_lt_le (fun k ω' ↦ ω' ∈ A k) K N ω
      _ = (K : ℝ) := by simp
  exact (summable_of_sum_range_le (fun _ ↦ measureReal_nonneg) hsum_le).tendsto_atTop_zero

private lemma measureReal_mono_ae_online {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {A B C : Set Ω}
    (hC : ∀ᵐ ω ∂P, ω ∈ C) (hsub : ∀ ω, ω ∈ A → ω ∈ C → ω ∈ B) :
    P.real A ≤ P.real B := by
  have hA : A ⊆ B ∪ Cᶜ := fun ω hωA ↦ by
    by_cases hωC : ω ∈ C
    · exact Or.inl (hsub ω hωA hωC)
    · exact Or.inr hωC
  have hnull : P Cᶜ = 0 := ae_iff.mp hC
  calc
    P.real A ≤ P.real (B ∪ Cᶜ) := measureReal_mono hA (measure_ne_top P _)
    _ ≤ P.real B + P.real Cᶜ := measureReal_union_le B Cᶜ
    _ = P.real B := by simp [Measure.real, hnull]

private lemma online_pred_prob_convergence {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set X} (htb : TotallyBounded 𝓧_bnd) (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {e₁ e₂ : ℝ} (hae_e : ∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc e₁ e₂)
    {epsbar : ℝ} (heps : 0 < epsbar)
    (htail_lo : ∀ δ ∈ Set.Ioo 0 epsbar, ∃ q > 0, ∀ k, q ≤ P.real {ω | e k ω < e₁ + δ})
    (htail_hi : ∀ δ ∈ Set.Ioo 0 epsbar, ∃ q > 0, ∀ k, q ≤ P.real {ω | e₂ - δ < e k ω})
    (Lstar L : ℝ) (hLstar : 0 ≤ Lstar) (hL : Lstar ≤ L)
    (f : X → ℝ)
    (pred : (I : Finset ℕ) → I.Nonempty → (ℕ → X) → (ℕ → ℝ) → ℝ → X → ℝ)
    (hloc : ∀ (I J : Finset ℕ) (hJ : J.Nonempty) (hJI : J ⊆ I)
      (s₀ : ℕ → X) (e₀ : ℕ → ℝ) (δ r : ℝ),
      (∀ i ∈ I, e₀ i ∈ Set.Icc e₁ e₂) → (∀ i ∈ I, s₀ i ∈ 𝓧_bnd) →
      (∃ i_lo ∈ J, e₀ i_lo < e₁ + δ) → (∃ i_hi ∈ J, e₂ - δ < e₀ i_hi) →
      ∀ (x₀ b : X), x₀ ∈ 𝓧_bnd →
        dist x₀ b < r → (∀ i ∈ J, dist (s₀ i) b < r) →
        |pred I (hJ.mono hJI) s₀ (fun i ↦ f (s₀ i) + e₀ i) L x₀ - f x₀| ≤
          δ + 2 * (Lstar + L) * r) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω) - f (x (n + 1) ω)|})
      atTop (𝓝 0) := by
  classical
  intro ε hε
  by_cases h𝓧 : 𝓧_bnd.Nonempty
  · set δ : ℝ := min (ε / 4) (epsbar / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos heps)
    have hδ_lt : δ < epsbar := (min_le_right _ _).trans_lt (half_lt_self heps)
    have hδ_le : δ ≤ ε / 4 := min_le_left _ _
    set r : ℝ := ε / (8 * (Lstar + L + 1))
    have hdenom_pos : 0 < Lstar + L + 1 := by linarith
    have hr_pos : 0 < r := by positivity
    have hr_mul : 2 * (Lstar + L) * r ≤ ε / 4 := by
      have h1 : 2 * (Lstar + L) * r < 2 * (Lstar + L + 1) * r := by
        nlinarith [hr_pos]
      have h2 : 2 * (Lstar + L + 1) * r = ε / 4 := by
        dsimp [r]
        field_simp [hdenom_pos.ne']
        ring
      linarith
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb r hr_pos
    let C_fin : Finset X := ht_fin.toFinset
    have hC_cov : ∀ z ∈ 𝓧_bnd, ∃ b ∈ C_fin, z ∈ Metric.ball b r := fun z hz ↦ by
      have hz' := ht_cov hz
      simp only [Set.mem_iUnion, exists_prop] at hz'
      obtain ⟨b, hb, hzb⟩ := hz'
      exact ⟨b, ht_fin.mem_toFinset.mpr hb, hzb⟩
    obtain ⟨q_lo, hq_lo_pos, hq_lo⟩ := htail_lo δ ⟨hδ_pos, hδ_lt⟩
    obtain ⟨q_hi, hq_hi_pos, hq_hi⟩ := htail_hi δ ⟨hδ_pos, hδ_lt⟩
    set q : ℝ := min q_lo q_hi
    have hq_pos : 0 < q := lt_min hq_lo_pos hq_hi_pos
    have hq_le1 : q ≤ 1 := (min_le_left _ _).trans ((hq_lo 0).trans measureReal_le_one)
    have hq_lo_all : ∀ k, q ≤ P.real {ω | e k ω < e₁ + δ} := fun k ↦
      (min_le_left _ _).trans (hq_lo k)
    have hq_hi_all : ∀ k, q ≤ P.real {ω | e₂ - δ < e k ω} := fun k ↦
      (min_le_right _ _).trans (hq_hi k)
    rw [Metric.tendsto_atTop]
    intro η hη
    have hpow_lim : Tendsto (fun K : ℕ ↦ 2 * (C_fin.card : ℝ) * (1 - q) ^ K) atTop (𝓝 0) := by
      have hpow : Tendsto (fun K : ℕ ↦ (1 - q) ^ K) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
      simpa using tendsto_const_nhds.mul hpow
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hpow_lim) (η / 2) (half_pos hη)
    let K : ℕ := max K₀ 1
    have hK_ge : 1 ≤ K := le_max_right K₀ 1
    have hpow_lt : 2 * (C_fin.card : ℝ) * (1 - q) ^ K < η / 2 := by
      have h1 := hK₀ K (le_max_left K₀ 1)
      have hnn : 0 ≤ 2 * (C_fin.card : ℝ) * (1 - q) ^ K :=
        mul_nonneg (by positivity) (pow_nonneg (by linarith) K)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    let badVisit : X → ℕ → Set Ω := fun b n ↦ {ω | x (n + 1) ω ∈ Metric.ball b r ∧
      ((Finset.range (n + 1)).filter fun i ↦ x i ω ∈ Metric.ball b r).card < K}
    have hvisit_lim : Tendsto (fun n ↦ ∑ b ∈ C_fin, P.real (badVisit b n)) atTop (𝓝 0) :=
      tendsto_sum_finset_zero C_fin fun b _ ↦
        tendsto_prob_online_badVisit_zero ℱ
          (A := fun k ↦ {ω | x k ω ∈ Metric.ball b r})
          (fun k ↦ (hx_meas k) Metric.isOpen_ball.measurableSet) K
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hvisit_lim) (η / 2) (half_pos hη)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hvisit_lt : ∑ b ∈ C_fin, P.real (badVisit b n) < η / 2 := by
      have h1 := hN n hn
      have hnn : 0 ≤ ∑ b ∈ C_fin, P.real (badVisit b n) :=
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    let T_lo : Set ℝ := {y | y < e₁ + δ}
    let T_hi : Set ℝ := {y | e₂ - δ < y}
    let BadLo : X → Set Ω := fun b ↦
      {ω | K ≤ ((Finset.range (n + 1)).filter fun i ↦ x i ω ∈ Metric.ball b r).card ∧
        ∀ i ∈ (Finset.range (n + 1)).filter fun i ↦ x i ω ∈ Metric.ball b r, e i ω ∉ T_lo}
    let BadHi : X → Set Ω := fun b ↦
      {ω | K ≤ ((Finset.range (n + 1)).filter fun i ↦ x i ω ∈ Metric.ball b r).card ∧
        ∀ i ∈ (Finset.range (n + 1)).filter fun i ↦ x i ω ∈ Metric.ball b r, e i ω ∉ T_hi}
    let Bad_all : Set Ω :=
      (⋃ b ∈ C_fin, badVisit b n) ∪ (⋃ b ∈ C_fin, BadLo b) ∪ (⋃ b ∈ C_fin, BadHi b)
    let goodAE : Set Ω :=
      {ω | (∀ i ∈ Finset.range (n + 2), x i ω ∈ 𝓧_bnd) ∧
        (∀ i ∈ Finset.range (n + 1), e i ω ∈ Set.Icc e₁ e₂)}
    have hgoodAE : ∀ᵐ ω ∂P, ω ∈ goodAE :=
      ((Filter.eventually_all_finset (Finset.range (n + 2))).mpr fun i _ ↦ hx_ae i).and
        ((Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun i _ ↦ hae_e i)
    have hsub : ∀ ω, ω ∈ {ω | ε < |pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω) - f (x (n + 1) ω)|} →
        ω ∈ goodAE → ω ∈ Bad_all := by
      intro ω hω ⟨hxω, heω⟩
      by_contra hnbad
      simp only [Bad_all, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnbad
      obtain ⟨⟨hbv, hblo⟩, hbhi⟩ := hnbad
      have hx_n1 : x (n + 1) ω ∈ 𝓧_bnd := hxω (n + 1) (Finset.mem_range.mpr (by omega))
      obtain ⟨b, hbC, hxb⟩ := hC_cov (x (n + 1) ω) hx_n1
      have hcard_ge : K ≤ ((Finset.range (n + 1)).filter fun i ↦ x i ω ∈ Metric.ball b r).card :=
        not_lt.mp fun hlt ↦ hbv b hbC ⟨hxb, hlt⟩
      set J : Finset ℕ := (Finset.range (n + 1)).filter fun i ↦ x i ω ∈ Metric.ball b r
      have hJ_ne : J.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hK_ge hcard_ge)
      have hJ_sub : J ⊆ Finset.range (n + 1) := Finset.filter_subset _ _
      have hlo_ex : ∃ i_lo ∈ J, e i_lo ω < e₁ + δ := by
        by_contra hnone
        push Not at hnone
        exact hblo b hbC ⟨hcard_ge, fun i hi ↦ not_lt.mpr (hnone i hi)⟩
      have hhi_ex : ∃ i_hi ∈ J, e₂ - δ < e i_hi ω := by
        by_contra hnone
        push Not at hnone
        exact hbhi b hbC ⟨hcard_ge, fun i hi ↦ not_lt.mpr (hnone i hi)⟩
      have hx_I : ∀ i ∈ Finset.range (n + 1), x i ω ∈ 𝓧_bnd := fun i hi ↦
        hxω i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self _)))
      have hball_J : ∀ i ∈ J, dist (x i ω) b < r := fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hpt := hloc (Finset.range (n + 1)) J hJ_ne hJ_sub (fun i ↦ x i ω) (fun i ↦ e i ω)
        δ r heω hx_I hlo_ex hhi_ex (x (n + 1) ω) b hx_n1 hxb hball_J
      have hle_eps : |pred (Finset.range (n + 1)) (rangeSucc_nonempty n) (fun i ↦ x i ω)
          (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω) - f (x (n + 1) ω)| ≤ ε / 2 := by
        calc
          |pred (Finset.range (n + 1)) (rangeSucc_nonempty n) (fun i ↦ x i ω)
              (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω) - f (x (n + 1) ω)|
              ≤ δ + 2 * (Lstar + L) * r := hpt
          _ ≤ ε / 4 + ε / 4 := add_le_add hδ_le hr_mul
          _ = ε / 2 := by ring
      exact absurd hω (not_lt.mpr (hle_eps.trans (by linarith)))
    have hBadLo : ∀ b ∈ C_fin, P.real (BadLo b) ≤ (1 - q) ^ K := fun b _ ↦
      prob_online_goodHit_badNoise_le ℱ (A := fun k ↦ {ω | x k ω ∈ Metric.ball b r})
        (fun k ↦ (hx_meas k) Metric.isOpen_ball.measurableSet) he_meas he_indep
        measurableSet_Iio hq_pos.le hq_lo_all (n + 1) K
    have hBadHi : ∀ b ∈ C_fin, P.real (BadHi b) ≤ (1 - q) ^ K := fun b _ ↦
      prob_online_goodHit_badNoise_le ℱ (A := fun k ↦ {ω | x k ω ∈ Metric.ball b r})
        (fun k ↦ (hx_meas k) Metric.isOpen_ball.measurableSet) he_meas he_indep
        measurableSet_Ioi hq_pos.le hq_hi_all (n + 1) K
    have hprob_le : P.real {ω | ε < |pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω) - f (x (n + 1) ω)|} <
        η := by
      have h1 : P.real {ω | ε < |pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
          (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω) - f (x (n + 1) ω)|} ≤
          P.real Bad_all := measureReal_mono_ae_online hgoodAE hsub
      have h2 : P.real Bad_all ≤
          ∑ b ∈ C_fin, P.real (badVisit b n) +
            ∑ b ∈ C_fin, P.real (BadLo b) + ∑ b ∈ C_fin, P.real (BadHi b) := by
        have hu1 := measureReal_union_le (μ := P)
          ((⋃ b ∈ C_fin, badVisit b n) ∪ ⋃ b ∈ C_fin, BadLo b) (⋃ b ∈ C_fin, BadHi b)
        have hu2 := measureReal_union_le (μ := P)
          (⋃ b ∈ C_fin, badVisit b n) (⋃ b ∈ C_fin, BadLo b)
        have hb1 := measureReal_biUnion_finset_le (μ := P) C_fin (fun b ↦ badVisit b n)
        have hb2 := measureReal_biUnion_finset_le (μ := P) C_fin BadLo
        have hb3 := measureReal_biUnion_finset_le (μ := P) C_fin BadHi
        linarith
      have h3 : ∑ b ∈ C_fin, P.real (BadLo b) ≤ (C_fin.card : ℝ) * (1 - q) ^ K := by
        calc
          ∑ b ∈ C_fin, P.real (BadLo b) ≤ ∑ _b ∈ C_fin, (1 - q) ^ K :=
            Finset.sum_le_sum fun b hb ↦ hBadLo b hb
          _ = (C_fin.card : ℝ) * (1 - q) ^ K := by rw [Finset.sum_const, nsmul_eq_mul]
      have h4 : ∑ b ∈ C_fin, P.real (BadHi b) ≤ (C_fin.card : ℝ) * (1 - q) ^ K := by
        calc
          ∑ b ∈ C_fin, P.real (BadHi b) ≤ ∑ _b ∈ C_fin, (1 - q) ^ K :=
            Finset.sum_le_sum fun b hb ↦ hBadHi b hb
          _ = (C_fin.card : ℝ) * (1 - q) ^ K := by rw [Finset.sum_const, nsmul_eq_mul]
      have htot : P.real Bad_all < η := by linarith
      exact h1.trans_lt htot
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hprob_le
  · have h𝓧_empty : 𝓧_bnd = ∅ := Set.not_nonempty_iff_eq_empty.mp h𝓧
    obtain ⟨ω₀, hω₀⟩ := (hx_ae 0).exists
    rw [h𝓧_empty] at hω₀
    exact False.elim hω₀

private lemma exists_diam_bound_online {X : Type*} [PseudoMetricSpace X]
    {𝓧 : Set X} (htb : TotallyBounded 𝓧) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, dist x y ≤ D := by
  by_cases h𝓧 : 𝓧.Nonempty
  · obtain ⟨x₀, hx₀⟩ := h𝓧
    obtain ⟨R, hR⟩ := htb.isBounded.subset_closedBall x₀
    have hR₀ : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hR hx₀))
    refine ⟨2 * R, by linarith, fun x hx y hy ↦ ?_⟩
    have hx' : dist x x₀ ≤ R := Metric.mem_closedBall.mp (hR hx)
    have hy' : dist y x₀ ≤ R := Metric.mem_closedBall.mp (hR hy)
    have htri := dist_triangle x x₀ y
    rw [dist_comm x₀ y] at htri
    linarith
  · exact ⟨0, le_rfl, fun x hx ↦ False.elim (h𝓧 ⟨x, hx⟩)⟩

private lemma aestronglyMeasurable_lipschitzCeiling_at {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓧_bnd : Set X}
    {I : Finset ℕ} (hI : I.Nonempty) {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable (x k))
    (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable (e k))
    {f : X → ℝ} {Lstar : ℝ≥0} (hf : LipschitzOnWith Lstar f 𝓧_bnd)
    (L : ℝ) (n : ℕ) :
    AEStronglyMeasurable (fun ω ↦
      lipschitzCeiling I hI (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω) -
        f (x (n + 1) ω)) P := by
  obtain ⟨f_ext, hf_ext_lip, hf_ext_eq⟩ := hf.extend_real
  have hf_ext_meas : Measurable f_ext := hf_ext_lip.continuous.measurable
  have hae_I : ∀ᵐ ω ∂P, ∀ i ∈ insert (n + 1) I, x i ω ∈ 𝓧_bnd :=
    (Filter.eventually_all_finset (insert (n + 1) I)).mpr fun i _ ↦ hx_ae i
  have haem_ceil : AEMeasurable (fun ω ↦
      lipschitzCeiling I hI (fun i ↦ x i ω) (fun i ↦ f_ext (x i ω) + e i ω) L (x (n + 1) ω)) P := by
    simp only [lipschitzCeiling_def]
    exact aemeasurable_finset_inf' I hI _ fun i _ ↦
      ((hf_ext_meas.comp (hx_meas i)).add (he_meas i)).aemeasurable.add
        ((aemeasurable_const (b := L)).mul
          ((hx_meas (n + 1)).aemeasurable.dist (hx_meas i).aemeasurable))
  have haem_diff : AEMeasurable (fun ω ↦
      lipschitzCeiling I hI (fun i ↦ x i ω) (fun i ↦ f_ext (x i ω) + e i ω) L (x (n + 1) ω) -
        f_ext (x (n + 1) ω)) P :=
    haem_ceil.sub (hf_ext_meas.comp (hx_meas (n + 1))).aemeasurable
  refine haem_diff.congr ?_ |>.aestronglyMeasurable
  filter_upwards [hae_I] with ω hω
  have h1 : f_ext (x (n + 1) ω) = f (x (n + 1) ω) :=
    (hf_ext_eq (hω (n + 1) (Finset.mem_insert_self _ _))).symm
  have h2 : lipschitzCeiling I hI (fun i ↦ x i ω) (fun i ↦ f_ext (x i ω) + e i ω) L (x (n + 1) ω) =
      lipschitzCeiling I hI (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω) := by
    rw [lipschitzCeiling_def, lipschitzCeiling_def]
    refine Finset.inf'_congr hI rfl fun i hi ↦ ?_
    rw [hf_ext_eq (hω i (Finset.mem_insert_of_mem hi))]
  rw [h1, h2]

private lemma aestronglyMeasurable_lipschitzFloor_at {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓧_bnd : Set X}
    {I : Finset ℕ} (hI : I.Nonempty) {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable (x k))
    (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable (e k))
    {f : X → ℝ} {Lstar : ℝ≥0} (hf : LipschitzOnWith Lstar f 𝓧_bnd)
    (L : ℝ) (n : ℕ) :
    AEStronglyMeasurable (fun ω ↦
      lipschitzFloor I hI (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω) -
        f (x (n + 1) ω)) P := by
  obtain ⟨f_ext, hf_ext_lip, hf_ext_eq⟩ := hf.extend_real
  have hf_ext_meas : Measurable f_ext := hf_ext_lip.continuous.measurable
  have hae_I : ∀ᵐ ω ∂P, ∀ i ∈ insert (n + 1) I, x i ω ∈ 𝓧_bnd :=
    (Filter.eventually_all_finset (insert (n + 1) I)).mpr fun i _ ↦ hx_ae i
  have haem_floor : AEMeasurable (fun ω ↦
      lipschitzFloor I hI (fun i ↦ x i ω) (fun i ↦ f_ext (x i ω) + e i ω) L (x (n + 1) ω)) P := by
    simp only [lipschitzFloor_def]
    exact aemeasurable_finset_sup' I hI _ fun i _ ↦
      ((hf_ext_meas.comp (hx_meas i)).add (he_meas i)).aemeasurable.sub
        ((aemeasurable_const (b := L)).mul
          ((hx_meas (n + 1)).aemeasurable.dist (hx_meas i).aemeasurable))
  have haem_diff : AEMeasurable (fun ω ↦
      lipschitzFloor I hI (fun i ↦ x i ω) (fun i ↦ f_ext (x i ω) + e i ω) L (x (n + 1) ω) -
        f_ext (x (n + 1) ω)) P :=
    haem_floor.sub (hf_ext_meas.comp (hx_meas (n + 1))).aemeasurable
  refine haem_diff.congr ?_ |>.aestronglyMeasurable
  filter_upwards [hae_I] with ω hω
  have h1 : f_ext (x (n + 1) ω) = f (x (n + 1) ω) :=
    (hf_ext_eq (hω (n + 1) (Finset.mem_insert_self _ _))).symm
  have h2 : lipschitzFloor I hI (fun i ↦ x i ω) (fun i ↦ f_ext (x i ω) + e i ω) L (x (n + 1) ω) =
      lipschitzFloor I hI (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω) := by
    rw [lipschitzFloor_def, lipschitzFloor_def]
    refine Finset.sup'_congr hI rfl fun i hi ↦ ?_
    rw [hf_ext_eq (hω i (Finset.mem_insert_of_mem hi))]
  rw [h1, h2]

private lemma aestronglyMeasurable_lipschitzInterp_at {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓧_bnd : Set X}
    {I : Finset ℕ} (hI : I.Nonempty) {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable (x k))
    (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable (e k))
    {f : X → ℝ} {Lstar : ℝ≥0} (hf : LipschitzOnWith Lstar f 𝓧_bnd)
    (L : ℝ) (n : ℕ) :
    AEStronglyMeasurable (fun ω ↦
      lipschitzInterp I hI (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω) -
        f (x (n + 1) ω)) P := by
  have hc := aestronglyMeasurable_lipschitzCeiling_at hI hx_meas hx_ae he_meas hf L n
  have hf' := aestronglyMeasurable_lipschitzFloor_at hI hx_meas hx_ae he_meas hf L n
  refine ((hc.add hf').const_smul (1 / 2 : ℝ)).congr (ae_of_all _ fun ω ↦ ?_)
  rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  dsimp only
  rw [lipschitzInterp_def]
  ring

private lemma online_pred_prob_convergence_of_generalNoise {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set X} (htb : TotallyBounded 𝓧_bnd) (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : ℝ} (hnoise : IsGeneralNoise e P ebar)
    (Lstar L : ℝ) (hLstar : 0 ≤ Lstar) (hL : Lstar ≤ L)
    (f : X → ℝ)
    (pred : (I : Finset ℕ) → I.Nonempty → (ℕ → X) → (ℕ → ℝ) → ℝ → X → ℝ)
    (hloc : ∀ (I J : Finset ℕ) (hJ : J.Nonempty) (hJI : J ⊆ I)
      (s₀ : ℕ → X) (e₀ : ℕ → ℝ) (δ r : ℝ),
      (∀ i ∈ I, e₀ i ∈ Set.Icc (-ebar) ebar) → (∀ i ∈ I, s₀ i ∈ 𝓧_bnd) →
      (∃ i_lo ∈ J, e₀ i_lo < -ebar + δ) → (∃ i_hi ∈ J, ebar - δ < e₀ i_hi) →
      ∀ (x₀ b : X), x₀ ∈ 𝓧_bnd →
        dist x₀ b < r → (∀ i ∈ J, dist (s₀ i) b < r) →
        |pred I (hJ.mono hJI) s₀ (fun i ↦ f (s₀ i) + e₀ i) L x₀ - f x₀| ≤
          δ + 2 * (Lstar + L) * r) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |pred (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω) - f (x (n + 1) ω)|})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hnoise.isProbabilityMeasure
  rcases hnoise with ⟨_, _, hidist, hae_e, epsbar, heps, htail⟩
  exact online_pred_prob_convergence ℱ hx_meas htb hx_ae he_meas he_indep hae_e heps
    (fun δ hδ ↦ ⟨P.real {ω | e 0 ω < -ebar + δ}, (htail 0 δ hδ).2, fun k ↦
      le_of_eq (by
        unfold Measure.real; congr 1
        exact (hidist 0 k).measure_mem_eq measurableSet_Iio)⟩)
    (fun δ hδ ↦ ⟨P.real {ω | ebar - δ < e 0 ω}, (htail 0 δ hδ).1, fun k ↦
      le_of_eq (by
        unfold Measure.real; congr 1
        exact (hidist 0 k).measure_mem_eq measurableSet_Ioi)⟩)
    Lstar L hLstar hL f pred hloc

/-- Causal online convergence in probability: for an adapted input sequence `x_k` a.s. remaining
inside a totally bounded set `𝓧_bnd`, noise `e_k` satisfying `IsGeneralNoise` and independent of
`ℱ k`, and `f` `Lstar`-Lipschitz on `𝓧_bnd` (`Lstar ≤ L`), the prediction error
`|f̂_n(x_{n+1}) - f(x_{n+1})|` converges to `0` in probability. -/
theorem online_prob_convergence {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set X} (htb : TotallyBounded 𝓧_bnd) (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : ℝ} (hnoise : IsGeneralNoise e P ebar)
    {f : X → ℝ} {Lstar : ℝ≥0} {L : ℝ} (hf : LipschitzOnWith Lstar f 𝓧_bnd)
    (hL : (Lstar : ℝ) ≤ L) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε <
      |lipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω) - f (x (n + 1) ω)|})
      atTop (𝓝 0) := by
  have hLip : ∀ u ∈ 𝓧_bnd, ∀ v ∈ 𝓧_bnd, |f u - f v| ≤ (Lstar : ℝ) * dist u v :=
    fun u hu v hv ↦ by simpa only [Real.dist_eq] using hf.dist_le_mul u hu v hv
  refine online_pred_prob_convergence_of_generalNoise ℱ hx_meas htb hx_ae he_meas he_indep hnoise
    (Lstar : ℝ) L Lstar.coe_nonneg hL f lipschitzInterp fun I J hJ hJI s₀ e₀ δ r he₀ hs₀
      ⟨i_lo, hi_lo, hei_lo⟩ ⟨i_hi, hi_hi, hei_hi⟩ x₀ b hx₀ hxb hsb ↦ by
    have hbase := abs_lipschitzInterp_sub_le hJ hJI e₀ hLip hL hs₀ hx₀
    have hsup_le : I.sup' (hJ.mono hJI) e₀ ≤ ebar :=
      Finset.sup'_le _ _ fun i hi ↦ (he₀ i hi).2
    have hinf_ge : -ebar ≤ I.inf' (hJ.mono hJI) e₀ :=
      Finset.le_inf' _ _ fun i hi ↦ (he₀ i hi).1
    have hLn : 0 ≤ (Lstar : ℝ) + L := by linarith [Lstar.coe_nonneg]
    have hd_lo : dist x₀ (s₀ i_lo) < 2 * r :=
      (dist_triangle x₀ b (s₀ i_lo)).trans_lt (by rw [dist_comm b]; linarith [hsb i_lo hi_lo])
    have hd_hi : dist x₀ (s₀ i_hi) < 2 * r :=
      (dist_triangle x₀ b (s₀ i_hi)).trans_lt (by rw [dist_comm b]; linarith [hsb i_hi hi_hi])
    have hJ_inf : J.inf' hJ (fun i ↦ e₀ i + ((Lstar : ℝ) + L) * dist x₀ (s₀ i)) ≤
        -ebar + δ + ((Lstar : ℝ) + L) * (2 * r) := by
      refine (Finset.inf'_le (fun i ↦ e₀ i + ((Lstar : ℝ) + L) * dist x₀ (s₀ i)) hi_lo).trans ?_
      have hm := mul_le_mul_of_nonneg_left hd_lo.le hLn
      linarith
    have hJ_sup : ebar - δ - ((Lstar : ℝ) + L) * (2 * r) ≤
        J.sup' hJ (fun i ↦ e₀ i - ((Lstar : ℝ) + L) * dist x₀ (s₀ i)) := by
      refine le_trans ?_
        (Finset.le_sup' (fun i ↦ e₀ i - ((Lstar : ℝ) + L) * dist x₀ (s₀ i)) hi_hi)
      have hm := mul_le_mul_of_nonneg_left hd_hi.le hLn
      linarith
    have hmax : max (I.sup' (hJ.mono hJI) e₀ +
        J.inf' hJ (fun i ↦ e₀ i + ((Lstar : ℝ) + L) * dist x₀ (s₀ i)))
        (-(I.inf' (hJ.mono hJI) e₀) -
          J.sup' hJ (fun i ↦ e₀ i - ((Lstar : ℝ) + L) * dist x₀ (s₀ i))) ≤
        δ + ((Lstar : ℝ) + L) * (2 * r) := max_le (by linarith) (by linarith)
    have h2 : |lipschitzInterp I (hJ.mono hJI) s₀ (fun i ↦ f (s₀ i) + e₀ i) L x₀ - f x₀| ≤
        (δ + ((Lstar : ℝ) + L) * (2 * r)) / 2 := hbase.trans (by linarith)
    have hnn : 0 ≤ δ + 2 * ((Lstar : ℝ) + L) * r := by
      have hr_pos : 0 < r := dist_nonneg.trans_lt hxb
      have hδ_pos : 0 < δ := by linarith [hei_lo, (he₀ i_lo (hJI hi_lo)).1]
      nlinarith
    linarith

/-- Causal online convergence in `p`-th moment (`1 ≤ p`): for an adapted input sequence `x_k` a.s.
inside a totally bounded set `𝓧_bnd`, `IsGeneralNoise`, and fixed `f` `Lstar`-Lipschitz on `𝓧_bnd`
(`Lstar ≤ L`), all `p`-th absolute moments (`1 ≤ p`) of the online prediction error converge to
`0`. -/
theorem online_moment_convergence {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set X} (htb : TotallyBounded 𝓧_bnd) (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : ℝ} (hnoise : IsGeneralNoise e P ebar)
    {f : X → ℝ} {Lstar : ℝ≥0} {L : ℝ} (hf : LipschitzOnWith Lstar f 𝓧_bnd)
    (hL : (Lstar : ℝ) ≤ L) {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun n ↦ ∫ ω, |f (x (n + 1) ω) -
      lipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω)| ^ p ∂P)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hnoise.isProbabilityMeasure
  obtain ⟨D, hD_nn, hD⟩ := exists_diam_bound_online htb
  set K : ℝ := ebar + ((Lstar : ℝ) + L) / 2 * D + 1
  have hK : 0 < K := by
    have : 0 < ebar := hnoise.1
    have : 0 ≤ ((Lstar : ℝ) + L) / 2 * D := mul_nonneg (by linarith [Lstar.coe_nonneg]) hD_nn
    dsimp [K]
    linarith
  have hLip : ∀ u ∈ 𝓧_bnd, ∀ v ∈ 𝓧_bnd, |f u - f v| ≤ (Lstar : ℝ) * dist u v :=
    fun u hu v hv ↦ by simpa only [Real.dist_eq] using hf.dist_le_mul u hu v hv
  have hprob := online_prob_convergence ℱ hx_meas htb hx_ae he_meas he_indep hnoise hf hL
  have hprob' : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |f (x (n + 1) ω) -
      lipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L (x (n + 1) ω)|}) atTop (𝓝 0) :=
    fun ε hε ↦ (hprob ε hε).congr fun n ↦ by simp only [abs_sub_comm]
  refine (tendsto_moment_iff_tendsto_prob hK hp (fun n ↦ ?_) (fun n ↦ ?_)).mpr hprob'
  · exact (aestronglyMeasurable_lipschitzInterp_at (rangeSucc_nonempty n)
      (fun k ↦ (hx_meas k).mono (ℱ.le k) le_rfl) hx_ae
      (fun k ↦ (he_meas k).mono (ℱ.le (k + 1)) le_rfl) hf L n).neg.congr
      (ae_of_all _ fun ω ↦ by rw [Pi.neg_apply, neg_sub])
  · have hae_x : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 2), x i ω ∈ 𝓧_bnd :=
      (Filter.eventually_all_finset (Finset.range (n + 2))).mpr fun i _ ↦ hx_ae i
    have hae_e : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 1), e i ω ∈ Set.Icc (-ebar) ebar :=
      (Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun i _ ↦ hnoise.2.2.2.1 i
    filter_upwards [hae_x, hae_e] with ω hxω heω
    rw [abs_sub_comm]
    have hbd := abs_lipschitzInterp_sub_le_const (Finset.range (n + 1)) (rangeSucc_nonempty n)
      hLip Lstar.coe_nonneg hL (fun i hi ↦ abs_le.mpr (heω i hi))
      (fun i hi ↦ hxω i
        (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self _))))
      hD (hxω (n + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
    dsimp [K]
    linarith

/-- The feasible systems set upper envelope `altLipschitzCeiling` converges in `p`-th moment
(`1 ≤ p`) in the causal online setting under `IsGeneralNoise`. -/
theorem altLipschitzCeiling_online_convergence {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set X} (htb : TotallyBounded 𝓧_bnd) (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : ℝ} (hnoise : IsGeneralNoise e P ebar)
    {f : X → ℝ} {Lstar : ℝ≥0} {L : ℝ} (hf : LipschitzOnWith Lstar f 𝓧_bnd)
    (hL : (Lstar : ℝ) ≤ L) {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun n ↦ ∫ ω, |f (x (n + 1) ω) -
      altLipschitzCeiling (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L ebar (x (n + 1) ω)| ^ p ∂P)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hnoise.isProbabilityMeasure
  obtain ⟨D, hD_nn, hD⟩ := exists_diam_bound_online htb
  set K : ℝ := 2 * ebar + ((Lstar : ℝ) + L) * D + 1
  have hK : 0 < K := by
    have : 0 < ebar := hnoise.1
    have : 0 ≤ ((Lstar : ℝ) + L) * D := mul_nonneg (by linarith [Lstar.coe_nonneg]) hD_nn
    dsimp [K]
    linarith
  have hLip : ∀ u ∈ 𝓧_bnd, ∀ v ∈ 𝓧_bnd, |f u - f v| ≤ (Lstar : ℝ) * dist u v :=
    fun u hu v hv ↦ by simpa only [Real.dist_eq] using hf.dist_le_mul u hu v hv
  have hprob : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε <
      |altLipschitzCeiling (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L ebar (x (n + 1) ω) - f (x (n + 1) ω)|})
      atTop (𝓝 0) := by
    refine online_pred_prob_convergence_of_generalNoise ℱ hx_meas htb hx_ae he_meas he_indep hnoise
      (Lstar : ℝ) L Lstar.coe_nonneg hL f
      (fun I hI s₀ y₀ L₀ z ↦ altLipschitzCeiling I hI s₀ y₀ L₀ ebar z)
      fun I J hJ hJI s₀ e₀ δ r he₀ hs₀ ⟨i_lo, hi_lo, hei_lo⟩ _ x₀ b hx₀ hxb hsb ↦ by
      have hbase := abs_altLipschitzCeiling_sub_le hJ hJI hLip hL
        (fun i hi ↦ abs_le.mpr (he₀ i hi)) hs₀ hx₀
      have hLn : 0 ≤ (Lstar : ℝ) + L := by linarith [Lstar.coe_nonneg]
      have hd_lo : dist x₀ (s₀ i_lo) < 2 * r :=
        (dist_triangle x₀ b (s₀ i_lo)).trans_lt (by rw [dist_comm b]; linarith [hsb i_lo hi_lo])
      have hJ_inf : J.inf' hJ (fun i ↦ e₀ i + ((Lstar : ℝ) + L) * dist x₀ (s₀ i)) ≤
          -ebar + δ + ((Lstar : ℝ) + L) * (2 * r) := by
        refine (Finset.inf'_le (fun i ↦ e₀ i + ((Lstar : ℝ) + L) * dist x₀ (s₀ i)) hi_lo).trans ?_
        have hm := mul_le_mul_of_nonneg_left hd_lo.le hLn
        linarith
      linarith
  have hprob' : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |f (x (n + 1) ω) -
      altLipschitzCeiling (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L ebar (x (n + 1) ω)|}) atTop (𝓝 0) :=
    fun ε hε ↦ (hprob ε hε).congr fun n ↦ by simp only [abs_sub_comm]
  refine (tendsto_moment_iff_tendsto_prob hK hp (fun n ↦ ?_) (fun n ↦ ?_)).mpr hprob'
  · have hc := aestronglyMeasurable_lipschitzCeiling_at (rangeSucc_nonempty n)
      (fun k ↦ (hx_meas k).mono (ℱ.le k) le_rfl) hx_ae
      (fun k ↦ (he_meas k).mono (ℱ.le (k + 1)) le_rfl) hf L n
    refine (hc.add_const ebar).neg.congr (ae_of_all _ fun ω ↦ ?_)
    rw [Pi.neg_apply]
    dsimp only
    rw [altLipschitzCeiling_eq]
    ring
  · have hae_x : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 2), x i ω ∈ 𝓧_bnd :=
      (Filter.eventually_all_finset (Finset.range (n + 2))).mpr fun i _ ↦ hx_ae i
    have hae_e' : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 1), e i ω ∈ Set.Icc (-ebar) ebar :=
      (Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun i _ ↦ hnoise.2.2.2.1 i
    filter_upwards [hae_x, hae_e'] with ω hxω heω
    rw [abs_sub_comm]
    have hbd := abs_altLipschitzCeiling_sub_le_const (Finset.range (n + 1)) (rangeSucc_nonempty n)
      hLip Lstar.coe_nonneg hL (fun i hi ↦ abs_le.mpr (heω i hi))
      (fun i hi ↦ hxω i
        (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self _))))
      hD (hxω (n + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
    dsimp [K]
    linarith

/-- The feasible systems set lower envelope `altLipschitzFloor` converges in `p`-th moment
(`1 ≤ p`) in the causal online setting under `IsGeneralNoise`. -/
theorem altLipschitzFloor_online_convergence {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set X} (htb : TotallyBounded 𝓧_bnd) (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : ℝ} (hnoise : IsGeneralNoise e P ebar)
    {f : X → ℝ} {Lstar : ℝ≥0} {L : ℝ} (hf : LipschitzOnWith Lstar f 𝓧_bnd)
    (hL : (Lstar : ℝ) ≤ L) {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun n ↦ ∫ ω, |f (x (n + 1) ω) -
      altLipschitzFloor (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L ebar (x (n + 1) ω)| ^ p ∂P)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hnoise.isProbabilityMeasure
  obtain ⟨D, hD_nn, hD⟩ := exists_diam_bound_online htb
  set K : ℝ := 2 * ebar + ((Lstar : ℝ) + L) * D + 1
  have hK : 0 < K := by
    have : 0 < ebar := hnoise.1
    have : 0 ≤ ((Lstar : ℝ) + L) * D := mul_nonneg (by linarith [Lstar.coe_nonneg]) hD_nn
    dsimp [K]
    linarith
  have hLip : ∀ u ∈ 𝓧_bnd, ∀ v ∈ 𝓧_bnd, |f u - f v| ≤ (Lstar : ℝ) * dist u v :=
    fun u hu v hv ↦ by simpa only [Real.dist_eq] using hf.dist_le_mul u hu v hv
  have hprob : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε <
      |altLipschitzFloor (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L ebar (x (n + 1) ω) - f (x (n + 1) ω)|})
      atTop (𝓝 0) := by
    refine online_pred_prob_convergence_of_generalNoise ℱ hx_meas htb hx_ae he_meas he_indep hnoise
      (Lstar : ℝ) L Lstar.coe_nonneg hL f
      (fun I hI s₀ y₀ L₀ z ↦ altLipschitzFloor I hI s₀ y₀ L₀ ebar z)
      fun I J hJ hJI s₀ e₀ δ r he₀ hs₀ _ ⟨i_hi, hi_hi, hei_hi⟩ x₀ b hx₀ hxb hsb ↦ by
      have hbase := abs_altLipschitzFloor_sub_le hJ hJI hLip hL
        (fun i hi ↦ abs_le.mpr (he₀ i hi)) hs₀ hx₀
      have hLn : 0 ≤ (Lstar : ℝ) + L := by linarith [Lstar.coe_nonneg]
      have hd_hi : dist x₀ (s₀ i_hi) < 2 * r :=
        (dist_triangle x₀ b (s₀ i_hi)).trans_lt (by rw [dist_comm b]; linarith [hsb i_hi hi_hi])
      have hJ_sup : ebar - δ - ((Lstar : ℝ) + L) * (2 * r) ≤
          J.sup' hJ (fun i ↦ e₀ i - ((Lstar : ℝ) + L) * dist x₀ (s₀ i)) := by
        refine le_trans ?_
          (Finset.le_sup' (fun i ↦ e₀ i - ((Lstar : ℝ) + L) * dist x₀ (s₀ i)) hi_hi)
        have hm := mul_le_mul_of_nonneg_left hd_hi.le hLn
        linarith
      linarith
  have hprob' : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |f (x (n + 1) ω) -
      altLipschitzFloor (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i ↦ f (x i ω) + e i ω) L ebar (x (n + 1) ω)|}) atTop (𝓝 0) :=
    fun ε hε ↦ (hprob ε hε).congr fun n ↦ by simp only [abs_sub_comm]
  refine (tendsto_moment_iff_tendsto_prob hK hp (fun n ↦ ?_) (fun n ↦ ?_)).mpr hprob'
  · have hf' := aestronglyMeasurable_lipschitzFloor_at (rangeSucc_nonempty n)
      (fun k ↦ (hx_meas k).mono (ℱ.le k) le_rfl) hx_ae
      (fun k ↦ (he_meas k).mono (ℱ.le (k + 1)) le_rfl) hf L n
    refine (hf'.add_const (-ebar)).neg.congr (ae_of_all _ fun ω ↦ ?_)
    rw [Pi.neg_apply]
    dsimp only
    rw [altLipschitzFloor_eq]
    ring
  · have hae_x : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 2), x i ω ∈ 𝓧_bnd :=
      (Filter.eventually_all_finset (Finset.range (n + 2))).mpr fun i _ ↦ hx_ae i
    have hae_e' : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 1), e i ω ∈ Set.Icc (-ebar) ebar :=
      (Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun i _ ↦ hnoise.2.2.2.1 i
    filter_upwards [hae_x, hae_e'] with ω hxω heω
    rw [abs_sub_comm]
    have hbd := abs_altLipschitzFloor_sub_le_const (Finset.range (n + 1)) (rangeSucc_nonempty n)
      hLip Lstar.coe_nonneg hL (fun i hi ↦ abs_le.mpr (heω i hi))
      (fun i hi ↦ hxω i
        (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self _))))
      hD (hxω (n + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
    dsimp [K]
    linarith

end OnlineConvergence

/-! ### Non-Linear Autoregressive Exogenous (NARX) Instantiation (Corollary 4.1) -/

section NarxOnline

/-- Causal NARX output sequence `y_n = f(x_n) + e_n` with autoregressive lag `d_y`, exogenous
control lag `d_u`, and control input dimension `s`. -/
noncomputable def narxOutput {Ω : Type*} {d_y d_u s : ℕ}
    (f : ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → ℝ)
    (y_init : ℤ → Ω → ℝ) (u : ℤ → Ω → Fin s → ℝ) (e : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | k, ω =>
    let y_hist : ℤ → ℝ := fun i ↦
      if _ : 0 ≤ i then
        if _ : i.toNat < k then narxOutput f y_init u e i.toNat ω else 0
      else y_init i ω
    let x_k : (Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ) :=
      (fun j : Fin d_y ↦ y_hist ((k : ℤ) - d_y + j),
        fun j : Fin (d_u + 1) ↦ u ((k : ℤ) - d_u + j) ω)
    f x_k + e k ω

/-- Causal NARX state vector
`x_n = (y_{n - d_y}, ..., y_{n - 1}, u_{n - d_u}, ..., u_n)` built from `narxOutput`. -/
noncomputable def narxState {Ω : Type*} {d_y d_u s : ℕ}
    (f : ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → ℝ)
    (y_init : ℤ → Ω → ℝ) (u : ℤ → Ω → Fin s → ℝ) (e : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) : (Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ) :=
  (fun j : Fin d_y ↦
      let i : ℤ := (k : ℤ) - d_y + j
      if 0 ≤ i then narxOutput f y_init u e i.toNat ω else y_init i ω,
    fun j : Fin (d_u + 1) ↦ u ((k : ℤ) - d_u + j) ω)

/-- Definitional unfolding of `narxState`. -/
theorem narxState_def {Ω : Type*} {d_y d_u s : ℕ}
    (f : ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → ℝ)
    (y_init : ℤ → Ω → ℝ) (u : ℤ → Ω → Fin s → ℝ) (e : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) :
    narxState f y_init u e k ω =
      (fun j : Fin d_y ↦
          let i : ℤ := (k : ℤ) - d_y + j
          if 0 ≤ i then narxOutput f y_init u e i.toNat ω else y_init i ω,
        fun j : Fin (d_u + 1) ↦ u ((k : ℤ) - d_u + j) ω) := by rfl

/-- Definitional recurrence identity `narxOutput k ω = f (narxState k ω) + e k ω`. -/
theorem narxOutput_eq {Ω : Type*} {d_y d_u s : ℕ}
    (f : ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → ℝ)
    (y_init : ℤ → Ω → ℝ) (u : ℤ → Ω → Fin s → ℝ) (e : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    narxOutput f y_init u e k ω = f (narxState f y_init u e k ω) + e k ω := by
  rw [narxOutput]
  congr 1
  congr 1
  refine Prod.ext (funext fun j ↦ ?_) rfl
  dsimp only [narxState]
  have hj : (j : ℕ) < d_y := j.isLt
  split_ifs with h0 hlt
  · rfl
  · exfalso
    omega
  · rfl

private lemma measurable_narxOutput_and_state {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {d_y d_u s : ℕ}
    {f : ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → ℝ} {Lstar : ℝ≥0}
    (hf : LipschitzWith Lstar f)
    {y_init : ℤ → Ω → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k)) :
    ∀ k : ℕ, Measurable[ℱ k] (narxState f y_init u e k) ∧
      Measurable[ℱ (k + 1)] (narxOutput f y_init u e k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hx_meas : Measurable[ℱ k] (narxState f y_init u e k) := by
      refine Measurable.prodMk ?_ ?_
      · refine @Measurable.of_eval _ _ _ (ℱ k) _ _ fun j ↦ ?_
        have hj : (j : ℕ) < d_y := j.isLt
        set i : ℤ := (k : ℤ) - d_y + j
        by_cases hi : 0 ≤ i
        · have hm : i.toNat < k := by dsimp [i]; omega
          have heq : (fun ω ↦ if 0 ≤ i then narxOutput f y_init u e i.toNat ω else y_init i ω) =
              narxOutput f y_init u e i.toNat := by
            ext ω; simp [hi]
          rw [heq]
          exact (ih i.toNat hm).2.mono (ℱ.mono (by omega)) le_rfl
        · have heq : (fun ω ↦ if 0 ≤ i then narxOutput f y_init u e i.toNat ω else y_init i ω) =
              y_init i := by
            ext ω; simp [hi]
          rw [heq]
          exact (hy_meas i).mono (ℱ.mono (Nat.zero_le k)) le_rfl
      · refine @Measurable.of_eval _ _ _ (ℱ k) _ _ fun j ↦ ?_
        have hj : (j : ℕ) < d_u + 1 := j.isLt
        set i : ℤ := (k : ℤ) - d_u + j
        have hi_le : i.toNat ≤ k := by dsimp [i]; omega
        exact (hu_meas i).mono (ℱ.mono hi_le) le_rfl
    have hy_k : Measurable[ℱ (k + 1)] (narxOutput f y_init u e k) := by
      have heq : narxOutput f y_init u e k = fun ω ↦ f (narxState f y_init u e k ω) + e k ω :=
        funext (narxOutput_eq f y_init u e k)
      rw [heq]
      exact (hf.continuous.measurable.comp (hx_meas.mono (ℱ.mono (Nat.le_succ k)) le_rfl)).add
        (he_meas k)
    exact ⟨hx_meas, hy_k⟩

private lemma narx_ae_compact_box {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {d_y d_u s : ℕ}
    {f : ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → ℝ} {Mstar ebar M_init R_u : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ Mstar)
    {y_init : ℤ → Ω → ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, |y_init i ω| ≤ M_init)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰_sub : 𝒰 ⊆ Metric.closedBall 0 R_u)
    {u : ℤ → Ω → Fin s → ℝ} (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {e : ℕ → Ω → ℝ} (he_ae : ∀ k, ∀ᵐ ω ∂P, e k ω ∈ Set.Icc (-ebar) ebar) :
    let B_y : ℝ := max M_init (Mstar + ebar)
    let 𝓧_bnd : Set ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) :=
      (Set.pi Set.univ fun _ : Fin d_y ↦ Set.Icc (-B_y) B_y) ×ˢ
        (Set.pi Set.univ fun _ : Fin (d_u + 1) ↦ Metric.closedBall (0 : Fin s → ℝ) R_u)
    TotallyBounded 𝓧_bnd ∧ ∀ k, ∀ᵐ ω ∂P, narxState f y_init u e k ω ∈ 𝓧_bnd := by
  intro B_y 𝓧_bnd
  have hcomp : IsCompact 𝓧_bnd :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
  refine ⟨hcomp.totallyBounded, fun k ↦ ?_⟩
  have hy_all : ∀ k' : ℕ, ∀ᵐ ω ∂P, ∀ m < k', |narxOutput f y_init u e m ω| ≤ Mstar + ebar := by
    intro k'
    have he_all : ∀ᵐ ω ∂P, ∀ m ∈ Finset.range k', e m ω ∈ Set.Icc (-ebar) ebar :=
      (Filter.eventually_all_finset (Finset.range k')).mpr fun m _ ↦ he_ae m
    filter_upwards [he_all] with ω hω m hm
    rw [narxOutput_eq]
    have h1 := hf_bdd (narxState f y_init u e m ω)
    have h2 := abs_le.mpr (hω m (Finset.mem_range.mpr hm))
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hy_init_fin : ∀ᵐ ω ∂P, ∀ j : Fin d_y, |y_init ((k : ℤ) - d_y + j) ω| ≤ M_init :=
    ((Filter.eventually_all_finset (Finset.univ : Finset (Fin d_y))).mpr fun j _ ↦
      hy_bdd ((k : ℤ) - d_y + j)).mono fun _ h j ↦ h j (Finset.mem_univ j)
  have hu_fin : ∀ᵐ ω ∂P, ∀ j : Fin (d_u + 1), u ((k : ℤ) - d_u + j) ω ∈ 𝒰 :=
    ((Filter.eventually_all_finset (Finset.univ : Finset (Fin (d_u + 1)))).mpr fun j _ ↦
      hu_ae ((k : ℤ) - d_u + j)).mono fun _ h j ↦ h j (Finset.mem_univ j)
  filter_upwards [hy_all k, hy_init_fin, hu_fin] with ω hyω hyiω huω
  refine ⟨fun j _ ↦ ?_, fun j _ ↦ h𝒰_sub (huω j)⟩
  dsimp only [narxState]
  have hj : (j : ℕ) < d_y := j.isLt
  set i : ℤ := (k : ℤ) - d_y + j
  by_cases hi : 0 ≤ i
  · simp only [hi, ↓reduceIte]
    have hm : i.toNat < k := by dsimp [i]; omega
    exact abs_le.mp ((hyω i.toNat hm).trans (le_max_right M_init (Mstar + ebar)))
  · simp only [hi, ↓reduceIte]
    exact abs_le.mp ((hyiω j).trans (le_max_left M_init (Mstar + ebar)))

private lemma narx_online_setup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {d_y d_u s : ℕ}
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, |y_init i ω| ≤ M_init)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    {ebar : ℝ} (hnoise : IsGeneralNoise e P ebar)
    {f : ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → ℝ}
    {Lstar : ℝ≥0} {Mstar : ℝ}
    (hf : LipschitzWith Lstar f) (hf_bdd : ∀ z, |f z| ≤ Mstar) :
    ∃ 𝓧_bnd : Set ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)),
      TotallyBounded 𝓧_bnd ∧
      (∀ k, ∀ᵐ ω ∂P, narxState f y_init u e k ω ∈ 𝓧_bnd) ∧
      (∀ k, Measurable[ℱ k] (narxState f y_init u e k)) := by
  have : IsProbabilityMeasure P := hnoise.isProbabilityMeasure
  obtain ⟨R_u, hR_u⟩ := h𝒰.subset_closedBall (0 : Fin s → ℝ)
  obtain ⟨htb, hx_ae⟩ := narx_ae_compact_box hf_bdd hy_bdd hR_u hu_ae hnoise.2.2.2.1
  exact ⟨_, htb, hx_ae, fun k ↦
    (measurable_narxOutput_and_state ℱ hf hy_meas hu_meas he_meas k).1⟩

/-- For the nonlinear autoregressive exogenous system `y_n = f(x_n) + e_n` with
`x_n = (y_{n-d_y},...,y_{n-1}, u_{n-d_u},...,u_n)`, bounded control space `𝒰 ⊂ ℝ^s`,
`IsGeneralNoise e P ebar`, and bounded `Lstar`-Lipschitz `f` (`Lstar ≤ L`), every `p`-th moment
(`1 ≤ p`) of `|f(x_{n+1}) - f̂_n(x_{n+1})|` converges to `0`. -/
theorem cor_online_narx {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (d_y d_u s : ℕ)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, |y_init i ω| ≤ M_init)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : ℝ} (hnoise : IsGeneralNoise e P ebar)
    {f : ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → ℝ}
    {Lstar : ℝ≥0} {Mstar L : ℝ}
    (hf : LipschitzWith Lstar f) (hf_bdd : ∀ z, |f z| ≤ Mstar) (hL : (Lstar : ℝ) ≤ L)
    {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun n ↦ ∫ ω, |f (narxState f y_init u e (n + 1) ω) -
      lipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ narxState f y_init u e i ω) (fun i ↦ narxOutput f y_init u e i ω)
        L (narxState f y_init u e (n + 1) ω)| ^ p ∂P)
      atTop (𝓝 0) := by
  obtain ⟨𝓧_bnd, htb, hx_ae, hx_meas⟩ :=
    narx_online_setup ℱ h𝒰 hu_meas hu_ae hy_meas hy_bdd he_meas hnoise hf hf_bdd
  simpa only [narxOutput_eq] using
    online_moment_convergence ℱ hx_meas htb hx_ae he_meas he_indep hnoise
      (hf.lipschitzOnWith (s := 𝓧_bnd)) hL hp

/-- Causal NARX upper-envelope convergence (`altLipschitzCeiling`) in `p`-th moment (`1 ≤ p`). -/
theorem cor_online_narx_altCeiling {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (d_y d_u s : ℕ)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, |y_init i ω| ≤ M_init)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : ℝ} (hnoise : IsGeneralNoise e P ebar)
    {f : ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → ℝ}
    {Lstar : ℝ≥0} {Mstar L : ℝ}
    (hf : LipschitzWith Lstar f) (hf_bdd : ∀ z, |f z| ≤ Mstar) (hL : (Lstar : ℝ) ≤ L)
    {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun n ↦ ∫ ω, |f (narxState f y_init u e (n + 1) ω) -
      altLipschitzCeiling (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ narxState f y_init u e i ω) (fun i ↦ narxOutput f y_init u e i ω)
        L ebar (narxState f y_init u e (n + 1) ω)| ^ p ∂P)
      atTop (𝓝 0) := by
  obtain ⟨𝓧_bnd, htb, hx_ae, hx_meas⟩ :=
    narx_online_setup ℱ h𝒰 hu_meas hu_ae hy_meas hy_bdd he_meas hnoise hf hf_bdd
  simpa only [narxOutput_eq] using
    altLipschitzCeiling_online_convergence ℱ hx_meas htb hx_ae he_meas he_indep hnoise
      (hf.lipschitzOnWith (s := 𝓧_bnd)) hL hp

/-- Causal NARX lower-envelope convergence (`altLipschitzFloor`) in `p`-th moment (`1 ≤ p`). -/
theorem cor_online_narx_altFloor {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (d_y d_u s : ℕ)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, |y_init i ω| ≤ M_init)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : ℝ} (hnoise : IsGeneralNoise e P ebar)
    {f : ((Fin d_y → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → ℝ}
    {Lstar : ℝ≥0} {Mstar L : ℝ}
    (hf : LipschitzWith Lstar f) (hf_bdd : ∀ z, |f z| ≤ Mstar) (hL : (Lstar : ℝ) ≤ L)
    {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun n ↦ ∫ ω, |f (narxState f y_init u e (n + 1) ω) -
      altLipschitzFloor (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ narxState f y_init u e i ω) (fun i ↦ narxOutput f y_init u e i ω)
        L ebar (narxState f y_init u e (n + 1) ω)| ^ p ∂P)
      atTop (𝓝 0) := by
  obtain ⟨𝓧_bnd, htb, hx_ae, hx_meas⟩ :=
    narx_online_setup ℱ h𝒰 hu_meas hu_ae hy_meas hy_bdd he_meas hnoise hf hf_bdd
  simpa only [narxOutput_eq] using
    altLipschitzFloor_online_convergence ℱ hx_meas htb hx_ae he_meas he_indep hnoise
      (hf.lipschitzOnWith (s := 𝓧_bnd)) hL hp

end NarxOnline

end Papers.arxiv_2310_07039
