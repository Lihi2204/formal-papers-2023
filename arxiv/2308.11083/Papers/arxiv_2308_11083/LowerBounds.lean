module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11083.MultinomialTail
public import Papers.arxiv_2308_11083.Processes

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic

/-!
# Section 7 Lower Bounds and Overload Counterexample

Formalizes Section 7 of `arXiv:2308.11083`: $\Omega(\log n)$ gap lower bounds, minimum
normalized load upper bounds, underload and repaired $[z_0, c_1 \log n)$ overload bin-count
lower bounds, $\mathsf{Exp}(1)$-weighted gap lower bounds, and
`oneChoice_overload_count_counterexample` ($z = 1 / n$, $m = 1$).
-/

public section

namespace Papers.arxiv_2308_11083

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Conditional Expectation, Trajectory Bounds, and Thinned-Process Helpers -/

section Helpers

private noncomputable abbrev qChoice {n : ℕ} (δ : ℝ) (x : Fin n → ℝ) (p : Fin n × Fin n) :
    Fin n := if (n : ℝ) * δ < ((binRank x p.1).1 + 1 : ℝ) then p.1 else p.2

private lemma singleBallWeightedTraj_zero {n : ℕ} {E₀ : Type*}
    (sel : ℕ → (Fin n → ℝ) → E₀ → Fin n) (ω : ℕ → E₀ × ℝ) :
    singleBallWeightedTraj sel 0 ω = 0 := by rw [singleBallWeightedTraj_def, iidTraj_zero]

private lemma singleBallWeightedTraj_succ {n : ℕ} {E₀ : Type*}
    (sel : ℕ → (Fin n → ℝ) → E₀ → Fin n) (s : ℕ) (ω : ℕ → E₀ × ℝ) :
    singleBallWeightedTraj sel (s + 1) ω = Function.update (singleBallWeightedTraj sel s ω)
      (sel s (singleBallWeightedTraj sel s ω) (ω s).1) (singleBallWeightedTraj sel s ω
        (sel s (singleBallWeightedTraj sel s ω) (ω s).1) + (ω s).2) := by
  rw [singleBallWeightedTraj_def, iidTraj_succ]

private lemma condExp_indicator_ge_of_iid {n : ℕ} {S E : Type*} [MeasurableSpace S]
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] {t : ℕ} {X : (ℕ → E) → S}
    (hX : Measurable[iidFiltration E t] X) {g : S → E → Option (Fin n)}
    (hg : Measurable (Function.uncurry g)) (i : Fin n) (q : ℝ)
    (hq : ∀ s : S, q ≤ ν.real {e | g s e = some i}) : (fun _ : ℕ → E ↦ q) ≤ᵐ[iidMeasure ν]
      (iidMeasure ν)[Set.indicator {ω | g (X ω) (ω t) = some i} (1 : (ℕ → E) → ℝ) |
        iidFiltration E t] := by
  let A : Set (S × E) := {p | g p.1 p.2 = some i}
  let f : S × E → ℝ := A.indicator (fun _ ↦ 1)
  have hA : MeasurableSet A := hg (measurableSet_singleton_optionFin (some i))
  have hint : Integrable (fun ω ↦ f (X ω, ω t)) (iidMeasure ν) := (integrable_const 1).indicator
    (((hX.mono ((iidFiltration E).le t) le_rfl).prodMk (measurable_pi_apply t)) hA)
  rw [show Set.indicator {ω | g (X ω) (ω t) = some i} (1 : (ℕ → E) → ℝ) = fun ω ↦
      f (X ω, ω t) by ext ω; simp [f, A, Set.indicator_apply]]
  filter_upwards [condExp_iidFiltration_eval_ae_eq ν hX
    (measurable_const.indicator hA).stronglyMeasurable hint] with ω hω
  rw [hω, show (fun e ↦ f (X ω, e)) = (Prod.mk (X ω) ⁻¹' A).indicator 1 by
    ext e; simp [f, A, Set.indicator_apply], integral_indicator_one (measurable_prodMk_left hA)]
  exact hq (X ω)

private lemma iid_thinned_of_adapted {n m : ℕ} {c : ℝ} {E S : Type*} [MeasurableSpace E]
    [MeasurableSpace S] (ν : Measure E) [IsProbabilityMeasure ν] (X : ℕ → (ℕ → E) → S)
    (hX : Adapted (iidFiltration E) X) (g : S → E → Option (Fin n))
    (hg : Measurable (Function.uncurry g))
    (hq : ∀ (s : S) (i : Fin n), c / (n : ℝ) ≤ ν.real {e | g s e = some i}) :
    (∀ t : Fin m, Measurable[iidFiltration E (t.1 + 1)] fun ω ↦ g (X t.1 ω) (ω t.1)) ∧
      (∀ (t : Fin m) (i : Fin n), (fun _ : ℕ → E ↦ c / (n : ℝ)) ≤ᵐ[iidMeasure ν]
        (iidMeasure ν)[Set.indicator {ω | g (X t.1 ω) (ω t.1) = some i} (1 : (ℕ → E) → ℝ) |
          iidFiltration E t.1]) :=
  ⟨fun t ↦ hg.comp (((hX t.1).mono ((iidFiltration E).mono (Nat.le_succ t.1)) le_rfl).prodMk
      (measurable_iidFiltration_eval_of_lt (Nat.lt_succ_self t.1))),
    fun t i ↦ condExp_indicator_ge_of_iid ν (hX t.1) hg i (c / (n : ℝ)) fun s ↦ hq s i⟩

private lemma iIndepFun_iidMeasure_pairs {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (m : ℕ) : iIndepFun
      (fun (t : Fin m) (ω : ℕ → E) ↦ (ω (2 * t.1), ω (2 * t.1 + 1))) (iidMeasure ν) := by
  let pair : ℕ → (ℕ → E) → E × E := fun t ω ↦ (ω (2 * t), ω (2 * t + 1))
  suffices hnat : iIndepFun pair (iidMeasure ν) from hnat.precomp Fin.val_injective
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets hsets
  induction s using Finset.induction_on_max with
  | empty => simp
  | @insert t₀ s ht₀ ih =>
    have hs_m : MeasurableSet[iidFiltration E (2 * t₀)] (⋂ t ∈ s, pair t ⁻¹' sets t) :=
      MeasurableSet.biInter s.countable_toSet fun t ht ↦ by
        have hlt := ht₀ t ht; exact ((measurable_iidFiltration_eval_of_lt (by omega)).prodMk
          (measurable_iidFiltration_eval_of_lt (by omega))) (hsets t (mem_insert_of_mem ht))
    rw [show (⋂ i ∈ insert t₀ s, pair i ⁻¹' sets i) =
          (⋂ i ∈ s, pair i ⁻¹' sets i) ∩ pair t₀ ⁻¹' sets t₀ by ext ω; simp [and_comm],
      show (iidMeasure ν) ((⋂ i ∈ s, pair i ⁻¹' sets i) ∩ pair t₀ ⁻¹' sets t₀) = (iidMeasure ν)
        (⋂ i ∈ s, pair i ⁻¹' sets i) * (iidMeasure ν) (pair t₀ ⁻¹' sets t₀) from by
        simpa using indep_iidFiltration_pair ν (2 * t₀) _ _ hs_m
          ⟨sets t₀, hsets t₀ (mem_insert_self t₀ s), rfl⟩,
      mul_comm, prod_insert fun h ↦ lt_irrefl t₀ (ht₀ t₀ h)]
    exact congrArg _ (ih fun t ht ↦ hsets t (mem_insert_of_mem ht))

private lemma ae_prod_snd_mem {E₀ : Type*} [MeasurableSpace E₀] (κ : Measure E₀)
    [IsProbabilityMeasure κ] {μ : Measure ℝ} [IsProbabilityMeasure μ] (M : ℕ)
    {S : Set ℝ} (hS : MeasurableSet S) (hμ : ∀ᵐ w ∂μ, w ∈ S) :
    ∀ᵐ ω ∂(iidMeasure (κ.prod μ)), ∀ s < M, (ω s).2 ∈ S := by
  have hs (s : ℕ) : ∀ᵐ ω ∂(iidMeasure (κ.prod μ)), (ω s).2 ∈ S :=
    (ae_map_iff (f := fun ω : ℕ → E₀ × ℝ ↦ (ω s).2)
      (measurable_snd.comp (measurable_pi_apply s)).aemeasurable hS).mp (by
      rw [show (fun ω : ℕ → E₀ × ℝ ↦ (ω s).2) = Prod.snd ∘ fun ω ↦ ω s from rfl,
        ← Measure.map_map measurable_snd (measurable_pi_apply s),
        (hasLaw_iidMeasure_eval _ s).map_eq, ← Measure.snd, Measure.snd_prod]; exact hμ)
  filter_upwards [(Filter.eventually_all_finset (range M)).mpr fun s _ ↦ hs s]
    with ω hω s hlt using hω s (mem_range.mpr hlt)

private lemma ae_weights_eq_one {E₀ : Type*} [MeasurableSpace E₀] (κ : Measure E₀)
    [IsProbabilityMeasure κ] (M : ℕ) : ∀ᵐ ω ∂(iidMeasure (κ.prod (Measure.dirac (1 : ℝ)))),
      ∀ s < M, (ω s).2 = 1 := by
  simpa using ae_prod_snd_mem κ M (measurableSet_singleton (1 : ℝ)) (by simp)

private lemma measureReal_prod_snd_univ {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] (A : Set α) :
    (μ.prod ν).real {p : α × β | p.1 ∈ A} = μ.real A := by
  rw [show {p : α × β | p.1 ∈ A} = A ×ˢ Set.univ by ext ⟨a, b⟩; simp,
    measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]

private lemma measureReal_unifFin_singleton {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (unifFinMeasure n hn).real {i} = 1 / (n : ℝ) := by
  classical rw [measureReal_unifFinMeasure hn, show (univ.filter fun j : Fin n ↦
    j ∈ ({i} : Set _)) = {i} by ext j; simp, card_singleton, Nat.cast_one]

private lemma measureReal_unifFin_ne {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (unifFinMeasure n hn).real {j : Fin n | j ≠ i} = 1 - 1 / (n : ℝ) := by
  rw [show ({j : Fin n | j ≠ i} : Set (Fin n)) = ({i} : Set (Fin n))ᶜ by ext j; simp,
    measureReal_compl (measurableSet_singleton i), probReal_univ, measureReal_unifFin_singleton]

private lemma one_sub_pow_ge_one_sub_mul {n : ℕ} (hn : 0 < n) (d : ℕ) :
    1 - (d : ℝ) / (n : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ d := by
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnn : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hnp).mpr (Nat.one_le_cast.mpr hn))
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']; have := mul_le_mul_of_nonneg_left ih hnn
    have : 0 ≤ (k : ℝ) / (n : ℝ) ^ 2 := by positivity
    push_cast; linarith [show (1 - 1 / (n : ℝ)) * (1 - (k : ℝ) / n) = 1 - ((k : ℝ) + 1) / n +
      (k : ℝ) / (n : ℝ) ^ 2 by field_simp [hnp.ne']; ring]

private lemma measureReal_unifFin_prod_ne {n : ℕ} (hn : 0 < n) (i : Fin n) :
    1 - ((2 : ℕ) : ℝ) / (n : ℝ) ≤ ((unifFinMeasure n hn).prod (unifFinMeasure n hn)).real
      {p : Fin n × Fin n | i ∉ ({p.1, p.2} : Finset (Fin n))} := by
  rw [show {p : Fin n × Fin n | i ∉ ({p.1, p.2} : Finset (Fin n))} =
      {j : Fin n | j ≠ i} ×ˢ {j : Fin n | j ≠ i} by ext ⟨a, b⟩; simp [ne_comm],
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    measureReal_unifFin_ne hn i, ← sq]; exact one_sub_pow_ge_one_sub_mul hn 2

private lemma measureReal_quantile_ge_half_div {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hnδ : 1 ≤ (n : ℝ) * δ) (x : Fin n → ℝ) (i : Fin n) :
    (δ / 2) / (n : ℝ) ≤ ((unifFinMeasure n hn).prod (unifFinMeasure n hn)).real
      {p : Fin n × Fin n | qChoice δ x p = i} := by
  have hgrid := (isGridQuantile_gridQuantileOf hδ.2 hnδ).2.1
  rw [show {p : Fin n × Fin n | qChoice δ x p = i} = {p : Fin n × Fin n | binRank x
      (qChoice δ x p) = binRank x i} by ext p; simp [(binRank x).injective.eq_iff],
    rankProb_quantile hn ⟨hδ.1.le, hδ.2.le⟩ x (binRank x i), quantileProbVec_apply]
  split_ifs <;> exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

private lemma measurable_qChoice {n : ℕ} (δ : ℝ) :
    Measurable (Function.uncurry (qChoice (n := n) δ)) :=
  measurable_of_binRank_cases measurable_fst (g := fun σ (q : (Fin n → ℝ) × (Fin n × Fin n)) ↦
    if (n : ℝ) * δ < ((σ q.2.1).1 + 1 : ℝ) then q.2.1 else q.2.2)
    fun σ ↦ (Measurable.of_discrete (f := fun p : Fin n × Fin n ↦
      if (n : ℝ) * δ < ((σ p.1).1 + 1 : ℝ) then p.1 else p.2)).comp measurable_snd

private lemma chooseLighterHigherIndex_mem {n : ℕ} (x : Fin n → ℝ) (i₁ i₂ : Fin n) :
    chooseLighterHigherIndex x i₁ i₂ = i₁ ∨ chooseLighterHigherIndex x i₁ i₂ = i₂ := by
  rw [chooseLighterHigherIndex_def]; split_ifs <;> simp

private lemma chooseLighterDChoice_mem {n d : ℕ} (hd : 1 ≤ d) (x : Fin n → ℝ)
    (cand : Fin d → Fin n) : ∃ j : Fin d, chooseLighterDChoice hd x cand = cand j := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' (univ_nonempty : (univ : Finset (Fin d)).Nonempty)
    fun j ↦ binRank x (cand j)
  exact ⟨j, by rw [chooseLighterDChoice_def, hj, Equiv.symm_apply_apply]⟩

private lemma one_le_mul_of_ceil_add_two_le {n N₁ : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hn : max N₁ (Nat.ceil (2 / δ) + 2) ≤ n) : N₁ ≤ n ∧ 1 ≤ (n : ℝ) * δ :=
  have hc : 2 / δ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (by have := (le_max_right N₁ _).trans hn; omega))
  ⟨(le_max_left _ _).trans hn, by linarith [(div_le_iff₀ hδ).mp hc]⟩

private lemma binCount_le_card_range {n m : ℕ} {E : Type*} (B : Fin m → (ℕ → E) → Option (Fin n))
    (f : ℕ → (ℕ → E) → Fin n) (ω : ℕ → E) (i : Fin n)
    (hB : ∀ t : Fin m, B t ω = some i → f t.1 ω = i) :
    (binCount B i ω : ℝ) ≤ (((range m).filter fun s ↦ f s ω = i).card : ℝ) := by
  rw [binCount_apply]; exact Nat.cast_le.mpr (card_le_card_of_injOn Fin.val (fun t ht ↦ by
    rw [mem_coe, mem_filter] at ht ⊢; exact ⟨mem_range.mpr t.2, hB t ht.2⟩)
    fun _ _ _ _ h ↦ Fin.ext h)

private lemma traj_path_bounds {n m : ℕ} {E : Type*} (X : ℕ → (ℕ → E) → Fin n → ℝ)
    (idx : ℕ → (ℕ → E) → Fin n) (wt : ℕ → (ℕ → E) → ℝ) (hX0 : ∀ ω, X 0 ω = 0)
    (hXstep : ∀ s ω, X (s + 1) ω = Function.update (X s ω) (idx s ω) (X s ω (idx s ω) + wt s ω))
    (ω : ℕ → E) (w_hi : ℝ) (hw : ∀ s < m, 1 ≤ wt s ω ∧ wt s ω ≤ w_hi) :
    (m : ℝ) ≤ totalWeight (X m ω) ∧ totalWeight (X m ω) ≤ (m : ℝ) * w_hi ∧
      (∀ B : Fin m → (ℕ → E) → Option (Fin n),
        (∀ t : Fin m, ∀ i : Fin n, B t ω = some i → idx t.1 ω = i) →
        ∀ i : Fin n, (binCount B i ω : ℝ) ≤ X m ω i) ∧
      (∀ T : Fin m → Finset (Fin n), (∀ t : Fin m, idx t.1 ω ∈ T t) →
        ∀ i : Fin n, (∀ t : Fin m, i ∉ T t) → X m ω i = 0) := by
  suffices h : ∀ k ≤ m, (k : ℝ) ≤ totalWeight (X k ω) ∧ totalWeight (X k ω) ≤ (k : ℝ) * w_hi ∧
      (∀ i : Fin n, (((range k).filter fun s ↦ idx s ω = i).card : ℝ) ≤ X k ω i) ∧
      (∀ i : Fin n, (∀ s < k, idx s ω ≠ i) → X k ω i = 0) by
    obtain ⟨h1, h2, h3, h4⟩ := h m le_rfl
    exact ⟨h1, h2, fun B hB i ↦ (binCount_le_card_range B idx ω i fun t ↦ hB t i).trans (h3 i),
      fun T hT i hi ↦ h4 i fun s hs h' ↦ hi ⟨s, hs⟩ (h' ▸ hT ⟨s, hs⟩)⟩
  intro k hk; induction k with
  | zero => simp [hX0 ω]
  | succ k ih =>
    obtain ⟨hw_lo, hw_hi, hcnt, hz⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨hwt_lo, hwt_hi⟩ := hw k hk; rw [hXstep k ω, totalWeight_update_add]
    refine ⟨by push_cast; linarith, by push_cast; linarith, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Finset.range_add_one, filter_insert]; by_cases hki : idx k ω = i
      · subst hki; rw [ite_eq_left rfl, card_insert_of_notMem (by simp), Function.update_self]
        push_cast; linarith [hcnt (idx k ω)]
      · rw [ite_eq_right hki, Function.update_of_ne (Ne.symm hki)]; exact hcnt i
    · rw [Function.update_of_ne (Ne.symm (hi k (Nat.lt_succ_self k)))]
      exact hz i fun s hs ↦ hi s (Nat.lt_succ_of_lt hs)

private lemma resetMemoryLoads_even_bounds {n : ℕ} (hn : 0 < n) (m : ℕ) (ω : ℕ → Fin n × ℝ)
    (hw : ∀ s < 2 * m, (ω s).2 = 1) : totalWeight (resetMemoryLoads hn (2 * m) ω) = 2 * (m : ℝ) ∧
      (∀ i : Fin n, (binCount (fun (t : Fin m) (ω' : ℕ → Fin n × ℝ) ↦
        some (ω' (2 * t.1)).1) i ω : ℝ) ≤ resetMemoryLoads hn (2 * m) ω i) ∧
      (∀ i : Fin n, (∀ t < m, i ≠ (ω (2 * t)).1 ∧ i ≠ (ω (2 * t + 1)).1) →
        resetMemoryLoads hn (2 * m) ω i = 0) := by
  suffices h : totalWeight (resetMemoryLoads hn (2 * m) ω) = 2 * (m : ℝ) ∧
      (∀ i : Fin n, (((range m).filter fun t ↦ (ω (2 * t)).1 = i).card : ℝ) ≤
        resetMemoryLoads hn (2 * m) ω i) ∧ (∀ i : Fin n, (∀ t < m, i ≠ (ω (2 * t)).1 ∧
        i ≠ (ω (2 * t + 1)).1) → resetMemoryLoads hn (2 * m) ω i = 0) from
    ⟨h.1, fun i ↦ (binCount_le_card_range (fun (t : Fin m) (ω' : ℕ → Fin n × ℝ) ↦
      some (ω' (2 * t.1)).1) (fun s ω' ↦ (ω' (2 * s)).1) ω i
      fun _ h' ↦ Option.some.inj h').trans (h.2.1 i), h.2.2⟩
  induction m with
  | zero => simp [resetMemoryLoads_zero]
  | succ k ih =>
    obtain ⟨hW, hcnt, hzero⟩ := ih fun s hs ↦ hw s (by omega)
    have heven : resetMemoryLoads hn (2 * k + 1) ω = Function.update (resetMemoryLoads hn (2 * k)
        ω) (ω (2 * k)).1 (resetMemoryLoads hn (2 * k) ω (ω (2 * k)).1 + 1) := by
      rw [resetMemoryLoads_even_succ, hw (2 * k) (by omega)]
    let tgt := chooseLighterHigherIndex (resetMemoryLoads hn (2 * k) ω)
      (ω (2 * k)).1 (ω (2 * k + 1)).1
    have hodd : resetMemoryLoads hn (2 * (k + 1)) ω = Function.update (resetMemoryLoads hn
        (2 * k + 1) ω) tgt (resetMemoryLoads hn (2 * k + 1) ω tgt + 1) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, resetMemoryLoads_odd_succ,
        hw (2 * k + 1) (by omega)]
    refine ⟨by rw [hodd, totalWeight_update_add, heven, totalWeight_update_add, hW]; push_cast
               ring, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · have hle : resetMemoryLoads hn (2 * k + 1) ω i ≤ resetMemoryLoads hn (2 * (k + 1)) ω i := by
        rw [hodd]; by_cases hit : i = tgt
        · subst hit; rw [Function.update_self]; linarith
        · rw [Function.update_of_ne hit]
      refine le_trans ?_ hle; rw [Finset.range_add_one, filter_insert, heven]
      by_cases hki : (ω (2 * k)).1 = i
      · subst hki; rw [ite_eq_left rfl, card_insert_of_notMem (by simp), Function.update_self]
        push_cast; linarith [hcnt (ω (2 * k)).1]
      · rw [ite_eq_right hki, Function.update_of_ne (Ne.symm hki)]; exact hcnt i
    · obtain ⟨h0, h1⟩ := hi k (Nat.lt_succ_self k)
      have ht : i ≠ tgt := by
        dsimp only [tgt]
        rcases chooseLighterHigherIndex_mem (resetMemoryLoads hn (2 * k) ω)
          (ω (2 * k)).1 (ω (2 * k + 1)).1 with h | h <;> rwa [h]
      rw [hodd, Function.update_of_ne ht, heven, Function.update_of_ne h0]
      exact hzero i fun t ht' ↦ hi t (Nat.lt_succ_of_lt ht')

private lemma step_add_expMeasure_allocGap_lower_bound :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ} {E₀ : Type*} [MeasurableSpace E₀] (κ : Measure E₀)
      [IsProbabilityMeasure κ] (X : ℕ → (ℕ → E₀ × ℝ) → Fin n → ℝ), N₀ ≤ n → (∀ ω, X 0 ω = 0) →
      (∀ s ω, ∃ i : Fin n, X (s + 1) ω = Function.update (X s ω) i (X s ω i + (ω s).2)) →
      1 - (n : ℝ)⁻¹ ≤ (iidMeasure (κ.prod (expMeasure 1))).real
        {ω | (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ allocGap (X n ω)} := by
  have : IsProbabilityMeasure (expMeasure 1) :=
    isFiniteMgfZeta_expMeasure_one.isProbabilityMeasure
  obtain ⟨N₀, hN₀, hexp⟩ := exists_expMeasure_allocGap_lower_bound
  refine ⟨N₀, hN₀, fun {n E₀} _ κ _ X hn hX0 hstep ↦ hexp hn
    (fun t ↦ measurable_snd.comp (measurable_pi_apply t.1))
    (((iIndepFun_iidMeasure_eval (κ.prod (expMeasure 1))).precomp Fin.val_injective).comp
      (fun (_ : Fin n) (ew : E₀ × ℝ) ↦ ew.2) fun _ ↦ measurable_snd)
    (fun t ↦ ⟨(measurable_snd.comp (measurable_pi_apply t.1)).aemeasurable, by
      rw [← Measure.map_map measurable_snd (measurable_pi_apply t.1),
        (hasLaw_iidMeasure_eval _ t.1).map_eq, ← Measure.snd, Measure.snd_prod]⟩) ?_⟩
  filter_upwards [ae_prod_snd_mem κ n measurableSet_Ici
    isFiniteMgfZeta_expMeasure_one.ae_nonneg] with ω hω
  suffices h : ∀ m ≤ n, totalWeight (X m ω) = ∑ s ∈ range m, (ω s).2 ∧
      (∀ i : Fin n, 0 ≤ X m ω i) ∧ (∀ t < m, ∃ i : Fin n, (ω t).2 ≤ X m ω i) by
    obtain ⟨hW, _, hex⟩ := h n le_rfl; rw [← Fin.sum_univ_eq_sum_range] at hW
    exact ⟨hW.le, fun t ↦ hex t.1 t.2⟩
  intro m hm; induction m with
  | zero => simp [hX0 ω]
  | succ k ih =>
    obtain ⟨hW, hnn, hex⟩ := ih (Nat.le_of_succ_le hm); obtain ⟨j, hj⟩ := hstep k ω
    have hwk : 0 ≤ (ω k).2 := hω k hm
    have hmono : ∀ i : Fin n, X k ω i ≤ X (k + 1) ω i := fun i ↦ by
      rw [hj]; by_cases hij : i = j
      · subst hij; rw [Function.update_self]; linarith
      · rw [Function.update_of_ne hij]
    refine ⟨by rw [hj, totalWeight_update_add, hW, sum_range_succ],
      fun i ↦ (hnn i).trans (hmono i), fun t ht ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with htk | rfl
    · obtain ⟨i, hi⟩ := hex t htk; exact ⟨i, hi.trans (hmono i)⟩
    · exact ⟨j, by rw [hj, Function.update_self]; linarith [hnn j]⟩

private lemma iidTraj_thinned_props {n m : ℕ} {q w_hi : ℝ} (hw_hi : 0 ≤ w_hi)
    {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (step : (Fin n → ℝ) → E → Fin n → ℝ)
    (idx : (Fin n → ℝ) → E → Fin n) (wt : (Fin n → ℝ) → E → ℝ)
    (hstep : ∀ x e, step x e = Function.update x (idx x e) (x (idx x e) + wt x e))
    (hwt : ∀ᵐ ω ∂iidMeasure ν, ∀ s < m,
      let X := iidTraj (0 : Fin n → ℝ) fun _ ↦ step
      1 ≤ wt (X s ω) (ω s) ∧ wt (X s ω) (ω s) ≤ w_hi)
    (hX : Adapted (iidFiltration E) (iidTraj (0 : Fin n → ℝ) fun _ ↦ step))
    (g : (Fin n → ℝ) → E → Option (Fin n)) (hg : Measurable (Function.uncurry g))
    (hagree : ∀ x e i, g x e = some i → idx x e = i)
    (hq : ∀ x i, q / (n : ℝ) ≤ ν.real {e | g x e = some i}) :
    let P := iidMeasure ν; let X := iidTraj (0 : Fin n → ℝ) fun _ ↦ step
    let B : Fin m → (ℕ → E) → Option (Fin n) := fun t ω ↦ g (X t.1 ω) (ω t.1)
    (∀ t : Fin m, Measurable[iidFiltration E (t.1 + 1)] (B t)) ∧
      (∀ (t : Fin m) (i : Fin n), (fun _ : ℕ → E ↦ q / (n : ℝ)) ≤ᵐ[P]
        P[Set.indicator {ω | B t ω = some i} (1 : (ℕ → E) → ℝ) | iidFiltration E t.1]) ∧
      (∀ᵐ ω ∂P, totalWeight (X m ω) ≤ ((m : ℝ) + 1) * w_hi ∧
        ∀ i : Fin n, (binCount B i ω : ℝ) ≤ X m ω i) := by
  obtain ⟨hB, hcond⟩ := iid_thinned_of_adapted ν _ hX g hg hq
  refine ⟨hB, hcond, hwt.mono fun ω hω ↦ ?_⟩
  have hpb := traj_path_bounds (m := m) (iidTraj 0 fun _ ↦ step)
    (fun s ω' ↦ idx (iidTraj 0 (fun _ ↦ step) s ω') (ω' s))
    (fun s ω' ↦ wt (iidTraj 0 (fun _ ↦ step) s ω') (ω' s)) (fun _ ↦ iidTraj_zero _ _ _)
    (fun s ω' ↦ by rw [iidTraj_succ, hstep]) ω w_hi hω
  exact ⟨hpb.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) hw_hi),
    hpb.2.2.1 _ fun t i h ↦ hagree _ _ i h⟩

private lemma twinningWithQuantile_thinned_props {n m : ℕ} (hn_pos : 0 < n) (δ q : ℝ)
    (hq : q ≤ 1) : let P := iidMeasure (unifFinMeasure n hn_pos)
    let B : Fin m → (ℕ → Fin n) → Option (Fin n) := fun t ω ↦ some (ω t.1)
    (∀ t : Fin m, Measurable[iidFiltration (Fin n) (t.1 + 1)] (B t)) ∧
      (∀ (t : Fin m) (i : Fin n), (fun _ : ℕ → Fin n ↦ q / (n : ℝ)) ≤ᵐ[P] P[Set.indicator
        {ω | B t ω = some i} (1 : (ℕ → Fin n) → ℝ) | iidFiltration (Fin n) t.1]) ∧
      (∀ᵐ ω ∂P, totalWeight (twinningWithQuantileTraj n δ m ω) ≤ ((m : ℝ) + 1) * 2 ∧
        ∀ i : Fin n, (binCount B i ω : ℝ) ≤ twinningWithQuantileTraj n δ m ω i) := by
  rw [twinningWithQuantileTraj_def]
  exact iidTraj_thinned_props (by norm_num) (unifFinMeasure n hn_pos)
    (twinningWithQuantileStep δ) (fun _ i ↦ i)
    (fun x i ↦ if (n : ℝ) * δ < ((binRank x i).1 + 1 : ℝ) then 2 else 1)
    (fun x i ↦ by rw [twinningWithQuantileStep_def])
    (Filter.Eventually.of_forall fun _ _ _ ↦ by
      dsimp only; split_ifs <;> constructor <;> norm_num)
    (by rw [← twinningWithQuantileTraj_def]; exact adapted_twinningWithQuantileTraj n δ)
    (fun _ i ↦ some i) (Measurable.of_discrete.comp measurable_snd)
    (fun _ _ _ h ↦ Option.some.inj h)
    fun _ i ↦ by rw [show {e : Fin n | some e = some i} = {i} by ext e; simp,
      measureReal_unifFin_singleton hn_pos i]; exact div_le_div_of_nonneg_right hq (by positivity)

private lemma quantileWithPenalty_thinned_props {n m : ℕ} (hn_pos : 0 < n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hnδ : 1 ≤ (n : ℝ) * δ) :
    let P := iidMeasure ((unifFinMeasure n hn_pos).prod (unifFinMeasure n hn_pos))
    let B : Fin m → (ℕ → Fin n × Fin n) → Option (Fin n) :=
      fun t ω ↦ some (qChoice δ (quantileWithPenaltyTraj n δ t.1 ω) (ω t.1))
    (∀ t : Fin m, Measurable[iidFiltration (Fin n × Fin n) (t.1 + 1)] (B t)) ∧
      (∀ (t : Fin m) (i : Fin n), (fun _ : ℕ → Fin n × Fin n ↦ (δ / 2) / (n : ℝ)) ≤ᵐ[P]
        P[Set.indicator {ω | B t ω = some i} (1 : (ℕ → Fin n × Fin n) → ℝ) |
          iidFiltration (Fin n × Fin n) t.1]) ∧
      (∀ᵐ ω ∂P, totalWeight (quantileWithPenaltyTraj n δ m ω) ≤ ((m : ℝ) + 1) * 2 ∧
        ∀ i : Fin n, (binCount B i ω : ℝ) ≤ quantileWithPenaltyTraj n δ m ω i) := by
  rw [quantileWithPenaltyTraj_def]
  exact iidTraj_thinned_props (by norm_num)
    ((unifFinMeasure n hn_pos).prod (unifFinMeasure n hn_pos))
    (quantileWithPenaltyStep δ) (qChoice δ)
    (fun x p ↦ if (n : ℝ) * δ < ((binRank x p.1).1 + 1 : ℝ) then 1 else 2)
    (fun x p ↦ by rw [quantileWithPenaltyStep_def]; dsimp only [qChoice]; split_ifs <;> rfl)
    (Filter.Eventually.of_forall fun _ _ _ ↦ by dsimp only; split_ifs <;> constructor <;> norm_num)
    (by rw [← quantileWithPenaltyTraj_def]; exact adapted_quantileWithPenaltyTraj n δ)
    (fun x p ↦ some (qChoice δ x p))
    (Measurable.of_discrete.comp (measurable_qChoice δ)) (fun _ _ _ h ↦ Option.some.inj h)
    fun x i ↦ by simpa only [Option.some.injEq] using
      measureReal_quantile_ge_half_div hn_pos hδ hnδ x i

private lemma resetMemory_thinned_props {n m : ℕ} (hn_pos : 0 < n) :
    let P := iidMeasure ((unifFinMeasure n hn_pos).prod (Measure.dirac (1 : ℝ)))
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin n × ℝ)) :=
      { seq := fun t ↦ iidFiltration (Fin n × ℝ) (2 * t)
        mono' := fun _ _ _ ↦ (iidFiltration _).mono (by omega)
        le' := fun t ↦ (iidFiltration _).le (2 * t) }
    let B : Fin m → (ℕ → Fin n × ℝ) → Option (Fin n) := fun t ω ↦ some (ω (2 * t.1)).1
    (∀ t : Fin m, Measurable[ℱ (t.1 + 1)] (B t)) ∧
      (∀ (t : Fin m) (i : Fin n), (fun _ : ℕ → Fin n × ℝ ↦ (1 : ℝ) / (n : ℝ)) ≤ᵐ[P]
        P[Set.indicator {ω | B t ω = some i} (1 : (ℕ → Fin n × ℝ) → ℝ) | ℱ t.1]) ∧
      (∀ᵐ ω ∂P, totalWeight (resetMemoryLoads hn_pos (2 * m) ω) ≤ ((m : ℝ) + 1) * 2 ∧
        ∀ i : Fin n, (binCount B i ω : ℝ) ≤ resetMemoryLoads hn_pos (2 * m) ω i) := by
  let ν := (unifFinMeasure n hn_pos).prod (Measure.dirac (1 : ℝ))
  refine ⟨fun t ↦ (Measurable.of_discrete (f := (some : Fin n → Option (Fin n)))).comp
      (measurable_fst.comp (measurable_iidFiltration_eval_of_lt (by omega))),
    fun t i ↦ condExp_indicator_ge_of_iid ν (X := fun _ ↦ ()) measurable_const
      (g := fun (_ : Unit) (e : Fin n × ℝ) ↦ some e.1)
      ((Measurable.of_discrete.comp measurable_fst).comp measurable_snd) i ((1 : ℝ) / (n : ℝ))
      fun _ ↦ by rw [show {e : Fin n × ℝ | some e.1 = some i} = {e | e.1 ∈ ({i} : Set _)} by
        ext ⟨a, w⟩; simp, measureReal_prod_snd_univ, measureReal_unifFin_singleton hn_pos i], ?_⟩
  filter_upwards [ae_weights_eq_one (unifFinMeasure n hn_pos) (2 * m)] with ω hω
  obtain ⟨hW, hcnt, _⟩ := resetMemoryLoads_even_bounds hn_pos m ω hω; exact ⟨by linarith, hcnt⟩

end Helpers

/-! ### 2. General $\Omega(\log n)$ Gap Lower Bound and Corollaries 7.2–7.4 -/

section GapLowerBounds

/-- **General $\Omega(\log n)$ gap lower bound**. -/
theorem general_allocGap_log_lower_bound {c c_max : ℝ} (hc : 0 < c) (hc_max : 0 < c_max) :
    ∃ C > 0, ∃ κ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n K : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
      {B : Fin K → Ω → Option (Fin n)} {X : Ω → Fin n → ℝ}, N₀ ≤ n →
      |(K : ℝ) - C * (n : ℝ) * Real.log (n : ℝ)| ≤ 1 →
      (∀ t : Fin K, Measurable[ℱ (t.1 + 1)] (B t)) → (∀ (t : Fin K) (i : Fin n),
        (fun _ : Ω ↦ min c 1 / (n : ℝ)) ≤ᵐ[P] P[Set.indicator {ω | B t ω = some i} (1 : Ω → ℝ) |
          ℱ t.1]) → (∀ᵐ ω ∂P, totalWeight (X ω) ≤ ((K : ℝ) + 1) * c_max ∧
        ∀ i : Fin n, (binCount B i ω : ℝ) ≤ X ω i) →
      1 - (n : ℝ)⁻¹ ≤ P.real {ω | κ * Real.log (n : ℝ) ≤ allocGap (X ω)} :=
  exists_allocGap_log_lower_bound hc hc_max

/-- **Corollary 7.2**. -/
theorem twinningWithQuantile_allocGap_log_lower_bound {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∃ κ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n K : ℕ} (hn_pos : 0 < n), N₀ ≤ n →
      |(K : ℝ) - C * (n : ℝ) * Real.log (n : ℝ)| ≤ 1 → 1 - (n : ℝ)⁻¹ ≤
        (iidMeasure (unifFinMeasure n hn_pos)).real
          {ω | κ * Real.log (n : ℝ) ≤ allocGap (twinningWithQuantileTraj n δ K ω)} := by
  obtain ⟨C, hC, κ, hκ, N₀, hN₀, hg⟩ :=
    general_allocGap_log_lower_bound hδ.1 (by norm_num : (0 : ℝ) < 2)
  refine ⟨C, hC, κ, hκ, N₀, hN₀, fun {n K} hn hn₀ hK ↦ ?_⟩
  obtain ⟨hB, hc, hp⟩ := twinningWithQuantile_thinned_props (m := K) hn δ δ hδ.2.le
  rw [min_eq_left hδ.2.le] at hg; exact hg (iidFiltration (Fin n)) hn₀ hK hB hc hp

/-- **Corollary 7.3**. -/
theorem quantileWithPenalty_allocGap_log_lower_bound {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∃ κ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n K : ℕ} (hn_pos : 0 < n), N₀ ≤ n →
      |(K : ℝ) - C * (n : ℝ) * Real.log (n : ℝ)| ≤ 1 → 1 - (n : ℝ)⁻¹ ≤ (iidMeasure
        ((unifFinMeasure n hn_pos).prod (unifFinMeasure n hn_pos))).real
        {ω | κ * Real.log (n : ℝ) ≤ allocGap (quantileWithPenaltyTraj n δ K ω)} := by
  obtain ⟨C, hC, κ, hκ, N₁, _, hg⟩ := general_allocGap_log_lower_bound
    (by linarith [hδ.1] : (0 : ℝ) < δ / 2) (by norm_num : (0 : ℝ) < 2)
  refine ⟨C, hC, κ, hκ, max N₁ (Nat.ceil (2 / δ) + 2), by omega, fun {n K} hn hn₀ hK ↦ ?_⟩
  obtain ⟨hn₁, hnδ⟩ := one_le_mul_of_ceil_add_two_le hδ.1 hn₀
  obtain ⟨hB, hc, hp⟩ := quantileWithPenalty_thinned_props (m := K) hn hδ hnδ
  rw [min_eq_left (by linarith [hδ.2])] at hg; exact hg (iidFiltration _) hn₁ hK hB hc hp

/-- **Corollary 7.4**. -/
theorem resetMemory_allocGap_log_lower_bound :
    ∃ C > 0, ∃ κ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n K : ℕ} (hn_pos : 0 < n), N₀ ≤ n →
      |(K : ℝ) - C * (n : ℝ) * Real.log (n : ℝ)| ≤ 1 →
      1 - (n : ℝ)⁻¹ ≤ (iidMeasure ((unifFinMeasure n hn_pos).prod (Measure.dirac (1 : ℝ)))).real
        {ω | κ * Real.log (n : ℝ) ≤ allocGap (resetMemoryLoads hn_pos (2 * K) ω)} := by
  obtain ⟨C, hC, κ, hκ, N₀, hN₀, hg⟩ :=
    general_allocGap_log_lower_bound zero_lt_one (by norm_num : (0 : ℝ) < 2)
  refine ⟨C, hC, κ, hκ, N₀, hN₀, fun {n K} hn hn₀ hK ↦ ?_⟩
  obtain ⟨hB, hc, hp⟩ := resetMemory_thinned_props (m := K) hn
  rw [min_self] at hg; exact hg _ hn₀ hK hB hc hp

end GapLowerBounds

/-! ### 3. Coupon-Collector Underload Remark and Lemma 7.8 -/

section UnderloadLowerBounds

private lemma iid_avoid_prob {n d m : ℕ} {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (binsOf : E → Finset (Fin n))
    (hm : ∀ i : Fin n, MeasurableSet {a : E | i ∉ binsOf a})
    (havoid : ∀ i : Fin n, 1 - (d : ℝ) / (n : ℝ) ≤ ν.real {a : E | i ∉ binsOf a})
    (t : Fin m) (i : Fin n) :
    1 - (d : ℝ) / (n : ℝ) ≤ (iidMeasure ν).real {ω | i ∉ binsOf (ω t.1)} := by
  rw [show {ω : ℕ → E | i ∉ binsOf (ω t.1)} = (fun ω ↦ ω t.1) ⁻¹' {a | i ∉ binsOf a} from rfl,
    ← map_measureReal_apply (measurable_pi_apply t.1) (hm i),
    (hasLaw_iidMeasure_eval ν t.1).map_eq]; exact havoid i

private lemma iid_step_underload_count {d : ℕ} (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z w_hi : ℝ} {E : Type*} [MeasurableSpace E]
      (κ : Measure E) [IsProbabilityMeasure κ] (step : (Fin n → ℝ) → E → Fin n → ℝ)
      (idx : (Fin n → ℝ) → E → Fin n) (wt : (Fin n → ℝ) → E → ℝ) (binsOf : E → Finset (Fin n)),
      N₀ ≤ n → z ∈ Set.Ioo (0 : ℝ) ((1 / (8 * (d : ℝ))) * Real.log (n : ℝ)) →
      (n : ℝ) * z ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) * z + 1 →
      (∀ x e, step x e = Function.update x (idx x e) (x (idx x e) + wt x e)) →
      (∀ᵐ ω ∂iidMeasure κ, ∀ s < m,
        let X := iidTraj (0 : Fin n → ℝ) (fun _ ↦ step)
        1 ≤ wt (X s ω) (ω s) ∧ wt (X s ω) (ω s) ≤ w_hi) →
      (∀ e, (binsOf e).card ≤ d) → (∀ i : Fin n, MeasurableSet {e : E | i ∉ binsOf e}) →
      (∀ i : Fin n, 1 - (d : ℝ) / (n : ℝ) ≤ κ.real {e : E | i ∉ binsOf e}) →
      (∀ x e, idx x e ∈ binsOf e) → 1 - (n : ℝ)⁻¹ ≤ (iidMeasure κ).real
        {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * (d : ℝ) * z) ≤ ((univ.filter fun i : Fin n ↦
          sortedNormLoad (iidTraj (0 : Fin n → ℝ) (fun _ ↦ step) m ω) i ≤ -z).card : ℝ)} := by
  obtain ⟨N₀, hN₀, hunder⟩ := exists_underload_count_lower_bound hd
  refine ⟨N₀, hN₀, fun {n m z w_hi E} _ κ _ step idx wt binsOf hn hz hm_lo hm_hi hstep hwt hc
      hm havoid hmem ↦ hunder hn hz hm_lo hm_hi hc hm (fun t ↦ measurable_pi_apply t.1)
    ((iIndepFun_iidMeasure_eval κ).precomp Fin.val_injective) (iid_avoid_prob κ binsOf hm havoid)
    (hwt.mono fun ω hω ↦ ?_)⟩
  have hpb := traj_path_bounds (m := m) (iidTraj 0 fun _ ↦ step)
    (fun s ω' ↦ idx (iidTraj 0 (fun _ ↦ step) s ω') (ω' s))
    (fun s ω' ↦ wt (iidTraj 0 (fun _ ↦ step) s ω') (ω' s)) (fun _ ↦ iidTraj_zero _ _ _)
    (fun s ω' ↦ by rw [iidTraj_succ, hstep]) ω w_hi hω
  exact ⟨hpb.1, fun i hi ↦ (hpb.2.2.2 (fun t ↦ binsOf (ω t.1)) (fun t ↦ hmem _ _) i hi).le⟩

private lemma singleBall_underload_count {d : ℕ} (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} {E₀ : Type*} [MeasurableSpace E₀]
      (κ : Measure E₀) [IsProbabilityMeasure κ] (sel : (Fin n → ℝ) → E₀ → Fin n)
      (bins₀ : E₀ → Finset (Fin n)), N₀ ≤ n →
      z ∈ Set.Ioo (0 : ℝ) ((1 / (8 * (d : ℝ))) * Real.log (n : ℝ)) → (n : ℝ) * z ≤ (m : ℝ) →
      (m : ℝ) ≤ (n : ℝ) * z + 1 → (∀ e, (bins₀ e).card ≤ d) →
      (∀ i : Fin n, MeasurableSet {e : E₀ | i ∉ bins₀ e}) →
      (∀ i : Fin n, 1 - (d : ℝ) / (n : ℝ) ≤ κ.real {e : E₀ | i ∉ bins₀ e}) →
      (∀ x e, sel x e ∈ bins₀ e) → 1 - (n : ℝ)⁻¹ ≤ (iidMeasure (κ.prod (Measure.dirac 1))).real
        {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * (d : ℝ) * z) ≤ ((univ.filter fun i : Fin n ↦
          sortedNormLoad (singleBallWeightedTraj (fun _ ↦ sel) m ω) i ≤ -z).card : ℝ)} := by
  obtain ⟨N₀, hN₀, hunder⟩ := iid_step_underload_count hd
  refine ⟨N₀, hN₀, fun {n m z E₀} _ κ _ sel bins₀ hn hz hm_lo hm_hi hc hm havoid hmem ↦ ?_⟩
  rw [singleBallWeightedTraj_def]
  exact hunder (w_hi := 1) (κ.prod (Measure.dirac 1))
    (fun x ew ↦ Function.update x (sel x ew.1) (x (sel x ew.1) + ew.2))
    (fun x ew ↦ sel x ew.1) (fun _ ew ↦ ew.2) (fun ew ↦ bins₀ ew.1) hn hz hm_lo hm_hi
    (fun _ _ ↦ rfl) ((ae_weights_eq_one κ m).mono fun ω hω s hs ↦ by
      rw [hω s hs]; exact ⟨le_rfl, le_rfl⟩)
    (fun ew ↦ hc ew.1) (fun i ↦ measurable_fst (hm i)) (fun i ↦ by
      rw [show {ew : E₀ × ℝ | i ∉ bins₀ ew.1} = {ew | ew.1 ∈ {e | i ∉ bins₀ e}} from rfl,
        measureReal_prod_snd_univ]; exact havoid i)
    fun x ew ↦ hmem x ew.1

private lemma min_of_underload {n m : ℕ} (d : ℝ) {C : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d) (hn : 4 ≤ n) (hC : C = 1 / (16 * d))
    (x : Ω → Fin n → ℝ) (hm_lo : (n : ℝ) * (C * Real.log (n : ℝ)) ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ (n : ℝ) * (C * Real.log (n : ℝ)) + 1)
    (hunder : ∀ {z : ℝ}, z ∈ Set.Ioo (0 : ℝ) ((1 / (8 * d)) * Real.log (n : ℝ)) →
      (n : ℝ) * z ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) * z + 1 → 1 - (n : ℝ)⁻¹ ≤ P.real
        {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * d * z) ≤
          ((univ.filter fun i : Fin n ↦ sortedNormLoad (x ω) i ≤ -z).card : ℝ)}) :
    1 - (n : ℝ)⁻¹ ≤ P.real {ω | ∃ i : Fin n, sortedNormLoad (x ω) i ≤ -C * Real.log (n : ℝ)} := by
  subst hC; have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); have hd0 : d ≠ 0 := by linarith
  have hlp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hz : (1 / (16 * d)) * Real.log n ∈ Set.Ioo 0 ((1 / (8 * d)) * Real.log n) :=
    ⟨by positivity, mul_lt_mul_of_pos_right
      (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith) hlp⟩
  have h2dz : -(1 / 2 : ℝ) * Real.log n ≤ -2 * d * ((1 / (16 * d)) * Real.log n) := by
    rw [show -2 * d * ((1 / (16 * d)) * Real.log n) = -(1 / 8 : ℝ) * Real.log n by
      field_simp [hd0]; ring]; nlinarith
  have hsqrt : Real.sqrt n ≤ n * Real.exp (-(1 / 2 : ℝ) * Real.log n) := by
    rw [show -(1 / 2 : ℝ) * Real.log n = Real.log (Real.sqrt n) - Real.log n by
      rw [Real.log_sqrt hnp.le]; ring, Real.exp_sub,
      Real.exp_log (Real.sqrt_pos.mpr hnp), Real.exp_log hnp, mul_div_cancel₀ _ hnp.ne']
  have hsq2 : (2 : ℝ) ≤ Real.sqrt n :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hcnt : (1 : ℝ) ≤ 1 / 2 * n * Real.exp (-2 * d * ((1 / (16 * d)) * Real.log n)) := by
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2dz) hnp.le; nlinarith
  refine (hunder hz hm_lo hm_hi).trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨i, hi⟩ := card_pos.mp (by exact_mod_cast lt_of_lt_of_le zero_lt_one (hcnt.trans hω))
  rw [mem_filter] at hi; exact ⟨i, by linarith [hi.2]⟩

/-- **Lemma 7.8** for $\mathrm{OneChoice}$. -/
theorem oneChoice_underload_count_lower_bound :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} (hn_pos : 0 < n), N₀ ≤ n →
      z ∈ Set.Ioo (0 : ℝ) ((1 / (8 * (1 : ℝ))) * Real.log (n : ℝ)) → (n : ℝ) * z ≤ (m : ℝ) →
      (m : ℝ) ≤ (n : ℝ) * z + 1 → 1 - (n : ℝ)⁻¹ ≤
        (iidMeasure ((unifFinMeasure n hn_pos).prod (Measure.dirac (1 : ℝ)))).real
          {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * (1 : ℝ) * z) ≤ ((univ.filter fun i : Fin n ↦
            sortedNormLoad (oneChoiceTraj n m ω) i ≤ -z).card : ℝ)} := by
  obtain ⟨N₀, hN₀, h⟩ := singleBall_underload_count (d := 1) le_rfl
  refine ⟨N₀, hN₀, fun {n m z} hn hn₀ hz h1 h2 ↦ ?_⟩; rw [oneChoiceTraj_def]
  have hres := h (unifFinMeasure n hn) (fun _ i ↦ i) (fun j ↦ {j}) hn₀
    (by simpa only [Nat.cast_one] using hz) h1 h2
    (fun _ ↦ by simp) (fun _ ↦ MeasurableSet.of_discrete) (fun i ↦ by
      rw [show {j : Fin n | i ∉ ({j} : Finset _)} = {j | j ≠ i} by ext j; simp [ne_comm],
        measureReal_unifFin_ne hn i, Nat.cast_one])
    fun _ _ ↦ by simp
  simpa only [Nat.cast_one] using hres

/-- **Lemma 7.8** for $(1 + \beta)$. -/
theorem onePlusBeta_underload_count_lower_bound :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {β z : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hn_pos : 0 < n),
      N₀ ≤ n → z ∈ Set.Ioo (0 : ℝ) ((1 / (8 * (2 : ℝ))) * Real.log (n : ℝ)) →
      (n : ℝ) * z ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) * z + 1 → 1 - (n : ℝ)⁻¹ ≤
        (iidMeasure ((((unifFinMeasure n hn_pos).prod (unifFinMeasure n hn_pos)).prod
          (bernoulliRealMeasure β hβ)).prod (Measure.dirac (1 : ℝ)))).real
          {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * (2 : ℝ) * z) ≤ ((univ.filter fun i : Fin n ↦
            sortedNormLoad (onePlusBetaTraj n m ω) i ≤ -z).card : ℝ)} := by
  obtain ⟨N₀, hN₀, h⟩ := singleBall_underload_count (d := 2) (by norm_num)
  refine ⟨N₀, hN₀, fun {n m β z} hβ hn hn₀ hz h1 h2 ↦ ?_⟩; rw [onePlusBetaTraj_def]
  have hres := h (((unifFinMeasure n hn).prod (unifFinMeasure n hn)).prod
      (bernoulliRealMeasure β hβ)) (fun x pb ↦ if pb.2 then chooseLighterHigherIndex x pb.1.1
        pb.1.2 else pb.1.1) (fun pb ↦ {pb.1.1, pb.1.2}) hn₀
    (by simpa only [Nat.cast_ofNat] using hz) h1 h2
    (fun _ ↦ card_le_two) (fun _ ↦ MeasurableSet.of_discrete) (fun i ↦ by
      rw [show {pb : (Fin n × Fin n) × Bool | i ∉ ({pb.1.1, pb.1.2} : Finset _)} =
        {pb | pb.1 ∈ {p : Fin n × Fin n | i ∉ ({p.1, p.2} : Finset (Fin n))}} by ext a; simp,
        measureReal_prod_snd_univ]; exact measureReal_unifFin_prod_ne hn i)
    fun x pb ↦ by
      split_ifs; · rcases chooseLighterHigherIndex_mem x pb.1.1 pb.1.2 with h | h <;> simp [h]
      · simp
  simpa only [Nat.cast_ofNat] using hres

/-- **Lemma 7.8** for $d\text{-}\mathrm{Choice}$. -/
theorem dChoice_underload_count_lower_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} (hn_pos : 0 < n), N₀ ≤ n →
      z ∈ Set.Ioo (0 : ℝ) ((1 / (8 * (d : ℝ))) * Real.log (n : ℝ)) → (n : ℝ) * z ≤ (m : ℝ) →
      (m : ℝ) ≤ (n : ℝ) * z + 1 → 1 - (n : ℝ)⁻¹ ≤
        (iidMeasure ((Measure.pi fun _ : Fin d ↦ unifFinMeasure n hn_pos).prod
          (Measure.dirac (1 : ℝ)))).real
          {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * (d : ℝ) * z) ≤ ((univ.filter fun i : Fin n ↦
            sortedNormLoad (dChoiceTraj n hd m ω) i ≤ -z).card : ℝ)} := by
  obtain ⟨N₀, hN₀, h⟩ := singleBall_underload_count hd
  refine ⟨N₀, hN₀, fun {n m z} hn hn₀ hz h1 h2 ↦ ?_⟩; rw [dChoiceTraj_def]
  refine h (Measure.pi fun _ : Fin d ↦ unifFinMeasure n hn) (chooseLighterDChoice hd)
    (fun c ↦ univ.image c) hn₀ hz h1 h2 (fun c ↦ card_image_le.trans (by simp))
    (fun _ ↦ MeasurableSet.of_discrete) (fun i ↦ ?_) fun x c ↦ ?_
  · rw [show {c : Fin d → Fin n | i ∉ univ.image c} = Set.univ.pi fun _ : Fin d ↦ {j : Fin n |
        j ≠ i} by ext c; simp [eq_comm], measureReal_def, Measure.pi_pi, prod_const, card_univ,
      Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def, measureReal_unifFin_ne hn i]
    exact one_sub_pow_ge_one_sub_mul hn d
  · obtain ⟨j, hj⟩ := chooseLighterDChoice_mem hd x c; rw [hj]
    exact mem_image_of_mem _ (mem_univ j)

/-- **Lemma 7.8** for $\mathrm{Quantile}(\delta)$. -/
theorem quantile_underload_count_lower_bound (δ : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} (hn_pos : 0 < n), N₀ ≤ n →
      z ∈ Set.Ioo (0 : ℝ) ((1 / (8 * (2 : ℝ))) * Real.log (n : ℝ)) → (n : ℝ) * z ≤ (m : ℝ) →
      (m : ℝ) ≤ (n : ℝ) * z + 1 → 1 - (n : ℝ)⁻¹ ≤ (iidMeasure (((unifFinMeasure n hn_pos).prod
        (unifFinMeasure n hn_pos)).prod (Measure.dirac (1 : ℝ)))).real
        {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * (2 : ℝ) * z) ≤ ((univ.filter fun i : Fin n ↦
          sortedNormLoad (quantileTraj n δ m ω) i ≤ -z).card : ℝ)} := by
  obtain ⟨N₀, hN₀, h⟩ := singleBall_underload_count (d := 2) (by norm_num)
  refine ⟨N₀, hN₀, fun {n m z} hn hn₀ hz h1 h2 ↦ ?_⟩; rw [quantileTraj_def]
  have hres := h ((unifFinMeasure n hn).prod (unifFinMeasure n hn)) (qChoice δ)
    (fun p ↦ {p.1, p.2}) hn₀ (by simpa only [Nat.cast_ofNat] using hz) h1 h2
    (fun _ ↦ card_le_two) (fun _ ↦ MeasurableSet.of_discrete)
    (fun i ↦ measureReal_unifFin_prod_ne hn i) fun _ _ ↦ by dsimp [qChoice]; split_ifs <;> simp
  simpa only [Nat.cast_ofNat] using hres

/-- **Lemma 7.8** for $\mathrm{TwinningWithQuantile}(\delta)$. -/
theorem twinningWithQuantile_underload_count_lower_bound (δ : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} (hn_pos : 0 < n), N₀ ≤ n →
      z ∈ Set.Ioo (0 : ℝ) ((1 / (8 * (1 : ℝ))) * Real.log (n : ℝ)) → (n : ℝ) * z ≤ (m : ℝ) →
      (m : ℝ) ≤ (n : ℝ) * z + 1 → 1 - (n : ℝ)⁻¹ ≤ (iidMeasure (unifFinMeasure n hn_pos)).real
        {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * (1 : ℝ) * z) ≤ ((univ.filter fun i : Fin n ↦
          sortedNormLoad (twinningWithQuantileTraj n δ m ω) i ≤ -z).card : ℝ)} := by
  obtain ⟨N₀, hN₀, h⟩ := iid_step_underload_count (d := 1) le_rfl
  refine ⟨N₀, hN₀, fun {n m z} hn hn₀ hz h1 h2 ↦ ?_⟩; rw [twinningWithQuantileTraj_def]
  have hres := h (w_hi := 2) (unifFinMeasure n hn) (twinningWithQuantileStep δ) (fun _ i ↦ i)
    (fun x i ↦ if (n : ℝ) * δ < ((binRank x i).1 + 1 : ℝ) then 2 else 1) (fun j ↦ {j}) hn₀
    (by simpa only [Nat.cast_one] using hz) h1 h2 (fun x i ↦ by rw [twinningWithQuantileStep_def])
    (Filter.Eventually.of_forall fun _ _ _ ↦ by dsimp only; split_ifs <;> constructor <;> norm_num)
    (fun _ ↦ by simp) (fun _ ↦ MeasurableSet.of_discrete) (fun i ↦ by
      rw [show {j : Fin n | i ∉ ({j} : Finset _)} = {j | j ≠ i} by ext j; simp [ne_comm],
        measureReal_unifFin_ne hn i, Nat.cast_one])
    fun _ _ ↦ by simp
  simpa only [Nat.cast_one] using hres

/-- **Lemma 7.8** for $\mathrm{QuantileWithPenalty}(\delta)$. -/
theorem quantileWithPenalty_underload_count_lower_bound (δ : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} (hn_pos : 0 < n), N₀ ≤ n →
      z ∈ Set.Ioo (0 : ℝ) ((1 / (8 * (2 : ℝ))) * Real.log (n : ℝ)) → (n : ℝ) * z ≤ (m : ℝ) →
      (m : ℝ) ≤ (n : ℝ) * z + 1 → 1 - (n : ℝ)⁻¹ ≤
        (iidMeasure ((unifFinMeasure n hn_pos).prod (unifFinMeasure n hn_pos))).real
          {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * (2 : ℝ) * z) ≤ ((univ.filter fun i : Fin n ↦
            sortedNormLoad (quantileWithPenaltyTraj n δ m ω) i ≤ -z).card : ℝ)} := by
  obtain ⟨N₀, hN₀, h⟩ := iid_step_underload_count (d := 2) (by norm_num)
  refine ⟨N₀, hN₀, fun {n m z} hn hn₀ hz h1 h2 ↦ ?_⟩; rw [quantileWithPenaltyTraj_def]
  have hres := h (w_hi := 2) ((unifFinMeasure n hn).prod (unifFinMeasure n hn))
    (quantileWithPenaltyStep δ) (qChoice δ)
    (fun x p ↦ if (n : ℝ) * δ < ((binRank x p.1).1 + 1 : ℝ) then 1 else 2)
    (fun p ↦ {p.1, p.2}) hn₀ (by simpa only [Nat.cast_ofNat] using hz) h1 h2
    (fun x p ↦ by rw [quantileWithPenaltyStep_def]; dsimp only [qChoice]; split_ifs <;> rfl)
    (Filter.Eventually.of_forall fun _ _ _ ↦ by dsimp only; split_ifs <;> constructor <;> norm_num)
    (fun _ ↦ card_le_two) (fun _ ↦ MeasurableSet.of_discrete)
    (fun i ↦ measureReal_unifFin_prod_ne hn i) fun _ _ ↦ by dsimp [qChoice]; split_ifs <;> simp
  simpa only [Nat.cast_ofNat] using hres

/-- **Lemma 7.8** for even-step $\mathrm{ResetMemory}$. -/
theorem resetMemory_underload_count_lower_bound :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} (hn_pos : 0 < n), N₀ ≤ n →
      z ∈ Set.Ioo (0 : ℝ) ((1 / (8 * (2 : ℝ))) * Real.log (n : ℝ)) → (n : ℝ) * z ≤ (m : ℝ) →
      (m : ℝ) ≤ (n : ℝ) * z + 1 → 1 - (n : ℝ)⁻¹ ≤
        (iidMeasure ((unifFinMeasure n hn_pos).prod (Measure.dirac (1 : ℝ)))).real
          {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * (2 : ℝ) * z) ≤ ((univ.filter fun i : Fin n ↦
            sortedNormLoad (resetMemoryLoads hn_pos (2 * m) ω) i ≤ -z).card : ℝ)} := by
  obtain ⟨N₀, hN₀, h⟩ := exists_underload_count_lower_bound (d := 2) (by norm_num)
  refine ⟨N₀, hN₀, fun {n m z} hn hn₀ hz h1 h2 ↦ ?_⟩
  let ν := (unifFinMeasure n hn).prod (Measure.dirac (1 : ℝ))
  let binsOf : (Fin n × ℝ) × (Fin n × ℝ) → Finset (Fin n) := fun p ↦ {p.1.1, p.2.1}
  let S : Fin m → (ℕ → Fin n × ℝ) → (Fin n × ℝ) × (Fin n × ℝ) :=
    fun t ω ↦ (ω (2 * t.1), ω (2 * t.1 + 1))
  have hm_bins (i : Fin n) : MeasurableSet {a | i ∉ binsOf a} := by
    rw [show {a : (Fin n × ℝ) × (Fin n × ℝ) | i ∉ binsOf a} = (fun a : (Fin n × ℝ) × (Fin n × ℝ)
      ↦ (a.1.1, a.2.1)) ⁻¹' {p : Fin n × Fin n | p.1 ≠ i ∧ p.2 ≠ i} by
      ext ⟨⟨a, _⟩, ⟨b, _⟩⟩; simp [binsOf, ne_comm]]
    exact ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
      MeasurableSet.of_discrete
  have hS (t : Fin m) : Measurable (S t) :=
    (measurable_pi_apply (2 * t.1)).prodMk (measurable_pi_apply (2 * t.1 + 1))
  refine h hn₀ (by simpa using hz) h1 h2 (fun _ ↦ card_le_two) hm_bins hS
    (iIndepFun_iidMeasure_pairs ν m) (fun t i ↦ ?_) ?_
  · rw [show {ω : ℕ → Fin n × ℝ | i ∉ binsOf (S t ω)} = S t ⁻¹' {a | i ∉ binsOf a} from rfl,
      ← map_measureReal_apply (hS t) (hm_bins i), (hasLaw_iidMeasure_pair ν (2 * t.1)).map_eq,
      show {a | i ∉ binsOf a} = {e : Fin n × ℝ | e.1 ∈ {j : Fin n | j ≠ i}} ×ˢ {e : Fin n × ℝ |
        e.1 ∈ {j : Fin n | j ≠ i}} by ext ⟨⟨a, _⟩, ⟨b, _⟩⟩; simp [binsOf, ne_comm],
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      measureReal_prod_snd_univ, measureReal_unifFin_ne hn i, ← sq]
    simpa using one_sub_pow_ge_one_sub_mul hn 2
  · filter_upwards [ae_weights_eq_one (unifFinMeasure n hn) (2 * m)] with ω hω
    obtain ⟨hW, _, hzero⟩ := resetMemoryLoads_even_bounds hn m ω hω
    exact ⟨by linarith, fun i hi ↦ by
      rw [hzero i fun t ht ↦ by have := hi ⟨t, ht⟩; simpa [binsOf, S] using this]⟩

/-- Coupon-collector minimum normalized load bound for $\mathrm{OneChoice}$. -/
theorem oneChoice_min_sortedNormLoad_log_upper_bound :
    ∃ C > 0, ∃ κ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} (hn_pos : 0 < n), N₀ ≤ n →
      (n : ℝ) * (C * Real.log (n : ℝ)) ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) * (C * Real.log (n : ℝ)) + 1
      → 1 - (n : ℝ)⁻¹ ≤ (iidMeasure ((unifFinMeasure n hn_pos).prod (Measure.dirac (1 : ℝ)))).real
        {ω | ∃ i : Fin n, sortedNormLoad (oneChoiceTraj n m ω) i ≤ -κ * Real.log (n : ℝ)} :=
  let ⟨N₁, _, h⟩ := oneChoice_underload_count_lower_bound
  ⟨1 / 16, by positivity, 1 / 16, by positivity, max 4 N₁, by omega, fun hn hn₀ h1 h2 ↦
    min_of_underload 1 le_rfl ((le_max_left _ _).trans hn₀) (by norm_num) _ h1 h2
      (h hn ((le_max_right _ _).trans hn₀))⟩

/-- Coupon-collector minimum normalized load bound for $(1 + \beta)$. -/
theorem onePlusBeta_min_sortedNormLoad_log_upper_bound :
    ∃ C > 0, ∃ κ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
      (hn_pos : 0 < n), N₀ ≤ n → (n : ℝ) * (C * Real.log (n : ℝ)) ≤ (m : ℝ) →
      (m : ℝ) ≤ (n : ℝ) * (C * Real.log (n : ℝ)) + 1 → 1 - (n : ℝ)⁻¹ ≤
        (iidMeasure ((((unifFinMeasure n hn_pos).prod (unifFinMeasure n hn_pos)).prod
          (bernoulliRealMeasure β hβ)).prod (Measure.dirac (1 : ℝ)))).real {ω | ∃ i : Fin n,
          sortedNormLoad (onePlusBetaTraj n m ω) i ≤ -κ * Real.log (n : ℝ)} :=
  let ⟨N₁, _, h⟩ := onePlusBeta_underload_count_lower_bound
  ⟨1 / 32, by positivity, 1 / 32, by positivity, max 4 N₁, by omega, fun hβ hn hn₀ h1 h2 ↦
    min_of_underload 2 (by norm_num) ((le_max_left _ _).trans hn₀) (by norm_num) _ h1 h2
      (h hβ hn ((le_max_right _ _).trans hn₀))⟩

/-- Coupon-collector minimum normalized load bound for $d\text{-}\mathrm{Choice}$ ($d \ge 1$). -/
theorem dChoice_min_sortedNormLoad_log_upper_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, ∃ κ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} (hn_pos : 0 < n), N₀ ≤ n →
      (n : ℝ) * (C * Real.log (n : ℝ)) ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) * (C * Real.log (n : ℝ)) + 1
      → 1 - (n : ℝ)⁻¹ ≤ (iidMeasure ((Measure.pi fun _ : Fin d ↦ unifFinMeasure n hn_pos).prod
        (Measure.dirac (1 : ℝ)))).real
        {ω | ∃ i : Fin n, sortedNormLoad (dChoiceTraj n hd m ω) i ≤ -κ * Real.log (n : ℝ)} :=
  let ⟨N₁, _, h⟩ := dChoice_underload_count_lower_bound hd
  ⟨1 / (16 * (d : ℝ)), by positivity, 1 / (16 * (d : ℝ)), by positivity, max 4 N₁, by omega,
    fun hn hn₀ h1 h2 ↦ min_of_underload d (Nat.one_le_cast.mpr hd) ((le_max_left _ _).trans hn₀)
      rfl _ h1 h2 (h hn ((le_max_right _ _).trans hn₀))⟩

/-- Coupon-collector minimum normalized load bound for $\mathrm{Quantile}(\delta)$. -/
theorem quantile_min_sortedNormLoad_log_upper_bound (δ : ℝ) :
    ∃ C > 0, ∃ κ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} (hn_pos : 0 < n), N₀ ≤ n →
      (n : ℝ) * (C * Real.log (n : ℝ)) ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) * (C * Real.log (n : ℝ)) + 1
      → 1 - (n : ℝ)⁻¹ ≤ (iidMeasure (((unifFinMeasure n hn_pos).prod
          (unifFinMeasure n hn_pos)).prod (Measure.dirac (1 : ℝ)))).real
        {ω | ∃ i : Fin n, sortedNormLoad (quantileTraj n δ m ω) i ≤ -κ * Real.log (n : ℝ)} :=
  let ⟨N₁, _, h⟩ := quantile_underload_count_lower_bound δ
  ⟨1 / 32, by positivity, 1 / 32, by positivity, max 4 N₁, by omega, fun hn hn₀ h1 h2 ↦
    min_of_underload 2 (by norm_num) ((le_max_left _ _).trans hn₀) (by norm_num) _ h1 h2
      (h hn ((le_max_right _ _).trans hn₀))⟩

/-- Coupon-collector minimum normalized load bound for $\mathrm{TwinningWithQuantile}(\delta)$. -/
theorem twinningWithQuantile_min_sortedNormLoad_log_upper_bound (δ : ℝ) :
    ∃ C > 0, ∃ κ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} (hn_pos : 0 < n), N₀ ≤ n →
      (n : ℝ) * (C * Real.log (n : ℝ)) ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) * (C * Real.log (n : ℝ)) + 1
      → 1 - (n : ℝ)⁻¹ ≤ (iidMeasure (unifFinMeasure n hn_pos)).real {ω | ∃ i : Fin n,
        sortedNormLoad (twinningWithQuantileTraj n δ m ω) i ≤ -κ * Real.log (n : ℝ)} :=
  let ⟨N₁, _, h⟩ := twinningWithQuantile_underload_count_lower_bound δ
  ⟨1 / 16, by positivity, 1 / 16, by positivity, max 4 N₁, by omega, fun hn hn₀ h1 h2 ↦
    min_of_underload 1 le_rfl ((le_max_left _ _).trans hn₀) (by norm_num) _ h1 h2
      (h hn ((le_max_right _ _).trans hn₀))⟩

/-- Coupon-collector minimum normalized load bound for $\mathrm{QuantileWithPenalty}(\delta)$. -/
theorem quantileWithPenalty_min_sortedNormLoad_log_upper_bound (δ : ℝ) :
    ∃ C > 0, ∃ κ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} (hn_pos : 0 < n), N₀ ≤ n →
      (n : ℝ) * (C * Real.log (n : ℝ)) ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) * (C * Real.log (n : ℝ)) + 1
      → 1 - (n : ℝ)⁻¹ ≤
        (iidMeasure ((unifFinMeasure n hn_pos).prod (unifFinMeasure n hn_pos))).real
        {ω | ∃ i : Fin n,
          sortedNormLoad (quantileWithPenaltyTraj n δ m ω) i ≤ -κ * Real.log (n : ℝ)} :=
  let ⟨N₁, _, h⟩ := quantileWithPenalty_underload_count_lower_bound δ
  ⟨1 / 32, by positivity, 1 / 32, by positivity, max 4 N₁, by omega, fun hn hn₀ h1 h2 ↦
    min_of_underload 2 (by norm_num) ((le_max_left _ _).trans hn₀) (by norm_num) _ h1 h2
      (h hn ((le_max_right _ _).trans hn₀))⟩

/-- Coupon-collector minimum normalized load bound for even-step $\mathrm{ResetMemory}$. -/
theorem resetMemory_min_sortedNormLoad_log_upper_bound :
    ∃ C > 0, ∃ κ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} (hn_pos : 0 < n), N₀ ≤ n →
      (n : ℝ) * (C * Real.log (n : ℝ)) ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) * (C * Real.log (n : ℝ)) + 1
      → 1 - (n : ℝ)⁻¹ ≤ (iidMeasure ((unifFinMeasure n hn_pos).prod (Measure.dirac (1 : ℝ)))).real
        {ω | ∃ i : Fin n,
          sortedNormLoad (resetMemoryLoads hn_pos (2 * m) ω) i ≤ -κ * Real.log (n : ℝ)} :=
  let ⟨N₁, _, h⟩ := resetMemory_underload_count_lower_bound
  ⟨1 / 32, by positivity, 1 / 32, by positivity, max 4 N₁, by omega, fun hn hn₀ h1 h2 ↦
    min_of_underload 2 (by norm_num) ((le_max_left _ _).trans hn₀) (by norm_num) _ h1 h2
      (h hn ((le_max_right _ _).trans hn₀))⟩

end UnderloadLowerBounds

/-! ### 4. Weighted $\mathsf{Exp}(1)$ Gap Lower Bounds (Remark 7.6) -/

section WeightedExpLowerBounds

/-- **Remark 7.6** for any single-ball `selectBin`. -/
theorem singleBallWeightedTraj_expMeasure_allocGap_lower_bound :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ} {E₀ : Type*} [MeasurableSpace E₀] (κ : Measure E₀)
      [IsProbabilityMeasure κ] (selectBin : ℕ → (Fin n → ℝ) → E₀ → Fin n), N₀ ≤ n →
      1 - (n : ℝ)⁻¹ ≤ (iidMeasure (κ.prod (expMeasure 1))).real {ω | (1 / 2 : ℝ) *
        Real.log (n : ℝ) ≤ allocGap (singleBallWeightedTraj selectBin n ω)} :=
  let ⟨N₀, hN₀, hgen⟩ := step_add_expMeasure_allocGap_lower_bound
  ⟨N₀, hN₀, fun {_ _} _ κ _ sel hn ↦ hgen κ (singleBallWeightedTraj sel) hn
    (singleBallWeightedTraj_zero sel) fun s ω ↦
      ⟨sel s (singleBallWeightedTraj sel s ω) (ω s).1, singleBallWeightedTraj_succ sel s ω⟩⟩

/-- **Remark 7.6** for $\mathsf{Exp}(1)$-weighted $\mathrm{OneChoice}$. -/
theorem oneChoice_expMeasure_allocGap_lower_bound :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ} (hn_pos : 0 < n), N₀ ≤ n →
      1 - (n : ℝ)⁻¹ ≤ (iidMeasure ((unifFinMeasure n hn_pos).prod (expMeasure 1))).real
        {ω | (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ allocGap (oneChoiceTraj n n ω)} :=
  let ⟨N₀, hN₀, h⟩ := singleBallWeightedTraj_expMeasure_allocGap_lower_bound
  ⟨N₀, hN₀, fun _ hn ↦ by rw [oneChoiceTraj_def]; exact h _ _ hn⟩

/-- **Remark 7.6** for $\mathsf{Exp}(1)$-weighted $\mathrm{TwoChoice}$. -/
theorem twoChoice_expMeasure_allocGap_lower_bound :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ} (hn_pos : 0 < n), N₀ ≤ n → 1 - (n : ℝ)⁻¹ ≤
      (iidMeasure (((unifFinMeasure n hn_pos).prod (unifFinMeasure n hn_pos)).prod
        (expMeasure 1))).real
        {ω | (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ allocGap (twoChoiceTraj n n ω)} :=
  let ⟨N₀, hN₀, h⟩ := singleBallWeightedTraj_expMeasure_allocGap_lower_bound
  ⟨N₀, hN₀, fun _ hn ↦ by rw [twoChoiceTraj_def]; exact h _ _ hn⟩

/-- **Remark 7.6** for $\mathsf{Exp}(1)$-weighted $(1 + \beta)$-process. -/
theorem onePlusBeta_expMeasure_allocGap_lower_bound :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ} {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hn_pos : 0 < n),
      N₀ ≤ n → 1 - (n : ℝ)⁻¹ ≤ (iidMeasure ((((unifFinMeasure n hn_pos).prod
        (unifFinMeasure n hn_pos)).prod (bernoulliRealMeasure β hβ)).prod (expMeasure 1))).real
        {ω | (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ allocGap (onePlusBetaTraj n n ω)} :=
  let ⟨N₀, hN₀, h⟩ := singleBallWeightedTraj_expMeasure_allocGap_lower_bound
  ⟨N₀, hN₀, fun _ _ hn ↦ by rw [onePlusBetaTraj_def]; exact h _ _ hn⟩

/-- **Remark 7.6** for $\mathsf{Exp}(1)$-weighted $\mathrm{Quantile}(\delta)$. -/
theorem quantile_expMeasure_allocGap_lower_bound (δ : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ} (hn_pos : 0 < n), N₀ ≤ n → 1 - (n : ℝ)⁻¹ ≤
      (iidMeasure (((unifFinMeasure n hn_pos).prod (unifFinMeasure n hn_pos)).prod
        (expMeasure 1))).real
        {ω | (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ allocGap (quantileTraj n δ n ω)} :=
  let ⟨N₀, hN₀, h⟩ := singleBallWeightedTraj_expMeasure_allocGap_lower_bound
  ⟨N₀, hN₀, fun _ hn ↦ by rw [quantileTraj_def]; exact h _ _ hn⟩

/-- **Remark 7.6** for $\mathsf{Exp}(1)$-weighted $\mathrm{Graphical}(G)$. -/
theorem graphical_expMeasure_allocGap_lower_bound :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (hne : (G.interedges univ univ).Nonempty), N₀ ≤ n →
      1 - (n : ℝ)⁻¹ ≤ (iidMeasure ((unifEdgeMeasure G hne).prod (expMeasure 1))).real
        {ω | (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ allocGap (graphicalTraj G n ω)} :=
  let ⟨N₀, hN₀, h⟩ := singleBallWeightedTraj_expMeasure_allocGap_lower_bound
  ⟨N₀, hN₀, fun G _ _ hn ↦ by rw [graphicalTraj_def]; exact h _ _ hn⟩

/-- **Remark 7.6** specialized to $\mathrm{Graphical}(\top)$. -/
theorem graphical_top_expMeasure_allocGap_lower_bound :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ} (hn : 2 ≤ n), N₀ ≤ n →
      let G := (⊤ : SimpleGraph (Fin n))
      let hne := interedges_univ_nonempty_of_isRegularOfDegree (by omega) (by omega)
        (isRegularOfDegree_top n)
      1 - (n : ℝ)⁻¹ ≤ (iidMeasure ((unifEdgeMeasure G hne).prod (expMeasure 1))).real
        {ω | (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ allocGap (graphicalTraj G n ω)} :=
  let ⟨N₀, hN₀, h⟩ := graphical_expMeasure_allocGap_lower_bound
  ⟨N₀, hN₀, fun _ hN ↦ h (⊤ : SimpleGraph (Fin _)) _ hN⟩

/-- **Remark 7.6** for $\mathsf{Exp}(1)$-weighted $\mathrm{ResetMemory}$ at step $n$. -/
theorem resetMemory_expMeasure_allocGap_lower_bound :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ} (hn_pos : 0 < n), N₀ ≤ n →
      1 - (n : ℝ)⁻¹ ≤ (iidMeasure ((unifFinMeasure n hn_pos).prod (expMeasure 1))).real
        {ω | (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ allocGap (resetMemoryLoads hn_pos n ω)} := by
  obtain ⟨N₀, hN₀, h⟩ := step_add_expMeasure_allocGap_lower_bound
  refine ⟨N₀, hN₀, fun {n} hn hn₀ ↦ h (unifFinMeasure n hn) (resetMemoryLoads hn) hn₀
    (resetMemoryLoads_zero hn) fun m ω ↦ ?_⟩
  rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
  · exact ⟨(ω (2 * t)).1, resetMemoryLoads_even_succ hn t ω⟩
  · rw [show 2 * t + 1 + 1 = 2 * t + 2 by omega]
    exact ⟨chooseLighterHigherIndex (resetMemoryLoads hn (2 * t) ω) (ω (2 * t)).1
      (ω (2 * t + 1)).1, resetMemoryLoads_odd_succ hn t ω⟩

end WeightedExpLowerBounds

/-! ### 5. Overload Bin-Count Lower Bounds and Counterexample (Lemma 7.7) -/

section OverloadLowerBounds

private lemma singleBall_overload_count {c z₀ : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) (hz₀ : 0 < z₀) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} {E₀ : Type*}
      [MeasurableSpace E₀] (κ : Measure E₀) [IsProbabilityMeasure κ]
      (sel : (Fin n → ℝ) → E₀ → Fin n), Measurable (Function.uncurry sel) →
      ∀ (g : (Fin n → ℝ) → E₀ → Option (Fin n)), Measurable (Function.uncurry g) →
      (∀ x e i, g x e = some i → sel x e = i) →
      (∀ x i, c / (n : ℝ) ≤ κ.real {e | g x e = some i}) →
      N₀ ≤ n → z ∈ Set.Ico z₀ (c₁ * Real.log (n : ℝ)) → |(m : ℝ) - (n : ℝ) * z| ≤ 1 →
      let p := (iidMeasure (κ.prod (Measure.dirac (1 : ℝ)))).real
        {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-c₂ * z) ≤ ((univ.filter fun i : Fin n ↦
          z ≤ sortedNormLoad (singleBallWeightedTraj (fun (_ : ℕ) ↦ sel) m ω) i).card : ℝ)}
      1 - 4 / Real.sqrt (n : ℝ) ≤ p ∧ 1 - (1 / 2 : ℝ) * Real.exp (-1 / 8) ≤ p := by
  obtain ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, ho⟩ :=
    exists_overload_count_lower_bound (c := c) (c_max := 1) hc le_rfl hz₀
  refine ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀,
    fun {n m z E₀} _ κ _ sel hsel g hg hagree hq hn hz hm ↦ ?_⟩
  rw [singleBallWeightedTraj_def]
  obtain ⟨hB, hcond, hpath⟩ := iidTraj_thinned_props zero_le_one (w_hi := 1)
    (κ.prod (Measure.dirac (1 : ℝ)))
    (fun x ew ↦ Function.update x (sel x ew.1) (x (sel x ew.1) + ew.2))
    (fun x ew ↦ sel x ew.1) (fun _ ew ↦ ew.2) (fun _ _ ↦ rfl)
    ((ae_weights_eq_one κ m).mono fun ω h s hs ↦ by rw [h s hs]; exact ⟨le_rfl, le_rfl⟩)
    (by rw [← singleBallWeightedTraj_def]; exact adapted_singleBallWeightedTraj fun _ ↦ hsel)
    (fun x ew ↦ g x ew.1) (hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (fun x ew i h ↦ hagree x ew.1 i h) fun x i ↦ by
      rw [show {ew : E₀ × ℝ | g x ew.1 = some i} = {ew | ew.1 ∈ {e | g x e = some i}} from rfl,
        measureReal_prod_snd_univ]; exact hq x i
  exact ho (iidFiltration _) hn hz hm hB hcond (hpath.mono fun ω hω ↦
    ⟨by linarith [hω.1], hω.2⟩)

/-- **Lemma 7.7** for $\mathrm{OneChoice}$. -/
theorem oneChoice_overload_count_lower_bound {z₀ : ℝ} (hz₀ : 0 < z₀) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} (hn_pos : 0 < n), N₀ ≤ n →
      z ∈ Set.Ico z₀ (c₁ * Real.log (n : ℝ)) → |(m : ℝ) - (n : ℝ) * z| ≤ 1 →
      let p := (iidMeasure ((unifFinMeasure n hn_pos).prod (Measure.dirac (1 : ℝ)))).real
        {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-c₂ * z) ≤
          ((univ.filter fun i : Fin n ↦ z ≤ sortedNormLoad (oneChoiceTraj n m ω) i).card : ℝ)}
      1 - 4 / Real.sqrt (n : ℝ) ≤ p ∧ 1 - (1 / 2 : ℝ) * Real.exp (-1 / 8) ≤ p := by
  obtain ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, ho⟩ :=
    singleBall_overload_count (c := 1) ⟨zero_lt_one, le_rfl⟩ hz₀
  refine ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, fun {n m z} hn hn₀ hz hm ↦ ?_⟩; rw [oneChoiceTraj_def]
  exact ho (unifFinMeasure n hn) (fun _ i ↦ i) measurable_snd (fun _ i ↦ some i)
    (Measurable.of_discrete.comp measurable_snd) (fun _ _ _ h ↦ Option.some.inj h)
    (fun _ i ↦ by rw [show {e : Fin n | some e = some i} = {i} by ext e; simp,
      measureReal_unifFin_singleton hn i]) hn₀ hz hm

/-- **Lemma 7.7** for $(1 + \beta)$. -/
theorem onePlusBeta_overload_count_lower_bound {β z₀ : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hz₀ : 0 < z₀) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} (hn_pos : 0 < n), N₀ ≤ n →
      z ∈ Set.Ico z₀ (c₁ * Real.log (n : ℝ)) → |(m : ℝ) - (n : ℝ) * z| ≤ 1 →
      let p := (iidMeasure ((((unifFinMeasure n hn_pos).prod (unifFinMeasure n hn_pos)).prod
        (bernoulliRealMeasure β ⟨hβ.1, hβ.2.le⟩)).prod (Measure.dirac (1 : ℝ)))).real
        {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-c₂ * z) ≤ ((univ.filter fun i : Fin n ↦
          z ≤ sortedNormLoad (onePlusBetaTraj n m ω) i).card : ℝ)}
      1 - 4 / Real.sqrt (n : ℝ) ≤ p ∧ 1 - (1 / 2 : ℝ) * Real.exp (-1 / 8) ≤ p := by
  have : IsProbabilityMeasure (bernoulliRealMeasure β ⟨hβ.1, hβ.2.le⟩) :=
    instIsProbabilityMeasureBernoulliRealMeasure _ _
  obtain ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, ho⟩ :=
    singleBall_overload_count (c := 1 - β) ⟨sub_pos.mpr hβ.2, sub_le_self 1 hβ.1⟩ hz₀
  refine ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, fun {n m z} hn hn₀ hz hm ↦ ?_⟩; rw [onePlusBetaTraj_def]
  exact ho (((unifFinMeasure n hn).prod (unifFinMeasure n hn)).prod (bernoulliRealMeasure β
    ⟨hβ.1, hβ.2.le⟩)) (fun x pb ↦ if pb.2 then chooseLighterHigherIndex x pb.1.1 pb.1.2 else
      pb.1.1) (Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_snd)
      measurable_const) (measurable_chooseLighterHigherIndex.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      (measurable_fst.comp (measurable_fst.comp measurable_snd)))
    (fun _ (pb : (Fin n × Fin n) × Bool) ↦ if pb.2 then none else some pb.1.1)
    (Measurable.ite ((measurable_snd.comp measurable_snd) (measurableSet_singleton true))
      measurable_const (Measurable.of_discrete.comp (measurable_fst.comp
        (measurable_fst.comp measurable_snd))))
    (fun _ pb i h ↦ by cases hb : pb.2 <;> simp_all) (fun _ i ↦ by
      rw [show {pb : (Fin n × Fin n) × Bool | (if pb.2 then none else some pb.1.1) = some i} =
          (({i} : Set (Fin n)) ×ˢ Set.univ) ×ˢ ({false} : Set Bool) by
        ext ⟨⟨_, _⟩, b⟩; cases b <;> simp, measureReal_def, Measure.prod_prod, Measure.prod_prod,
        measure_univ, mul_one, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        measureReal_unifFin_singleton, show (bernoulliRealMeasure β ⟨hβ.1, hβ.2.le⟩).real {false}
          = 1 - β by rw [← integral_indicator_one (measurableSet_singleton false),
          integral_bernoulliRealMeasure ⟨hβ.1, hβ.2.le⟩]; simp,
        mul_comm, ← mul_div_assoc, mul_one]) hn₀ hz hm

/-- **Lemma 7.7** for $\mathrm{Quantile}(\delta)$. -/
theorem quantile_overload_count_lower_bound {δ z₀ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hz₀ : 0 < z₀) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} (hn_pos : 0 < n), N₀ ≤ n →
      z ∈ Set.Ico z₀ (c₁ * Real.log (n : ℝ)) → |(m : ℝ) - (n : ℝ) * z| ≤ 1 →
      let p := (iidMeasure (((unifFinMeasure n hn_pos).prod (unifFinMeasure n hn_pos)).prod
        (Measure.dirac (1 : ℝ)))).real
        {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-c₂ * z) ≤
          ((univ.filter fun i : Fin n ↦ z ≤ sortedNormLoad (quantileTraj n δ m ω) i).card : ℝ)}
      1 - 4 / Real.sqrt (n : ℝ) ≤ p ∧ 1 - (1 / 2 : ℝ) * Real.exp (-1 / 8) ≤ p := by
  obtain ⟨c₁, hc₁, c₂, hc₂, N₁, _, ho⟩ :=
    singleBall_overload_count (c := δ / 2) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ hz₀
  refine ⟨c₁, hc₁, c₂, hc₂, max N₁ (Nat.ceil (2 / δ) + 2), by omega,
    fun {n m z} hn hn₀ hz hm ↦ ?_⟩
  obtain ⟨hn₁, hnδ⟩ := one_le_mul_of_ceil_add_two_le hδ.1 hn₀; rw [quantileTraj_def]
  exact ho ((unifFinMeasure n hn).prod (unifFinMeasure n hn)) (qChoice δ) (measurable_qChoice δ)
    (fun x p ↦ some (qChoice δ x p)) (Measurable.of_discrete.comp (measurable_qChoice δ))
    (fun _ _ _ h ↦ Option.some.inj h) (fun x i ↦ by
      simpa only [Option.some.injEq] using measureReal_quantile_ge_half_div hn hδ hnδ x i)
    hn₁ hz hm

/-- **Lemma 7.7** for
$\mathrm{TwinningWithQuantile}(\delta)$. -/
theorem twinningWithQuantile_overload_count_lower_bound (δ : ℝ) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} (hn_pos : 0 < n), N₀ ≤ n →
      z ∈ Set.Ico z₀ (c₁ * Real.log (n : ℝ)) → |(m : ℝ) - (n : ℝ) * z| ≤ 1 →
      let p := (iidMeasure (unifFinMeasure n hn_pos)).real
        {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-c₂ * z) ≤ ((univ.filter fun i : Fin n ↦
          z ≤ sortedNormLoad (twinningWithQuantileTraj n δ m ω) i).card : ℝ)}
      1 - 4 / Real.sqrt (n : ℝ) ≤ p ∧ 1 - (1 / 2 : ℝ) * Real.exp (-1 / 8) ≤ p := by
  obtain ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, ho⟩ := exists_overload_count_lower_bound (c := 1)
    (c_max := 2) ⟨zero_lt_one, le_rfl⟩ (by norm_num) hz₀
  refine ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, fun {n m z} hn hn₀ hz hm ↦ ?_⟩
  obtain ⟨hB, hc, hp⟩ := twinningWithQuantile_thinned_props (m := m) hn δ 1 le_rfl
  exact ho (iidFiltration (Fin n)) hn₀ hz hm hB hc hp

/-- **Lemma 7.7** for
$\mathrm{QuantileWithPenalty}(\delta)$. -/
theorem quantileWithPenalty_overload_count_lower_bound {δ z₀ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hz₀ : 0 < z₀) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} (hn_pos : 0 < n), N₀ ≤ n →
      z ∈ Set.Ico z₀ (c₁ * Real.log (n : ℝ)) → |(m : ℝ) - (n : ℝ) * z| ≤ 1 →
      let p := (iidMeasure ((unifFinMeasure n hn_pos).prod (unifFinMeasure n hn_pos))).real
        {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-c₂ * z) ≤ ((univ.filter fun i : Fin n ↦
          z ≤ sortedNormLoad (quantileWithPenaltyTraj n δ m ω) i).card : ℝ)}
      1 - 4 / Real.sqrt (n : ℝ) ≤ p ∧ 1 - (1 / 2 : ℝ) * Real.exp (-1 / 8) ≤ p := by
  obtain ⟨c₁, hc₁, c₂, hc₂, N₁, _, ho⟩ := exists_overload_count_lower_bound (c := δ / 2)
    (c_max := 2) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩ (by norm_num) hz₀
  refine ⟨c₁, hc₁, c₂, hc₂, max N₁ (Nat.ceil (2 / δ) + 2), by omega,
    fun {n m z} hn hn₀ hz hm ↦ ?_⟩
  obtain ⟨hn₁, hnδ⟩ := one_le_mul_of_ceil_add_two_le hδ.1 hn₀
  obtain ⟨hB, hc, hp⟩ := quantileWithPenalty_thinned_props (m := m) hn hδ hnδ
  exact ho (iidFiltration _) hn₁ hz hm hB hc hp

/-- **Lemma 7.7** for $\mathrm{ResetMemory}$. -/
theorem resetMemory_overload_count_lower_bound {z₀ : ℝ} (hz₀ : 0 < z₀) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} (hn_pos : 0 < n), N₀ ≤ n →
      z ∈ Set.Ico z₀ (c₁ * Real.log (n : ℝ)) → |(m : ℝ) - (n : ℝ) * z| ≤ 1 →
      let p := (iidMeasure ((unifFinMeasure n hn_pos).prod (Measure.dirac (1 : ℝ)))).real
        {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-c₂ * z) ≤ ((univ.filter fun i : Fin n ↦
          z ≤ sortedNormLoad (resetMemoryLoads hn_pos (2 * m) ω) i).card : ℝ)}
      1 - 4 / Real.sqrt (n : ℝ) ≤ p ∧ 1 - (1 / 2 : ℝ) * Real.exp (-1 / 8) ≤ p := by
  obtain ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, ho⟩ := exists_overload_count_lower_bound (c := 1)
    (c_max := 2) ⟨zero_lt_one, le_rfl⟩ (by norm_num) hz₀
  refine ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, fun {n m z} hn hn₀ hz hm ↦ ?_⟩
  obtain ⟨hB, hc, hp⟩ := resetMemory_thinned_props (m := m) hn; exact ho _ hn₀ hz hm hB hc hp

/-- **Counterexample to unguarded Lemma 7.7**:
at $z = 1 / n$, unit-weight $\mathrm{OneChoice}$ puts $m = 1$ ball in at most one bin. -/
theorem oneChoice_overload_count_counterexample {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ} (hn_pos : 0 < n), N₀ ≤ n →
      let z : ℝ := 1 / (n : ℝ)
      z ∈ Set.Ioo (0 : ℝ) (c₁ * Real.log (n : ℝ)) ∧ (1 : ℝ) = (n : ℝ) * z ∧
        (iidMeasure ((unifFinMeasure n hn_pos).prod (Measure.dirac (1 : ℝ)))).real
          {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-c₂ * z) ≤ ((univ.filter fun i : Fin n ↦
            z ≤ sortedNormLoad (oneChoiceTraj n 1 ω) i).card : ℝ)} <
          1 - (1 / 2 : ℝ) * Real.exp (-1 / 8) := by
  let N₀ := max 5 (max (Nat.ceil (1 / c₁) + 1) (Nat.ceil (2 * c₂) + 1))
  refine ⟨N₀, by omega, fun {n} hn_pos hn ↦ ?_⟩; dsimp only
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hlog : 1 < Real.log n := (Real.lt_log_iff_exp_lt hnr).mpr (by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹)
      (Real.exp_pos (1 / 2)).le; rw [mul_inv_cancel₀ (Real.exp_pos (1 / 2)).ne'] at h2
    have hexp_le2 : Real.exp (1 / 2) ≤ 2 := by linarith
    have hexp_nn := (Real.exp_pos (1 / 2)).le
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]; nlinarith)
  have hc1n : 1 / c₁ < n := by
    have : (Nat.ceil (1 / c₁) : ℝ) + 1 ≤ n := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    linarith [Nat.le_ceil (1 / c₁)]
  have hz_mem : (1 / (n : ℝ)) ∈ Set.Ioo 0 (c₁ * Real.log n) := ⟨div_pos zero_lt_one hnr,
    (div_lt_iff₀' hnr).mpr (by
      have : 1 < c₁ * n := (div_lt_iff₀' hc₁).mp hc1n; have : 0 < c₁ * n := mul_pos hc₁ hnr
      nlinarith)⟩
  have hc2n : 2 * c₂ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hn; omega))
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-c₂ * (1 / n)) := by
    have : c₂ * (1 / (n : ℝ)) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) hc2n) hc₂.le).trans_eq (by field_simp [hc₂.ne'])
    linarith [Real.add_one_le_exp (-c₂ * (1 / (n : ℝ)))]
  have hrhs : (1 : ℝ) < 1 / 2 * n * Real.exp (-c₂ * (1 / n)) := by
    nlinarith [mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (1 / 2 : ℝ) * n)]
  let P := iidMeasure ((unifFinMeasure n hn_pos).prod (Measure.dirac (1 : ℝ)))
  let E : Set (ℕ → Fin n × ℝ) := {ω | 1 / 2 * n * Real.exp (-c₂ * (1 / n)) ≤ ((univ.filter fun
    i : Fin n ↦ 1 / (n : ℝ) ≤ sortedNormLoad (oneChoiceTraj n 1 ω) i).card : ℝ)}
  have hae : ∀ᵐ ω ∂P, ω ∉ E := by
    filter_upwards [ae_weights_eq_one (unifFinMeasure n hn_pos) 1] with ω hω
    have hx1 : oneChoiceTraj n 1 ω = Function.update (0 : Fin n → ℝ) (ω 0).1 1 := by
      rw [oneChoiceTraj_def, singleBallWeightedTraj_succ, singleBallWeightedTraj_zero,
        hω 0 zero_lt_one, Pi.zero_apply, zero_add]
    have hbij : (univ.filter fun i : Fin n ↦ 1 / (n : ℝ) ≤ sortedNormLoad (oneChoiceTraj n 1 ω)
        i).card = (univ.filter fun i : Fin n ↦
          1 / (n : ℝ) ≤ normLoad (oneChoiceTraj n 1 ω) i).card :=
      card_bij (fun r _ ↦ (binRank _).symm r)
        (fun r hr ↦ by
          rw [mem_filter] at hr ⊢; rw [normLoad_binRank_symm]; exact ⟨mem_univ _, hr.2⟩)
        (fun _ _ _ _ h ↦ (binRank _).symm.injective h) (fun i hi ↦ ⟨binRank _ i, by
          rw [mem_filter] at hi ⊢; rw [sortedNormLoad_binRank]; exact ⟨mem_univ _, hi.2⟩,
          (binRank _).symm_apply_apply i⟩)
    have hsub : (univ.filter fun i : Fin n ↦ 1 / (n : ℝ) ≤
        normLoad (Function.update (0 : Fin n → ℝ) (ω 0).1 1) i) ⊆ {(ω 0).1} := by
      intro i hi; rw [mem_filter] at hi; rw [mem_singleton]; by_contra hne
      have hval := normLoad_update_add (0 : Fin n → ℝ) (ω 0).1 i 1
      simp only [normLoad_zero, Pi.zero_apply, zero_add, ite_eq_right hne] at hval
      linarith [hi.2, div_pos zero_lt_one hnr]
    have hcard : ((univ.filter fun i : Fin n ↦
        1 / (n : ℝ) ≤ sortedNormLoad (oneChoiceTraj n 1 ω) i).card : ℝ) ≤ 1 := by
      rw [hbij, hx1]; exact_mod_cast (card_le_card hsub).trans_eq (card_singleton _)
    simp only [E, Set.mem_ofPred_eq, not_le]; linarith
  have hPE0 : P.real E = 0 := by
    have hnull : P E = 0 := by simpa [E, ae_iff] using hae
    simp [measureReal_def, hnull]
  exact ⟨hz_mem, by field_simp [hnr.ne'], hPE0.symm ▸ by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 / 8 : ℝ) < 0)]⟩

end OverloadLowerBounds

end Papers.arxiv_2308_11083
