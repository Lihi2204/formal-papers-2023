module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venugopal V. Veeravalli, Georgios
   Fellouris, George V. Moustakides, "Quickest Change Detection with Controlled Sensing",
   arXiv:2310.17223 (v1), https://arxiv.org/abs/2310.17223. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2310_17223.AppendixIdentity

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Appendix Non-Asymptotic and Asymptotic Delayed Hitting-Time Bounds

This module formalizes Appendix Proposition `th:appen` (`paper.tex:997-1034`) of
*Quickest Change Detection with Controlled Sensing*, without requiring `𝒢 0 = ⊥` so that
later sections may invoke it on shifted filtrations `𝒢 j = ℱ_{w + j}`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2310.17223».th_appen_i`, `Papers.«arxiv-2310.17223».th_appen_i_toReal`:
  part (i), finiteness of `E[τ_b]` with explicit upper bound via
  `c = max 1 (2 * v / min μ_low μ_high)`.
* `Papers.«arxiv-2310.17223».th_appen_ii_slack`, `Papers.«arxiv-2310.17223».th_appen_ii`:
  part (ii), uniform non-asymptotic upper bound on `E[τ_b]` (with additive slack `q_off` and at
  `q_off = 0`), where `C > 0` depends only on `(m₀, μ, v)`.
* `Papers.«arxiv-2310.17223».appen_bound_eventually_le`,
  `Papers.«arxiv-2310.17223».th_appen_iii_slack`, `Papers.«arxiv-2310.17223».th_appen_iii`:
  part (iii), first-order asymptotic upper bound `(1 + ε) * (b / μ)`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

public section

namespace Papers.arxiv_2310_17223

section Helpers

private lemma min_ge_sub_ite (y c : ℝ) (hc : 0 < c) :
    y - (if c ≤ y then y else 0) ≤ min y c := by
  by_cases h : c ≤ y
  · simp [h, hc.le]
  · simp [h, le_of_not_ge h]

private lemma ite_le_sq_div (y c : ℝ) (hc : 0 < c) :
    (if c ≤ y then y else 0) ≤ y ^ 2 / c := by
  split_ifs with h
  · rw [le_div_iff₀ hc]; nlinarith
  · positivity

private lemma abs_le_one_add_sq (y : ℝ) : |y| ≤ 1 + y ^ 2 := by
  nlinarith [sq_abs y, sq_nonneg (|y| - 1), abs_nonneg y]

private lemma sq_integral_le_integral_sq {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set m : ℝ := ∫ ω, f ω ∂P
  have hnonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_int : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) P :=
    hf2.sub (hf.const_mul (2 * m))
  have hexp : ∫ ω, (f ω - m) ^ 2 ∂P = ∫ ω, f ω ^ 2 ∂P - m ^ 2 := by
    have heq : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * m * f ω) + m ^ 2 := by
      ext ω; ring
    rw [heq, integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    change ∫ ω, f ω ^ 2 ∂P - 2 * m * m + m ^ 2 = ∫ ω, f ω ^ 2 ∂P - m ^ 2
    ring
  linarith

private lemma integrable_untopA_of_lintegral_ne_top {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} {𝒢 : Filtration ℕ mΩ₀} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝒢 τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P ∧
      ∫ ω, ((τ ω).untopA : ℝ) ∂P = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
  have hmeas : Measurable (fun ω ↦ ((τ ω).untopA : ℝ)) :=
    measurable_from_nat.comp hτ.measurable'.untopA
  have hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int
  have h_le : ∀ᵐ ω ∂P, ‖((τ ω).untopA : ℝ)‖ₑ ≤ ENat.toENNReal (τ ω) := by
    filter_upwards [hfin] with ω hω
    lift τ ω to ℕ using hω with k
    change ‖((k : WithTop ℕ).untopA : ℝ)‖ₑ ≤ ENat.toENNReal (k : ℕ∞)
    have huntop : (k : WithTop ℕ).untopA = k := rfl
    rw [huntop, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _),
      ENat.toENNReal_coe, ENNReal.ofReal_natCast]
  have hhas : HasFiniteIntegral (fun ω ↦ ((τ ω).untopA : ℝ)) P :=
    lt_of_le_of_lt (lintegral_mono_ae h_le) (lt_top_iff_ne_top.mpr hτ_int)
  refine ⟨⟨hmeas.aestronglyMeasurable, hhas⟩, ?_⟩
  have hae_eq : (fun ω ↦ ((τ ω).untopA : ℝ)) =ᵐ[P] fun ω ↦ (ENat.toENNReal (τ ω)).toReal := by
    filter_upwards [hfin] with ω hω
    lift τ ω to ℕ using hω with k
    change ((k : WithTop ℕ).untopA : ℝ) = (ENat.toENNReal (k : ℕ∞)).toReal
    have huntop : (k : WithTop ℕ).untopA = k := rfl
    rw [huntop, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  rw [integral_congr_ae hae_eq]
  have hmeas_to : Measurable (fun t : WithTop ℕ ↦ ENat.toENNReal t) :=
    measurable_of_countable _
  have hmeas_enn : AEMeasurable (fun ω ↦ ENat.toENNReal (τ ω)) P :=
    (hmeas_to.comp hτ.measurable').aemeasurable
  have hae_lt : ∀ᵐ ω ∂P, ENat.toENNReal (τ ω) < ⊤ := by
    filter_upwards [hfin] with ω hω
    lift τ ω to ℕ using hω with k
    change ENat.toENNReal (k : ℕ∞) < ⊤
    rw [ENat.toENNReal_coe]
    exact ENNReal.natCast_lt_top k
  exact integral_toReal hmeas_enn hae_lt

private lemma condExp_le_of_le_const {Ω : Type*} {mΩ₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ₀} {n m : ℕ} (hmn : m ≤ n)
    {f : Ω → ℝ} {C : ℝ} (hC : P[f | 𝒢 n] ≤ᵐ[P] fun _ ↦ C) :
    P[f | 𝒢 m] ≤ᵐ[P] fun _ ↦ C := by
  have htower : P[P[f | 𝒢 n] | 𝒢 m] =ᵐ[P] P[f | 𝒢 m] :=
    condExp_condExp_of_le (𝒢.mono hmn) (𝒢.le n)
  have hmono : P[P[f | 𝒢 n] | 𝒢 m] ≤ᵐ[P] P[fun _ : Ω ↦ C | 𝒢 m] :=
    condExp_mono integrable_condExp (integrable_const C) hC
  rw [condExp_const (𝒢.le m)] at hmono
  exact (htower.symm.le).trans hmono

private lemma condExp_abs_le_of_le_add_sq {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ₀}
    {m : ℕ} {f g : Ω → ℝ} (hf : Integrable f P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P)
    {A v : ℝ} (hpt : ∀ ω, |f ω| ≤ A + g ω ^ 2)
    (hvar : P[fun ω ↦ g ω ^ 2 | 𝒢 m] ≤ᵐ[P] fun _ ↦ v) :
    P[fun ω ↦ |f ω| | 𝒢 m] ≤ᵐ[P] fun _ ↦ A + v := by
  have hce1 : P[fun ω ↦ |f ω| | 𝒢 m] ≤ᵐ[P] P[fun ω ↦ A + g ω ^ 2 | 𝒢 m] :=
    condExp_mono hf.abs ((integrable_const A).add hg2) (ae_of_all P hpt)
  have hce2 : P[fun ω ↦ A + g ω ^ 2 | 𝒢 m] =ᵐ[P]
      (fun _ ↦ A) + P[fun ω ↦ g ω ^ 2 | 𝒢 m] := by
    refine (condExp_add (integrable_const A) hg2 (𝒢 m)).trans ?_
    rw [condExp_const (𝒢.le m)]
  filter_upwards [hce1, hce2, hvar] with ω h1 h2 h3
  rw [h2, Pi.add_apply] at h1
  linarith

private def extWindowEvent {Ω : Type*} (τ : Ω → WithTop ℕ) (w n : ℕ) : Set Ω :=
  if w < n then {ω | ((n - w - 1 : ℕ) : WithTop ℕ) < τ ω} else ∅

private def tailWindowEvent {Ω : Type*} (τ : Ω → WithTop ℕ) (w n : ℕ) : Set Ω :=
  if w < n then
    {ω | τ ω < (n : WithTop ℕ) ∧ ((n - w - 1 : ℕ) : WithTop ℕ) < τ ω}
  else ∅

private def prefixWindowEvent {Ω : Type*} (τ : Ω → WithTop ℕ) (w n : ℕ) : Set Ω :=
  if w < n then {ω | ((n - 1 : ℕ) : WithTop ℕ) < τ ω} else ∅

private lemma measurableSet_extWindowEvent {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ₀} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ) (w n : ℕ) :
    MeasurableSet[𝒢 (n - w - 1)] (extWindowEvent τ w n) := by
  dsimp [extWindowEvent]
  split_ifs
  · exact hτ.measurableSet_gt (n - w - 1)
  · exact @MeasurableSet.empty _ (𝒢 (n - w - 1))

private lemma measurableSet_tailWindowEvent {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ₀} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ) (w n : ℕ) :
    MeasurableSet[𝒢 (n - 1)] (tailWindowEvent τ w n) := by
  dsimp [tailWindowEvent]
  split_ifs
  · have h1 : MeasurableSet[𝒢 (n - 1)] {ω | τ ω < (n : WithTop ℕ)} := by
      have heq : {ω | τ ω < (n : WithTop ℕ)} =
          {ω | τ ω ≤ ((n - 1 : ℕ) : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        cases h : τ ω with
        | top => simp
        | coe k =>
          change WithTop.some k < WithTop.some n ↔ WithTop.some k ≤ WithTop.some (n - 1)
          simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]
          omega
      rw [heq]
      exact hτ (n - 1)
    exact h1.inter (𝒢.mono (by omega) _ (hτ.measurableSet_gt (n - w - 1)))
  · exact @MeasurableSet.empty _ (𝒢 (n - 1))

private lemma measurableSet_prefixWindowEvent {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ₀} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ) (w n : ℕ) :
    MeasurableSet[𝒢 (n - 1)] (prefixWindowEvent τ w n) := by
  dsimp [prefixWindowEvent]
  split_ifs
  · exact hτ.measurableSet_gt (n - 1)
  · exact @MeasurableSet.empty _ (𝒢 (n - 1))

private lemma tsum_measure_extWindowEvent {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    (P : Measure Ω) {𝒢 : Filtration ℕ mΩ₀} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝒢 τ) (w : ℕ) :
    ∑' n : ℕ, P (extWindowEvent τ w n) = ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := by
  have hsum_add : ∀ k : ℕ, (∑ n ∈ Finset.range k, P (extWindowEvent τ w n)) +
      ∑' n : ℕ, P (extWindowEvent τ w (n + k)) = ∑' n : ℕ, P (extWindowEvent τ w n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc, ← ih]
      congr 1
      have hshift := (tsum_eq_zero_add'
        (f := fun n ↦ P (extWindowEvent τ w (n + k))) CompleteLattice.summable).symm
      simpa [add_assoc, add_comm 1 k] using hshift
  have hhead : ∑ n ∈ Finset.range (w + 1), P (extWindowEvent τ w n) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hle : ¬ (w < n) := by rw [Finset.mem_range] at hn; omega
    simp [extWindowEvent, hle]
  have htail : (fun k : ℕ ↦ P (extWindowEvent τ w (k + (w + 1)))) =
      fun k : ℕ ↦ P {ω | (k : WithTop ℕ) < τ ω} := by
    ext k
    have hk : w < k + (w + 1) := by omega
    have hsub : k + (w + 1) - w - 1 = k := by omega
    simp [extWindowEvent, hk, hsub]
  rw [← hsum_add (w + 1), hhead, zero_add, htail,
    lintegral_toENNReal_eq_tsum_measure_gt P hτ.measurable']

private lemma measurable_stopped_Icc_sum {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ₀} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ)
    (a b : ℕ → ℕ) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ k, ∀ n ∈ Finset.Icc (a k) (b k), Measurable (Z n)) :
    Measurable (fun ω ↦ ∑ n ∈ Finset.Icc (a (τ ω).untopA) (b (τ ω).untopA), Z n ω) := by
  intro s hs
  have heq : (fun ω ↦ ∑ n ∈ Finset.Icc (a (τ ω).untopA) (b (τ ω).untopA), Z n ω) ⁻¹' s =
      ⋃ k : ℕ, {ω | (τ ω).untopA = k} ∩ {ω | ∑ n ∈ Finset.Icc (a k) (b k), Z n ω ∈ s} := by
    ext ω; simp [Set.mem_preimage]
  rw [heq]
  refine MeasurableSet.iUnion fun k ↦
    (hτ.measurable'.untopA (measurableSet_singleton k)).inter ?_
  let _ : MeasurableSpace Ω := mΩ₀
  exact (Finset.measurable_sum _ fun n hn ↦ hZ k n hn) hs

private lemma stopped_window_sum_props {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ₀}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤)
    (w : ℕ) {Z : ℕ → Ω → ℝ}
    (hZ_int : ∀ n, w < n → Integrable (Z n) P)
    {K : ℝ} (hK : 0 ≤ K)
    (hZ_bdd : ∀ n, w < n → P[fun ω ↦ |Z n ω| | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ K)
    {E : ℕ → Set Ω}
    (hE_empty : ∀ n, n ≤ w → E n = ∅)
    (hE_meas : ∀ n, w < n → MeasurableSet[𝒢 (n - 1)] (E n))
    (hE_sub : ∀ n, w < n → E n ⊆ extWindowEvent τ w n)
    {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_ae : ∀ᵐ ω ∂P, ∃ S : Finset ℕ, (∀ n ∈ S, w < n ∧ ω ∈ E n) ∧
      (∀ n, w < n → ω ∈ E n → n ∈ S) ∧ f ω = ∑ n ∈ S, Z n ω) :
    Integrable f P ∧
      Summable (fun n ↦ P.real (E n)) ∧
      Summable (fun n ↦ ∫ ω in E n, Z n ω ∂P) ∧
      ∫ ω, f ω ∂P = ∑' n : ℕ, ∫ ω in E n, Z n ω ∂P := by
  have hE_le : ∀ n : ℕ, P (E n) ≤ P (extWindowEvent τ w n) := fun n ↦ by
    by_cases hn : w < n
    · exact measure_mono (hE_sub n hn)
    · rw [hE_empty n (not_lt.mp hn), measure_empty]; exact bot_le
  have hPE_ne_top : ∑' n : ℕ, P (E n) ≠ ⊤ := by
    have hsum_le : ∑' n : ℕ, P (E n) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := by
      rw [← tsum_measure_extWindowEvent P hτ w]
      exact tsum_le_tsum hE_le
    exact ne_top_of_le_ne_top hτ_int hsum_le
  let F : ℕ → Ω → ℝ := fun n ω ↦ if w < n then (E n).indicator (Z n) ω else 0
  have hE_amb : ∀ n, MeasurableSet (E n) := fun n ↦ by
    by_cases hn : w < n
    · exact 𝒢.le (n - 1) _ (hE_meas n hn)
    · rw [hE_empty n (not_lt.mp hn)]; exact MeasurableSet.empty
  have hF_int : ∀ n, Integrable (F n) P := fun n ↦ by
    dsimp [F]; split_ifs with hn
    · exact (hZ_int n hn).indicator (hE_amb n)
    · exact integrable_zero Ω ℝ P
  have hF_int_eq : ∀ n, ∫ ω, F n ω ∂P = ∫ ω in E n, Z n ω ∂P := fun n ↦ by
    dsimp [F]; split_ifs with hn
    · exact integral_indicator (hE_amb n)
    · rw [hE_empty n (not_lt.mp hn), setIntegral_empty, integral_zero]
  have hF_norm_le : ∀ n, ∫ ω, ‖F n ω‖ ∂P ≤ K * P.real (E n) := fun n ↦ by
    by_cases hn : w < n
    · have hF_eq : F n = (E n).indicator (Z n) := funext fun ω ↦ by dsimp [F]; simp [hn]
      have hnorm : (fun ω ↦ ‖(E n).indicator (Z n) ω‖) =
          (E n).indicator (fun ω ↦ |Z n ω|) := by
        ext ω; by_cases hmem : ω ∈ E n <;> simp [hmem, Real.norm_eq_abs]
      rw [hF_eq, hnorm, integral_indicator (hE_amb n),
        ← setIntegral_condExp (𝒢.le (n - 1)) (hZ_int n hn).abs (hE_meas n hn)]
      calc ∫ ω in E n, P[fun ω' ↦ |Z n ω'| | 𝒢 (n - 1)] ω ∂P
          ≤ ∫ _ in E n, K ∂P := setIntegral_mono_ae integrable_condExp.integrableOn
            (integrableOn_const (measure_ne_top _ _)) (hZ_bdd n hn)
        _ = K * P.real (E n) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    · have hF_eq : F n = 0 := funext fun ω ↦ by dsimp [F]; simp [hn]
      rw [hF_eq, hE_empty n (not_lt.mp hn)]; simp
  have hF_enorm_le : ∀ n, ∫⁻ ω, ‖F n ω‖ₑ ∂P ≤ ENNReal.ofReal K * P (E n) := fun n ↦ by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)]
    calc ENNReal.ofReal (∫ ω, ‖F n ω‖ ∂P)
        ≤ ENNReal.ofReal (K * P.real (E n)) := ENNReal.ofReal_le_ofReal (hF_norm_le n)
      _ = ENNReal.ofReal K * P (E n) := by
          rw [ENNReal.ofReal_mul hK, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hF_sum_ne_top : ∑' n : ℕ, ∫⁻ ω, ‖F n ω‖ₑ ∂P ≠ ⊤ := by
    have hbound : ∑' n : ℕ, ∫⁻ ω, ‖F n ω‖ₑ ∂P ≤ ENNReal.ofReal K * ∑' n : ℕ, P (E n) := by
      rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hF_enorm_le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPE_ne_top) hbound
  have hf_eq_tsum : f =ᵐ[P] fun ω ↦ ∑' n : ℕ, F n ω := by
    filter_upwards [hf_ae] with ω ⟨S, hS_in, hS_all, hS_sum⟩
    have hzero : ∀ n ∉ S, F n ω = 0 := fun n hnS ↦ by
      dsimp [F]; split_ifs with hn
      · exact Set.indicator_of_notMem (fun hmem ↦ hnS (hS_all n hn hmem)) _
      · rfl
    rw [tsum_eq_sum hzero, hS_sum]
    refine Finset.sum_congr rfl fun n hnS ↦ ?_
    rcases hS_in n hnS with ⟨hnw, hmem⟩
    dsimp [F]; simp [hnw, Set.indicator_of_mem hmem]
  have hf_int : Integrable f P := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have hnorm_le : ∀ᵐ ω ∂P, ‖f ω‖ₑ ≤ ∑' n : ℕ, ‖F n ω‖ₑ := by
      filter_upwards [hf_ae] with ω ⟨S, hS_in, _, hS_sum⟩
      rw [hS_sum]
      calc ‖∑ n ∈ S, Z n ω‖ₑ
          ≤ ∑ n ∈ S, ‖Z n ω‖ₑ := eNorm_sum_le S fun n ↦ Z n ω
        _ = ∑ n ∈ S, ‖F n ω‖ₑ := by
            refine Finset.sum_congr rfl fun n hnS ↦ ?_
            rcases hS_in n hnS with ⟨hnw, hmem⟩
            dsimp [F]; simp [hnw, Set.indicator_of_mem hmem]
        _ ≤ ∑' n : ℕ, ‖F n ω‖ₑ := sum_le_tsum S
    calc ∫⁻ ω, ‖f ω‖ₑ ∂P
        ≤ ∫⁻ ω, ∑' n : ℕ, ‖F n ω‖ₑ ∂P := lintegral_mono_ae hnorm_le
      _ = ∑' n : ℕ, ∫⁻ ω, ‖F n ω‖ₑ ∂P :=
          lintegral_tsum fun n ↦ (hF_int n).aestronglyMeasurable.eNorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hF_sum_ne_top
  have hPE_sum : Summable (fun n ↦ P.real (E n)) := by
    simpa [measureReal_def] using ENNReal.summable_toReal hPE_ne_top
  have hZ_sum : Summable (fun n ↦ ∫ ω in E n, Z n ω ∂P) := by
    refine Summable.of_norm_bounded (hPE_sum.mul_left K) fun n ↦ ?_
    rw [← hF_int_eq n]
    exact (norm_integral_le_integral_norm _).trans (hF_norm_le n)
  refine ⟨hf_int, hPE_sum, hZ_sum, ?_⟩
  rw [integral_congr_ae hf_eq_tsum,
    integral_tsum (fun n ↦ (hF_int n).aestronglyMeasurable) hF_sum_ne_top]
  exact tsum_congr hF_int_eq

private lemma stopped_window_setIntegral_le {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ₀}
    {E : ℕ → Set Ω} {w : ℕ} (hE_empty : ∀ n, n ≤ w → E n = ∅)
    {k : ℕ → ℕ} (hE_meas : ∀ n, w < n → MeasurableSet[𝒢 (k n)] (E n))
    {Z : ℕ → Ω → ℝ} (hZ_int : ∀ n, w < n → Integrable (Z n) P)
    {B : ℕ → ℝ} (hB : ∀ n, w < n → P[Z n | 𝒢 (k n)] ≤ᵐ[P] fun _ ↦ B n)
    (hZ_sum : Summable fun n ↦ ∫ ω in E n, Z n ω ∂P)
    (hB_sum : Summable fun n ↦ B n * P.real (E n)) :
    ∑' n : ℕ, ∫ ω in E n, Z n ω ∂P ≤ ∑' n : ℕ, B n * P.real (E n) := by
  refine hZ_sum.tsum_le_tsum (fun n ↦ ?_) hB_sum
  by_cases hn : w < n
  · rw [← setIntegral_condExp (𝒢.le (k n)) (hZ_int n hn) (hE_meas n hn)]
    calc ∫ ω in E n, P[Z n | 𝒢 (k n)] ω ∂P
        ≤ ∫ _ in E n, B n ∂P := setIntegral_mono_ae integrable_condExp.integrableOn
          (integrableOn_const (measure_ne_top _ _)) (hB n hn)
      _ = B n * P.real (E n) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  · rw [hE_empty n (not_lt.mp hn)]; simp

private lemma stopped_window_setIntegral_ge {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ₀}
    {E : ℕ → Set Ω} {w : ℕ} (hE_empty : ∀ n, n ≤ w → E n = ∅)
    {k : ℕ → ℕ} (hE_meas : ∀ n, w < n → MeasurableSet[𝒢 (k n)] (E n))
    {Z : ℕ → Ω → ℝ} (hZ_int : ∀ n, w < n → Integrable (Z n) P)
    {B : ℕ → ℝ} (hB : ∀ n, w < n → (fun _ : Ω ↦ B n) ≤ᵐ[P] P[Z n | 𝒢 (k n)])
    (hB_sum : Summable fun n ↦ B n * P.real (E n))
    (hZ_sum : Summable fun n ↦ ∫ ω in E n, Z n ω ∂P) :
    ∑' n : ℕ, B n * P.real (E n) ≤ ∑' n : ℕ, ∫ ω in E n, Z n ω ∂P := by
  refine hB_sum.tsum_le_tsum (fun n ↦ ?_) hZ_sum
  by_cases hn : w < n
  · rw [← setIntegral_condExp (𝒢.le (k n)) (hZ_int n hn) (hE_meas n hn)]
    calc B n * P.real (E n)
        = ∫ _ in E n, B n ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in E n, P[Z n | 𝒢 (k n)] ω ∂P := setIntegral_mono_ae
          (integrableOn_const (measure_ne_top _ _)) integrable_condExp.integrableOn (hB n hn)
  · rw [hE_empty n (not_lt.mp hn)]; simp

private lemma ae_stopped_ext_sum {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} {𝒢 : Filtration ℕ mΩ₀} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝒢 τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) (w : ℕ) (Z : ℕ → Ω → ℝ) :
    ∀ᵐ ω ∂P, ∃ S : Finset ℕ,
      (∀ n ∈ S, w < n ∧ ω ∈ extWindowEvent τ w n) ∧
      (∀ n, w < n → ω ∈ extWindowEvent τ w n → n ∈ S) ∧
      (∑ n ∈ Finset.Icc (w + 1) ((τ ω).untopA + w), Z n ω) = ∑ n ∈ S, Z n ω := by
  filter_upwards [hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int] with ω hfin
  rcases WithTop.ne_top_iff_exists.mp hfin with ⟨t, ht⟩
  have huntop : (τ ω).untopA = t := by rw [← ht]; rfl
  refine ⟨Finset.Icc (w + 1) (t + w), fun n hn ↦ ?_, fun n hn hmem ↦ ?_, by rw [huntop]⟩
  · rw [Finset.mem_Icc] at hn
    have hn_gt : w < n := by omega
    refine ⟨hn_gt, ?_⟩
    simp only [extWindowEvent, hn_gt, ↓reduceIte, Set.mem_ofPred_eq, ← ht]
    change ((n - w - 1 : ℕ) : WithTop ℕ) < ((t : ℕ) : WithTop ℕ)
    exact Nat.cast_lt.mpr (by omega)
  · rw [Finset.mem_Icc]
    simp only [extWindowEvent, hn, ↓reduceIte, Set.mem_ofPred_eq, ← ht] at hmem
    change ((n - w - 1 : ℕ) : WithTop ℕ) < ((t : ℕ) : WithTop ℕ) at hmem
    have hlt : n - w - 1 < t := Nat.cast_lt.mp hmem
    omega

private lemma ae_stopped_tail_sum {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} {𝒢 : Filtration ℕ mΩ₀} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝒢 τ) {w : ℕ} (hτ_gt : ∀ ω, (w : WithTop ℕ) < τ ω)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) (Z : ℕ → Ω → ℝ) :
    ∀ᵐ ω ∂P, ∃ S : Finset ℕ,
      (∀ n ∈ S, w < n ∧ ω ∈ tailWindowEvent τ w n) ∧
      (∀ n, w < n → ω ∈ tailWindowEvent τ w n → n ∈ S) ∧
      (∑ n ∈ Finset.Icc ((τ ω).untopA + 1) ((τ ω).untopA + w), Z n ω) =
        ∑ n ∈ S, Z n ω := by
  filter_upwards [hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int] with ω hfin
  rcases WithTop.ne_top_iff_exists.mp hfin with ⟨t, ht⟩
  have hwt : w < t := by
    have hω_gt := hτ_gt ω
    rw [← ht] at hω_gt
    change ((w : ℕ) : WithTop ℕ) < ((t : ℕ) : WithTop ℕ) at hω_gt
    exact Nat.cast_lt.mp hω_gt
  have huntop : (τ ω).untopA = t := by rw [← ht]; rfl
  refine ⟨Finset.Icc (t + 1) (t + w), fun n hn ↦ ?_, fun n hn hmem ↦ ?_, by rw [huntop]⟩
  · rw [Finset.mem_Icc] at hn
    have hn_gt : w < n := by omega
    refine ⟨hn_gt, ?_⟩
    simp only [tailWindowEvent, hn_gt, ↓reduceIte, Set.mem_ofPred_eq, ← ht]
    change ((t : ℕ) : WithTop ℕ) < ((n : ℕ) : WithTop ℕ) ∧
      ((n - w - 1 : ℕ) : WithTop ℕ) < ((t : ℕ) : WithTop ℕ)
    exact ⟨Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩
  · rw [Finset.mem_Icc]
    simp only [tailWindowEvent, hn, ↓reduceIte, Set.mem_ofPred_eq, ← ht] at hmem
    have h1 : t < n := by
      have h' := hmem.1
      change ((t : ℕ) : WithTop ℕ) < ((n : ℕ) : WithTop ℕ) at h'
      exact Nat.cast_lt.mp h'
    have h2 : n - w - 1 < t := by
      have h' := hmem.2
      change ((n - w - 1 : ℕ) : WithTop ℕ) < ((t : ℕ) : WithTop ℕ) at h'
      exact Nat.cast_lt.mp h'
    omega

private lemma ae_stopped_prefix_sum {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} {𝒢 : Filtration ℕ mΩ₀} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝒢 τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) (w : ℕ) (Z : ℕ → Ω → ℝ) :
    ∀ᵐ ω ∂P, ∃ S : Finset ℕ,
      (∀ n ∈ S, w < n ∧ ω ∈ prefixWindowEvent τ w n) ∧
      (∀ n, w < n → ω ∈ prefixWindowEvent τ w n → n ∈ S) ∧
      (∑ n ∈ Finset.Icc (w + 1) (τ ω).untopA, Z n ω) = ∑ n ∈ S, Z n ω := by
  filter_upwards [hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int] with ω hfin
  rcases WithTop.ne_top_iff_exists.mp hfin with ⟨t, ht⟩
  have huntop : (τ ω).untopA = t := by rw [← ht]; rfl
  refine ⟨Finset.Icc (w + 1) t, fun n hn ↦ ?_, fun n hn hmem ↦ ?_, by rw [huntop]⟩
  · rw [Finset.mem_Icc] at hn
    have hn_gt : w < n := by omega
    refine ⟨hn_gt, ?_⟩
    simp only [prefixWindowEvent, hn_gt, ↓reduceIte, Set.mem_ofPred_eq, ← ht]
    change ((n - 1 : ℕ) : WithTop ℕ) < ((t : ℕ) : WithTop ℕ)
    exact Nat.cast_lt.mpr (by omega)
  · rw [Finset.mem_Icc]
    simp only [prefixWindowEvent, hn, ↓reduceIte, Set.mem_ofPred_eq, ← ht] at hmem
    change ((n - 1 : ℕ) : WithTop ℕ) < ((t : ℕ) : WithTop ℕ) at hmem
    have hlt : n - 1 < t := Nat.cast_lt.mp hmem
    omega

private lemma tailWindow_integral_le {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ₀}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ) {w : ℕ}
    (hτ_gt : ∀ ω, (w : WithTop ℕ) < τ ω)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤)
    {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (Z n))
    (hZ_int : ∀ n, 1 ≤ n → Integrable (Z n) P)
    {K μ : ℝ} (hK : 0 ≤ K)
    (hZ_bdd : ∀ n, w < n → P[fun ω ↦ |Z n ω| | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ K)
    (hZ_up : ∀ n, w < n → P[Z n | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ μ) :
    Integrable (fun ω ↦ ∑ n ∈ Finset.Icc ((τ ω).untopA + 1) ((τ ω).untopA + w), Z n ω) P ∧
      ∫ ω, (∑ n ∈ Finset.Icc ((τ ω).untopA + 1) ((τ ω).untopA + w), Z n ω) ∂P ≤
        (w : ℝ) * μ := by
  have htail_empty : ∀ n, n ≤ w → tailWindowEvent τ w n = ∅ := fun n hn ↦ by
    simp [tailWindowEvent, show ¬ (w < n) by omega]
  have htail_sub : ∀ n, w < n → tailWindowEvent τ w n ⊆ extWindowEvent τ w n :=
    fun n hn ω hmem ↦ by
      simp only [tailWindowEvent, extWindowEvent, hn, ↓reduceIte, Set.mem_ofPred_eq] at hmem ⊢
      exact hmem.2
  have hprops := stopped_window_sum_props hτ hτ_int w
    (fun n hn ↦ hZ_int n (by omega)) hK hZ_bdd htail_empty
    (fun n _ ↦ measurableSet_tailWindowEvent hτ w n) htail_sub
    (measurable_stopped_Icc_sum hτ (fun k ↦ k + 1) (fun k ↦ k + w) fun _ n hn ↦ by
      rw [Finset.mem_Icc] at hn; exact ((hZ_meas n (by omega)).mono (𝒢.le n)).measurable)
    (ae_stopped_tail_sum hτ hτ_gt hτ_int Z)
  have h1_props := stopped_window_sum_props hτ hτ_int w (Z := fun _ _ ↦ (1 : ℝ))
    (fun _ _ ↦ integrable_const 1) zero_le_one
    (fun n _ ↦ by
      have h1 : (fun _ : Ω ↦ |(1 : ℝ)|) = fun _ ↦ (1 : ℝ) := by ext; simp
      rw [h1, condExp_const (𝒢.le (n - 1))])
    htail_empty (fun n _ ↦ measurableSet_tailWindowEvent hτ w n) htail_sub
    (measurable_stopped_Icc_sum hτ (fun k ↦ k + 1) (fun k ↦ k + w) fun _ _ _ ↦ measurable_const)
    (ae_stopped_tail_sum hτ hτ_gt hτ_int fun _ _ ↦ (1 : ℝ))
  have hcard_ae : (fun ω ↦ ∑ n ∈ Finset.Icc ((τ ω).untopA + 1) ((τ ω).untopA + w), (1 : ℝ)) =ᵐ[P]
      fun _ ↦ (w : ℝ) := by
    filter_upwards [hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int] with ω _
    rw [Finset.sum_const, Nat.card_Icc]
    have hcard : (τ ω).untopA + w + 1 - ((τ ω).untopA + 1) = w := by omega
    rw [hcard, nsmul_eq_mul, mul_one]
  have hsum_one : ∑' n : ℕ, P.real (tailWindowEvent τ w n) = (w : ℝ) := by
    have h1 := h1_props.2.2.2
    rw [integral_congr_ae hcard_ae, integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    have heq : (fun n ↦ ∫ _ in tailWindowEvent τ w n, (1 : ℝ) ∂P) =
        fun n ↦ P.real (tailWindowEvent τ w n) := by
      ext n; rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [heq] at h1
    exact h1.symm
  refine ⟨hprops.1, ?_⟩
  rw [hprops.2.2.2]
  calc ∑' n : ℕ, ∫ ω in tailWindowEvent τ w n, Z n ω ∂P
      ≤ ∑' n : ℕ, μ * P.real (tailWindowEvent τ w n) :=
        stopped_window_setIntegral_le htail_empty (fun n _ ↦ measurableSet_tailWindowEvent hτ w n)
          (fun n hn ↦ hZ_int n (by omega)) hZ_up hprops.2.2.1 (hprops.2.1.mul_left μ)
    _ = μ * ∑' n : ℕ, P.real (tailWindowEvent τ w n) := tsum_mul_left
    _ = (w : ℝ) * μ := by rw [hsum_one, mul_comm]

private lemma extWindow_sum_eq_sum_add_tail {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} {𝒢 : Filtration ℕ mΩ₀} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝒢 τ) {w : ℕ} (hτ_gt : ∀ ω, (w : WithTop ℕ) < τ ω)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) (Z : ℕ → Ω → ℝ) :
    (fun ω ↦ ∑ n ∈ Finset.Icc (w + 1) ((τ ω).untopA + w), Z n ω) =ᵐ[P]
      fun ω ↦ delayedPartialSum Z w (τ ω).untopA ω +
        ∑ n ∈ Finset.Icc ((τ ω).untopA + 1) ((τ ω).untopA + w), Z n ω := by
  filter_upwards [hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int] with ω hfin
  have hwt : w < (τ ω).untopA := by
    have h := hτ_gt ω
    cases hτ_eq : τ ω with
    | top => exact absurd hτ_eq hfin
    | coe t =>
      change w < (WithTop.some t).untopA
      exact WithTop.coe_lt_coe.mp (hτ_eq ▸ h)
  rw [delayedPartialSum_apply]
  set t : ℕ := (τ ω).untopA
  have hdisj : Disjoint (Finset.Icc (w + 1) t) (Finset.Icc (t + 1) (t + w)) := by
    rw [Finset.disjoint_left]; intro n hn1 hn2; rw [Finset.mem_Icc] at hn1 hn2; omega
  have hunion : Finset.Icc (w + 1) t ∪ Finset.Icc (t + 1) (t + w) =
      Finset.Icc (w + 1) (t + w) := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← hunion, Finset.sum_union hdisj]

private lemma extWindow_tsum_prob_eq {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ₀}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) (w : ℕ) :
    Summable (fun n ↦ P.real (extWindowEvent τ w n)) ∧
      ∑' n : ℕ, P.real (extWindowEvent τ w n) = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
  have hne : ∑' n : ℕ, P (extWindowEvent τ w n) ≠ ⊤ := by
    rw [tsum_measure_extWindowEvent P hτ w]; exact hτ_int
  have hsum : Summable (fun n ↦ P.real (extWindowEvent τ w n)) := by
    simpa [measureReal_def] using ENNReal.summable_toReal hne
  have heq : (∑' n : ℕ, P (extWindowEvent τ w n)).toReal =
      ∑' n : ℕ, P.real (extWindowEvent τ w n) := by
    simpa [measureReal_def] using
      ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top P (extWindowEvent τ w n)
  rw [tsum_measure_extWindowEvent P hτ w] at heq
  exact ⟨hsum, heq.symm⟩

private lemma extWindow_sum_props {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ₀}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) (w : ℕ) {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ n, w < n → StronglyMeasurable[𝒢 n] (Z n))
    (hZ_int : ∀ n, w < n → Integrable (Z n) P)
    {K : ℝ} (hK : 0 ≤ K)
    (hZ_bdd : ∀ n, w < n → P[fun ω ↦ |Z n ω| | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ K) :
    Integrable (fun ω ↦ ∑ n ∈ Finset.Icc (w + 1) ((τ ω).untopA + w), Z n ω) P ∧
      Summable (fun n ↦ P.real (extWindowEvent τ w n)) ∧
      Summable (fun n ↦ ∫ ω in extWindowEvent τ w n, Z n ω ∂P) ∧
      ∫ ω, (∑ n ∈ Finset.Icc (w + 1) ((τ ω).untopA + w), Z n ω) ∂P =
        ∑' n : ℕ, ∫ ω in extWindowEvent τ w n, Z n ω ∂P :=
  stopped_window_sum_props hτ hτ_int w hZ_int hK hZ_bdd
    (E := extWindowEvent τ w)
    (fun n hn ↦ by dsimp [extWindowEvent]; split_ifs with h <;> [omega; rfl])
    (fun n hn ↦ 𝒢.mono (by omega) _ (measurableSet_extWindowEvent hτ w n))
    (fun _ _ ↦ Subset.rfl)
    (measurable_stopped_Icc_sum hτ (fun _ ↦ w + 1) (fun k ↦ k + w) fun _ n hn ↦ by
      rw [Finset.mem_Icc] at hn
      exact ((hZ_meas n (by omega)).mono (𝒢.le n)).measurable)
    (ae_stopped_ext_sum hτ hτ_int w Z)

end Helpers

section AppendixProposition

/-- **Proposition `th:appen`, part (i)** (`paper.tex:1022, 1043-1137`): without requiring
`𝒢 0 = ⊥`, under uniform lower conditional drift `μ_low` on `𝒩` and `μ_high` off `𝒩` given
`𝒢 (n - w - 1)`, upper conditional drift `μ` given `𝒢 (n - 1)`, and conditional second-moment
bound `v` given `𝒢 (n - 1)`, the delayed hitting time `delayedHittingTime Y w b` (`b > 0`)
has finite expectation bounded explicitly using `c = max 1 (2 * v / min μ_low μ_high)`. -/
theorem th_appen_i
    {Ω : Type*} {mΩ₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ₀} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (Y n))
    (hY_L2 : ∀ n, 1 ≤ n → MemLp (Y n) 2 P)
    (w : ℕ) (𝒩 : Set ℕ)
    {b μ_low μ_high μ v : ℝ}
    (hb : 0 < b) (hμ_low : 0 < μ_low) (hμ_high : 0 < μ_high) (hμ : 0 < μ) (hv : 0 < v)
    (h_low_out : ∀ n, w < n → n ∉ 𝒩 → (fun _ : Ω ↦ μ_high) ≤ᵐ[P] P[Y n | 𝒢 (n - w - 1)])
    (h_low_in : ∀ n, w < n → n ∈ 𝒩 → (fun _ : Ω ↦ μ_low) ≤ᵐ[P] P[Y n | 𝒢 (n - w - 1)])
    (h_up : ∀ n, w < n → P[Y n | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ μ)
    (h_var : ∀ n, w < n → P[fun ω ↦ Y n ω ^ 2 | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ v) :
    ∫⁻ ω, ENat.toENNReal (delayedHittingTime Y w b ω) ∂P ≠ ⊤ ∧
      ∫⁻ ω, ENat.toENNReal (delayedHittingTime Y w b ω) ∂P ≤
        ENNReal.ofReal ((b + max 1 (2 * v / min μ_low μ_high) + (w : ℝ) * μ) /
          (min μ_low μ_high / 2)) := by
  let m₀ : ℝ := min μ_low μ_high
  have hm₀ : 0 < m₀ := lt_min hμ_low hμ_high
  let c : ℝ := max 1 (2 * v / m₀)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left 1 (2 * v / m₀))
  have hc_half : v / c ≤ m₀ / 2 := by
    have hmul : 2 * v ≤ c * m₀ := (div_le_iff₀ hm₀).mp (le_max_right 1 (2 * v / m₀))
    rw [div_le_div_iff₀ hc_pos (by norm_num)]
    linarith
  let Yt : ℕ → Ω → ℝ := fun n ω ↦ min (Y n ω) c
  have hYt_meas : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (Yt n) := fun n hn ↦
    (continuous_id.min continuous_const).comp_stronglyMeasurable (hY_meas n hn)
  have hYt_int : ∀ n, 1 ≤ n → Integrable (Yt n) P := fun n hn ↦ by
    have hY_int := (hY_L2 n hn).integrable one_le_two
    have hbound : ∀ ω, ‖Yt n ω‖ ≤ ‖Y n ω‖ + c := fun ω ↦ by
      dsimp [Yt]
      by_cases hy : Y n ω ≤ c
      · rw [min_eq_left hy]; linarith
      · rw [min_eq_right (le_of_not_ge hy), abs_of_pos hc_pos]; linarith [abs_nonneg (Y n ω)]
    exact (hY_int.norm.add (integrable_const c)).mono'
      ((hYt_meas n hn).mono (𝒢.le n)).aestronglyMeasurable (ae_of_all P hbound)
  have hYt_abs_bdd : ∀ n, w < n → P[fun ω ↦ |Yt n ω| | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ 1 + c + v :=
    fun n hn ↦ condExp_abs_le_of_le_add_sq (hYt_int n (by omega)) (hY_L2 n (by omega)).integrable_sq
      (fun ω ↦ by
        have h1 : |Yt n ω| ≤ |Y n ω| + c := by
          dsimp [Yt]
          by_cases hy : Y n ω ≤ c
          · rw [min_eq_left hy]; linarith
          · rw [min_eq_right (le_of_not_ge hy), abs_of_pos hc_pos]; linarith [abs_nonneg (Y n ω)]
        linarith [abs_le_one_add_sq (Y n ω)])
      (h_var n hn)
  have hYt_low : ∀ n, w < n → (fun _ : Ω ↦ m₀ / 2) ≤ᵐ[P] P[Yt n | 𝒢 (n - w - 1)] := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hY_int := (hY_L2 n hn1).integrable one_le_two
    have hY_sq := (hY_L2 n hn1).integrable_sq
    let Tn : Ω → ℝ := fun ω ↦ if c ≤ Y n ω then Y n ω else 0
    have hTn_meas : StronglyMeasurable[𝒢 n] Tn :=
      StronglyMeasurable.ite (measurableSet_le measurable_const (hY_meas n hn1).measurable)
        (hY_meas n hn1) stronglyMeasurable_const
    have hTn_int : Integrable Tn P :=
      hY_int.mono ((hTn_meas.mono (𝒢.le n)).aestronglyMeasurable) (ae_of_all P fun ω ↦ by
        dsimp [Tn]
        split_ifs <;> simp)
    have hTn_le : P[Tn | 𝒢 (n - w - 1)] ≤ᵐ[P] fun _ ↦ m₀ / 2 := by
      have h1 : P[Tn | 𝒢 (n - w - 1)] ≤ᵐ[P] P[fun ω ↦ Y n ω ^ 2 / c | 𝒢 (n - w - 1)] :=
        condExp_mono hTn_int (hY_sq.div_const c) (ae_of_all P fun ω ↦ ite_le_sq_div _ c hc_pos)
      have hdiv : (fun ω ↦ Y n ω ^ 2 / c) = c⁻¹ • (fun ω ↦ Y n ω ^ 2) := by
        ext ω; simp [div_eq_inv_mul]
      have h2 : P[fun ω ↦ Y n ω ^ 2 / c | 𝒢 (n - w - 1)] =ᵐ[P]
          fun ω ↦ c⁻¹ * P[fun ω ↦ Y n ω ^ 2 | 𝒢 (n - w - 1)] ω := by
        rw [hdiv]; exact condExp_smul c⁻¹ (fun ω ↦ Y n ω ^ 2) (𝒢 (n - w - 1))
      have hvar_sub : P[fun ω ↦ Y n ω ^ 2 | 𝒢 (n - w - 1)] ≤ᵐ[P] fun _ ↦ v :=
        condExp_le_of_le_const (by omega) (h_var n hn)
      filter_upwards [h1, h2, hvar_sub] with ω hω1 hω2 hω3
      have hmul : c⁻¹ * P[fun ω ↦ Y n ω ^ 2 | 𝒢 (n - w - 1)] ω ≤ c⁻¹ * v :=
        mul_le_mul_of_nonneg_left hω3 (inv_nonneg.mpr hc_pos.le)
      have hv_eq : c⁻¹ * v = v / c := by rw [div_eq_inv_mul]
      linarith
    have hY_low : (fun _ : Ω ↦ m₀) ≤ᵐ[P] P[Y n | 𝒢 (n - w - 1)] := by
      by_cases hmem : n ∈ 𝒩
      · exact EventuallyLE.trans (ae_of_all P fun _ ↦ min_le_left μ_low μ_high)
          (h_low_in n hn hmem)
      · exact EventuallyLE.trans (ae_of_all P fun _ ↦ min_le_right μ_low μ_high)
          (h_low_out n hn hmem)
    have hsub_le : P[fun ω ↦ Y n ω - Tn ω | 𝒢 (n - w - 1)] ≤ᵐ[P] P[Yt n | 𝒢 (n - w - 1)] :=
      condExp_mono (hY_int.sub hTn_int) (hYt_int n hn1)
        (ae_of_all P fun ω ↦ min_ge_sub_ite (Y n ω) c hc_pos)
    have hsub_eq : P[fun ω ↦ Y n ω - Tn ω | 𝒢 (n - w - 1)] =ᵐ[P]
        P[Y n | 𝒢 (n - w - 1)] - P[Tn | 𝒢 (n - w - 1)] :=
      condExp_sub hY_int hTn_int (𝒢 (n - w - 1))
    filter_upwards [hY_low, hTn_le, hsub_le, hsub_eq] with ω h1 h2 h3 h4
    rw [h4, Pi.sub_apply] at h3; linarith
  have hYt_up : ∀ n, w < n → P[Yt n | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ μ := fun n hn ↦
    (condExp_mono (hYt_int n (by omega)) ((hY_L2 n (by omega)).integrable one_le_two)
      (ae_of_all P fun ω ↦ min_le_left (Y n ω) c)).trans (h_up n hn)
  let τt : Ω → WithTop ℕ := delayedHittingTime Yt w b
  have hτt_stop : IsStoppingTime 𝒢 τt := isStoppingTime_delayedHittingTime hYt_meas w b
  let B : ℝ := (b + c + (w : ℝ) * μ) / (m₀ / 2)
  have hm_bound : ∀ m : ℕ, w < m →
      ∫⁻ ω, ENat.toENNReal (min (τt ω) (m : WithTop ℕ)) ∂P ≤ ENNReal.ofReal B := by
    intro m hm
    let τm : Ω → WithTop ℕ := fun ω ↦ min (τt ω) (m : WithTop ℕ)
    have hτm_stop : IsStoppingTime 𝒢 τm := hτt_stop.min_const m
    have hτm_gt : ∀ ω, (w : WithTop ℕ) < τm ω := fun ω ↦
      lt_min (lt_delayedHittingTime Yt w b ω) (WithTop.coe_lt_coe.mpr hm)
    have hτm_le : ∀ ω, τm ω ≤ (m : WithTop ℕ) := fun ω ↦ min_le_right _ _
    have hτm_int : ∫⁻ ω, ENat.toENNReal (τm ω) ∂P ≠ ⊤ := by
      have hle_m : ∫⁻ ω, ENat.toENNReal (τm ω) ∂P ≤ (m : ℝ≥0∞) := by
        calc ∫⁻ ω, ENat.toENNReal (τm ω) ∂P
            ≤ ∫⁻ _ : Ω, (m : ℝ≥0∞) ∂P := lintegral_mono fun ω ↦ by
              have hne : τm ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτm_le ω)
              have hle_m : τm ω ≤ (m : WithTop ℕ) := hτm_le ω
              lift τm ω to ℕ using hne with k
              have hkm : k ≤ m := Nat.cast_le.mp hle_m
              change ENat.toENNReal (k : ℕ∞) ≤ (m : ℝ≥0∞)
              rw [ENat.toENNReal_coe]
              exact Nat.cast_le.mpr hkm
          _ = (m : ℝ≥0∞) := by simp
      exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) hle_m
    have hSm_le : ∀ ω, delayedPartialSum Yt w (τm ω).untopA ω ≤ b + c := fun ω ↦ by
      have hne : τm ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτm_le ω)
      have hgt : w < (τm ω).untopA := by
        rcases WithTop.ne_top_iff_exists.mp hne with ⟨k, hk⟩
        have huntop : (τm ω).untopA = k := by rw [← hk]; rfl
        rw [huntop]
        have h1 := hτm_gt ω
        rw [← hk] at h1
        change ((w : ℕ) : WithTop ℕ) < ((k : ℕ) : WithTop ℕ) at h1
        exact Nat.cast_lt.mp h1
      set t : ℕ := (τm ω).untopA
      have ht_le_τt : (t : WithTop ℕ) ≤ τt ω := by
        have hτm_le_τt : τm ω ≤ τt ω := min_le_left _ _
        rcases WithTop.ne_top_iff_exists.mp hne with ⟨k, hk⟩
        have htk : t = k := by dsimp [t]; rw [← hk]; rfl
        rw [htk]
        change ((k : ℕ) : WithTop ℕ) = τm ω at hk
        rw [hk]
        exact hτm_le_τt
      have hpred : t - 1 + 1 = t := Nat.sub_add_cancel (by omega)
      have hrec : delayedPartialSum Yt w t ω = delayedPartialSum Yt w (t - 1) ω + Yt t ω := by
        conv_lhs => rw [← hpred]
        rw [delayedPartialSum_succ_of_le Yt (by omega), hpred]
      have hprev_lt : delayedPartialSum Yt w (t - 1) ω < b := by
        by_cases hw1 : t - 1 = w
        · rw [hw1, delayedPartialSum_self]; exact hb
        · have hprev_gt : w < t - 1 := by omega
          have h1 : t - 1 < t := by omega
          have hprev_lt_τt : ((t - 1 : ℕ) : WithTop ℕ) < τt ω :=
            lt_of_lt_of_le (Nat.cast_lt.mpr h1) ht_le_τt
          exact delayedPartialSum_lt_of_lt_delayedHittingTime hprev_gt hprev_lt_τt
      have hYt_le : Yt t ω ≤ c := min_le_right _ _
      linarith
    have hK_nn : 0 ≤ 1 + c + v := by linarith [hc_pos, hv]
    have hext_props := extWindow_sum_props hτm_stop hτm_int w
      (fun n hn ↦ hYt_meas n (by omega)) (fun n hn ↦ hYt_int n (by omega)) hK_nn hYt_abs_bdd
    have htail := tailWindow_integral_le hτm_stop hτm_gt hτm_int hYt_meas hYt_int
      hK_nn hYt_abs_bdd hYt_up
    obtain ⟨h1_sum, h1_eq⟩ := extWindow_tsum_prob_eq hτm_stop hτm_int w
    have hext_empty : ∀ n, n ≤ w → extWindowEvent τm w n = ∅ := fun n hn ↦ by
      simp [extWindowEvent, show ¬ (w < n) by omega]
    have hext_lower : (m₀ / 2) * (∫⁻ ω, ENat.toENNReal (τm ω) ∂P).toReal ≤
        ∫ ω, (∑ n ∈ Finset.Icc (w + 1) ((τm ω).untopA + w), Yt n ω) ∂P := by
      rw [hext_props.2.2.2, ← h1_eq, ← tsum_mul_left]
      exact stopped_window_setIntegral_ge hext_empty
        (fun n _ ↦ measurableSet_extWindowEvent hτm_stop w n)
        (fun n hn ↦ hYt_int n (by omega)) hYt_low (h1_sum.mul_left (m₀ / 2)) hext_props.2.2.1
    have hext_upper : ∫ ω, (∑ n ∈ Finset.Icc (w + 1) ((τm ω).untopA + w), Yt n ω) ∂P ≤
        b + c + (w : ℝ) * μ := by
      have hdecomp := extWindow_sum_eq_sum_add_tail hτm_stop hτm_gt hτm_int Yt
      have hS_int : Integrable (fun ω ↦ delayedPartialSum Yt w (τm ω).untopA ω) P := by
        have hsub : (fun ω ↦ delayedPartialSum Yt w (τm ω).untopA ω) =ᵐ[P]
            fun ω ↦ (∑ n ∈ Finset.Icc (w + 1) ((τm ω).untopA + w), Yt n ω) -
              (∑ n ∈ Finset.Icc ((τm ω).untopA + 1) ((τm ω).untopA + w), Yt n ω) := by
          filter_upwards [hdecomp] with ω hω; linarith
        exact (hext_props.1.sub htail.1).congr hsub.symm
      have hS_le : ∫ ω, delayedPartialSum Yt w (τm ω).untopA ω ∂P ≤ b + c := by
        calc ∫ ω, delayedPartialSum Yt w (τm ω).untopA ω ∂P
            ≤ ∫ _ : Ω, (b + c) ∂P := integral_mono hS_int (integrable_const _) hSm_le
          _ = b + c := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [integral_congr_ae hdecomp, integral_add hS_int htail.1]
      linarith [htail.2]
    have htoReal_le : (∫⁻ ω, ENat.toENNReal (τm ω) ∂P).toReal ≤ B := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hext_lower.trans hext_upper
    have hB_nn : 0 ≤ B := by
      have : 0 ≤ (w : ℝ) * μ := mul_nonneg (Nat.cast_nonneg w) hμ.le
      positivity
    exact (ENNReal.le_ofReal_iff_toReal_le hτm_int hB_nn).mpr htoReal_le
  have hτt_le : ∫⁻ ω, ENat.toENNReal (τt ω) ∂P ≤ ENNReal.ofReal B :=
    le_of_tendsto (hτt_stop.tendsto_lintegral_min_toENNReal P)
      (eventually_atTop.mpr ⟨w + 1, fun m hm ↦ hm_bound m (by omega)⟩)
  have hτ_le_τt : ∫⁻ ω, ENat.toENNReal (delayedHittingTime Y w b ω) ∂P ≤
      ∫⁻ ω, ENat.toENNReal (τt ω) ∂P :=
    lintegral_mono fun ω ↦ ENat.toENNReal_mono (delayedHittingTime_anti_process
      (fun n ω' ↦ min_le_left (Y n ω') c) w b ω)
  have hbound : ∫⁻ ω, ENat.toENNReal (delayedHittingTime Y w b ω) ∂P ≤ ENNReal.ofReal B :=
    hτ_le_τt.trans hτt_le
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound, hbound⟩

/-- Real-valued `.toReal` version of `th_appen_i`. -/
theorem th_appen_i_toReal
    {Ω : Type*} {mΩ₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ₀} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (Y n))
    (hY_L2 : ∀ n, 1 ≤ n → MemLp (Y n) 2 P)
    (w : ℕ) (𝒩 : Set ℕ)
    {b μ_low μ_high μ v : ℝ}
    (hb : 0 < b) (hμ_low : 0 < μ_low) (hμ_high : 0 < μ_high) (hμ : 0 < μ) (hv : 0 < v)
    (h_low_out : ∀ n, w < n → n ∉ 𝒩 → (fun _ : Ω ↦ μ_high) ≤ᵐ[P] P[Y n | 𝒢 (n - w - 1)])
    (h_low_in : ∀ n, w < n → n ∈ 𝒩 → (fun _ : Ω ↦ μ_low) ≤ᵐ[P] P[Y n | 𝒢 (n - w - 1)])
    (h_up : ∀ n, w < n → P[Y n | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ μ)
    (h_var : ∀ n, w < n → P[fun ω ↦ Y n ω ^ 2 | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ v) :
    (∫⁻ ω, ENat.toENNReal (delayedHittingTime Y w b ω) ∂P).toReal ≤
      (b + max 1 (2 * v / min μ_low μ_high) + (w : ℝ) * μ) / (min μ_low μ_high / 2) :=
  ENNReal.toReal_le_of_le_ofReal (by positivity)
    (th_appen_i hY_meas hY_L2 w 𝒩 hb hμ_low hμ_high hμ hv h_low_out h_low_in h_up h_var).2

private lemma overshoot_expectation_le {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ₀} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (Y n))
    (hY_L2 : ∀ n, 1 ≤ n → MemLp (Y n) 2 P)
    (w : ℕ) {b m₀ μ v : ℝ} (hb : 0 < b) (hm₀ : 0 < m₀) (hμ : 0 < μ) (hv : 0 < v)
    (h_var : ∀ n, w < n → P[fun ω ↦ Y n ω ^ 2 | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ v)
    (hτ_ne_top : ∫⁻ ω, ENat.toENNReal (delayedHittingTime Y w b ω) ∂P ≠ ⊤)
    {c₀ C : ℝ} (hc₀ : c₀ = max 1 (2 * v / m₀))
    (hC1 : Real.sqrt (2 * v * c₀ / m₀) ≤ C)
    (hC2 : Real.sqrt (2 * v / m₀) ≤ C)
    (hC3 : Real.sqrt (2 * v * μ / m₀) ≤ C)
    (hτ_le : (∫⁻ ω, ENat.toENNReal (delayedHittingTime Y w b ω) ∂P).toReal ≤
      (2 / m₀) * (b + c₀ + (w : ℝ) * μ)) :
    Integrable (fun ω ↦ delayedPartialSum Y w (delayedHittingTime Y w b ω).untopA ω - b) P ∧
      ∫ ω, (delayedPartialSum Y w (delayedHittingTime Y w b ω).untopA ω - b) ∂P ≤
        C * (1 + Real.sqrt b + Real.sqrt w) := by
  let τ : Ω → WithTop ℕ := delayedHittingTime Y w b
  have hτ_stop : IsStoppingTime 𝒢 τ := isStoppingTime_delayedHittingTime hY_meas w b
  have hY_sq_meas : ∀ n, w < n → StronglyMeasurable[𝒢 n] (fun ω ↦ Y n ω ^ 2) := fun n hn ↦
    (continuous_pow 2).comp_stronglyMeasurable (hY_meas n (by omega))
  have hY_sq_int : ∀ n, w < n → Integrable (fun ω ↦ Y n ω ^ 2) P := fun n hn ↦
    (hY_L2 n (by omega)).integrable_sq
  have hY_sq_bdd : ∀ n, w < n → P[fun ω ↦ |Y n ω ^ 2| | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ v := by
    intro n hn
    have heq : (fun ω ↦ |Y n ω ^ 2|) = fun ω ↦ Y n ω ^ 2 := by
      ext ω; exact abs_of_nonneg (sq_nonneg _)
    rw [heq]; exact h_var n hn
  have hpref_empty : ∀ n, n ≤ w → prefixWindowEvent τ w n = ∅ := fun n hn ↦ by
    simp [prefixWindowEvent, show ¬ (w < n) by omega]
  have hpref_sub : ∀ n, w < n → prefixWindowEvent τ w n ⊆ extWindowEvent τ w n :=
    fun n hn ω hmem ↦ by
      simp only [prefixWindowEvent, extWindowEvent, hn, ↓reduceIte, Set.mem_ofPred_eq] at hmem ⊢
      exact lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hmem
  have hpref_props := stopped_window_sum_props hτ_stop hτ_ne_top w
    (Z := fun n ω ↦ Y n ω ^ 2) hY_sq_int hv.le hY_sq_bdd hpref_empty
    (fun n _ ↦ measurableSet_prefixWindowEvent hτ_stop w n) hpref_sub
    (measurable_stopped_Icc_sum hτ_stop (fun _ ↦ w + 1) (fun k ↦ k) fun _ n hn ↦ by
      rw [Finset.mem_Icc] at hn; exact ((hY_sq_meas n (by omega)).mono (𝒢.le n)).measurable)
    (ae_stopped_prefix_sum hτ_stop hτ_ne_top w fun n ω ↦ Y n ω ^ 2)
  have hpref_sum_le :
      ∫ ω, (∑ n ∈ Finset.Icc (w + 1) (τ ω).untopA, Y n ω ^ 2) ∂P ≤
        v * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
    have hE_toReal : ∑' n : ℕ, P.real (prefixWindowEvent τ w n) ≤
        (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
      have htsum_le : ∑' n : ℕ, P (prefixWindowEvent τ w n) ≤
          ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := by
        rw [← tsum_measure_extWindowEvent P hτ_stop w]
        exact tsum_le_tsum fun n ↦ by
          by_cases hn : w < n
          · exact measure_mono (hpref_sub n hn)
          · rw [hpref_empty n (not_lt.mp hn), measure_empty]; exact bot_le
      have heq_toReal : (∑' n : ℕ, P (prefixWindowEvent τ w n)).toReal =
          ∑' n : ℕ, P.real (prefixWindowEvent τ w n) := by
        simpa [measureReal_def] using
          ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top P (prefixWindowEvent τ w n)
      rw [← heq_toReal]
      exact ENNReal.toReal_mono hτ_ne_top htsum_le
    rw [hpref_props.2.2.2]
    calc ∑' n : ℕ, ∫ ω in prefixWindowEvent τ w n, Y n ω ^ 2 ∂P
        ≤ ∑' n : ℕ, v * P.real (prefixWindowEvent τ w n) :=
          stopped_window_setIntegral_le hpref_empty
            (fun n _ ↦ measurableSet_prefixWindowEvent hτ_stop w n)
            hY_sq_int h_var hpref_props.2.2.1 (hpref_props.2.1.mul_left v)
      _ = v * ∑' n : ℕ, P.real (prefixWindowEvent τ w n) := tsum_mul_left
      _ ≤ v * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := mul_le_mul_of_nonneg_left hE_toReal hv.le
  let R : Ω → ℝ := fun ω ↦ delayedPartialSum Y w (τ ω).untopA ω - b
  have hS_meas : Measurable (fun ω ↦ delayedPartialSum Y w (τ ω).untopA ω) := by
    have heq : (fun ω ↦ delayedPartialSum Y w (τ ω).untopA ω) =
        fun ω ↦ ∑ n ∈ Finset.Icc (w + 1) (τ ω).untopA, Y n ω := by
      ext ω; exact delayedPartialSum_apply Y w _ ω
    rw [heq]
    exact measurable_stopped_Icc_sum hτ_stop (fun _ ↦ w + 1) (fun k ↦ k) fun _ n hn ↦ by
      rw [Finset.mem_Icc] at hn; exact ((hY_meas n (by omega)).mono (𝒢.le n)).measurable
  have hR_meas : Measurable R := hS_meas.sub measurable_const
  have hτ_fin := hτ_stop.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_ne_top
  have hR_sq_le : (fun ω ↦ R ω ^ 2) ≤ᵐ[P]
      fun ω ↦ ∑ n ∈ Finset.Icc (w + 1) (τ ω).untopA, Y n ω ^ 2 := by
    filter_upwards [hτ_fin] with ω hfin
    have hseq_τ : seqHittingTime (fun i ↦ Y i ω) w b = τ ω := by
      dsimp only [τ]
      rw [seqHittingTime_def, delayedHittingTime_apply]
      congr 1; ext n; simp [seqPartialSum_apply, delayedPartialSum_apply]
    have hseq_R : seqOvershoot (fun i ↦ Y i ω) w b = R ω := by
      rw [seqOvershoot_apply, seqPartialSum_apply, hseq_τ]
      dsimp [R]; rw [delayedPartialSum_apply]
    have hov := overshoot_sq_le_sum_sq_of_ne_top (fun i ↦ Y i ω) w hb (hseq_τ ▸ hfin)
    rwa [hseq_R, hseq_τ] at hov
  have hR_sq_int : Integrable (fun ω ↦ R ω ^ 2) P := by
    refine hpref_props.1.mono' (hR_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hR_sq_le] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hω
  have hR_int : Integrable R P :=
    ((integrable_const (1 : ℝ)).add hR_sq_int).mono' hR_meas.aestronglyMeasurable
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_le_one_add_sq (R ω))
  refine ⟨hR_int, ?_⟩
  have hER_sq : (∫ ω, R ω ∂P) ^ 2 ≤ (2 * v / m₀) * (b + c₀ + (w : ℝ) * μ) := by
    calc (∫ ω, R ω ∂P) ^ 2
        ≤ ∫ ω, R ω ^ 2 ∂P := sq_integral_le_integral_sq hR_int hR_sq_int
      _ ≤ ∫ ω, (∑ n ∈ Finset.Icc (w + 1) (τ ω).untopA, Y n ω ^ 2) ∂P :=
          integral_mono_ae hR_sq_int hpref_props.1 hR_sq_le
      _ ≤ v * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := hpref_sum_le
      _ ≤ v * ((2 / m₀) * (b + c₀ + (w : ℝ) * μ)) := mul_le_mul_of_nonneg_left hτ_le hv.le
      _ = (2 * v / m₀) * (b + c₀ + (w : ℝ) * μ) := by ring
  have hsqrt_le : ∫ ω, R ω ∂P ≤ Real.sqrt ((2 * v / m₀) * (b + c₀ + (w : ℝ) * μ)) :=
    Real.le_sqrt_of_sq_le hER_sq
  have hadd_sqrt : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := fun x y hx hy ↦ by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.mul_self_sqrt hx, Real.mul_self_sqrt hy,
      mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  have hc₀_nn : 0 ≤ c₀ := by rw [hc₀]; positivity
  have h1 : Real.sqrt ((2 * v * c₀ / m₀) + (2 * v / m₀) * b + (2 * v * μ / m₀) * (w : ℝ)) ≤
      Real.sqrt (2 * v * c₀ / m₀) + Real.sqrt (2 * v / m₀) * Real.sqrt b +
        Real.sqrt (2 * v * μ / m₀) * Real.sqrt w := by
    have ha := hadd_sqrt ((2 * v * c₀ / m₀) + (2 * v / m₀) * b)
      ((2 * v * μ / m₀) * (w : ℝ)) (by positivity) (by positivity)
    have hb_s := hadd_sqrt (2 * v * c₀ / m₀) ((2 * v / m₀) * b) (by positivity) (by positivity)
    rw [Real.sqrt_mul (by positivity) w] at ha
    rw [Real.sqrt_mul (by positivity) b] at hb_s
    linarith
  have hsplit_eq : (2 * v / m₀) * (b + c₀ + (w : ℝ) * μ) =
      (2 * v * c₀ / m₀) + (2 * v / m₀) * b + (2 * v * μ / m₀) * (w : ℝ) := by ring
  have hb_nn : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hw_nn : 0 ≤ Real.sqrt w := Real.sqrt_nonneg w
  have hC_sum : Real.sqrt (2 * v * c₀ / m₀) + Real.sqrt (2 * v / m₀) * Real.sqrt b +
      Real.sqrt (2 * v * μ / m₀) * Real.sqrt w ≤ C * (1 + Real.sqrt b + Real.sqrt w) := by
    nlinarith
  rw [hsplit_eq] at hsqrt_le
  linarith [hsqrt_le, h1, hC_sum]

private lemma extWindow_sampling_lower {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ₀} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (Y n))
    (hY_int : ∀ n, 1 ≤ n → Integrable (Y n) P)
    (w : ℕ) (hw : 1 ≤ w) (𝒩 : Set ℕ) {b : ℝ} {q : ℕ} {q_off μ_low μ_high K : ℝ}
    (hμ_low : 0 < μ_low) (hμ_high : 0 < μ_high) (hK : 0 ≤ K)
    (hY_abs_bdd : ∀ n, w < n → P[fun ω ↦ |Y n ω| | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ K)
    (h_low_out : ∀ n, w < n → n ∉ 𝒩 → (fun _ : Ω ↦ μ_high) ≤ᵐ[P] P[Y n | 𝒢 (n - w - 1)])
    (h_low_in : ∀ n, w < n → n ∈ 𝒩 → (fun _ : Ω ↦ μ_low) ≤ᵐ[P] P[Y n | 𝒢 (n - w - 1)])
    (h_samp : ∀ n : ℕ, 1 ≤ n →
      ((Set.Icc (w + 1) (w + n) ∩ 𝒩).ncard : ℝ) ≤ (n : ℝ) / w * q + q_off)
    (hτ_ne_top : ∫⁻ ω, ENat.toENNReal (delayedHittingTime Y w b ω) ∂P ≠ ⊤) :
    μ_high * ((1 - (q : ℝ) / w) *
        (∫⁻ ω, ENat.toENNReal (delayedHittingTime Y w b ω) ∂P).toReal - q_off) ≤
      ∫ ω, (∑ n ∈ Finset.Icc (w + 1) ((delayedHittingTime Y w b ω).untopA + w), Y n ω) ∂P := by
  classical
  let τ : Ω → WithTop ℕ := delayedHittingTime Y w b
  have hτ_stop : IsStoppingTime 𝒢 τ := isStoppingTime_delayedHittingTime hY_meas w b
  have hτ_fin := hτ_stop.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_ne_top
  have hτ_gt : ∀ ω, (w : WithTop ℕ) < τ ω := fun ω ↦ lt_delayedHittingTime Y w b ω
  have hext_props := extWindow_sum_props hτ_stop hτ_ne_top w
    (fun n hn ↦ hY_meas n (by omega)) (fun n hn ↦ hY_int n (by omega)) hK hY_abs_bdd
  let W : ℕ → Ω → ℝ := fun n _ ↦ if n ∉ 𝒩 then μ_high else 0
  have hW_props := extWindow_sum_props hτ_stop hτ_ne_top w (Z := W)
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ integrable_const _) hμ_high.le (fun n _ ↦ by
      by_cases hmem : n ∈ 𝒩
      · have hW0 : (fun ω ↦ |W n ω|) = fun _ ↦ 0 := by ext; simp [W, hmem]
        rw [hW0, condExp_const (𝒢.le (n - 1))]; exact ae_of_all P fun _ ↦ hμ_high.le
      · have hWμ : (fun ω ↦ |W n ω|) = fun _ ↦ μ_high := by
          ext; simp [W, hmem, abs_of_pos hμ_high]
        rw [hWμ, condExp_const (𝒢.le (n - 1))])
  have hW_le_ext : ∫ ω, (∑ n ∈ Finset.Icc (w + 1) ((τ ω).untopA + w), W n ω) ∂P ≤
      ∫ ω, (∑ n ∈ Finset.Icc (w + 1) ((τ ω).untopA + w), Y n ω) ∂P := by
    have hext_empty : ∀ n, n ≤ w → extWindowEvent τ w n = ∅ := fun n hn ↦ by
      dsimp [extWindowEvent]; split_ifs with h <;> [omega; rfl]
    have hlow : ∀ n, w < n → (fun _ : Ω ↦ if n ∉ 𝒩 then μ_high else 0) ≤ᵐ[P]
        P[Y n | 𝒢 (n - w - 1)] := fun n hn ↦ by
      by_cases hmem : n ∈ 𝒩
      · have h0 : (fun _ : Ω ↦ if n ∉ 𝒩 then μ_high else 0) = fun _ ↦ 0 := by ext; simp [hmem]
        rw [h0]
        exact EventuallyLE.trans (ae_of_all P fun _ ↦ hμ_low.le) (h_low_in n hn hmem)
      · have hμh : (fun _ : Ω ↦ if n ∉ 𝒩 then μ_high else 0) = fun _ ↦ μ_high := by
          ext; simp [hmem]
        rw [hμh]; exact h_low_out n hn hmem
    have hW_sum_eq : ∑' n : ℕ, ∫ ω in extWindowEvent τ w n, W n ω ∂P =
        ∑' n : ℕ, (if n ∉ 𝒩 then μ_high else 0) * P.real (extWindowEvent τ w n) := by
      refine tsum_congr fun n ↦ ?_
      dsimp [W]; rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hB_sum : Summable fun n ↦
        (if n ∉ 𝒩 then μ_high else 0) * P.real (extWindowEvent τ w n) :=
      Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (by by_cases hmem : n ∈ 𝒩 <;> simp [hmem, hμ_high.le])
          measureReal_nonneg)
        (fun n ↦ mul_le_mul_of_nonneg_right
          (by by_cases hmem : n ∈ 𝒩 <;> simp [hmem, hμ_high.le]) measureReal_nonneg)
        (hext_props.2.1.mul_left μ_high)
    rw [hW_props.2.2.2, hext_props.2.2.2, hW_sum_eq]
    exact stopped_window_setIntegral_ge hext_empty
      (fun n _ ↦ measurableSet_extWindowEvent hτ_stop w n)
      (fun n hn ↦ hY_int n (by omega)) hlow hB_sum hext_props.2.2.1
  have hpt : (fun ω ↦ μ_high * ((1 - (q : ℝ) / w) * ((τ ω).untopA : ℝ) - q_off)) ≤ᵐ[P]
      fun ω ↦ ∑ n ∈ Finset.Icc (w + 1) ((τ ω).untopA + w), W n ω := by
    filter_upwards [hτ_fin] with ω hfin
    have hgt_nat : w < (τ ω).untopA := by
      cases hτ_eq : τ ω with
      | top => exact absurd hτ_eq hfin
      | coe t => exact WithTop.coe_lt_coe.mp (hτ_eq ▸ hτ_gt ω)
    set t : ℕ := (τ ω).untopA
    have ht_pos : 1 ≤ t := by omega
    have hsum_split : ∑ n ∈ Finset.Icc (w + 1) (t + w), W n ω =
        μ_high * ((t : ℝ) - ((Set.Icc (w + 1) (w + t) ∩ 𝒩).ncard : ℝ)) := by
      have hW_mul : ∀ n, W n ω = (if n ∉ 𝒩 then (1 : ℝ) else 0) * μ_high := fun n ↦ by
        dsimp [W]; split_ifs <;> ring
      simp_rw [hW_mul, ← Finset.sum_mul]
      have heq_sum : ∑ n ∈ Finset.Icc (w + 1) (t + w), (if n ∉ 𝒩 then (1 : ℝ) else 0) =
          (t : ℝ) - ((Set.Icc (w + 1) (w + t) ∩ 𝒩).ncard : ℝ) := by
        have hcompl : (Finset.Icc (w + 1) (t + w)).filter (fun n ↦ n ∈ 𝒩) =
            (Finset.Icc (w + 1) (w + t)).filter (fun n ↦ n ∈ 𝒩) := by
          ext n; simp [add_comm t w]
        have hsum_all : ∑ _ ∈ Finset.Icc (w + 1) (t + w), (1 : ℝ) = (t : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc]
          have : t + w + 1 - (w + 1) = t := by omega
          rw [this, nsmul_eq_mul, mul_one]
        have hsum_in : ∑ n ∈ Finset.Icc (w + 1) (t + w), (if n ∈ 𝒩 then (1 : ℝ) else 0) =
            ((Set.Icc (w + 1) (w + t) ∩ 𝒩).ncard : ℝ) := by
          rw [← Finset.sum_filter, hcompl, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          have hset_eq : (Set.Icc (w + 1) (w + t) ∩ 𝒩) =
              ↑((Finset.Icc (w + 1) (w + t)).filter (fun n ↦ n ∈ 𝒩)) := by ext n; simp
          rw [hset_eq, Set.ncard_coe_finset]
        have hsplit : (∑ n ∈ Finset.Icc (w + 1) (t + w), (if n ∉ 𝒩 then (1 : ℝ) else 0)) +
            (∑ n ∈ Finset.Icc (w + 1) (t + w), (if n ∈ 𝒩 then (1 : ℝ) else 0)) =
            ∑ _ ∈ Finset.Icc (w + 1) (t + w), (1 : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases hn : n ∈ 𝒩 <;> simp [hn]
        linarith
      rw [heq_sum, mul_comm]
    have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
    have hineq : (1 - (q : ℝ) / w) * (t : ℝ) - q_off ≤
        (t : ℝ) - ((Set.Icc (w + 1) (w + t) ∩ 𝒩).ncard : ℝ) := by
      have hring : (1 - (q : ℝ) / w) * (t : ℝ) - q_off =
          (t : ℝ) - ((t : ℝ) / w * q + q_off) := by ring
      rw [hring]
      exact sub_le_sub_left (h_samp t ht_pos) (t : ℝ)
    rw [hsum_split]
    exact mul_le_mul_of_nonneg_left hineq hμ_high.le
  obtain ⟨hτ_untop_int, hτ_untop_eq⟩ := integrable_untopA_of_lintegral_ne_top hτ_stop hτ_ne_top
  have hLHS_int : Integrable
      (fun ω ↦ μ_high * ((1 - (q : ℝ) / w) * ((τ ω).untopA : ℝ) - q_off)) P :=
    ((hτ_untop_int.const_mul (1 - (q : ℝ) / w)).sub (integrable_const q_off)).const_mul μ_high
  have hLHS_eq : ∫ ω, μ_high * ((1 - (q : ℝ) / w) * ((τ ω).untopA : ℝ) - q_off) ∂P =
      μ_high * ((1 - (q : ℝ) / w) * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal - q_off) := by
    rw [integral_const_mul, integral_sub (hτ_untop_int.const_mul _) (integrable_const q_off),
      integral_const_mul, hτ_untop_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact (hLHS_eq ▸ integral_mono_ae hLHS_int hW_props.1 hpt).trans hW_le_ext

/-- **Proposition `th:appen`, part (ii) with additive sampling slack `q_off`**
(`paper.tex:1023-1026, 1139-1239`): without requiring `𝒢 0 = ⊥`, there exists `C > 0` depending
solely on `(m₀, μ, v)` (with `0 < m₀ ≤ min μ_low μ_high`) such that under the generalized
sampling bound `|Icc (w + 1) (w + n) ∩ 𝒩| ≤ (n / w) * q + q_off`,
`E[τ_b] ≤ (b + w * μ + μ_high * q_off + C * (1 + √b + √w)) / (μ_high * (1 - q / w))`. -/
theorem th_appen_ii_slack
    {m₀ μ v : ℝ} (hm₀ : 0 < m₀) (hμ : 0 < μ) (hv : 0 < v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} {mΩ₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {𝒢 : Filtration ℕ mΩ₀} {Y : ℕ → Ω → ℝ},
        (∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (Y n)) →
        (∀ n, 1 ≤ n → MemLp (Y n) 2 P) →
        ∀ (w : ℕ), 1 ≤ w → ∀ (𝒩 : Set ℕ) {b : ℝ} {q : ℕ} {q_off μ_low μ_high : ℝ},
        0 < b → q < w → 0 ≤ q_off → m₀ ≤ μ_low → m₀ ≤ μ_high →
        (∀ n, w < n → n ∉ 𝒩 → (fun _ : Ω ↦ μ_high) ≤ᵐ[P] P[Y n | 𝒢 (n - w - 1)]) →
        (∀ n, w < n → n ∈ 𝒩 → (fun _ : Ω ↦ μ_low) ≤ᵐ[P] P[Y n | 𝒢 (n - w - 1)]) →
        (∀ n, w < n → P[Y n | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ μ) →
        (∀ n, w < n → P[fun ω ↦ Y n ω ^ 2 | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ v) →
        (∀ n : ℕ, 1 ≤ n →
          ((Set.Icc (w + 1) (w + n) ∩ 𝒩).ncard : ℝ) ≤ (n : ℝ) / w * q + q_off) →
        (∫⁻ ω, ENat.toENNReal (delayedHittingTime Y w b ω) ∂P).toReal ≤
          (b + (w : ℝ) * μ + μ_high * q_off + C * (1 + Real.sqrt b + Real.sqrt w)) /
            (μ_high * (1 - (q : ℝ) / w)) := by
  let c₀ : ℝ := max 1 (2 * v / m₀)
  let C : ℝ := max 1 (max (Real.sqrt (2 * v * c₀ / m₀))
    (max (Real.sqrt (2 * v / m₀)) (Real.sqrt (2 * v * μ / m₀))))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro Ω mΩ₀ P _ 𝒢 Y hY_meas hY_L2 w hw 𝒩 b q q_off μ_low μ_high
    hb hq_lt _ hμ_low hμ_high h_low_out h_low_in h_up h_var h_samp
  have hμ_low_pos : 0 < μ_low := lt_of_lt_of_le hm₀ hμ_low
  have hμ_high_pos : 0 < μ_high := lt_of_lt_of_le hm₀ hμ_high
  have hm_ge : m₀ ≤ min μ_low μ_high := le_min hμ_low hμ_high
  let τ : Ω → WithTop ℕ := delayedHittingTime Y w b
  have hτ_stop : IsStoppingTime 𝒢 τ := isStoppingTime_delayedHittingTime hY_meas w b
  obtain ⟨hτ_ne_top, _⟩ := th_appen_i hY_meas hY_L2 w 𝒩 hb hμ_low_pos hμ_high_pos hμ hv
    h_low_out h_low_in h_up h_var
  have hτ_toReal_le : (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal ≤
      (2 / m₀) * (b + c₀ + (w : ℝ) * μ) := by
    have hi := th_appen_i_toReal hY_meas hY_L2 w 𝒩 hb hμ_low_pos hμ_high_pos hμ hv
      h_low_out h_low_in h_up h_var
    have hc_le : max 1 (2 * v / min μ_low μ_high) ≤ c₀ :=
      max_le (le_max_left _ _)
        ((div_le_div_of_nonneg_left (mul_nonneg zero_le_two hv.le) hm₀ hm_ge).trans
          (le_max_right _ _))
    have hnum_nn : 0 ≤ b + max 1 (2 * v / min μ_low μ_high) + (w : ℝ) * μ := by positivity
    have hden_le : m₀ / 2 ≤ min μ_low μ_high / 2 :=
      div_le_div_of_nonneg_right hm_ge zero_le_two
    have hnum_le : b + max 1 (2 * v / min μ_low μ_high) + (w : ℝ) * μ ≤
        b + c₀ + (w : ℝ) * μ := by gcongr
    calc (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal
        ≤ (b + max 1 (2 * v / min μ_low μ_high) + (w : ℝ) * μ) / (min μ_low μ_high / 2) := hi
      _ ≤ (b + max 1 (2 * v / min μ_low μ_high) + (w : ℝ) * μ) / (m₀ / 2) :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) hden_le
      _ ≤ (b + c₀ + (w : ℝ) * μ) / (m₀ / 2) := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (2 / m₀) * (b + c₀ + (w : ℝ) * μ) := by ring
  have hY_int : ∀ n, 1 ≤ n → Integrable (Y n) P := fun n hn ↦
    (hY_L2 n hn).integrable one_le_two
  have hY_abs_bdd : ∀ n, w < n → P[fun ω ↦ |Y n ω| | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ 1 + v :=
    fun n hn ↦ condExp_abs_le_of_le_add_sq (hY_int n (by omega)) (hY_L2 n (by omega)).integrable_sq
      (fun ω ↦ abs_le_one_add_sq (Y n ω)) (h_var n hn)
  obtain ⟨hR_int, hER_le⟩ := overshoot_expectation_le hY_meas hY_L2 w hb hm₀ hμ hv h_var
    hτ_ne_top rfl
    ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    hτ_toReal_le
  have hτ_gt : ∀ ω, (w : WithTop ℕ) < τ ω := fun ω ↦ lt_delayedHittingTime Y w b ω
  have htail := tailWindow_integral_le hτ_stop hτ_gt hτ_ne_top hY_meas hY_int
    (by positivity) hY_abs_bdd h_up
  have hext_upper : ∫ ω, (∑ n ∈ Finset.Icc (w + 1) ((τ ω).untopA + w), Y n ω) ∂P ≤
      b + C * (1 + Real.sqrt b + Real.sqrt w) + (w : ℝ) * μ := by
    have hdecomp := extWindow_sum_eq_sum_add_tail hτ_stop hτ_gt hτ_ne_top Y
    have hS_int : Integrable (fun ω ↦ delayedPartialSum Y w (τ ω).untopA ω) P := by
      have heq : (fun ω ↦ delayedPartialSum Y w (τ ω).untopA ω) =
          fun ω ↦ (delayedPartialSum Y w (τ ω).untopA ω - b) + b := by ext ω; ring
      rw [heq]; exact hR_int.add (integrable_const b)
    have hS_eq : ∫ ω, delayedPartialSum Y w (τ ω).untopA ω ∂P =
        b + ∫ ω, (delayedPartialSum Y w (τ ω).untopA ω - b) ∂P := by
      have heq : (fun ω ↦ delayedPartialSum Y w (τ ω).untopA ω) =
          fun ω ↦ b + (delayedPartialSum Y w (τ ω).untopA ω - b) := by ext ω; ring
      rw [heq, integral_add (integrable_const b) hR_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    rw [integral_congr_ae hdecomp, integral_add hS_int htail.1, hS_eq]
    exact add_le_add (add_le_add le_rfl hER_le) htail.2
  have hext_lower := extWindow_sampling_lower hY_meas hY_int w hw 𝒩 hμ_low_pos hμ_high_pos
    (by positivity) hY_abs_bdd h_low_out h_low_in h_samp hτ_ne_top
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have h1mq_pos : 0 < 1 - (q : ℝ) / w :=
    sub_pos.mpr ((div_lt_one hw_pos).mpr (Nat.cast_lt.mpr hq_lt))
  have hden_pos : 0 < μ_high * (1 - (q : ℝ) / w) := mul_pos hμ_high_pos h1mq_pos
  have hmul_le : μ_high * (1 - (q : ℝ) / w) * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal ≤
      b + (w : ℝ) * μ + μ_high * q_off + C * (1 + Real.sqrt b + Real.sqrt w) := by
    have h1 := hext_lower.trans hext_upper
    rw [mul_sub, ← mul_assoc, sub_le_iff_le_add'] at h1
    exact h1.trans_eq (by ring)
  exact (le_div_iff₀ hden_pos).mpr (by rw [mul_comm]; exact hmul_le)

/-- **Proposition `th:appen`, part (ii)** (`paper.tex:1023-1026`): uniform non-asymptotic upper
bound under exact `(sampling2)` (`|Icc (w + 1) (w + n) ∩ 𝒩| ≤ (n / w) * q`), with `C > 0`
depending solely on `(m₀, μ, v)`. -/
theorem th_appen_ii
    {m₀ μ v : ℝ} (hm₀ : 0 < m₀) (hμ : 0 < μ) (hv : 0 < v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} {mΩ₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {𝒢 : Filtration ℕ mΩ₀} {Y : ℕ → Ω → ℝ},
        (∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (Y n)) →
        (∀ n, 1 ≤ n → MemLp (Y n) 2 P) →
        ∀ (w : ℕ), 1 ≤ w → ∀ (𝒩 : Set ℕ) {b : ℝ} {q : ℕ} {μ_low μ_high : ℝ},
        0 < b → q < w → m₀ ≤ μ_low → m₀ ≤ μ_high →
        (∀ n, w < n → n ∉ 𝒩 → (fun _ : Ω ↦ μ_high) ≤ᵐ[P] P[Y n | 𝒢 (n - w - 1)]) →
        (∀ n, w < n → n ∈ 𝒩 → (fun _ : Ω ↦ μ_low) ≤ᵐ[P] P[Y n | 𝒢 (n - w - 1)]) →
        (∀ n, w < n → P[Y n | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ μ) →
        (∀ n, w < n → P[fun ω ↦ Y n ω ^ 2 | 𝒢 (n - 1)] ≤ᵐ[P] fun _ ↦ v) →
        (∀ n : ℕ, 1 ≤ n →
          ((Set.Icc (w + 1) (w + n) ∩ 𝒩).ncard : ℝ) ≤ (n : ℝ) / w * q) →
        (∫⁻ ω, ENat.toENNReal (delayedHittingTime Y w b ω) ∂P).toReal ≤
          (b + (w : ℝ) * μ + C * (1 + Real.sqrt b + Real.sqrt w)) /
            (μ_high * (1 - (q : ℝ) / w)) := by
  obtain ⟨C, hC_pos, hC⟩ := th_appen_ii_slack hm₀ hμ hv
  refine ⟨C, hC_pos, fun hY_meas hY_L2 w hw 𝒩 b q μ_low μ_high hb hq_lt hμ_low hμ_high
      h_low_out h_low_in h_up h_var h_samp ↦ ?_⟩
  have h := hC hY_meas hY_L2 w hw 𝒩 hb hq_lt le_rfl hμ_low hμ_high h_low_out h_low_in h_up h_var
    (q_off := 0) (fun n hn ↦ by simpa using h_samp n hn)
  simpa using h

/-- Deterministic asymptotic limit lemma for the right-hand side of `th_appen_ii_slack`:
as `b → ∞`, `q / w → 0`, `w / b → 0`, `q_off / b → 0`, and `μ_high → μ > 0`, the bound
is eventually at most `(1 + ε) * (b / μ)`. -/
theorem appen_bound_eventually_le
    {ι : Type*} {l : Filter ι} {C μ : ℝ} (hμ : 0 < μ)
    {b q_off μ_high : ι → ℝ} {w q : ι → ℕ}
    (hb_top : Tendsto b l atTop)
    (hq_o_w : Tendsto (fun i ↦ (q i : ℝ) / (w i : ℝ)) l (𝓝 0))
    (hw_o_b : Tendsto (fun i ↦ (w i : ℝ) / b i) l (𝓝 0))
    (hq_off_o_b : Tendsto (fun i ↦ q_off i / b i) l (𝓝 0))
    (hμ_lim : Tendsto μ_high l (𝓝 μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l,
      (b i + (w i : ℝ) * μ + μ_high i * q_off i +
          C * (1 + Real.sqrt (b i) + Real.sqrt (w i))) /
        (μ_high i * (1 - (q i : ℝ) / (w i : ℝ))) ≤ (1 + ε) * (b i / μ) := by
  have hb_pos : ∀ᶠ i in l, 0 < b i := hb_top.eventually (eventually_gt_atTop 0)
  have hsqrt_b_top : Tendsto (fun i ↦ Real.sqrt (b i)) l atTop := by
    rw [tendsto_atTop]
    intro M
    filter_upwards [hb_top.eventually (eventually_ge_atTop (max M 0 ^ 2))] with i hi
    exact (le_max_left M 0).trans (Real.le_sqrt_of_sq_le hi)
  have hinv_b : Tendsto (fun i ↦ 1 / b i) l (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hb_top
  have hinv_sqrt_b : Tendsto (fun i ↦ 1 / Real.sqrt (b i)) l (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt_b_top
  have hsqrt_b_div : Tendsto (fun i ↦ Real.sqrt (b i) / b i) l (𝓝 0) := by
    refine hinv_sqrt_b.congr' ?_
    filter_upwards [hb_pos] with i hbi
    have hs_pos : 0 < Real.sqrt (b i) := Real.sqrt_pos.mpr hbi
    calc 1 / Real.sqrt (b i)
        = Real.sqrt (b i) / (Real.sqrt (b i) * Real.sqrt (b i)) := by field_simp [hs_pos.ne']
      _ = Real.sqrt (b i) / b i := by rw [Real.mul_self_sqrt hbi.le]
  have hsqrt_w_div : Tendsto (fun i ↦ Real.sqrt (w i) / b i) l (𝓝 0) := by
    have hprod : Tendsto (fun i ↦ Real.sqrt ((w i : ℝ) / b i) * (1 / Real.sqrt (b i))) l
        (𝓝 (Real.sqrt 0 * 0)) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp hw_o_b).mul hinv_sqrt_b
    rw [Real.sqrt_zero, zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hb_pos] with i hbi
    have hs_pos : 0 < Real.sqrt (b i) := Real.sqrt_pos.mpr hbi
    rw [Real.sqrt_div (Nat.cast_nonneg _), one_div]
    calc Real.sqrt (w i) / Real.sqrt (b i) * (Real.sqrt (b i))⁻¹
        = Real.sqrt (w i) / (Real.sqrt (b i) * Real.sqrt (b i)) := by field_simp [hs_pos.ne']
      _ = Real.sqrt (w i) / b i := by rw [Real.mul_self_sqrt hbi.le]
  have hnum_lim : Tendsto
      (fun i ↦ μ * (1 + ((w i : ℝ) / b i) * μ + μ_high i * (q_off i / b i) +
        C * (1 / b i + Real.sqrt (b i) / b i + Real.sqrt (w i) / b i))) l
      (𝓝 (μ * (1 + 0 * μ + μ * 0 + C * (0 + 0 + 0)))) :=
    tendsto_const_nhds.mul ((((tendsto_const_nhds.add (hw_o_b.mul tendsto_const_nhds)).add
      (hμ_lim.mul hq_off_o_b)).add (tendsto_const_nhds.mul
      ((hinv_b.add hsqrt_b_div).add hsqrt_w_div))))
  have hnum_lim' : Tendsto
      (fun i ↦ μ * (1 + ((w i : ℝ) / b i) * μ + μ_high i * (q_off i / b i) +
        C * (1 / b i + Real.sqrt (b i) / b i + Real.sqrt (w i) / b i))) l (𝓝 μ) := by
    simpa using hnum_lim
  have hden_lim : Tendsto (fun i ↦ μ_high i * (1 - (q i : ℝ) / (w i : ℝ))) l (𝓝 (μ * (1 - 0))) :=
    hμ_lim.mul (tendsto_const_nhds.sub hq_o_w)
  have hden_lim' : Tendsto (fun i ↦ μ_high i * (1 - (q i : ℝ) / (w i : ℝ))) l (𝓝 μ) := by
    simpa using hden_lim
  have hratio_lim : Tendsto
      (fun i ↦ μ * (1 + ((w i : ℝ) / b i) * μ + μ_high i * (q_off i / b i) +
          C * (1 / b i + Real.sqrt (b i) / b i + Real.sqrt (w i) / b i)) /
        (μ_high i * (1 - (q i : ℝ) / (w i : ℝ)))) l (𝓝 1) := by
    have h : Tendsto
        (fun i ↦ μ * (1 + ((w i : ℝ) / b i) * μ + μ_high i * (q_off i / b i) +
            C * (1 / b i + Real.sqrt (b i) / b i + Real.sqrt (w i) / b i)) /
          (μ_high i * (1 - (q i : ℝ) / (w i : ℝ)))) l (𝓝 (μ / μ)) :=
      hnum_lim'.div hden_lim' hμ.ne'
    simpa only [div_self hμ.ne'] using h
  have hratio_lt := hratio_lim.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))
  have hμ_high_pos := hμ_lim.eventually (lt_mem_nhds hμ)
  have h1mq_pos : ∀ᶠ i in l, 0 < 1 - (q i : ℝ) / (w i : ℝ) := by
    filter_upwards [hq_o_w.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hi
    exact sub_pos.mpr hi
  filter_upwards [hb_pos, hratio_lt, hμ_high_pos, h1mq_pos] with i hbi hrat hμi h1mq
  have hden_pos : 0 < μ_high i * (1 - (q i : ℝ) / (w i : ℝ)) := mul_pos hμi h1mq
  have hrew : (b i + (w i : ℝ) * μ + μ_high i * q_off i +
        C * (1 + Real.sqrt (b i) + Real.sqrt (w i))) /
      (μ_high i * (1 - (q i : ℝ) / (w i : ℝ))) =
      (μ * (1 + ((w i : ℝ) / b i) * μ + μ_high i * (q_off i / b i) +
          C * (1 / b i + Real.sqrt (b i) / b i + Real.sqrt (w i) / b i)) /
        (μ_high i * (1 - (q i : ℝ) / (w i : ℝ)))) * (b i / μ) := by
    field_simp [hbi.ne', hμ.ne', hden_pos.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hrat.le (div_nonneg hbi.le hμ.le)

/-- **Proposition `th:appen`, part (iii) with additive sampling slack `q_off`**
(`paper.tex:1027-1033`): along any filter `l` where `b → ∞`, `q / w → 0`, `w / b → 0`,
`q_off / b → 0`, `μ_low ≥ m₀ > 0`, and `μ_high → μ`, eventually
`E[τ_b] ≤ (1 + ε) * (b / μ)`. -/
theorem th_appen_iii_slack
    {ι : Type*} (l : Filter ι)
    {Ω : ι → Type*} {mΩ₀ : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {𝒢 : ∀ i, Filtration ℕ (mΩ₀ i)} {Y : ∀ i, ℕ → Ω i → ℝ}
    {w q : ι → ℕ} {𝒩 : ι → Set ℕ} {b q_off μ_low μ_high : ι → ℝ}
    {m₀ μ v : ℝ} (hm₀ : 0 < m₀) (hμ : 0 < μ) (hv : 0 < v)
    (hY_meas : ∀ᶠ i in l, ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 i n] (Y i n))
    (hY_L2 : ∀ᶠ i in l, ∀ n, 1 ≤ n → MemLp (Y i n) 2 (P i))
    (hw : ∀ᶠ i in l, 1 ≤ w i)
    (hq_off : ∀ᶠ i in l, 0 ≤ q_off i)
    (hμ_low : ∀ᶠ i in l, m₀ ≤ μ_low i)
    (h_low_out : ∀ᶠ i in l, ∀ n, w i < n → n ∉ 𝒩 i →
      (fun _ : Ω i ↦ μ_high i) ≤ᵐ[P i] (P i)[Y i n | 𝒢 i (n - w i - 1)])
    (h_low_in : ∀ᶠ i in l, ∀ n, w i < n → n ∈ 𝒩 i →
      (fun _ : Ω i ↦ μ_low i) ≤ᵐ[P i] (P i)[Y i n | 𝒢 i (n - w i - 1)])
    (h_up : ∀ᶠ i in l, ∀ n, w i < n → (P i)[Y i n | 𝒢 i (n - 1)] ≤ᵐ[P i] fun _ ↦ μ)
    (h_var : ∀ᶠ i in l, ∀ n, w i < n →
      (P i)[fun ω ↦ Y i n ω ^ 2 | 𝒢 i (n - 1)] ≤ᵐ[P i] fun _ ↦ v)
    (h_samp : ∀ᶠ i in l, ∀ n : ℕ, 1 ≤ n →
      ((Set.Icc (w i + 1) (w i + n) ∩ 𝒩 i).ncard : ℝ) ≤
        (n : ℝ) / w i * q i + q_off i)
    (hb_top : Tendsto b l atTop)
    (hq_o_w : Tendsto (fun i ↦ (q i : ℝ) / (w i : ℝ)) l (𝓝 0))
    (hw_o_b : Tendsto (fun i ↦ (w i : ℝ) / b i) l (𝓝 0))
    (hq_off_o_b : Tendsto (fun i ↦ q_off i / b i) l (𝓝 0))
    (hμ_lim : Tendsto μ_high l (𝓝 μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l,
      (∫⁻ ω, ENat.toENNReal (delayedHittingTime (Y i) (w i) (b i) ω) ∂(P i)).toReal ≤
        (1 + ε) * (b i / μ) := by
  let m₁ : ℝ := min m₀ (μ / 2)
  have hm₁ : 0 < m₁ := lt_min hm₀ (by positivity)
  obtain ⟨C, _, hC⟩ := th_appen_ii_slack hm₁ hμ hv
  have hb_pos : ∀ᶠ i in l, 0 < b i := hb_top.eventually (eventually_gt_atTop 0)
  have hμ_high_ge : ∀ᶠ i in l, m₁ ≤ μ_high i := by
    filter_upwards [hμ_lim.eventually (lt_mem_nhds (by linarith : μ / 2 < μ))] with i hi
    exact (min_le_right m₀ (μ / 2)).trans hi.le
  have hμ_low_ge : ∀ᶠ i in l, m₁ ≤ μ_low i := by
    filter_upwards [hμ_low] with i hi
    exact (min_le_left m₀ (μ / 2)).trans hi
  have hq_lt : ∀ᶠ i in l, q i < w i := by
    filter_upwards [hw, hq_o_w.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with i hwi hdiv
    have hwi_pos : (0 : ℝ) < w i := Nat.cast_pos.mpr hwi
    exact Nat.cast_lt.mp ((div_lt_one hwi_pos).mp hdiv)
  have hbound := appen_bound_eventually_le (C := C) hμ hb_top hq_o_w hw_o_b hq_off_o_b hμ_lim hε
  filter_upwards [hY_meas, hY_L2, hw, hq_off, hμ_low_ge, hμ_high_ge, hq_lt, hb_pos,
    h_low_out, h_low_in, h_up, h_var, h_samp, hbound]
    with i hYm hYL2 hwi hqi_off hμli hμhi hqli hbi hlo hli hup hvar hsamp hbd
  have hnonas := hC hYm hYL2 (w i) hwi (𝒩 i) hbi hqli hqi_off hμli hμhi hlo hli hup hvar hsamp
  exact hnonas.trans hbd

/-- **Proposition `th:appen`, part (iii)** (`paper.tex:1027-1033`): asymptotic upper bound
`E[τ_b] ≤ (1 + ε) * (b / μ)` under exact `(sampling2)`. -/
theorem th_appen_iii
    {ι : Type*} (l : Filter ι)
    {Ω : ι → Type*} {mΩ₀ : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {𝒢 : ∀ i, Filtration ℕ (mΩ₀ i)} {Y : ∀ i, ℕ → Ω i → ℝ}
    {w q : ι → ℕ} {𝒩 : ι → Set ℕ} {b μ_low μ_high : ι → ℝ}
    {m₀ μ v : ℝ} (hm₀ : 0 < m₀) (hμ : 0 < μ) (hv : 0 < v)
    (hY_meas : ∀ᶠ i in l, ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 i n] (Y i n))
    (hY_L2 : ∀ᶠ i in l, ∀ n, 1 ≤ n → MemLp (Y i n) 2 (P i))
    (hw : ∀ᶠ i in l, 1 ≤ w i)
    (hμ_low : ∀ᶠ i in l, m₀ ≤ μ_low i)
    (h_low_out : ∀ᶠ i in l, ∀ n, w i < n → n ∉ 𝒩 i →
      (fun _ : Ω i ↦ μ_high i) ≤ᵐ[P i] (P i)[Y i n | 𝒢 i (n - w i - 1)])
    (h_low_in : ∀ᶠ i in l, ∀ n, w i < n → n ∈ 𝒩 i →
      (fun _ : Ω i ↦ μ_low i) ≤ᵐ[P i] (P i)[Y i n | 𝒢 i (n - w i - 1)])
    (h_up : ∀ᶠ i in l, ∀ n, w i < n → (P i)[Y i n | 𝒢 i (n - 1)] ≤ᵐ[P i] fun _ ↦ μ)
    (h_var : ∀ᶠ i in l, ∀ n, w i < n →
      (P i)[fun ω ↦ Y i n ω ^ 2 | 𝒢 i (n - 1)] ≤ᵐ[P i] fun _ ↦ v)
    (h_samp : ∀ᶠ i in l, ∀ n : ℕ, 1 ≤ n →
      ((Set.Icc (w i + 1) (w i + n) ∩ 𝒩 i).ncard : ℝ) ≤ (n : ℝ) / w i * q i)
    (hb_top : Tendsto b l atTop)
    (hq_o_w : Tendsto (fun i ↦ (q i : ℝ) / (w i : ℝ)) l (𝓝 0))
    (hw_o_b : Tendsto (fun i ↦ (w i : ℝ) / b i) l (𝓝 0))
    (hμ_lim : Tendsto μ_high l (𝓝 μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l,
      (∫⁻ ω, ENat.toENNReal (delayedHittingTime (Y i) (w i) (b i) ω) ∂(P i)).toReal ≤
        (1 + ε) * (b i / μ) := by
  refine th_appen_iii_slack l hm₀ hμ hv hY_meas hY_L2 hw (Eventually.of_forall fun _ ↦ le_rfl)
    hμ_low h_low_out h_low_in h_up h_var ?_ hb_top hq_o_w hw_o_b ?_ hμ_lim hε
  · filter_upwards [h_samp] with i hi n hn
    simpa using hi n hn
  · simpa using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ)) l (𝓝 0))

end AppendixProposition

end Papers.arxiv_2310_17223
