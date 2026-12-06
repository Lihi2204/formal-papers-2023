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

public import PaperLib.Statistics.Sequential.ChangePoint
public import Papers.arxiv_2310_17223.UniversalLowerBound
public import Papers.arxiv_2310_17223.WindowedPolicy

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# WCC CUSUM Statistic, Stopping Time, and MTFA Guarantee (`lem1`)

This module formalizes the Windowed Chernoff-CuSum (WCC) detection statistic `wccStat`
(`eq:CuSum_stat`), stopping time `wccStoppingTime` (`eq:Tba`), conditional expectation helpers
along `mleθ`, and Lemma 1 (`lem1`, `paper.tex:538-590`) showing `(A, T_{log γ, A}) ∈ 𝒞_γ`.
All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2310.17223».wccStat`: WCC CUSUM statistic `W_{n, A}` (`eq:CuSum_stat`).
* `Papers.«arxiv-2310.17223».wccStoppingTime`: WCC stopping time `T_{b, A}` (`eq:Tba`).
* `Papers.«arxiv-2310.17223».lem1`: MTFA lower bound `(A, T_{log γ, A}) ∈ 𝒞_γ`.
-/

open Filter MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u v w

public section

namespace Papers.arxiv_2310_17223

section WCCProcedure

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

private lemma natCast_withTop_eq_some' : ∀ m : ℕ, ((m : ℕ) : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_withTop_eq_some' m]; rfl

private lemma measurable_finset_sum_wrt'' {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable[mΩ] (f i)) :
    Measurable[mΩ] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  let _ : MeasurableSpace Ω := mΩ; exact Finset.measurable_sum s hf

omit [MeasurableSpace 𝓧] in
/-- Partition identity `∑ u, {y | f y = u}.indicator (g u) x = g (f x) x` for finite `β`. -/
theorem sum_indicator_eq {α β : Type*} [Fintype β] (f : α → β) (g : β → α → ℝ) (x : α) :
    (∑ u : β, ({y | f y = u}).indicator (g u) x) = g (f x) x := by
  classical
  rw [Finset.sum_eq_single (f x)]
  · simp [Set.indicator_of_mem]
  · intro u _ hne; exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
  · intro hx; exact absurd (Finset.mem_univ (f x)) hx

/-- For `w < n`, `llrStep M (mleθ M A w n ·) A n` is `obsFiltration 𝓧 n`-measurable. -/
theorem measurable_llrStep_mle [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) {w n : ℕ} (hn : w < n) :
    Measurable[obsFiltration 𝓧 n] (fun ω ↦ llrStep M (mleθ M A w n ω) A n ω) := by
  rw [show (fun ω ↦ llrStep M (mleθ M A w n ω) A n ω) =
      fun ω ↦ ∑ u : Θ, ({ω' | mleθ M A w n ω' = u}).indicator (llrStep M u A n) ω from
    funext fun ω ↦ (sum_indicator_eq (mleθ M A w n) (fun u ↦ llrStep M u A n) ω).symm]
  refine measurable_finset_sum_wrt'' Finset.univ fun u _ ↦ ?_
  let _ : MeasurableSpace (PathSpace 𝓧) := obsFiltration 𝓧 n
  exact (measurable_llrStep_obsFiltration M u A (by omega : 1 ≤ n)).indicator
    ((obsFiltration 𝓧).mono (Nat.sub_le n 1) _ (measurableSet_mleθ_eq_obsFiltration M A hn u))

/-- Integrability of `ω ↦ φ (mleθ M A w n ω) (A.act n ω) (obs n ω)` along `trajMeasure` for
`w < n`. -/
theorem integrable_mle_step [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    (stepLaw : ℕ → 𝔸 → Measure 𝓧) [∀ n a, IsProbabilityMeasure (stepLaw n a)]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) {w n : ℕ} (hn : w < n)
    (φ : Θ → 𝔸 → 𝓧 → ℝ) (hφ_meas : ∀ u a, Measurable (φ u a))
    (hφ_int : ∀ u a, Integrable (φ u a) (stepLaw n a)) :
    Integrable (fun ω ↦ φ (mleθ M A w n ω) (A.act n ω) (obs n ω))
      (Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)) := by
  classical
  have hn_eq : n - 1 + 1 = n := by omega
  rw [show (fun ω ↦ φ (mleθ M A w n ω) (A.act n ω) (obs n ω)) =
      ∑ u : Θ, ({ω' : PathSpace 𝓧 | mleθ M A w n ω' = u}).indicator
        (fun ω' ↦ φ u (A.act n ω') (obs n ω')) from by
    ext ω; rw [Finset.sum_apply]
    exact (sum_indicator_eq (mleθ M A w n) (fun u ω' ↦ φ u (A.act n ω') (obs n ω')) ω).symm]
  refine integrable_finsetSum' _ fun u _ ↦ ?_
  have hfull := integrable_step_trajMeasure stepLaw A (n - 1) (φ u) (hφ_meas u)
    (fun a ↦ by simpa only [hn_eq] using hφ_int u a)
  have hfull' : Integrable (fun ω' ↦ φ u (A.act n ω') (obs n ω'))
      (Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)) := by
    simpa only [hn_eq] using hfull
  exact hfull'.indicator
    ((obsFiltration 𝓧).le (n - 1) _ (measurableSet_mleθ_eq_obsFiltration M A hn u))

/-- Disintegration of `P[φ (mleθ M A w n ·) (A.act n ·) (obs n ·) | m₀]` over `mleθ` fibers. -/
theorem condExp_mle_step_of_condExp [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    (stepLaw : ℕ → 𝔸 → Measure 𝓧) [∀ n a, IsProbabilityMeasure (stepLaw n a)]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) {w n : ℕ} (hn_pos : 1 ≤ n)
    {m₀ : MeasurableSpace (PathSpace 𝓧)} (hm₀ : m₀ ≤ MeasurableSpace.pi)
    (hmle : ∀ u : Θ, MeasurableSet[m₀] {ω' | mleθ M A w n ω' = u})
    (φ : Θ → 𝔸 → 𝓧 → ℝ) (hφ_meas : ∀ u a, Measurable (φ u a))
    (hφ_int : ∀ u a, Integrable (φ u a) (stepLaw n a)) (rhs : Θ → PathSpace 𝓧 → ℝ)
    (hrhs : ∀ u : Θ,
      (Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A))[
        fun ω' ↦ φ u (A.act n ω') (obs n ω') | m₀] =ᵐ[
          Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)] rhs u) :
    let P := Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    P[fun ω ↦ φ (mleθ M A w n ω) (A.act n ω) (obs n ω) | m₀] =ᵐ[P]
      fun ω ↦ ∑ u : Θ, ({ω' | mleθ M A w n ω' = u}).indicator (rhs u) ω := by
  classical
  dsimp only
  let P := Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
    (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
  have hn_eq : n - 1 + 1 = n := by omega
  have hfull_int (u : Θ) : Integrable (fun ω' ↦ φ u (A.act n ω') (obs n ω')) P := by
    simpa only [hn_eq] using integrable_step_trajMeasure stepLaw A (n - 1) (φ u) (hφ_meas u)
      (fun a ↦ by simpa only [hn_eq] using hφ_int u a)
  rw [show (fun ω ↦ φ (mleθ M A w n ω) (A.act n ω) (obs n ω)) =
      ∑ u : Θ, ({ω' : PathSpace 𝓧 | mleθ M A w n ω' = u}).indicator
        (fun ω' ↦ φ u (A.act n ω') (obs n ω')) from by
    ext ω; rw [Finset.sum_apply]
    exact (sum_indicator_eq (mleθ M A w n) (fun u ω' ↦ φ u (A.act n ω') (obs n ω')) ω).symm]
  have hind_ce (u : Θ) : P[({ω' : PathSpace 𝓧 | mleθ M A w n ω' = u}).indicator
        (fun ω' ↦ φ u (A.act n ω') (obs n ω')) | m₀] =ᵐ[P]
      ({ω' : PathSpace 𝓧 | mleθ M A w n ω' = u}).indicator (rhs u) := by
    filter_upwards [condExp_indicator (hfull_int u) (hmle u), hrhs u] with ω h1 h2
    rw [h1]; by_cases hmem : ω ∈ {ω' : PathSpace 𝓧 | mleθ M A w n ω' = u}
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, h2]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  filter_upwards [condExp_finsetSum (s := Finset.univ) (μ := P)
    (fun u _ ↦ (hfull_int u).indicator (hm₀ _ (hmle u))) m₀, ae_all_iff.mpr hind_ce] with ω h1 h2
  rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun u _ ↦ h2 u

/-- Integrability and `obsFiltration 𝓧 (n - 1)`-conditional expectation along `mleθ` when
`1 ≤ w < n`. -/
theorem integrable_and_condExp_mle_step_obsFiltration [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    (stepLaw : ℕ → 𝔸 → Measure 𝓧) [∀ n a, IsProbabilityMeasure (stepLaw n a)]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) {w n : ℕ} (hw : 1 ≤ w) (hn : w < n)
    (φ : Θ → 𝔸 → 𝓧 → ℝ) (hφ_meas : ∀ u a, Measurable (φ u a))
    (hφ_int : ∀ u a, Integrable (φ u a) (stepLaw n a)) :
    let P := Kernel.trajMeasure (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
    Integrable (fun ω ↦ φ (mleθ M A w n ω) (A.act n ω) (obs n ω)) P ∧
      P[fun ω ↦ φ (mleθ M A w n ω) (A.act n ω) (obs n ω) | obsFiltration 𝓧 (n - 1)] =ᵐ[P]
        fun ω ↦ ∑ u : Θ, ({ω' | mleθ M A w n ω' = u}).indicator
          (fun ω' ↦ ∫ y, φ u (A.act n ω') y ∂(stepLaw n (A.act n ω'))) ω := by
  refine ⟨integrable_mle_step stepLaw M A hn φ hφ_meas hφ_int,
    condExp_mle_step_of_condExp stepLaw M A (by omega) ((obsFiltration 𝓧).le (n - 1))
      (measurableSet_mleθ_eq_obsFiltration M A hn) φ hφ_meas hφ_int _ fun u ↦ ?_⟩
  have hn_eq : n - 1 + 1 = n := by omega
  simpa only [hn_eq] using condExp_obsFiltration_step_trajMeasure stepLaw A (by omega : 1 ≤ n - 1)
    (φ u) (hφ_meas u) (fun a ↦ by simpa only [hn_eq] using hφ_int u a)

/-- Windowed Chernoff-CuSum statistic `W_{n, A}` (`eq:CuSum_stat`, `paper.tex:540`). -/
noncomputable def wccStat [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w : ℕ) :
    ℕ → PathSpace 𝓧 → ℝ
  | 0, _ => 0
  | n + 1, ω =>
    if n + 1 ≤ w then 0
    else max (wccStat M A w n ω) 0 + llrStep M (mleθ M A w (n + 1) ω) A (n + 1) ω

/-- Definitional recursion for `wccStat`. -/
theorem wccStat_def [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w n : ℕ) (ω : PathSpace 𝓧) :
    wccStat M A w n ω = match n with
      | 0 => 0
      | k + 1 =>
        if k + 1 ≤ w then 0
        else max (wccStat M A w k ω) 0 + llrStep M (mleθ M A w (k + 1) ω) A (k + 1) ω := by
  cases n with
  | zero => change wccStat M A w 0 ω = 0; rfl
  | succ _ => rfl

/-- For `n ≤ w`, `wccStat M A w n ω = 0`. -/
theorem wccStat_of_le [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) {w n : ℕ} (hn : n ≤ w)
    (ω : PathSpace 𝓧) : wccStat M A w n ω = 0 := by
  rw [wccStat_def M A]
  cases n with
  | zero => rfl
  | succ k => simp [hn]

/-- At the initial time `w`, `wccStat M A w w ω = 0`. -/
@[simp]
theorem wccStat_self [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w : ℕ) (ω : PathSpace 𝓧) :
    wccStat M A w w ω = 0 := wccStat_of_le M A le_rfl ω

/-- One-step recursion for `wccStat` when `w < n + 1`. -/
theorem wccStat_succ_of_gt [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) {w n : ℕ} (hn : w < n + 1)
    (ω : PathSpace 𝓧) :
    wccStat M A w (n + 1) ω =
      max (wccStat M A w n ω) 0 + llrStep M (mleθ M A w (n + 1) ω) A (n + 1) ω := by
  rw [wccStat_def M A]; simp [not_le.mpr hn]

/-- `wccStat M A w` is strongly adapted to `obsFiltration 𝓧`. -/
theorem stronglyAdapted_wccStat [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w : ℕ) :
    StronglyAdapted (obsFiltration 𝓧) (wccStat M A w) := fun n ↦ by
  induction n with
  | zero =>
    let _ : MeasurableSpace (PathSpace 𝓧) := obsFiltration 𝓧 0; exact stronglyMeasurable_const
  | succ k ih =>
    let _ : MeasurableSpace (PathSpace 𝓧) := obsFiltration 𝓧 (k + 1)
    by_cases hk : k + 1 ≤ w
    · rw [show wccStat M A w (k + 1) = fun _ ↦ 0 from funext (wccStat_of_le M A hk)]
      exact stronglyMeasurable_const
    · have hk_gt : w < k + 1 := not_le.mp hk
      rw [show wccStat M A w (k + 1) = fun ω ↦ max (wccStat M A w k ω) 0 +
        llrStep M (mleθ M A w (k + 1) ω) A (k + 1) ω from funext (wccStat_succ_of_gt M A hk_gt)]
      exact ((ih.mono ((obsFiltration 𝓧).mono (Nat.le_succ k))).sup stronglyMeasurable_const).add
        (measurable_llrStep_mle M A hk_gt).stronglyMeasurable

/-- Windowed Chernoff-CuSum stopping time `T_{b, A} := inf {n > w | W_{n, A} ≥ b}` (`eq:Tba`,
`paper.tex:545`). -/
noncomputable def wccStoppingTime [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w : ℕ) (b : ℝ)
    (ω : PathSpace 𝓧) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | w < n ∧ b ≤ wccStat M A w n ω})

/-- Definitional formula for `wccStoppingTime`. -/
theorem wccStoppingTime_def [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w : ℕ) (b : ℝ) (ω : PathSpace 𝓧) :
    wccStoppingTime M A w b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | w < n ∧ b ≤ wccStat M A w n ω}) := by rfl

/-- `wccStoppingTime M A w b` equals `hittingAfter (wccStat M A w) (Set.Ici b) (w + 1)`. -/
theorem wccStoppingTime_eq_hittingAfter [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w : ℕ) (b : ℝ) :
    wccStoppingTime M A w b = hittingAfter (wccStat M A w) (Set.Ici b) (w + 1) := by
  classical
  ext ω; rw [wccStoppingTime_def, hittingAfter_def]; simp only [mem_Ici, Nat.succ_le_iff]
  split_ifs with h
  · refine le_antisymm (natCast_withTop_eq_some' _ ▸
        sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) (Nat.sInf_mem h))) (le_sInf ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact natCast_withTop_eq_some' k ▸ WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
  · have hemp : {n : ℕ | w < n ∧ b ≤ wccStat M A w n ω} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ h ⟨n, hn⟩
    simp [hemp]

/-- `wccStoppingTime M A w b` is an `obsFiltration 𝓧`-stopping time. -/
theorem isStoppingTime_wccStoppingTime [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w : ℕ) (b : ℝ) :
    IsStoppingTime (obsFiltration 𝓧) (wccStoppingTime M A w b) :=
  wccStoppingTime_eq_hittingAfter M A w b ▸
    (stronglyAdapted_wccStat M A w).adapted.isStoppingTime_hittingAfter measurableSet_Ici

/-- `w + 1 ≤ wccStoppingTime M A w b ω` everywhere. -/
theorem succ_le_wccStoppingTime [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w : ℕ) (b : ℝ) (ω : PathSpace 𝓧) :
    ((w + 1 : ℕ) : WithTop ℕ) ≤ wccStoppingTime M A w b ω := by
  rw [wccStoppingTime_eq_hittingAfter M A w b, natCast_withTop_eq_some']; exact le_hittingAfter ω

/-- `wccStoppingTime M A w b ω ≤ n` iff `wccStat` reaches `b` at some `k` with `w < k ≤ n`. -/
theorem wccStoppingTime_le_iff [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    {M : DensityModel lam 𝔸 Θ} {A : ControlPolicy 𝓧 𝔸} {w : ℕ} {b : ℝ} {n : ℕ}
    {ω : PathSpace 𝓧} :
    wccStoppingTime M A w b ω ≤ (n : WithTop ℕ) ↔
      ∃ k, w < k ∧ k ≤ n ∧ b ≤ wccStat M A w k ω := by
  rw [wccStoppingTime_eq_hittingAfter, natCast_withTop_eq_some', hittingAfter_le_iff]
  simp only [mem_Icc, mem_Ici, Nat.succ_le_iff]
  exact ⟨fun ⟨k, h1, h2⟩ ↦ ⟨k, h1.1, h1.2, h2⟩, fun ⟨k, h1, h2, h3⟩ ↦ ⟨k, ⟨h1, h2⟩, h3⟩⟩

/-- `wccStoppingTime M A w b ω < n` iff `wccStat` reaches `b` at some `k` with `w < k < n`. -/
theorem wccStoppingTime_lt_iff [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    {M : DensityModel lam 𝔸 Θ} {A : ControlPolicy 𝓧 𝔸} {w : ℕ} {b : ℝ} {n : ℕ}
    {ω : PathSpace 𝓧} :
    wccStoppingTime M A w b ω < (n : WithTop ℕ) ↔
      ∃ k, w < k ∧ k < n ∧ b ≤ wccStat M A w k ω := by
  rw [wccStoppingTime_eq_hittingAfter, natCast_withTop_eq_some', hittingAfter_lt_iff]
  simp only [mem_Ico, mem_Ici, Nat.succ_le_iff]
  exact ⟨fun ⟨k, h1, h2⟩ ↦ ⟨k, h1.1, h1.2, h2⟩, fun ⟨k, h1, h2, h3⟩ ↦ ⟨k, ⟨h1, h2⟩, h3⟩⟩

/-- `wccStoppingTime M A w b ω = ⊤` iff `wccStat M A w n ω < b` for all `n > w`. -/
theorem wccStoppingTime_eq_top_iff [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    {M : DensityModel lam 𝔸 Θ} {A : ControlPolicy 𝓧 𝔸} {w : ℕ} {b : ℝ} {ω : PathSpace 𝓧} :
    wccStoppingTime M A w b ω = ⊤ ↔ ∀ n, w < n → wccStat M A w n ω < b := by
  rw [wccStoppingTime_eq_hittingAfter, hittingAfter_eq_top_iff]; simp

/-- On `{wccStoppingTime M A w b ≠ ⊤}`, the stopped WCC statistic is at least `b`. -/
theorem le_wccStat_wccStoppingTime [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    {M : DensityModel lam 𝔸 Θ} {A : ControlPolicy 𝓧 𝔸} {w : ℕ} {b : ℝ}
    {ω : PathSpace 𝓧} (hne : wccStoppingTime M A w b ω ≠ ⊤) :
    b ≤ stoppedValue (wccStat M A w) (wccStoppingTime M A w b) ω := by
  rw [wccStoppingTime_eq_hittingAfter] at hne ⊢; exact hittingAfter_mem_set_of_ne_top hne

/-- For `w < k` before `wccStoppingTime M A w b ω`, `wccStat M A w k ω < b`. -/
theorem wccStat_lt_of_lt_wccStoppingTime [Fintype Θ] [Nonempty Θ]
    [MeasurableSpace 𝔸] [Nonempty 𝔸] {M : DensityModel lam 𝔸 Θ} {A : ControlPolicy 𝓧 𝔸}
    {w k : ℕ} {b : ℝ} {ω : PathSpace 𝓧}
    (hk1 : w < k) (hk2 : (k : WithTop ℕ) < wccStoppingTime M A w b ω) :
    wccStat M A w k ω < b := by
  rw [wccStoppingTime_eq_hittingAfter, natCast_withTop_eq_some'] at hk2
  exact not_le.mp (notMem_of_lt_hittingAfter hk2 hk1)

/-- **Lemma 1 (`lem1`, `paper.tex:553-588`)**: for any admissible policy `A`, `w ≥ 1`, and `γ > 1`,
setting `b = log γ` ensures `(A, T_{log γ, A}) ∈ 𝒞_γ` under `SupportEquiv`. -/
theorem lem1 [Nonempty 𝓧] [Finite 𝔸] [Nonempty 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    {M : DensityModel lam 𝔸 Θ} (hsupp : M.SupportEquiv) (A : ControlPolicy 𝓧 𝔸)
    {w : ℕ} (hw : 1 ≤ w) {γ : ℝ} (hγ : 1 < γ) :
    inProcClass M γ A (wccStoppingTime M A w (Real.log γ)) := by
  rw [inProcClass_def]; refine ⟨isStoppingTime_wccStoppingTime M A w (Real.log γ), ?_⟩
  let Z' : ℕ → PathSpace 𝓧 → ℝ := fun k ω ↦ llrStep M (mleθ M A w (w + k + 1) ω) A (w + k + 1) ω
  have hwcc_le_cusum (k : ℕ) (ω : PathSpace 𝓧) : wccStat M A w (w + k) ω ≤ cusumProcess Z' k ω := by
    induction k with
    | zero => rw [add_zero, wccStat_self, cusumProcess_zero]
    | succ k ih =>
      rw [← add_assoc, wccStat_succ_of_gt M A (by omega), cusumProcess_succ]
      exact (add_le_add (max_le ih (cusumProcess_nonneg Z' k ω)) le_rfl).trans (le_max_left _ _)
  have hstop_le (ω : PathSpace 𝓧) :
      cusumStoppingTime Z' (Real.log γ) ω ≤ wccStoppingTime M A w (Real.log γ) ω := by
    by_cases htop : wccStoppingTime M A w (Real.log γ) ω = ⊤
    · simp [htop]
    · lift wccStoppingTime M A w (Real.log γ) ω to ℕ using htop with n hn
      obtain ⟨m, _, _, hm_stat⟩ :=
        wccStoppingTime_le_iff.mp (by rw [← hn, natCast_withTop_eq_some'])
      exact (cusumStoppingTime_le_iff.mpr ⟨m - w, le_rfl, hm_stat.trans (by
        simpa only [show w + (m - w) = m by omega] using hwcc_le_cusum (m - w) ω)⟩).trans
          (by rw [natCast_withTop_eq_some']; exact WithTop.coe_le_coe.mpr (by omega))
  let ℱ := shiftFiltration 𝓧 (w + 1)
  have hZ'_meas (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (Z' k) := by
    rw [show ℱ (k + 1) = obsFiltration 𝓧 (w + k + 1) by simp [ℱ, add_assoc]]
    exact (measurable_llrStep_mle M A (by omega : w < w + k + 1)).stronglyMeasurable
  let φ : Θ → 𝔸 → 𝓧 → ℝ := fun ϑ a x ↦ Real.exp (Real.log (M.fPost ϑ a x / M.fPre a x))
  have hφ_meas (ϑ : Θ) (a : 𝔸) : Measurable (φ ϑ a) :=
    ((M.measurable_fPost ϑ a).div (M.measurable_fPre a)).log.exp
  have hφ_lint (ϑ : Θ) (a : 𝔸) : ∫⁻ x, ENNReal.ofReal (φ ϑ a x) ∂(M.preStepMeasure a) = 1 := by
    have h := congrArg (fun μ : Measure 𝓧 ↦ μ Set.univ)
      (M.postStepMeasure_eq_withDensity_preStepMeasure hsupp ϑ a)
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h; exact h.symm
  have hφ_int (ϑ : Θ) (a : 𝔸) : Integrable (φ ϑ a) (M.preStepMeasure a) :=
    ⟨(hφ_meas ϑ a).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun x ↦ (Real.exp_pos _).le)).mpr (by rw [hφ_lint]; exact ENNReal.one_lt_top)⟩
  have hφ_integral (ϑ : Θ) (a : 𝔸) : ∫ x, φ ϑ a x ∂(M.preStepMeasure a) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
      (hφ_meas ϑ a).aestronglyMeasurable, hφ_lint ϑ a, ENNReal.toReal_one]
  have hbridge (k : ℕ) := integrable_and_condExp_mle_step_obsFiltration
    (fun _ ↦ M.preStepMeasure) M A hw (by omega : w < w + k + 1) φ hφ_meas hφ_int
  have hZ'_exp_eq (k : ℕ) : (fun ω ↦ Real.exp (Z' k ω)) =
      fun ω ↦ φ (mleθ M A w (w + k + 1) ω) (A.act (w + k + 1) ω) (obs (w + k + 1) ω) :=
    funext fun ω ↦ by dsimp only [Z', φ]; rw [llrStep_apply]
  have hZ'_cond (k : ℕ) : (Pinf M A)[fun ω ↦ Real.exp (Z' k ω) | ℱ k] ≤ᵐ[Pinf M A] 1 := by
    have hce := (hbridge k).2; rw [← Pinf_def, Nat.add_sub_cancel] at hce
    rw [show ℱ k = obsFiltration 𝓧 (w + k) by simp [ℱ], hZ'_exp_eq k]
    filter_upwards [hce] with ω hω
    rw [hω, show (∑ u : Θ, ({ω' | mleθ M A w (w + k + 1) ω' = u}).indicator
      (fun ω' ↦ ∫ y, φ u (A.act _ ω') y ∂(M.preStepMeasure (A.act _ ω'))) ω) = 1 by
        simp_rw [hφ_integral]; exact sum_indicator_eq (mleθ M A w (w + k + 1)) (fun _ _ ↦ 1) ω]
    exact le_rfl
  exact (ofReal_le_lintegral_cusumStoppingTime_log hγ hZ'_meas
    (fun k ↦ by rw [hZ'_exp_eq k, Pinf_def]; exact (hbridge k).1) hZ'_cond).trans
    (lintegral_mono fun ω ↦ ENat.toENNReal_mono (hstop_le ω))

end WCCProcedure

end Papers.arxiv_2310_17223
