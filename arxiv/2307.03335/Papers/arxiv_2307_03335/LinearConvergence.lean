module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Nozawa, Pierre-Louis Poirion, Akiko
   Takeda, "Randomized subspace gradient method for constrained optimization", arXiv:2307.03335,
   https://arxiv.org/abs/2307.03335, DOI: https://doi.org/10.1287/moor.2024.0664. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03335.LinearConstraints

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Global Convergence of RSG-LC and Reusable Multi-Step Subspace Machinery

Product-measure trajectory union bounds, active-set piecewise measurability, backtracking line
search guarantees, augmented column-space Gaussian subspace embeddings, and global convergence of
Algorithm 1 (RSG-LC) in Section 3.4 of Nozawa, Poirion, and Takeda (`arXiv:2307.03335`).

## Main declarations

* Trajectory & union bound: `runIter`, `allGoodSteps`, `measureReal_allGoodSteps_ge`,
  `measureReal_exists_first_stop_ge`.
* Measurability: `measurable_matrix_inv`, `measurableSet_activeSet_eq`,
  `measurable_of_activeSet_piecewise`, `measurableSet_of_activeSet_piecewise`,
  `measurable_lagrangeMultiplier`, `measurableSet_forall_lagrangeMultiplier_ge`,
  `measurable_dirLC1`, `measurable_dirLC2`.
* Backtracking: `backtrackCount`, `backtrackStep`, `backtrackStep_feasible_and_bounds`,
  `measurable_backtrackStep`.
* Augmented subspace: `augGradMatrix`, `badRowSet`, `badAugColSet`, `badInactiveGradSet`,
  `projectedGram_good_of_not_mem_badAugColSet`, `jl_grad_of_not_mem_badAugColSet`,
  `jl_active_grad_of_not_mem_badAugColSet`, `norm_kkt_stationarity_le_of_not_mem_badAugColSet`,
  `kkt_complementarity_of_not_mem_badAugColSet`.
* Theorem 5 & Remark 2: `lcStopCond`, `lcDelta1Step`, `lcDelta2Step`, `lcDelta`,
  `lcComplementarityBound`, `lcStepExact`, `lcStepBacktrack`, `lcSingleStepFailProb`,
  `theorem_global_convergence_lc`, `theorem_global_convergence_lc_backtrack`, `lcDelta_large_n_eq`.

Read against `main.tex` (Algorithm 1, Eq. `\label{eq:eval_cond3}`,
Theorem 5 `\label{theorem:global convergence}`, Remark 2).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2307_03335

private abbrev StateSample (d n : ℕ) := EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ

/-! ### 1. Product-Space Trajectory and Multi-Step Union Bound -/

section ProductTrajectory

/-- Finite-sample trajectory generated from `x₀` by iterating `step` along `ωs : Fin N → Ω` and
freezing once `k ≥ N`. -/
def runIter {X Ω : Type*} (step : X → Ω → X) (x₀ : X) {N : ℕ} (ωs : Fin N → Ω) : ℕ → X
  | 0 => x₀
  | k + 1 => if hk : k < N then step (runIter step x₀ ωs k) (ωs ⟨k, hk⟩) else runIter step x₀ ωs k

@[simp] theorem runIter_zero {X Ω : Type*} (step : X → Ω → X) (x₀ : X) {N : ℕ} (ωs : Fin N → Ω) :
    runIter step x₀ ωs 0 = x₀ := by rfl

theorem runIter_succ {X Ω : Type*} (step : X → Ω → X) (x₀ : X) {N : ℕ} (ωs : Fin N → Ω) (k : ℕ) :
    runIter step x₀ ωs (k + 1) =
    if hk : k < N then step (runIter step x₀ ωs k) (ωs ⟨k, hk⟩) else runIter step x₀ ωs k := by rfl

theorem runIter_succ_of_lt {X Ω : Type*} (step : X → Ω → X) (x₀ : X) {N k : ℕ} (ωs : Fin N → Ω)
    (hk : k < N) : runIter step x₀ ωs (k + 1) = step (runIter step x₀ ωs k) (ωs ⟨k, hk⟩) := by
  rw [runIter_succ]; simp only [hk, ↓reduceDIte]

theorem runIter_succ_of_ge {X Ω : Type*} (step : X → Ω → X) (x₀ : X) {N k : ℕ} (ωs : Fin N → Ω)
    (hk : N ≤ k) : runIter step x₀ ωs (k + 1) = runIter step x₀ ωs k := by
  have hnot : ¬ k < N := not_lt.mpr hk; rw [runIter_succ]; simp only [hnot, ↓reduceDIte]

/-- Up to step `N`, `runIter` along `ωs : Fin (N + 1) → Ω` depends only on the initial prefix
`fun i : Fin N ↦ ωs i.castSucc`. -/
theorem runIter_eq_init {X Ω : Type*} (step : X → Ω → X) (x₀ : X) {N : ℕ} (ωs : Fin (N + 1) → Ω)
    {k : ℕ} (hk : k ≤ N) :
    runIter step x₀ ωs k = runIter step x₀ (fun i : Fin N ↦ ωs i.castSucc) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    rw [runIter_succ_of_lt _ _ _ (Nat.lt_succ_of_lt hkN), runIter_succ_of_lt _ _ _ hkN, ih hkN.le]
    rfl

/-- Measurability of the `k`-th iterate `ωs ↦ runIter step x₀ ωs k` on the product space. -/
theorem measurable_runIter {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {step : X → Ω → X} (hstep : Measurable (Function.uncurry step)) (x₀ : X) {N : ℕ} (k : ℕ) :
    Measurable (fun ωs : Fin N → Ω ↦ runIter step x₀ ωs k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    by_cases hk : k < N
    · simp_rw [runIter_succ_of_lt step x₀ _ hk]
      exact hstep.comp (ih.prodMk (measurable_pi_apply ⟨k, hk⟩))
    · simp_rw [runIter_succ_of_ge step x₀ _ (not_lt.mp hk)]; exact ih

/-- Event on `Fin N → Ω` that every step `k : Fin N` draws a sample in `Good (x_k)`. -/
def allGoodSteps {X Ω : Type*} (step : X → Ω → X) (x₀ : X) (Good : X → Set Ω) (N : ℕ) :
    Set (Fin N → Ω) := {ωs | ∀ k : Fin N, ωs k ∈ Good (runIter step x₀ ωs k.1)}

/-- Definitional unfolding of `allGoodSteps`. -/
theorem allGoodSteps_def {X Ω : Type*} (step : X → Ω → X) (x₀ : X) (Good : X → Set Ω) (N : ℕ) :
    allGoodSteps step x₀ Good N =
    {ωs | ∀ k : Fin N, ωs k ∈ Good (runIter step x₀ ωs k.1)} := by rfl

@[simp] theorem mem_allGoodSteps_iff {X Ω : Type*} (step : X → Ω → X) (x₀ : X) (Good : X → Set Ω)
    {N : ℕ} {ωs : Fin N → Ω} :
    ωs ∈ allGoodSteps step x₀ Good N ↔ ∀ k : Fin N, ωs k ∈ Good (runIter step x₀ ωs k.1) := by rfl

/-- On `allGoodSteps`, every iterate stays inside any invariant `Valid` set containing `x₀`. -/
theorem valid_runIter_of_mem_allGoodSteps {X Ω : Type*} {step : X → Ω → X} {x₀ : X}
    {Valid : Set X} {Good : X → Set Ω} {N : ℕ} {ωs : Fin N → Ω} (hx₀ : x₀ ∈ Valid)
    (hpres : ∀ x ∈ Valid, ∀ ω ∈ Good x, step x ω ∈ Valid) (hωs : ωs ∈ allGoodSteps step x₀ Good N)
    (k : ℕ) : runIter step x₀ ωs k ∈ Valid := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    by_cases hk : k < N
    · rw [runIter_succ_of_lt _ _ _ hk]; exact hpres _ ih _ (hωs ⟨k, hk⟩)
    · rw [runIter_succ_of_ge _ _ _ (not_lt.mp hk)]; exact ih

/-- Measurability of `allGoodSteps` when `step` and `Good` are jointly measurable. -/
theorem measurableSet_allGoodSteps {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {step : X → Ω → X} {Good : X → Set Ω} (hstep : Measurable (Function.uncurry step))
    (hGood : MeasurableSet {p : X × Ω | p.2 ∈ Good p.1}) (x₀ : X) (N : ℕ) :
    MeasurableSet (allGoodSteps step x₀ Good N) := by
  rw [show allGoodSteps step x₀ Good N = ⋂ k : Fin N, (fun ωs : Fin N → Ω ↦
      (runIter step x₀ ωs k.1, ωs k)) ⁻¹' {p : X × Ω | p.2 ∈ Good p.1} from by ext ωs; simp]
  exact MeasurableSet.iInter fun k ↦
    ((measurable_runIter hstep x₀ k.1).prodMk (measurable_pi_apply k)) hGood

private lemma measure_compl_allGoodSteps_le {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {step : X → Ω → X} {x₀ : X} {Valid : Set X}
    {Good : X → Set Ω} {p : ℝ} (hstep : Measurable (Function.uncurry step))
    (hGood : MeasurableSet {p : X × Ω | p.2 ∈ Good p.1}) (hx₀ : x₀ ∈ Valid)
    (hpres : ∀ x ∈ Valid, ∀ ω ∈ Good x, step x ω ∈ Valid)
    (hfail : ∀ x ∈ Valid, ν.real (Good x)ᶜ ≤ p) (N : ℕ) :
    (Measure.pi fun _ : Fin N ↦ ν) (allGoodSteps step x₀ Good N)ᶜ ≤
    (N : ℝ≥0∞) * ENNReal.ofReal p := by
  induction N with
  | zero =>
    rw [show (allGoodSteps step x₀ Good 0)ᶜ = (∅ : Set (Fin 0 → Ω)) from by
      ext ωs; simp [IsEmpty.forall_iff], measure_empty, Nat.cast_zero, zero_mul]
  | succ N ih =>
    let μN := Measure.pi fun _ : Fin N ↦ ν
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Ω) (Fin.last N)
    let A : Set (Ω × (Fin N → Ω)) := Set.univ ×ˢ (allGoodSteps step x₀ Good N)ᶜ
    let B : Set (Ω × (Fin N → Ω)) :=
      {q | q.2 ∈ allGoodSteps step x₀ Good N ∧ q.1 ∉ Good (runIter step x₀ q.2 N)}
    have hB_meas : MeasurableSet B :=
      ((measurableSet_allGoodSteps hstep hGood x₀ N).preimage measurable_snd).inter
        (((measurable_runIter hstep x₀ N).comp measurable_snd).prodMk measurable_fst hGood.compl)
    have hpre : (allGoodSteps step x₀ Good (N + 1))ᶜ = e ⁻¹' (A ∪ B) := by
      have he2 : ∀ ωs : Fin (N + 1) → Ω, (e ωs).2 = fun j : Fin N ↦ ωs j.castSucc := fun ωs ↦ by
        ext j; change Fin.removeNth (Fin.last N) ωs j = ωs j.castSucc; simp [Fin.removeNth]
      ext ωs; simp only [mem_compl_iff, mem_allGoodSteps_iff, mem_preimage, mem_union, A, B,
        mem_prod, mem_univ, true_and, Set.mem_ofPred_eq, he2, Fin.forall_iff_castSucc,
        Fin.val_last, Fin.val_castSucc, runIter_eq_init step x₀ ωs le_rfl]
      rw [forall_congr' fun i : Fin N ↦ by rw [runIter_eq_init step x₀ ωs i.2.le]]; tauto
    have hB_le : (ν.prod μN) B ≤ ENNReal.ofReal p := by
      rw [Measure.prod_apply_symm hB_meas, ← show ∫⁻ _ : Fin N → Ω, ENNReal.ofReal p ∂μN =
        ENNReal.ofReal p by simp [μN]]
      refine lintegral_mono fun init ↦ ?_
      by_cases hinit : init ∈ allGoodSteps step x₀ Good N
      · rw [show (fun ω ↦ (ω, init)) ⁻¹' B = (Good (runIter step x₀ init N))ᶜ from by
            ext ω; exact and_iff_right hinit,
          ← ENNReal.ofReal_toReal (measure_ne_top ν _), ← Measure.real_def]
        exact ENNReal.ofReal_le_ofReal
          (hfail _ (valid_runIter_of_mem_allGoodSteps hx₀ hpres hinit N))
      · rw [show (fun ω ↦ (ω, init)) ⁻¹' B = ∅ from by
            ext ω; exact iff_false_intro fun h ↦ hinit h.1, measure_empty]; exact bot_le
    rw [hpre, (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ν)
      (Fin.last N)).measure_preimage ((MeasurableSet.univ.prod
        (measurableSet_allGoodSteps hstep hGood x₀ N).compl).union hB_meas).nullMeasurableSet]
    have hA_le : (ν.prod μN) A ≤ (N : ℝ≥0∞) * ENNReal.ofReal p := by
      rw [Measure.prod_prod, measure_univ, one_mul]; exact ih
    exact (measure_union_le A B).trans
      ((add_le_add hA_le hB_le).trans_eq (by rw [Nat.cast_succ, add_one_mul]))

/-- **Multi-step adapted union bound**: if `Valid` is preserved by `Good` transitions and the
conditional failure probability satisfies `ν.real (Good x)ᶜ ≤ p` for every `x ∈ Valid`, then
`allGoodSteps step x₀ Good N` holds with product probability at least `1 - N * p`. -/
theorem measureReal_allGoodSteps_ge {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {step : X → Ω → X} {x₀ : X} {Valid : Set X}
    {Good : X → Set Ω} {p : ℝ} (hstep : Measurable (Function.uncurry step))
    (hGood : MeasurableSet {p : X × Ω | p.2 ∈ Good p.1}) (hx₀ : x₀ ∈ Valid)
    (hpres : ∀ x ∈ Valid, ∀ ω ∈ Good x, step x ω ∈ Valid)
    (hfail : ∀ x ∈ Valid, ν.real (Good x)ᶜ ≤ p) (N : ℕ) :
    1 - (N : ℝ) * p ≤ (Measure.pi fun _ : Fin N ↦ ν).real (allGoodSteps step x₀ Good N) := by
  let μ := Measure.pi fun _ : Fin N ↦ ν
  have hp0 : 0 ≤ p := measureReal_nonneg.trans (hfail x₀ hx₀)
  have hbad : μ.real (allGoodSteps step x₀ Good N)ᶜ ≤ (N : ℝ) * p := by
    rw [Measure.real]; exact (ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ENNReal.ofReal_ne_top)
      (measure_compl_allGoodSteps_le ν hstep hGood hx₀ hpres hfail N)).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hp0])
  have huniv : (1 : ℝ) ≤
      μ.real (allGoodSteps step x₀ Good N) + μ.real (allGoodSteps step x₀ Good N)ᶜ := by
    rw [← probReal_univ (μ := μ), ← Set.union_compl_self (allGoodSteps step x₀ Good N)]
    exact measureReal_union_le _ _
  linarith

/-- **Reusable multi-step stopping and output guarantee**: if on every good sample either `Stop`
holds (implying `Out`) or `f` decreases by at least `δ > 0` while remaining in `Valid` (where
`fStar ≤ f`), then within `K = ⌈(f x₀ - fStar) / δ⌉` steps the trajectory hits a first
stopping index `k : Fin (K + 1)` satisfying `Out` with probability at least `1 - (K + 1) * p`. -/
theorem measureReal_exists_first_stop_ge {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {step : X → Ω → X} {x₀ : X} {Valid : Set X}
    {Good : X → Set Ω} {Stop Out : X → Ω → Prop} {f : X → ℝ} {fStar δ p : ℝ} (hδ : 0 < δ)
    (hstep : Measurable (Function.uncurry step))
    (hGood : MeasurableSet {q : X × Ω | q.2 ∈ Good q.1}) (hx₀ : x₀ ∈ Valid)
    (hfStar : ∀ x ∈ Valid, fStar ≤ f x) (hpres : ∀ x ∈ Valid, ∀ ω ∈ Good x, step x ω ∈ Valid)
    (hstop_out : ∀ x ∈ Valid, ∀ ω ∈ Good x, Stop x ω → Out x ω)
    (hdesc : ∀ x ∈ Valid, ∀ ω ∈ Good x, ¬ Stop x ω → f (step x ω) ≤ f x - δ)
    (hfail : ∀ x ∈ Valid, ν.real (Good x)ᶜ ≤ p) : let K := Nat.ceil ((f x₀ - fStar) / δ)
    1 - ((K + 1 : ℕ) : ℝ) * p ≤ (Measure.pi fun _ : Fin (K + 1) ↦ ν).real
      {ωs | ∃ k : Fin (K + 1), (∀ j : Fin (K + 1), j < k →
        ¬ Stop (runIter step x₀ ωs j.1) (ωs j)) ∧
        Stop (runIter step x₀ ωs k.1) (ωs k) ∧ Out (runIter step x₀ ωs k.1) (ωs k)} := by
  classical
  intro K
  refine (measureReal_allGoodSteps_ge ν hstep hGood hx₀ hpres hfail (K + 1)).trans
    (measureReal_mono (fun ωs hωs ↦ ?_) (measure_ne_top _ _))
  have hex : ∃ t : ℕ, ∃ ht : t < K + 1, Stop (runIter step x₀ ωs t) (ωs ⟨t, ht⟩) := by
    by_contra hnone; push Not at hnone
    have hiter : ∀ t ≤ K + 1, f (runIter step x₀ ωs t) ≤ f x₀ - (t : ℝ) * δ := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        have ht_lt : t < K + 1 := Nat.lt_of_succ_le ht
        rw [runIter_succ_of_lt _ _ _ ht_lt, Nat.cast_succ]
        have hd := hdesc _ (valid_runIter_of_mem_allGoodSteps hx₀ hpres hωs t) _
          (hωs ⟨t, ht_lt⟩) (hnone t ht_lt)
        linarith [ih ht_lt.le]
    have hlow := hfStar _ (valid_runIter_of_mem_allGoodSteps hx₀ hpres hωs (K + 1))
    have hupp := hiter (K + 1) le_rfl
    have hmul : f x₀ - fStar ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
    rw [Nat.cast_succ] at hupp; linarith
  obtain ⟨hk₀_lt, hk₀_stop⟩ := Nat.find_spec hex
  refine ⟨⟨Nat.find hex, hk₀_lt⟩, fun j hj hj_stop ↦ Nat.find_min hex hj ⟨j.2, hj_stop⟩,
    hk₀_stop, hstop_out _ (valid_runIter_of_mem_allGoodSteps hx₀ hpres hωs _) _
      (hωs ⟨Nat.find hex, hk₀_lt⟩) hk₀_stop⟩

end ProductTrajectory

/-! ### 2. Active-Set Piecewise Measurability and Matrix Inverse Measurability -/

section MeasurabilityHelpers

variable {d n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Nonsingular matrix inversion `A ↦ A⁻¹` is Borel measurable on square real matrices. -/
theorem measurable_matrix_inv {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Measurable (fun A : Matrix κ κ ℝ ↦ A⁻¹) := by
  rw [show (fun A : Matrix κ κ ℝ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate from by
    ext A i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]]
  exact (continuous_id : Continuous (fun A : Matrix κ κ ℝ ↦ A)).matrix_det.measurable.inv.smul
    (continuous_id : Continuous (fun A : Matrix κ κ ℝ ↦ A)).matrix_adjugate.measurable

/-- Each level piece `{x | activeSet g ε₀ x = A}` is Borel measurable when `g_i` and `∇ g_i` are
continuous. -/
theorem measurableSet_activeSet_eq (hg_cont : ∀ i : Fin m, Continuous (g i))
    (hgrad_cont : ∀ i : Fin m, Continuous (gradient (g i))) (ε₀ : ℝ) (A : Finset (Fin m)) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | activeSet g ε₀ x = A} := by
  let S : Fin m → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ {x | max 0 (-g i x) ≤ ε₀ * ‖gradient (g i) x‖}
  have hS : ∀ i : Fin m, MeasurableSet (S i) := fun i ↦
    (isClosed_le (continuous_const.max (hg_cont i).neg)
      (continuous_const.mul (hgrad_cont i).norm)).measurableSet
  rw [show {x : EuclideanSpace ℝ (Fin n) | activeSet g ε₀ x = A} =
      (⋂ i ∈ A, S i) ∩ (⋂ i ∈ Finset.univ \ A, (S i)ᶜ) from by
    ext x; simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_activeSet_iff, mem_inter_iff,
      mem_iInter, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_compl_iff, S]
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi hxi ↦ hi ((h i).mp hxi)⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨fun hxi ↦ by by_contra hi; exact h2 i hi hxi, fun hi ↦ h1 i hi⟩⟩]
  exact (A.measurableSet_biInter fun i _ ↦ hS i).inter
    ((Finset.univ \ A).measurableSet_biInter fun i _ ↦ (hS i).compl)

/-- Finite-partition measurability criterion across the `2 ^ m` pieces `activeSet g ε₀ p.1 = A`. -/
theorem measurable_of_activeSet_piecewise {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (ε₀ : ℝ) (hg_cont : ∀ i : Fin m, Continuous (g i))
    (hgrad_cont : ∀ i : Fin m, Continuous (gradient (g i))) {F : EuclideanSpace ℝ (Fin n) × Ω → Y}
    (F_piece : Finset (Fin m) → EuclideanSpace ℝ (Fin n) × Ω → Y)
    (hmeas : ∀ A : Finset (Fin m), Measurable (F_piece A))
    (heq : ∀ (A : Finset (Fin m)) (p : EuclideanSpace ℝ (Fin n) × Ω),
    activeSet g ε₀ p.1 = A → F p = F_piece A p) : Measurable F := by
  intro s hs
  rw [show F ⁻¹' s = ⋃ A : Finset (Fin m),
      ((Prod.fst ⁻¹' {x | activeSet g ε₀ x = A}) ∩ F_piece A ⁻¹' s) from by
    ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hp ↦ ⟨activeSet g ε₀ p.1, rfl, by rwa [← heq _ p rfl]⟩,
      fun ⟨A, hA, hp⟩ ↦ by rwa [heq A p hA]⟩]
  exact MeasurableSet.iUnion fun A ↦
    (measurable_fst (measurableSet_activeSet_eq hg_cont hgrad_cont ε₀ A)).inter (hmeas A hs)

/-- Finite-partition `MeasurableSet` criterion across the `2 ^ m` pieces
`activeSet g ε₀ p.1 = A`. -/
theorem measurableSet_of_activeSet_piecewise {Ω : Type*} [MeasurableSpace Ω] (ε₀ : ℝ)
    (hg_cont : ∀ i : Fin m, Continuous (g i))
    (hgrad_cont : ∀ i : Fin m, Continuous (gradient (g i)))
    {S : Set (EuclideanSpace ℝ (Fin n) × Ω)}
    (S_piece : Finset (Fin m) → Set (EuclideanSpace ℝ (Fin n) × Ω))
    (hmeas : ∀ A : Finset (Fin m), MeasurableSet (S_piece A))
    (heq : ∀ (A : Finset (Fin m)) (p : EuclideanSpace ℝ (Fin n) × Ω),
    activeSet g ε₀ p.1 = A → (p ∈ S ↔ p ∈ S_piece A)) : MeasurableSet S := by
  rw [show S = ⋃ A : Finset (Fin m),
      ((Prod.fst ⁻¹' {x | activeSet g ε₀ x = A}) ∩ S_piece A) from by
    ext p; simp only [mem_iUnion, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun hp ↦ ⟨activeSet g ε₀ p.1, rfl, (heq _ p rfl).mp hp⟩,
      fun ⟨A, hA, hp⟩ ↦ (heq A p hA).mpr hp⟩]
  exact MeasurableSet.iUnion fun A ↦
    (measurable_fst (measurableSet_activeSet_eq hg_cont hgrad_cont ε₀ A)).inter (hmeas A)

private def activeGradMatrixOn (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (A : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) {i : Fin m // i ∈ A} ℝ :=
  Matrix.of fun r c ↦ gradient (g c.1) x r

private def projectedGramOn (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (A : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    Matrix {i : Fin m // i ∈ A} {i : Fin m // i ∈ A} ℝ :=
  (activeGradMatrixOn g A x)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ * activeGradMatrixOn g A x

private def lagrangeMultiplierOn (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (A : Finset (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : {i : Fin m // i ∈ A} → ℝ :=
  -((projectedGramOn g A x P)⁻¹ *ᵥ
    (((activeGradMatrixOn g A x)ᵀ * sketchMatrix P * (sketchMatrix P)ᵀ) *ᵥ (gradient f x).ofLp))

private lemma continuous_sketchMatrix :
    Continuous (sketchMatrix : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin n) (Fin d) ℝ) := by
  rw [show (sketchMatrix : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin n) (Fin d) ℝ) =
    fun P ↦ ((1 : ℝ) / (n : ℝ)) • Pᵀ from funext fun P ↦ sketchMatrix_def P]
  exact (continuous_const : Continuous (fun _ : Matrix (Fin d) (Fin n) ℝ ↦
    ((1 : ℝ) / (n : ℝ)))).smul
    (continuous_id : Continuous (fun P : Matrix (Fin d) (Fin n) ℝ ↦ P)).matrix_transpose

private lemma measurable_matrix_mulVec {X ι κ : Type*} [MeasurableSpace X] [Fintype κ]
    {A : X → Matrix ι κ ℝ} {v : X → κ → ℝ} (hA : Measurable A) (hv : Measurable v) :
    Measurable (fun x ↦ A x *ᵥ v x) :=
  measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).mul
      ((measurable_pi_apply j).comp hv)

private lemma continuous_activeGradMatrixOn_fst
    (hg_grad : ∀ i : Fin m, Continuous (gradient (g i))) (A : Finset (Fin m)) :
    Continuous (fun p : StateSample d n ↦ activeGradMatrixOn g A p.1) :=
  (continuous_matrix fun r (c : {i : Fin m // i ∈ A}) ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r).comp (hg_grad c.1)).comp continuous_fst

private lemma continuous_sketchMatrix_snd :
    Continuous (fun p : StateSample d n ↦ sketchMatrix p.2) :=
  (continuous_sketchMatrix (d := d) (n := n)).comp continuous_snd

private lemma continuous_projectedGramOn
    (hg_grad : ∀ i : Fin m, Continuous (gradient (g i))) (A : Finset (Fin m)) :
    Continuous (fun p : StateSample d n ↦ projectedGramOn g A p.1 p.2) :=
  (((continuous_activeGradMatrixOn_fst (d := d) hg_grad A).matrix_transpose.matrix_mul
    continuous_sketchMatrix_snd).matrix_mul continuous_sketchMatrix_snd.matrix_transpose).matrix_mul
    (continuous_activeGradMatrixOn_fst hg_grad A)

private lemma measurable_lagrangeMultiplierOn (hf_grad : Continuous (gradient f))
    (hg_grad : ∀ i : Fin m, Continuous (gradient (g i))) (A : Finset (Fin m)) :
    Measurable (fun p : StateSample d n ↦ lagrangeMultiplierOn f g A p.1 p.2) := by
  classical
  have hG := continuous_activeGradMatrixOn_fst (d := d) hg_grad A
  have hM := continuous_sketchMatrix_snd (d := d) (n := n)
  exact (measurable_matrix_mulVec
    (measurable_matrix_inv.comp (continuous_projectedGramOn hg_grad A).measurable)
    (((hG.matrix_transpose.matrix_mul hM).matrix_mul hM.matrix_transpose).matrix_mulVec
      ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (hf_grad.comp continuous_fst))).measurable).neg

/-- Joint measurability of the lifted Lagrange multiplier `(x, P) ↦ η(x, P)` in `ℝ^m`. -/
theorem measurable_lagrangeMultiplier {L Lg : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i))) (ε₀ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ ↦
    liftMultiplier g ε₀ p.1 (lagrangeMultiplier f g ε₀ p.1 p.2)) := by
  classical
  refine measurable_of_activeSet_piecewise ε₀ (fun i ↦ (hg i).continuous)
    (fun i ↦ (hg i).continuous_grad)
    (fun A p i ↦ if hi : i ∈ A then lagrangeMultiplierOn f g A p.1 p.2 ⟨i, hi⟩ else 0)
    (fun A ↦ measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i ∈ A <;> simp only [hi, ↓reduceDIte]
      · exact (measurable_pi_apply (⟨i, hi⟩ : {j : Fin m // j ∈ A})).comp
          (measurable_lagrangeMultiplierOn (d := d) hf.continuous_grad
            (fun j ↦ (hg j).continuous_grad) A)
      · exact measurable_const)
    (fun A p hA ↦ by
      subst hA; ext i; by_cases hi : i ∈ activeSet g ε₀ p.1
      · rw [liftMultiplier_of_mem _ _ _ _ hi]
        simp only [hi, ↓reduceDIte, lagrangeMultiplier_def, lagrangeMultiplierOn,
          projectedGram_def, projectedGramOn, activeGradMatrix_def, activeGradMatrixOn]
      · rw [liftMultiplier_of_not_mem _ _ _ _ hi]; simp only [hi, ↓reduceDIte])

/-- Joint measurability of the multiplier nonnegativity test `∀ c, -ε₂ ≤ λ^(k)_c`. -/
theorem measurableSet_forall_lagrangeMultiplier_ge {L Lg : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i))) (ε₀ ε₂ : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ |
    ∀ c : {i : Fin m // i ∈ activeSet g ε₀ p.1}, -ε₂ ≤ lagrangeMultiplier f g ε₀ p.1 p.2 c} :=
  measurableSet_of_activeSet_piecewise ε₀ (fun i ↦ (hg i).continuous)
    (fun i ↦ (hg i).continuous_grad)
    (fun A ↦ ⋂ c : {i : Fin m // i ∈ A},
      (fun p : StateSample d n ↦ lagrangeMultiplierOn f g A p.1 p.2 c) ⁻¹' Set.Ici (-ε₂))
    (fun A ↦ MeasurableSet.iInter fun c ↦ ((measurable_pi_apply c).comp
      (measurable_lagrangeMultiplierOn hf.continuous_grad
        (fun j ↦ (hg j).continuous_grad) A)) measurableSet_Ici)
    (fun A p hA ↦ by
      subst hA; simp only [Set.mem_ofPred_eq, mem_iInter, mem_preimage, Set.mem_Ici,
        lagrangeMultiplier_def, lagrangeMultiplierOn, projectedGram_def, projectedGramOn,
        activeGradMatrix_def, activeGradMatrixOn])

/-- Joint measurability of the first RSG-LC search direction `(x, P) ↦ dirLC1 f g ε₀ x P`. -/
theorem measurable_dirLC1 {L Lg : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i))) (ε₀ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ ↦
    dirLC1 f g ε₀ p.1 p.2) :=
  measurable_of_activeSet_piecewise ε₀ (fun i ↦ (hg i).continuous) (fun i ↦ (hg i).continuous_grad)
    (fun A p ↦ -((sketchMatrix p.2)ᵀ *ᵥ
      ((gradient f p.1).ofLp + activeGradMatrixOn g A p.1 *ᵥ lagrangeMultiplierOn f g A p.1 p.2)))
    (fun A ↦ (measurable_matrix_mulVec
      (continuous_sketchMatrix_snd (d := d) (n := n)).matrix_transpose.measurable
      (((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (hf.continuous_grad.comp continuous_fst)).measurable.add (measurable_matrix_mulVec
        (continuous_activeGradMatrixOn_fst (fun i ↦ (hg i).continuous_grad) A).measurable
        (measurable_lagrangeMultiplierOn (d := d) hf.continuous_grad
          (fun i ↦ (hg i).continuous_grad) A)))).neg)
    (fun A p hA ↦ by
      subst hA; rw [dirLC1_def, lagrangeMultiplier_def, lagrangeMultiplierOn, projectedGram_def,
        projectedGramOn, activeGradMatrix_def, activeGradMatrixOn])

/-- Joint measurability of the second RSG-LC search direction `(x, P) ↦ dirLC2 f g ε₀ x P`. -/
theorem measurable_dirLC2 {L Lg : ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i))) (ε₀ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ ↦
    dirLC2 f g ε₀ p.1 p.2) := by
  classical
  refine measurable_of_activeSet_piecewise ε₀ (fun i ↦ (hg i).continuous)
    (fun i ↦ (hg i).continuous_grad)
    (fun A p ↦ -(((d : ℝ) / (n : ℝ)) •
      (((sketchMatrix p.2)ᵀ * activeGradMatrixOn g A p.1 * (projectedGramOn g A p.1 p.2)⁻¹) *ᵥ
        posPartVec (-lagrangeMultiplierOn f g A p.1 p.2))))
    (fun A ↦ ?_) (fun A p hA ↦ by
      subst hA; rw [dirLC2_def, lagrangeMultiplier_def, lagrangeMultiplierOn, projectedGram_def,
        projectedGramOn, activeGradMatrix_def, activeGradMatrixOn])
  have h1 := ((continuous_sketchMatrix_snd (d := d) (n := n)).matrix_transpose.matrix_mul
    (continuous_activeGradMatrixOn_fst (d := d) (fun i ↦ (hg i).continuous_grad) A)).measurable
  have h2 := measurable_matrix_inv.comp
    (continuous_projectedGramOn (d := d) (fun i ↦ (hg i).continuous_grad) A).measurable
  have hOp : Measurable (fun p : StateSample d n ↦
      (sketchMatrix p.2)ᵀ * activeGradMatrixOn g A p.1 * (projectedGramOn g A p.1 p.2)⁻¹) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp h1)).mul
          ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp h2))
  have hPos : Measurable (fun p : StateSample d n ↦
      posPartVec (-lagrangeMultiplierOn f g A p.1 p.2)) := measurable_pi_iff.mpr fun c ↦ by
    simp_rw [posPartVec_apply, Pi.neg_apply]
    exact measurable_const.max (((measurable_pi_apply c).comp
      (measurable_lagrangeMultiplierOn (d := d) hf.continuous_grad
        (fun i ↦ (hg i).continuous_grad) A)).neg)
  exact ((measurable_const : Measurable (fun _ : StateSample d n ↦
    (d : ℝ) / (n : ℝ))).smul (measurable_matrix_mulVec hOp hPos)).neg

end MeasurabilityHelpers

/-! ### 3. Backtracking Feasibility Line Search -/

section Backtracking

variable {n m : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Number of halving/shrinking iterations executed by the feasibility while-loop starting at `h`
with shrinkage factor `β` along direction `v` (`0` if no `t : ℕ` achieves feasibility). -/
def backtrackCount (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (h β : ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical
  exact if hex : ∃ t : ℕ, x + (h * β ^ t) • v ∈ feasibleSet g then Nat.find hex else 0

/-- Resulting step size `h * β ^ (backtrackCount g h β x v)` produced by the feasibility
while-loop. -/
def backtrackStep (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (h β : ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) : ℝ := h * β ^ backtrackCount g h β x v

/-- Definitional unfolding of `backtrackStep`. -/
theorem backtrackStep_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (h β : ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    backtrackStep g h β x v = h * β ^ backtrackCount g h β x v := by rfl

private lemma backtrackCount_spec_of_exists {h β : ℝ} {x v : EuclideanSpace ℝ (Fin n)}
    (hex : ∃ t : ℕ, x + (h * β ^ t) • v ∈ feasibleSet g) :
    x + (h * β ^ backtrackCount g h β x v) • v ∈ feasibleSet g := by
  classical
  simpa only [backtrackCount, hex, ↓reduceDIte] using Nat.find_spec hex

private lemma backtrackCount_le_of_mem {h β : ℝ} {x v : EuclideanSpace ℝ (Fin n)} {t : ℕ}
    (ht : x + (h * β ^ t) • v ∈ feasibleSet g) : backtrackCount g h β x v ≤ t := by
  classical
  have hex : ∃ s : ℕ, x + (h * β ^ s) • v ∈ feasibleSet g := ⟨t, ht⟩
  simpa only [backtrackCount, hex, ↓reduceDIte] using Nat.find_min' hex ht

private lemma not_mem_of_lt_backtrackCount {h β : ℝ} {x v : EuclideanSpace ℝ (Fin n)} {s : ℕ}
    (hs : s < backtrackCount g h β x v) : x + (h * β ^ s) • v ∉ feasibleSet g := by
  classical
  by_cases hex : ∃ t : ℕ, x + (h * β ^ t) • v ∈ feasibleSet g
  · simp only [backtrackCount, hex, ↓reduceDIte] at hs; exact Nat.find_min hex hs
  · simp only [backtrackCount, hex, ↓reduceDIte] at hs; exact absurd hs (Nat.not_lt_zero s)

/-- **Backtracking feasibility, step-size bounds, and iteration complexity**: if `[0, αFeas]` is a
feasible step-size interval (`αFeas > 0`), `h > 0`, and `0 < β < 1`, then `backtrackStep` produces
a feasible iterate with step size in `[min h (β * αFeas), h]` in at most
`⌈log (αFeas / h) / log β⌉` loop iterations. -/
theorem backtrackStep_feasible_and_bounds {h β αFeas : ℝ} {x v : EuclideanSpace ℝ (Fin n)}
    (hh : 0 < h) (hβ0 : 0 < β) (hβ1 : β < 1) (hαFeas : 0 < αFeas)
    (hfeas : ∀ α : ℝ, 0 ≤ α → α ≤ αFeas → x + α • v ∈ feasibleSet g) :
    x + backtrackStep g h β x v • v ∈ feasibleSet g ∧
    min h (β * αFeas) ≤ backtrackStep g h β x v ∧ backtrackStep g h β x v ≤ h ∧
    (h ≤ αFeas → backtrackCount g h β x v = 0) ∧
    (αFeas ≤ h → backtrackCount g h β x v ≤ Nat.ceil (Real.log (αFeas / h) / Real.log β)) := by
  have hzero_mem : h ≤ αFeas → x + (h * β ^ 0) • v ∈ feasibleSet g := fun hle ↦ by
    rw [pow_zero, mul_one]; exact hfeas h hh.le hle
  have hceil_mem : αFeas ≤ h →
      x + (h * β ^ Nat.ceil (Real.log (αFeas / h) / Real.log β)) • v ∈ feasibleSet g := fun _ ↦ by
    set t₀ := Nat.ceil (Real.log (αFeas / h) / Real.log β)
    have hlog_le : Real.log (β ^ t₀) ≤ Real.log (αFeas / h) := by
      rw [Real.log_pow]; exact (div_le_iff_of_neg (Real.log_neg hβ0 hβ1)).mp (Nat.le_ceil _)
    exact hfeas _ (by positivity) ((le_div_iff₀' hh).mp
      ((Real.log_le_log_iff (pow_pos hβ0 t₀) (div_pos hαFeas hh)).mp hlog_le))
  have hex : ∃ t : ℕ, x + (h * β ^ t) • v ∈ feasibleSet g := by
    rcases le_total h αFeas with hle | hle
    · exact ⟨0, hzero_mem hle⟩
    · exact ⟨_, hceil_mem hle⟩
  refine ⟨?_, ?_, ?_, fun hle ↦ Nat.eq_zero_of_le_zero (backtrackCount_le_of_mem (hzero_mem hle)),
    fun hle ↦ backtrackCount_le_of_mem (hceil_mem hle)⟩
  · rw [backtrackStep_def]; exact backtrackCount_spec_of_exists hex
  · rw [backtrackStep_def]; rcases eq_zero_or_pos (backtrackCount g h β x v) with hk0 | hk_pos
    · rw [hk0, pow_zero, mul_one]; exact min_le_left _ _
    · obtain ⟨s, hs_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have hgt : αFeas < h * β ^ s := by
        by_contra hle; push Not at hle
        exact not_mem_of_lt_backtrackCount (by rw [hs_eq]; exact Nat.lt_succ_self s)
          (hfeas _ (by positivity) hle)
      rw [hs_eq]; exact (min_le_right _ _).trans
        (by calc β * αFeas ≤ β * (h * β ^ s) := mul_le_mul_of_nonneg_left hgt.le hβ0.le
          _ = h * β ^ (s + 1) := by rw [pow_succ]; ring)
  · rw [backtrackStep_def]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hβ0.le hβ1.le) hh.le).trans_eq (mul_one h)

/-- Measurability of `y ↦ backtrackStep g h β (x y) (v y)` when `g_i` are continuous and `x, v`
are measurable. -/
theorem measurable_backtrackStep {Y : Type*} [MeasurableSpace Y]
    (hg_cont : ∀ i : Fin m, Continuous (g i)) (h β : ℝ)
    {x v : Y → EuclideanSpace ℝ (Fin n)} (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun y : Y ↦ backtrackStep g h β (x y) (v y)) := by
  classical
  let Feas : ℕ → Set Y := fun t ↦ {y | x y + (h * β ^ t) • v y ∈ feasibleSet g}
  have hFeas : ∀ t : ℕ, MeasurableSet (Feas t) := fun t ↦ by
    rw [show Feas t = ⋂ i : Fin m, (fun y ↦ g i (x y + (h * β ^ t) • v y)) ⁻¹' Set.Iic 0 from by
      ext y; simp [Feas]]
    exact MeasurableSet.iInter fun i ↦
      ((hg_cont i).measurable.comp (hx.add (hv.const_smul (h * β ^ t)))) measurableSet_Iic
  have hSingle : ∀ k : ℕ,
      MeasurableSet ((fun y : Y ↦ backtrackCount g h β (x y) (v y)) ⁻¹' {k}) := fun k ↦ by
    rcases k with _ | k
    · rw [show (fun y : Y ↦ backtrackCount g h β (x y) (v y)) ⁻¹' {0} =
          Feas 0 ∪ ⋂ t : ℕ, (Feas t)ᶜ from by
        ext y; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_compl_iff,
          Feas, Set.mem_ofPred_eq]; refine ⟨fun hy0 ↦ ?_, ?_⟩
        · by_cases hex : ∃ t : ℕ, x y + (h * β ^ t) • v y ∈ feasibleSet g
          · left; have hspec := backtrackCount_spec_of_exists hex; rwa [hy0] at hspec
          · right; exact fun t ht ↦ hex ⟨t, ht⟩
        · rintro (h0 | hall)
          · exact Nat.eq_zero_of_le_zero (backtrackCount_le_of_mem h0)
          · have hno : ¬ ∃ t : ℕ, x y + (h * β ^ t) • v y ∈ feasibleSet g := fun ⟨t, ht⟩ ↦ hall t ht
            simp only [backtrackCount, hno, ↓reduceDIte]]
      exact (hFeas 0).union (MeasurableSet.iInter fun t ↦ (hFeas t).compl)
    · rw [show (fun y : Y ↦ backtrackCount g h β (x y) (v y)) ⁻¹' {k + 1} =
          Feas (k + 1) ∩ ⋂ s : Fin (k + 1), (Feas s.1)ᶜ from by
        ext y; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter,
          mem_compl_iff, Feas, Set.mem_ofPred_eq]; refine ⟨fun hyk ↦ ?_, fun ⟨hmem, hprev⟩ ↦ ?_⟩
        · have hpos : 0 < backtrackCount g h β (x y) (v y) := by omega
          have hex : ∃ t : ℕ, x y + (h * β ^ t) • v y ∈ feasibleSet g := by
            by_contra hno; simp only [backtrackCount, hno, ↓reduceDIte] at hpos; omega
          exact ⟨by simpa only [hyk] using backtrackCount_spec_of_exists hex,
            fun s ↦ not_mem_of_lt_backtrackCount (by rw [hyk]; exact s.2)⟩
        · refine le_antisymm (backtrackCount_le_of_mem hmem) ?_; by_contra hlt
          exact hprev ⟨_, not_le.mp hlt⟩ (backtrackCount_spec_of_exists ⟨k + 1, hmem⟩)]
      exact (hFeas (k + 1)).inter (MeasurableSet.iInter fun s ↦ (hFeas s.1).compl)
  have hCount : Measurable (fun y : Y ↦ backtrackCount g h β (x y) (v y)) := fun s _ ↦ by
    rw [show (fun y : Y ↦ backtrackCount g h β (x y) (v y)) ⁻¹' s =
        ⋃ k : ℕ, ⋃ (_ : k ∈ s), (fun y : Y ↦ backtrackCount g h β (x y) (v y)) ⁻¹' {k} from by
      ext y; simp]; exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hSingle k
  simp_rw [backtrackStep_def]
  exact measurable_const.mul ((measurable_of_countable fun t : ℕ ↦ β ^ t).comp hCount)

end Backtracking

/-! ### 4. Augmented Column-Space Subspace Embedding and KKT Extraction -/

section AugmentedSubspace

variable {d n m : ℕ}

/-- Bad event on `Matrix (Fin d) (Fin n) ℝ` where `Pᵀ` fails to be a two-sided `(1 ± ε)` isometry
on `EuclideanSpace ℝ (Fin d)`. -/
def badRowSet (d n : ℕ) (ε : ℝ) : Set (Matrix (Fin d) (Fin n) ℝ) :=
  {P | ¬ ∀ u : EuclideanSpace ℝ (Fin d),
    (1 - ε) * ‖u‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ∧
      (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2}

/-- Definitional unfolding of `badRowSet`. -/
theorem badRowSet_def (d n : ℕ) (ε : ℝ) : badRowSet d n ε = {P | ¬ ∀ u : EuclideanSpace ℝ (Fin d),
    (1 - ε) * ‖u‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ∧
    (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2} := by rfl

/-- Upper norm bound `‖Pᵀ *ᵥ u‖₂² ≤ (1 + ε) n ‖u‖₂²` outside `badRowSet d n ε`. -/
theorem row_bound_of_not_mem_badRowSet (hn : 0 < n) {ε : ℝ} {P : Matrix (Fin d) (Fin n) ℝ}
    (h : P ∉ badRowSet d n ε) (u : Fin d → ℝ) :
    ‖WithLp.toLp 2 (Pᵀ *ᵥ u)‖ ^ 2 ≤ (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [badRowSet_def, Set.mem_ofPred_eq, not_not] at h
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul := mul_le_mul_of_nonneg_left (h (WithLp.toLp 2 u)).2 hn_real.le
  rw [show (n : ℝ) * ((1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u)‖ ^ 2) =
    ‖WithLp.toLp 2 (Pᵀ *ᵥ u)‖ ^ 2 by field_simp [hn_real.ne']] at hmul; linarith

/-- Gaussian tail bound for `badRowSet d n ε`. -/
theorem measureReal_badRowSet_le (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (stdGaussianMatrix d n).real (badRowSet d n ε) ≤
    2 * (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (n : ℝ)) :=
  ProbabilityTheory.measureReal_transpose_mulVec_stdGaussianMatrix_bad_le d hn hε0 hε1

/-- Joint measurability of `{(x, P) | P ∈ badRowSet d n ε}` for any measurable space `X`. -/
theorem measurableSet_badRowSet_prod {X : Type*} [MeasurableSpace X] (d n : ℕ) (ε : ℝ) :
    MeasurableSet {p : X × Matrix (Fin d) (Fin n) ℝ | p.2 ∈ badRowSet d n ε} := by
  let S := ⋂ u : EuclideanSpace ℝ (Fin d), {P : Matrix (Fin d) (Fin n) ℝ |
    (1 - ε) * ‖u‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ∧
      (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2}
  have hclosed : IsClosed S := isClosed_iInter fun u ↦ by
    have hcont : Continuous (fun P : Matrix (Fin d) (Fin n) ℝ ↦
        (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2) :=
      continuous_const.mul ((((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (continuous_id.matrix_transpose.matrix_mulVec continuous_const)).norm).pow 2)
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  rw [show {p : X × Matrix (Fin d) (Fin n) ℝ | p.2 ∈ badRowSet d n ε} = Prod.snd ⁻¹' Sᶜ from by
    ext p; simp [S, badRowSet_def]]; exact measurable_snd hclosed.measurableSet.compl

/-- Augmented gradient matrix `[∇ f(x) | G_k]` indexed by `Option {i : Fin m // i ∈ A(x)}`. -/
def augGradMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Option {i : Fin m // i ∈ activeSet g ε₀ x}) ℝ :=
  Matrix.of fun r c ↦ match c with | none => gradient f x r | some i => gradient (g i.1) x r

/-- Definitional unfolding of `augGradMatrix`. -/
theorem augGradMatrix_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    augGradMatrix f g ε₀ x = Matrix.of fun r c ↦ match c with
    | none => gradient f x r | some i => gradient (g i.1) x r := by rfl

@[simp] theorem augGradMatrix_apply_none (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (r : Fin n) : augGradMatrix f g ε₀ x r none = gradient f x r := by rfl

@[simp] theorem augGradMatrix_apply_some (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (r : Fin n) (c : {i : Fin m // i ∈ activeSet g ε₀ x}) :
    augGradMatrix f g ε₀ x r (some c) = gradient (g c.1) x r := by rfl

/-- Action of `augGradMatrix` on `w : Option {i // i ∈ activeSet g ε₀ x} → ℝ`. -/
theorem augGradMatrix_mulVec (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (w : Option {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ) : augGradMatrix f g ε₀ x *ᵥ w =
    w none • (gradient f x).ofLp + activeGradMatrix g ε₀ x *ᵥ fun c ↦ w (some c) := by
  ext r; simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, augGradMatrix_apply_none,
    augGradMatrix_apply_some, Pi.add_apply, Pi.smul_apply, smul_eq_mul, activeGradMatrix_apply]
  rw [mul_comm]

/-- Bad event where `P` fails to preserve Euclidean squared norms within `(1 ± ε)` on the column
space of `augGradMatrix f g ε₀ x`. -/
def badAugColSet (d : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (Matrix (Fin d) (Fin n) ℝ) := {P | ¬ ∀ w : Option {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ,
    (1 - ε) * ‖WithLp.toLp 2 (augGradMatrix f g ε₀ x *ᵥ w)‖ ^ 2 ≤
        (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * augGradMatrix f g ε₀ x) *ᵥ w)‖ ^ 2 ∧
      (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * augGradMatrix f g ε₀ x) *ᵥ w)‖ ^ 2 ≤
        (1 + ε) * ‖WithLp.toLp 2 (augGradMatrix f g ε₀ x *ᵥ w)‖ ^ 2}

/-- Definitional unfolding of `badAugColSet`. -/
theorem badAugColSet_def (d : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    badAugColSet d f g ε₀ ε x = {P | ¬ ∀ w : Option {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ,
    (1 - ε) * ‖WithLp.toLp 2 (augGradMatrix f g ε₀ x *ᵥ w)‖ ^ 2 ≤
    (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * augGradMatrix f g ε₀ x) *ᵥ w)‖ ^ 2 ∧
    (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * augGradMatrix f g ε₀ x) *ᵥ w)‖ ^ 2 ≤
    (1 + ε) * ‖WithLp.toLp 2 (augGradMatrix f g ε₀ x *ᵥ w)‖ ^ 2} := by rfl

/-- Gaussian subspace tail bound for `badAugColSet` with net factor `9 ^ (|A(x)| + 1)`. -/
theorem measureReal_badAugColSet_le (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ε₀ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : EuclideanSpace ℝ (Fin n)) : (stdGaussianMatrix d n).real (badAugColSet d f g ε₀ ε x) ≤
    2 * (9 : ℝ) ^ ((activeSet g ε₀ x).card + 1) *
    Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) := by
  simpa only [badAugColSet_def, Fintype.card_option, Fintype.card_coe] using
    ProbabilityTheory.measureReal_mulVec_mul_stdGaussianMatrix_bad_le hd hε0 hε1
      (augGradMatrix f g ε₀ x)

/-- Joint measurability of `{(x, P) | P ∈ badAugColSet d f g ε₀ ε x}`. -/
theorem measurableSet_badAugColSet_prod {L Lg : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i))) (d : ℕ) (ε₀ ε : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ |
    p.2 ∈ badAugColSet d f g ε₀ ε p.1} := by
  let augOn (A : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
      Matrix (Fin n) (Option {i : Fin m // i ∈ A}) ℝ :=
    Matrix.of fun r c ↦ match c with | none => gradient f x r | some i => gradient (g i.1) x r
  refine measurableSet_of_activeSet_piecewise ε₀ (fun i ↦ (hg i).continuous)
    (fun i ↦ (hg i).continuous_grad)
    (fun A ↦ (⋂ w : Option {i : Fin m // i ∈ A} → ℝ, {p : StateSample d n |
      (1 - ε) * ‖WithLp.toLp 2 (augOn A p.1 *ᵥ w)‖ ^ 2 ≤
          (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((p.2 * augOn A p.1) *ᵥ w)‖ ^ 2 ∧
        (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((p.2 * augOn A p.1) *ᵥ w)‖ ^ 2 ≤
          (1 + ε) * ‖WithLp.toLp 2 (augOn A p.1 *ᵥ w)‖ ^ 2})ᶜ)
    (fun A ↦ ?_) (fun A p hA ↦ ?_)
  · have hAug : Continuous (fun p : StateSample d n ↦ augOn A p.1) :=
      continuous_matrix fun r c ↦ by cases c with
        | none => exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r).comp
            hf.continuous_grad).comp continuous_fst
        | some i => exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r).comp
            (hg i.1).continuous_grad).comp continuous_fst
    refine (isClosed_iInter fun w ↦ ?_).measurableSet.compl
    have hc1 : Continuous (fun p : StateSample d n ↦ ‖WithLp.toLp 2 (augOn A p.1 *ᵥ w)‖ ^ 2) :=
      (((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (hAug.matrix_mulVec continuous_const)).norm).pow 2
    have hc2 : Continuous (fun p : StateSample d n ↦
        (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((p.2 * augOn A p.1) *ᵥ w)‖ ^ 2) :=
      continuous_const.mul ((((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
        ((continuous_snd.matrix_mul hAug).matrix_mulVec continuous_const)).norm).pow 2)
    exact (isClosed_le (continuous_const.mul hc1) hc2).inter
      (isClosed_le hc2 (continuous_const.mul hc1))
  · subst hA; simp only [Set.mem_ofPred_eq, badAugColSet_def, augGradMatrix_def, mem_compl_iff,
      mem_iInter, augOn]
    exact ⟨fun h ↦ by convert h <;> rename_i c <;> cases c <;> rfl,
      fun h ↦ by convert h <;> rename_i c <;> cases c <;> rfl⟩

/-- Bad event where `P` fails two-sided `(1 ± ε)` norm concentration on some inactive constraint
gradient `∇ g_i(x)` (`i ∉ activeSet g ε₀ x`). -/
def badInactiveGradSet (d : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (Matrix (Fin d) (Fin n) ℝ) :=
  {P | ∃ i : Fin m, i ∉ activeSet g ε₀ x ∧ (‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 <
        (1 - ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 ∨ (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 <
        ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2)}

/-- Definitional unfolding of `badInactiveGradSet`. -/
theorem badInactiveGradSet_def (d : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : badInactiveGradSet d g ε₀ ε x =
    {P | ∃ i : Fin m, i ∉ activeSet g ε₀ x ∧ (‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 <
    (1 - ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 ∨ (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 <
    ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2)} := by rfl

/-- Outside `badInactiveGradSet`, every inactive constraint gradient satisfies two-sided `(1 ± ε)`
norm bounds under `P`. -/
theorem jl_inactive_grad_of_not_mem_badInactiveGradSet {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ε₀ ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin d) (Fin n) ℝ}
    (h : P ∉ badInactiveGradSet d g ε₀ ε x) {i : Fin m} (hi : i ∉ activeSet g ε₀ x) :
    (1 - ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 ≤
    ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ∧
    ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ≤
    (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 := by
  rw [badInactiveGradSet_def, Set.mem_ofPred_eq] at h; push Not at h; exact h i hi

/-- Gaussian union bound for `badInactiveGradSet`. -/
theorem measureReal_badInactiveGradSet_le {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ε₀ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x : EuclideanSpace ℝ (Fin n)) :
    (stdGaussianMatrix d n).real (badInactiveGradSet d g ε₀ ε x) ≤
    2 * (m : ℝ) * Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ)) := by
  let badVec (i : Fin m) : Set (Matrix (Fin d) (Fin n) ℝ) :=
    {P | ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 <
        (1 - ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 ∨ (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 <
        ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2}
  calc (stdGaussianMatrix d n).real (badInactiveGradSet d g ε₀ ε x)
      ≤ (stdGaussianMatrix d n).real (⋃ i ∈ (Finset.univ : Finset (Fin m)), badVec i) :=
        measureReal_mono (fun P hP ↦ by
          rw [badInactiveGradSet_def, Set.mem_ofPred_eq] at hP
          obtain ⟨i, _, hi⟩ := hP; exact mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩)
          (measure_ne_top _ _)
    _ ≤ ∑ i : Fin m, (stdGaussianMatrix d n).real (badVec i) :=
        measureReal_biUnion_finset_le Finset.univ badVec
    _ ≤ ∑ _i : Fin m, 2 * Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦
          ProbabilityTheory.measureReal_norm_sq_mulVec_stdGaussianMatrix_bad_le d hε0 hε1
            (gradient (g i) x)
    _ = 2 * (m : ℝ) * Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Joint measurability of `{(x, P) | P ∈ badInactiveGradSet d g ε₀ ε x}`. -/
theorem measurableSet_badInactiveGradSet_prod {Lg : ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i))) (d : ℕ) (ε₀ ε : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin n) × Matrix (Fin d) (Fin n) ℝ |
    p.2 ∈ badInactiveGradSet d g ε₀ ε p.1} := by
  rw [show {p : StateSample d n | p.2 ∈ badInactiveGradSet d g ε₀ ε p.1} =
      ⋃ i : Fin m, ({p : StateSample d n | ¬ max 0 (-g i p.1) ≤ ε₀ * ‖gradient (g i) p.1‖} ∩
        ({p | ‖WithLp.toLp 2 (p.2 *ᵥ (gradient (g i) p.1).ofLp)‖ ^ 2 <
            (1 - ε) * (d : ℝ) * ‖gradient (g i) p.1‖ ^ 2} ∪
          {p | (1 + ε) * (d : ℝ) * ‖gradient (g i) p.1‖ ^ 2 <
            ‖WithLp.toLp 2 (p.2 *ᵥ (gradient (g i) p.1).ofLp)‖ ^ 2})) from by
    ext p; simp [badInactiveGradSet_def]]
  refine MeasurableSet.iUnion fun i ↦ ?_
  have hgradi : Continuous (fun p : StateSample d n ↦ gradient (g i) p.1) :=
    (hg i).continuous_grad.comp continuous_fst
  have hPgrad := (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_snd.matrix_mulVec
      ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp hgradi))).norm).pow 2
  exact (isClosed_le (continuous_const.max ((hg i).continuous.comp continuous_fst).neg)
      (continuous_const.mul hgradi.norm)).measurableSet.compl.inter
    ((isOpen_lt hPgrad (continuous_const.mul (hgradi.norm.pow 2))).measurableSet.union
      (isOpen_lt (continuous_const.mul (hgradi.norm.pow 2)) hPgrad).measurableSet)

/-- Outside `badAugColSet`, `projectedGram g ε₀ x P` is positive definite and inherits the scaled
minimum-eigenvalue bound `((d (1 - ε)) / n²) * lamStar`. -/
theorem projectedGram_good_of_not_mem_badAugColSet (hd : 0 < d) (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ε₀ ε lamStar : ℝ} (hε1 : ε < 1) {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin d) (Fin n) ℝ}
    (hlicq : HasActiveLICQ g ε₀ d x) (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
    lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue)
    (hbad : P ∉ badAugColSet d f g ε₀ ε x) : (projectedGram g ε₀ x P).PosDef ∧
    ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
    ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar ≤
    (projectedGram_isHermitian g ε₀ x P).minEigenvalue := by
  rw [badAugColSet_def, Set.mem_ofPred_eq, not_not] at hbad
  have hemb : ∀ w : {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ,
      (1 - ε) * ‖WithLp.toLp 2 (activeGradMatrix g ε₀ x *ᵥ w)‖ ^ 2 ≤
        (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * activeGradMatrix g ε₀ x) *ᵥ w)‖ ^ 2 := fun w ↦ by
    have hmul : augGradMatrix f g ε₀ x *ᵥ (fun c ↦ Option.elim c 0 w) =
        activeGradMatrix g ε₀ x *ᵥ w := by rw [augGradMatrix_mulVec]; simp
    simpa only [← Matrix.mulVec_mulVec, hmul] using (hbad (fun c ↦ Option.elim c 0 w)).1
  obtain ⟨hG, hminP⟩ := projectedGram_posDef_and_minEigenvalue_ge hd hn hε1 hlicq hemb
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  exact ⟨hG, (mul_le_mul_of_nonneg_left hmin (by positivity)).trans hminP⟩

private lemma jl_vec_of_not_mem_badAugColSet (hd : 0 < d) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ε₀ ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin d) (Fin n) ℝ} (hbad : P ∉ badAugColSet d f g ε₀ ε x)
    (w : Option {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ) (v : EuclideanSpace ℝ (Fin n))
    (hwv : augGradMatrix f g ε₀ x *ᵥ w = v.ofLp) :
    (1 - ε) * (d : ℝ) * ‖v‖ ^ 2 ≤ ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ∧
    ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * (d : ℝ) * ‖v‖ ^ 2 := by
  rw [badAugColSet_def, Set.mem_ofPred_eq, not_not] at hbad
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hw := hbad w; rw [← Matrix.mulVec_mulVec, hwv, WithLp.toLp_ofLp] at hw
  have hcancel : (d : ℝ) * ((1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2) =
      ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 := by field_simp [hd_real.ne']
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hw.1 hd_real.le],
    by linarith [mul_le_mul_of_nonneg_left hw.2 hd_real.le]⟩

/-- Outside `badAugColSet`, `P *ᵥ (gradient f x).ofLp` satisfies two-sided `(1 ± ε)` norm bounds. -/
theorem jl_grad_of_not_mem_badAugColSet (hd : 0 < d) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ε₀ ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin d) (Fin n) ℝ} (hbad : P ∉ badAugColSet d f g ε₀ ε x) :
    (1 - ε) * (d : ℝ) * ‖gradient f x‖ ^ 2 ≤ ‖WithLp.toLp 2 (P *ᵥ (gradient f x).ofLp)‖ ^ 2 ∧
    ‖WithLp.toLp 2 (P *ᵥ (gradient f x).ofLp)‖ ^ 2 ≤ (1 + ε) * (d : ℝ) * ‖gradient f x‖ ^ 2 := by
  refine jl_vec_of_not_mem_badAugColSet hd hbad (fun c ↦ Option.elim c 1 0) (gradient f x) ?_
  rw [augGradMatrix_mulVec]
  change (1 : ℝ) • (gradient f x).ofLp + activeGradMatrix g ε₀ x *ᵥ 0 = (gradient f x).ofLp
  rw [one_smul, Matrix.mulVec_zero, add_zero]

/-- Outside `badAugColSet`, every active constraint gradient `∇ g_i(x)` (`i ∈ activeSet g ε₀ x`)
satisfies two-sided `(1 ± ε)` norm bounds under `P`. -/
theorem jl_active_grad_of_not_mem_badAugColSet (hd : 0 < d) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ε₀ ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin d) (Fin n) ℝ} (hbad : P ∉ badAugColSet d f g ε₀ ε x)
    {i : Fin m} (hi : i ∈ activeSet g ε₀ x) : (1 - ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 ≤
    ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ∧
    ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ≤
    (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 := by
  classical
  let c₀ : {j : Fin m // j ∈ activeSet g ε₀ x} := ⟨i, hi⟩
  refine jl_vec_of_not_mem_badAugColSet hd hbad (fun c ↦ Option.elim c 0 (Pi.single c₀ 1))
    (gradient (g i) x) ?_
  rw [augGradMatrix_mulVec]
  change (0 : ℝ) • (gradient f x).ofLp + activeGradMatrix g ε₀ x *ᵥ Pi.single c₀ 1 =
    (gradient (g i) x).ofLp
  rw [zero_smul, zero_add, Matrix.mulVec_single_one]; ext r; simp [c₀]

/-- Outside `badAugColSet`, bounding `‖Z_k M_kᵀ ∇ f(x)‖₂ ≤ √(d (1 - ε) / n²) * ε₁` implies the
full-space KKT stationarity bound `‖∇ f(x) + ∑ i, η_i ∇ g_i(x)‖ ≤ ε₁`. -/
theorem norm_kkt_stationarity_le_of_not_mem_badAugColSet (hd : 0 < d) (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ε₀ ε ε₁ : ℝ} (hε1 : ε < 1) (hε₁ : 0 ≤ ε₁) {x : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin d) (Fin n) ℝ} (hbad : P ∉ badAugColSet d f g ε₀ ε x)
    (hstop : ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ≤
    Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁) : ‖gradient f x + ∑ i : Fin m,
    liftMultiplier g ε₀ x (lagrangeMultiplier f g ε₀ x P) i • gradient (g i) x‖ ≤ ε₁ := by
  rw [badAugColSet_def, Set.mem_ofPred_eq, not_not] at hbad
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  have hs_pos : 0 < (d : ℝ) * (1 - ε) / (n : ℝ) ^ 2 := by positivity
  let w : Option {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ :=
    fun c ↦ Option.elim c 1 (lagrangeMultiplier f g ε₀ x P)
  have hw_vec : augGradMatrix f g ε₀ x *ᵥ w =
      (gradient f x).ofLp + activeGradMatrix g ε₀ x *ᵥ lagrangeMultiplier f g ε₀ x P := by
    rw [augGradMatrix_mulVec]; change (1 : ℝ) • _ + _ = _; rw [one_smul]; rfl
  have hw_eq : WithLp.toLp 2 (augGradMatrix f g ε₀ x *ᵥ w) = gradient f x + ∑ i : Fin m,
        liftMultiplier g ε₀ x (lagrangeMultiplier f g ε₀ x P) i • gradient (g i) x := by
    rw [hw_vec, WithLp.toLp_add, WithLp.toLp_ofLp, activeGradMatrix_mulVec_eq_sum_liftMultiplier]
  have hlow : ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) *
        ‖WithLp.toLp 2 (augGradMatrix f g ε₀ x *ᵥ w)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 := by
    rw [projZ_mulVec_grad_eq, ← hw_vec, sketchMatrix_transpose_mulVec, Matrix.mulVec_mulVec,
      WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow, ← one_div]
    exact ((mul_le_mul_of_nonneg_left (hbad w).1
      (by positivity : (0 : ℝ) ≤ (d : ℝ) / (n : ℝ) ^ 2)).trans_eq
      (by field_simp [hd_real.ne', hn_real.ne'])).trans' (le_of_eq (by ring))
  have hupp := (pow_le_pow_left₀ (norm_nonneg _) hstop 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt hs_pos.le])
  rw [← hw_eq]
  exact (sq_le_sq₀ (norm_nonneg _) hε₁).mp (le_of_mul_le_mul_left (hlow.trans hupp) hs_pos)

/-- **Approximate KKT complementarity bound (Eq. `\label{eq:eval_cond3}` and pointwise form)**:
outside `badAugColSet`, the lifted multiplier `η = liftMultiplier g ε₀ x (lagrangeMultiplier
...)` satisfies both the `ℓ₂`-squared active-set bound of Eq. and
the pointwise bound `|η_i g_i(x)| ≤ ε₀ √((1 + ε) / (1 - ε)) (Ug Uf / √lamStar)`. -/
theorem kkt_complementarity_of_not_mem_badAugColSet (hd : 0 < d) (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {ε₀ ε Uf Ug lamStar : ℝ} (hε₀ : 0 ≤ ε₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hUf_pos : 0 ≤ Uf) (hUg_pos : 0 ≤ Ug) (hlam_pos : 0 < lamStar)
    {x : EuclideanSpace ℝ (Fin n)} (hfeas : x ∈ feasibleSet g) (hUf : ‖gradient f x‖ ≤ Uf)
    (hUg : ∀ i : Fin m, ‖gradient (g i) x‖ ≤ Ug) (hlicq : HasActiveLICQ g ε₀ d x)
    (hlam : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
    lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue)
    {P : Matrix (Fin d) (Fin n) ℝ} (hbad : P ∉ badAugColSet d f g ε₀ ε x) :
    let η := liftMultiplier g ε₀ x (lagrangeMultiplier f g ε₀ x P)
    ∑ i ∈ activeSet g ε₀ x, (η i * max 0 (-g i x)) ^ 2 ≤
        ε₀ ^ 2 * ((1 + ε) / (1 - ε)) * (Ug ^ 2 * Uf ^ 2 / lamStar) ∧ ∀ i : Fin m,
        |η i * g i x| ≤ ε₀ * Real.sqrt ((1 + ε) / (1 - ε)) * (Ug * Uf / Real.sqrt lamStar) := by
  intro η
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1pe : 0 < 1 + ε := by linarith
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  have hsum_le : ∑ i ∈ activeSet g ε₀ x, (η i * max 0 (-g i x)) ^ 2 ≤
      ε₀ ^ 2 * ((1 + ε) / (1 - ε)) * (Ug ^ 2 * Uf ^ 2 / lamStar) := by
    by_cases hne : Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}
    · obtain ⟨hG, hminP⟩ := projectedGram_good_of_not_mem_badAugColSet hd hn hε1 hlicq hlam hbad
      have hMf : ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖ ^ 2 ≤
          ((1 + ε) * (d : ℝ) / (n : ℝ) ^ 2) * Uf ^ 2 := by
        rw [sketchMatrix_transpose_mulVec, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, one_div, inv_pow, ← one_div]
        exact (mul_le_mul_of_nonneg_left ((jl_grad_of_not_mem_badAugColSet hd hbad).2.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hUf 2) (by positivity)))
          (by positivity)).trans_eq (by ring)
      have hlam_sq : ‖WithLp.toLp 2 (lagrangeMultiplier f g ε₀ x P)‖ ^ 2 ≤
          ((1 + ε) / (1 - ε)) * (Uf ^ 2 / lamStar) := (norm_sq_lagrangeMultiplier_le f hG).trans
          ((div_le_div₀ (by positivity) hMf (by positivity) hminP).trans_eq
            (by field_simp [hd_real.ne', hn_real.ne', h1me.ne', hlam_pos.ne']))
      have hterm : ∑ i ∈ activeSet g ε₀ x, (η i * max 0 (-g i x)) ^ 2 ≤
          (ε₀ * Ug) ^ 2 * ‖WithLp.toLp 2 (lagrangeMultiplier f g ε₀ x P)‖ ^ 2 := by
        rw [← Finset.sum_coe_sort (activeSet g ε₀ x), EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ ↦ ?_
        have hact : max 0 (-g c.1 x) ≤ ε₀ * Ug :=
          ((mem_activeSet_iff g ε₀ x c.1).mp c.2).trans (mul_le_mul_of_nonneg_left (hUg c.1) hε₀)
        dsimp only [η]; rw [liftMultiplier_of_mem _ _ _ _ c.2, Real.norm_eq_abs, sq_abs, mul_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left 0 _) hact 2)
          (sq_nonneg _)).trans_eq (mul_comm _ _)
      exact (hterm.trans (mul_le_mul_of_nonneg_left hlam_sq (sq_nonneg _))).trans_eq (by ring)
    · have hempty : activeSet g ε₀ x = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]; exact fun hi ↦ hne ⟨⟨i, hi⟩⟩
      rw [hempty, Finset.sum_empty]; positivity
  refine ⟨hsum_le, fun i ↦ ?_⟩
  by_cases hi : i ∈ activeSet g ε₀ x
  · have hmax : max 0 (-g i x) = -g i x :=
      max_eq_right (neg_nonneg.mpr ((mem_feasibleSet_iff g).mp hfeas i))
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
    rw [sq_abs, show (η i * g i x) ^ 2 = (η i * max 0 (-g i x)) ^ 2 by rw [hmax]; ring]
    refine ((Finset.single_le_sum (f := fun j ↦ (η j * max 0 (-g j x)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) hi).trans hsum_le).trans_eq ?_
    rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlam_pos.le]
  · dsimp only [η]; rw [liftMultiplier_of_not_mem _ _ _ _ hi, zero_mul, abs_zero]; positivity

end AugmentedSubspace

/-! ### 5. Algorithm 1 (RSG-LC) and Global Convergence (Theorem 5) -/

section LinearConvergenceTheorem

variable {d n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Termination condition of Algorithm 1 (RSG-LC): `‖d_k‖₂ ≤ δ₁` for `dirLC1` and
`λ^(k)_c ≥ -ε₂` for every active constraint `c`. -/
def lcStopCond (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ δ₁ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ‖WithLp.toLp 2 (dirLC1 f g ε₀ x P)‖ ≤ δ₁ ∧
    ∀ c : {i : Fin m // i ∈ activeSet g ε₀ x}, -ε₂ ≤ lagrangeMultiplier f g ε₀ x P c

/-- Definitional unfolding of `lcStopCond`. -/
theorem lcStopCond_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ δ₁ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    lcStopCond f g ε₀ δ₁ ε₂ x P = (‖WithLp.toLp 2 (dirLC1 f g ε₀ x P)‖ ≤ δ₁ ∧
    ∀ c : {i : Fin m // i ∈ activeSet g ε₀ x}, -ε₂ ≤ lagrangeMultiplier f g ε₀ x P c) := by rfl

@[simp]
theorem lcStopCond_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ δ₁ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    lcStopCond f g ε₀ δ₁ ε₂ x P ↔ ‖WithLp.toLp 2 (dirLC1 f g ε₀ x P)‖ ≤ δ₁ ∧
    ∀ c : {i : Fin m // i ∈ activeSet g ε₀ x}, -ε₂ ≤ lagrangeMultiplier f g ε₀ x P c := by rfl

/-- Theoretical step size `α₁` for `dirLC1` (Eq. `\label{eq:global convergence, 1}`). -/
def lcDelta1Step (L ε₀ ε Uf : ℝ) (d n : ℕ) : ℝ :=
  min ((n : ℝ) / (L * (1 + ε))) ((ε₀ / Uf) * ((n : ℝ) ^ 2 / ((1 + ε) * (d : ℝ))))

/-- Definitional unfolding of `lcDelta1Step`. -/
theorem lcDelta1Step_def (L ε₀ ε Uf : ℝ) (d n : ℕ) : lcDelta1Step L ε₀ ε Uf d n =
    min ((n : ℝ) / (L * (1 + ε))) ((ε₀ / Uf) * ((n : ℝ) ^ 2 / ((1 + ε) * (d : ℝ)))) := by rfl

/-- Theoretical step size `α₂` for `dirLC2` (Eq. `\label{eq:global convergence, 2}`). -/
def lcDelta2Step (L ε₀ ε Uf lamStar : ℝ) (d n : ℕ) : ℝ :=
  min (((1 - ε) * lamStar) / ((1 + ε) * L))
    (((n : ℝ) / (d : ℝ)) * (((1 - ε) * lamStar) / ((1 + ε) * Uf)) * ε₀)

/-- Definitional unfolding of `lcDelta2Step`. -/
theorem lcDelta2Step_def (L ε₀ ε Uf lamStar : ℝ) (d n : ℕ) : lcDelta2Step L ε₀ ε Uf lamStar d n =
    min (((1 - ε) * lamStar) / ((1 + ε) * L))
    (((n : ℝ) / (d : ℝ)) * (((1 - ε) * lamStar) / ((1 + ε) * Uf)) * ε₀) := by rfl

/-- Per-iteration objective-decrease constant `δ(ε, ε₀, ε₁, ε₂)` of Theorem 5. -/
def lcDelta (L ε₀ ε ε₁ ε₂ Uf lamStar : ℝ) (d n : ℕ) : ℝ :=
  min (lcDelta1Step L ε₀ ε Uf d n * (((d : ℝ) * (1 - ε)) / (2 * (n : ℝ) ^ 2)) * ε₁ ^ 2)
    (lcDelta2Step L ε₀ ε Uf lamStar d n * ((d : ℝ) / (2 * (n : ℝ))) * ε₂ ^ 2)

/-- Definitional unfolding of `lcDelta`. -/
theorem lcDelta_def (L ε₀ ε ε₁ ε₂ Uf lamStar : ℝ) (d n : ℕ) : lcDelta L ε₀ ε ε₁ ε₂ Uf lamStar d n =
    min (lcDelta1Step L ε₀ ε Uf d n * (((d : ℝ) * (1 - ε)) / (2 * (n : ℝ) ^ 2)) * ε₁ ^ 2)
    (lcDelta2Step L ε₀ ε Uf lamStar d n * ((d : ℝ) / (2 * (n : ℝ))) * ε₂ ^ 2) := by rfl

/-- Approximate KKT complementarity tolerance `ε₀ √((1 + ε) / (1 - ε)) (U_g U_f / √λ*_min)` of
Theorem 5. -/
def lcComplementarityBound (ε₀ ε Uf Ug lamStar : ℝ) : ℝ :=
  ε₀ * Real.sqrt ((1 + ε) / (1 - ε)) * (Ug * Uf / Real.sqrt lamStar)

/-- Definitional unfolding of `lcComplementarityBound`. -/
theorem lcComplementarityBound_def (ε₀ ε Uf Ug lamStar : ℝ) :
    lcComplementarityBound ε₀ ε Uf Ug lamStar =
    ε₀ * Real.sqrt ((1 + ε) / (1 - ε)) * (Ug * Uf / Real.sqrt lamStar) := by rfl

/-- Single-step transition of Algorithm 1 (RSG-LC) with theoretical step sizes `lcDelta1Step`
and `lcDelta2Step`, freezing `x` once `lcStopCond` holds. -/
def lcStepExact (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (L ε₀ ε δ₁ ε₂ Uf lamStar : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if lcStopCond f g ε₀ δ₁ ε₂ x P then x
    else if δ₁ < ‖WithLp.toLp 2 (dirLC1 f g ε₀ x P)‖ then
      x + lcDelta1Step L ε₀ ε Uf d n • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P)
    else x + lcDelta2Step L ε₀ ε Uf lamStar d n •
      WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P)

/-- Definitional unfolding of `lcStepExact`. -/
theorem lcStepExact_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (L ε₀ ε δ₁ ε₂ Uf lamStar : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    lcStepExact f g L ε₀ ε δ₁ ε₂ Uf lamStar x P = by
  classical
  exact if lcStopCond f g ε₀ δ₁ ε₂ x P then x
    else if δ₁ < ‖WithLp.toLp 2 (dirLC1 f g ε₀ x P)‖ then
      x + lcDelta1Step L ε₀ ε Uf d n • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P)
    else x + lcDelta2Step L ε₀ ε Uf lamStar d n •
      WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P) := by rfl

/-- Literal single-step transition of Algorithm 1 (RSG-LC) using backtracking line search
`backtrackStep g h β`, freezing `x` once `lcStopCond` holds. -/
def lcStepBacktrack (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h β ε₀ δ₁ ε₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if lcStopCond f g ε₀ δ₁ ε₂ x P then x else
    let dir := if δ₁ < ‖WithLp.toLp 2 (dirLC1 f g ε₀ x P)‖ then
      WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P)
    else WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P)
    x + backtrackStep g h β x dir • dir

/-- Definitional unfolding of `lcStepBacktrack`. -/
theorem lcStepBacktrack_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (h β ε₀ δ₁ ε₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin d) (Fin n) ℝ) :
    lcStepBacktrack f g h β ε₀ δ₁ ε₂ x P = by
  classical
  exact if lcStopCond f g ε₀ δ₁ ε₂ x P then x else
    let dir := if δ₁ < ‖WithLp.toLp 2 (dirLC1 f g ε₀ x P)‖ then
      WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P)
    else WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P)
    x + backtrackStep g h β x dir • dir := by rfl

/-- Per-iteration failure probability upper bound for RSG-LC under Gaussian subspace embeddings on
row space (`9 ^ d`), augmented column space (`9 ^ min (m + 1) d`), and inactive gradients (`m`). -/
def lcSingleStepFailProb (d n m : ℕ) (ε : ℝ) : ℝ :=
  2 * (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (n : ℝ)) +
    2 * (9 : ℝ) ^ min (m + 1) d *
      Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) +
    2 * (m : ℝ) * Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ))

/-- Definitional unfolding of `lcSingleStepFailProb`. -/
theorem lcSingleStepFailProb_def (d n m : ℕ) (ε : ℝ) : lcSingleStepFailProb d n m ε =
    2 * (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (n : ℝ)) +
      2 * (9 : ℝ) ^ min (m + 1) d *
        Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) +
      2 * (m : ℝ) * Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ)) := by rfl

private def lcGoodSet (d : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (Matrix (Fin d) (Fin n) ℝ) :=
  (badRowSet d n ε ∪ badAugColSet d f g ε₀ ε x ∪ badInactiveGradSet d g ε₀ ε x)ᶜ

private lemma measurable_lc_lifted_dirs {L Lg : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i))) (d : ℕ) (ε₀ : ℝ) :
    Measurable (fun p : StateSample d n ↦ ‖WithLp.toLp 2 (dirLC1 f g ε₀ p.1 p.2)‖) ∧
      Measurable (fun p : StateSample d n ↦
        WithLp.toLp 2 (sketchMatrix p.2 *ᵥ dirLC1 f g ε₀ p.1 p.2)) ∧
      Measurable (fun p : StateSample d n ↦
        WithLp.toLp 2 (sketchMatrix p.2 *ᵥ dirLC2 f g ε₀ p.1 p.2)) := by
  have hM := (continuous_sketchMatrix_snd (d := d) (n := n)).measurable
  exact ⟨((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable).comp
      (measurable_dirLC1 (d := d) hf hg ε₀),
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
      (measurable_matrix_mulVec hM (measurable_dirLC1 (d := d) hf hg ε₀)),
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
      (measurable_matrix_mulVec hM (measurable_dirLC2 (d := d) hf hg ε₀))⟩

private lemma half_step_quad_bound {L ε C α : ℝ} (hL : 0 < L) (h1pe : 0 < 1 + ε) (hC : 0 < C)
    (hα0 : 0 ≤ α) (hα : α ≤ C / ((1 + ε) * L)) :
    (1 / 2 : ℝ) * α ≤ α - L * α ^ 2 * (1 + ε) / (2 * C) := by
  have hmul : L * α ^ 2 * (1 + ε) ≤ α * C :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ L * α))
      h1pe.le).trans_eq (by field_simp [hL.ne', h1pe.ne']) |>.trans' (le_of_eq (by ring))
  have hdiv : L * α ^ 2 * (1 + ε) / (2 * C) ≤ (1 / 2 : ℝ) * α := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

private lemma lc_convergence_of_branch_steps (hd : 1 ≤ d) (hn : 1 ≤ n)
    {L ε₀ ε ε₁ ε₂ Uf Ug lamStar fStar α₁_lb α₂_lb : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hL : 0 < L) (hε₀ : 0 < ε₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hUf_pos : 0 < Uf) (hUg_pos : 0 < Ug) (hlam_pos : 0 < lamStar)
    (hα₁_lb : 0 < α₁_lb) (hα₂_lb : 0 < α₂_lb) (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (haff : ∀ i : Fin m, IsAffineConstraint (g i)) (hx₀ : x₀ ∈ feasibleSet g)
    (hfStar : ∀ x ∈ feasibleSet g, fStar ≤ f x) (hUf : ∀ x ∈ levelSet f g x₀, ‖gradient f x‖ ≤ Uf)
    (hUg : ∀ i : Fin m, ∀ x ∈ levelSet f g x₀, ‖gradient (g i) x‖ ≤ Ug)
    (hlicq : ∀ x ∈ levelSet f g x₀, HasActiveLICQ g ε₀ d x)
    (hlam : ∀ x ∈ levelSet f g x₀, ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue)
    {α₁ α₂ : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin n) ℝ → ℝ}
    {step : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin n) ℝ → EuclideanSpace ℝ (Fin n)}
    (hstep_meas : Measurable (Function.uncurry step)) (hstep_eq : ∀ x P, step x P = by
      classical
      exact if lcStopCond f g ε₀ (Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁) ε₂ x P then x
        else if Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁ <
            ‖WithLp.toLp 2 (dirLC1 f g ε₀ x P)‖ then
          x + α₁ x P • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P)
        else x + α₂ x P • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P))
    (hα₁_bounds : ∀ x ∈ levelSet f g x₀, ∀ P ∈ lcGoodSet d f g ε₀ ε x,
      (∀ α : ℝ, 0 ≤ α → α ≤ (ε₀ / Uf) * ((n : ℝ) ^ 2 / ((1 + ε) * (d : ℝ))) →
        x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P) ∈ feasibleSet g) →
      x + α₁ x P • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC1 f g ε₀ x P) ∈ feasibleSet g ∧
        α₁_lb ≤ α₁ x P ∧ α₁ x P ≤ (n : ℝ) / (L * (1 + ε)))
    (hα₂_bounds : ∀ x ∈ levelSet f g x₀, ∀ P ∈ lcGoodSet d f g ε₀ ε x,
      (∀ α : ℝ, 0 ≤ α → α ≤ ((n : ℝ) / (d : ℝ)) * (((1 - ε) * lamStar) / ((1 + ε) * Uf)) * ε₀ →
        x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P) ∈ feasibleSet g) →
      x + α₂ x P • WithLp.toLp 2 (sketchMatrix P *ᵥ dirLC2 f g ε₀ x P) ∈ feasibleSet g ∧
        α₂_lb ≤ α₂ x P ∧ α₂ x P ≤ ((1 - ε) * lamStar) / ((1 + ε) * L)) :
    let δ := min (α₁_lb * (((d : ℝ) * (1 - ε)) / (2 * (n : ℝ) ^ 2)) * ε₁ ^ 2)
      (α₂_lb * ((d : ℝ) / (2 * (n : ℝ))) * ε₂ ^ 2)
    let K := Nat.ceil ((f x₀ - fStar) / δ)
    let δ₁ := Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁
    0 < δ ∧ 1 - ((K + 1 : ℕ) : ℝ) * lcSingleStepFailProb d n m ε ≤
      (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix d n).real
        {Ps | ∃ k : Fin (K + 1),
          (∀ j : Fin (K + 1), j < k → ¬ lcStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps j.1) (Ps j)) ∧
          lcStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps k.1) (Ps k) ∧
          IsApproxKKT f g ε₁ ε₂ (lcComplementarityBound ε₀ ε Uf Ug lamStar)
            (runIter step x₀ Ps k.1) (liftMultiplier g ε₀ (runIter step x₀ Ps k.1)
              (lagrangeMultiplier f g ε₀ (runIter step x₀ Ps k.1) (Ps k)))} := by
  classical
  intro δ K δ₁
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hg_lip : ∀ i : Fin m, TauCeti.HasLipschitzGrad 0 (g i) (gradient (g i)) :=
    fun i ↦ (haff i).hasLipschitzGrad_zero
  have hstep_spec : ∀ x ∈ levelSet f g x₀, ∀ P ∈ lcGoodSet d f g ε₀ ε x,
      ¬ lcStopCond f g ε₀ δ₁ ε₂ x P → step x P ∈ feasibleSet g ∧ f (step x P) ≤ f x - δ := by
    intro x hx P hP hnostop; rw [hstep_eq]; simp only [δ₁] at hnostop ⊢
    simp only [hnostop, ↓reduceIte]
    have hnot_col : P ∉ badAugColSet d f g ε₀ ε x := fun h ↦ hP (Or.inl (Or.inr h))
    obtain ⟨hG, hminP⟩ := projectedGram_good_of_not_mem_badAugColSet (by omega) (by omega) hε1
      (hlicq x hx) (hlam x hx) hnot_col
    have hfx := (mem_feasibleSet_iff g).mpr ((mem_levelSet_iff f g x₀ x).mp hx).1
    have hgrad := (jl_grad_of_not_mem_badAugColSet (by omega) hnot_col).2
    have hinact : ∀ i : Fin m, i ∉ activeSet g ε₀ x →
        ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ≤
          (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 := fun i hi ↦
      (jl_inactive_grad_of_not_mem_badInactiveGradSet (fun h ↦ hP (Or.inr h)) hi).2
    by_cases hdir1 : Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁ <
        ‖WithLp.toLp 2 (dirLC1 f g ε₀ x P)‖
    · simp only [hdir1, ↓reduceIte]
      obtain ⟨hfeas', hlow, hupp⟩ := hα₁_bounds x hx P hP (fun α h0 h1 ↦
        feasibility_lc1_of_good (by omega) (by omega) hε0 hUf_pos (hUf x hx) haff hfx hG hgrad
          hinact h0 h1)
      have hα1_nn : 0 ≤ α₁ x P := hα₁_lb.le.trans hlow
      have hdec := dec_obj_lc1_of_good (by omega) hf hG
        (row_bound_of_not_mem_badRowSet (by omega) (fun h ↦ hP (Or.inl (Or.inl h))) _) (α := α₁ x P)
      have hquad := half_step_quad_bound (ε := ε) (C := (n : ℝ)) hL (by linarith)
        (Nat.cast_pos.mpr (by omega)) hα1_nn (hupp.trans_eq (by rw [mul_comm L (1 + ε)]))
      have hproj_sq : ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁ ^ 2 ≤
          ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 :=
        (by rw [mul_pow, Real.sq_sqrt (by positivity)] :
          ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁ ^ 2 =
            (Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁) ^ 2).trans_le
          (pow_le_pow_left₀ (by positivity) (by
            simpa only [dirLC1_eq_neg_projZ, WithLp.toLp_neg, norm_neg] using hdir1.le) 2)
      have hprod := mul_le_mul hquad hproj_sq (by positivity)
        ((by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * α₁ x P).trans hquad)
      have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow
        (by positivity : 0 ≤ ((d : ℝ) * (1 - ε)) / (2 * (n : ℝ) ^ 2))) (sq_nonneg ε₁)
      exact ⟨hfeas', by
        linarith [show (1 / 2 : ℝ) * α₁ x P * (((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁ ^ 2) =
          α₁ x P * (((d : ℝ) * (1 - ε)) / (2 * (n : ℝ) ^ 2)) * ε₁ ^ 2 by ring,
          (min_le_left _ _ : δ ≤ _).trans hle]⟩
    · simp only [hdir1, ↓reduceIte]
      have hneg : ∃ c : {i : Fin m // i ∈ activeSet g ε₀ x},
          lagrangeMultiplier f g ε₀ x P c < -ε₂ := by
        by_contra hall; push Not at hall
        exact hnostop ((lcStopCond_iff ..).mpr ⟨not_lt.mp hdir1, hall⟩)
      obtain ⟨hfeas', hlow, hupp⟩ := hα₂_bounds x hx P hP (fun α h0 h1 ↦
        feasibility_lc2_of_good (by omega) (by omega) hε0 hε1 hUf_pos hlam_pos (hUf x hx) haff hfx
          hG hminP hgrad hinact h0 h1)
      have hα2_nn : 0 ≤ α₂ x P := hα₂_lb.le.trans hlow
      have hdec := dec_obj_lc2_of_good (by omega) (by omega) hε1 hlam_pos hf hG hminP
        (row_bound_of_not_mem_badRowSet (by omega) (fun h ↦ hP (Or.inl (Or.inl h))) _) (α := α₂ x P)
      have hquad : (1 / 2 : ℝ) * α₂ x P ≤
          α₂ x P - L * (α₂ x P) ^ 2 * (1 + ε) / (2 * (1 - ε) * lamStar) := by
        rw [mul_assoc 2]
        exact half_step_quad_bound hL (by linarith) (mul_pos h1me hlam_pos) hα2_nn hupp
      obtain ⟨c₀, hc₀⟩ := hneg
      have hdn : ((d : ℝ) / (n : ℝ)) * ((1 / 2 : ℝ) * α₂ x P * ε₂ ^ 2) ≤
          ((d : ℝ) / (n : ℝ)) * (α₂ x P - L * (α₂ x P) ^ 2 * (1 + ε) / (2 * (1 - ε) * lamStar)) *
            ‖WithLp.toLp 2 (posPartVec (-lagrangeMultiplier f g ε₀ x P))‖ ^ 2 := by
        rw [mul_assoc ((d : ℝ) / (n : ℝ))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hquad
          (sq_le_norm_sq_posPartVec_neg hε₂.le hc₀.le (i₀ := c₀)) (by positivity)
          ((by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * α₂ x P).trans hquad)) (by positivity)
      have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow
        (by positivity : 0 ≤ (d : ℝ) / (2 * (n : ℝ)))) (sq_nonneg ε₂)
      exact ⟨hfeas', by
        linarith [show ((d : ℝ) / (n : ℝ)) * ((1 / 2 : ℝ) * α₂ x P * ε₂ ^ 2) =
          α₂ x P * ((d : ℝ) / (2 * (n : ℝ))) * ε₂ ^ 2 by ring,
          (min_le_right _ _ : δ ≤ _).trans hle]⟩
  refine ⟨hδ, measureReal_exists_first_stop_ge (stdGaussianMatrix d n)
    (Good := lcGoodSet d f g ε₀ ε) (Stop := lcStopCond f g ε₀ δ₁ ε₂)
    (Out := fun x P ↦ IsApproxKKT f g ε₁ ε₂ (lcComplementarityBound ε₀ ε Uf Ug lamStar) x
      (liftMultiplier g ε₀ x (lagrangeMultiplier f g ε₀ x P)))
    (p := lcSingleStepFailProb d n m ε) hδ hstep_meas
    ((((measurableSet_badRowSet_prod d n ε).union (measurableSet_badAugColSet_prod hf hg_lip d
      ε₀ ε)).union (measurableSet_badInactiveGradSet_prod hg_lip d ε₀ ε)).compl)
    ((mem_levelSet_iff f g x₀ x₀).mpr ⟨(mem_feasibleSet_iff g).mp hx₀, le_rfl⟩)
    (fun x hx ↦ hfStar x ((mem_feasibleSet_iff g).mpr ((mem_levelSet_iff f g x₀ x).mp hx).1))
    (fun x hx P hP ↦ ?_) (fun x hx P hP hstop ↦ ?_)
    (fun x hx P hP hno ↦ (hstep_spec x hx P hP hno).2) (fun x hx ↦ ?_)⟩
  · by_cases hstop : lcStopCond f g ε₀ δ₁ ε₂ x P
    · rw [hstep_eq]; simp only [δ₁] at hstop ⊢; simp only [hstop, ↓reduceIte]; exact hx
    · obtain ⟨hfeas', hdec'⟩ := hstep_spec x hx P hP hstop
      rw [mem_levelSet_iff] at hx ⊢
      exact ⟨(mem_feasibleSet_iff g).mp hfeas', by linarith [hx.2]⟩
  · have hnot_col : P ∉ badAugColSet d f g ε₀ ε x := fun h ↦ hP (Or.inl (Or.inr h))
    rw [lcStopCond_iff] at hstop; rw [isApproxKKT_iff, lcComplementarityBound_def]
    refine ⟨norm_kkt_stationarity_le_of_not_mem_badAugColSet (by omega) (by omega) hε1 hε₁.le
        hnot_col (by simpa only [dirLC1_eq_neg_projZ, WithLp.toLp_neg, norm_neg] using hstop.1),
      ((mem_levelSet_iff f g _ x).mp hx).1, fun i ↦ ?_, fun i ↦
      (kkt_complementarity_of_not_mem_badAugColSet (by omega) (by omega) hε₀.le hε0 hε1 hUf_pos.le
        hUg_pos.le hlam_pos ((mem_feasibleSet_iff g).mpr ((mem_levelSet_iff f g _ x).mp hx).1)
        (hUf x hx) (fun j ↦ hUg j x hx) (hlicq x hx) (hlam x hx) hnot_col).2 i⟩
    by_cases hi : i ∈ activeSet g ε₀ x
    · rw [liftMultiplier_of_mem _ _ _ _ hi]; exact hstop.2 ⟨i, hi⟩
    · rw [liftMultiplier_of_not_mem _ _ _ _ hi]; linarith
  · rw [lcGoodSet, compl_compl, lcSingleStepFailProb_def]
    have hcard_le : (activeSet g ε₀ x).card + 1 ≤ min (m + 1) d :=
      le_min (Nat.succ_le_succ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)))
        ((hasActiveLICQ_iff ..).mp (hlicq x hx)).2
    have hcard : (9 : ℝ) ^ ((activeSet g ε₀ x).card + 1) ≤ (9 : ℝ) ^ min (m + 1) d :=
      pow_le_pow_right₀ (by norm_num) hcard_le
    have hcol := (measureReal_badAugColSet_le (f := f) hd hε0 hε1 x).trans
      (by gcongr : 2 * (9 : ℝ) ^ ((activeSet g ε₀ x).card + 1) *
          Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) ≤
        2 * (9 : ℝ) ^ min (m + 1) d *
          Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)))
    have hu1 := measureReal_union_le (μ := stdGaussianMatrix d n)
      (badRowSet d n ε ∪ badAugColSet d f g ε₀ ε x) (badInactiveGradSet d g ε₀ ε x)
    have hu2 := measureReal_union_le (μ := stdGaussianMatrix d n)
      (badRowSet d n ε) (badAugColSet d f g ε₀ ε x)
    linarith [measureReal_badRowSet_le (d := d) hn hε0 hε1, hcol,
      measureReal_badInactiveGradSet_le (d := d) (n := n) (g := g) (ε₀ := ε₀) hε0 hε1 x]

/-- **Theorem 5 (`\label{theorem:global convergence}`, theoretical step sizes)**: Algorithm 1 with
theoretical step sizes `lcDelta1Step` and `lcDelta2Step` terminates within `K = ⌈(f x₀ - fStar) /
δ⌉` steps at an `(ε₁, ε₂, lcComplementarityBound)`-KKT pair with probability at least
`1 - (K + 1) * lcSingleStepFailProb d n m ε`. -/
theorem theorem_global_convergence_lc (hd : 1 ≤ d) (hn : 1 ≤ n)
    {L ε₀ ε ε₁ ε₂ Uf Ug lamStar fStar : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hL : 0 < L) (hε₀ : 0 < ε₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hUf_pos : 0 < Uf) (hUg_pos : 0 < Ug) (hlam_pos : 0 < lamStar)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (haff : ∀ i : Fin m, IsAffineConstraint (g i)) (hx₀ : x₀ ∈ feasibleSet g)
    (hfStar : ∀ x ∈ feasibleSet g, fStar ≤ f x) (hUf : ∀ x ∈ levelSet f g x₀, ‖gradient f x‖ ≤ Uf)
    (hUg : ∀ i : Fin m, ∀ x ∈ levelSet f g x₀, ‖gradient (g i) x‖ ≤ Ug)
    (hlicq : ∀ x ∈ levelSet f g x₀, HasActiveLICQ g ε₀ d x)
    (hlam : ∀ x ∈ levelSet f g x₀, ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue) :
    let δ := lcDelta L ε₀ ε ε₁ ε₂ Uf lamStar d n
    let K := Nat.ceil ((f x₀ - fStar) / δ)
    let δ₁ := Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁
    let step := lcStepExact f g L ε₀ ε δ₁ ε₂ Uf lamStar
    0 < δ ∧ 1 - ((K + 1 : ℕ) : ℝ) * lcSingleStepFailProb d n m ε ≤
      (Measure.pi fun _ : Fin (K + 1) ↦ stdGaussianMatrix d n).real
        {Ps | ∃ k : Fin (K + 1),
          (∀ j : Fin (K + 1), j < k → ¬ lcStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps j.1) (Ps j)) ∧
          lcStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps k.1) (Ps k) ∧
          IsApproxKKT f g ε₁ ε₂ (lcComplementarityBound ε₀ ε Uf Ug lamStar)
            (runIter step x₀ Ps k.1) (liftMultiplier g ε₀ (runIter step x₀ Ps k.1)
              (lagrangeMultiplier f g ε₀ (runIter step x₀ Ps k.1) (Ps k)))} := by
  classical
  intro δ K δ₁ step
  have hα1_pos : 0 < lcDelta1Step L ε₀ ε Uf d n := lt_min (by positivity) (by positivity)
  have hα2_pos : 0 < lcDelta2Step L ε₀ ε Uf lamStar d n := lt_min (by positivity) (by positivity)
  have hg_lip : ∀ i : Fin m, TauCeti.HasLipschitzGrad 0 (g i) (gradient (g i)) :=
    fun i ↦ (haff i).hasLipschitzGrad_zero
  obtain ⟨hnorm_m, hv1_m, hv2_m⟩ := measurable_lc_lifted_dirs hf hg_lip d ε₀
  have hstep_meas : Measurable (Function.uncurry step) := Measurable.ite
    ((hnorm_m (measurableSet_Iic (a := δ₁))).inter
      (measurableSet_forall_lagrangeMultiplier_ge hf hg_lip ε₀ ε₂))
    continuous_fst.measurable
    (Measurable.ite (hnorm_m (measurableSet_Ioi (a := δ₁)))
      (continuous_fst.measurable.add (hv1_m.const_smul (lcDelta1Step L ε₀ ε Uf d n)))
      (continuous_fst.measurable.add (hv2_m.const_smul (lcDelta2Step L ε₀ ε Uf lamStar d n))))
  exact lc_convergence_of_branch_steps hd hn hL hε₀ hε0 hε1 hε₁ hε₂ hUf_pos hUg_pos hlam_pos
    hα1_pos hα2_pos hf haff hx₀ hfStar hUf hUg hlicq hlam hstep_meas
    (fun x P ↦ lcStepExact_def f g L ε₀ ε δ₁ ε₂ Uf lamStar x P)
    (fun _ _ _ _ hf1 ↦ ⟨hf1 _ hα1_pos.le (by rw [lcDelta1Step_def]; exact min_le_right _ _),
      le_rfl, by rw [lcDelta1Step_def]; exact min_le_left _ _⟩)
    (fun _ _ _ _ hf2 ↦ ⟨hf2 _ hα2_pos.le (by rw [lcDelta2Step_def]; exact min_le_right _ _),
      le_rfl, by rw [lcDelta2Step_def]; exact min_le_left _ _⟩)

/-- **Theorem 5 (`\label{theorem:global convergence}`, backtracking line search)**: under initial
step size `0 < h ≤ min (n / (L (1 + ε))) (((1 - ε) lamStar) / ((1 + ε) L))` and `β ∈ (0, 1)`,
literal Algorithm 1 (`lcStepBacktrack`) terminates within `K_bt = ⌈(f x₀ - fStar) / δ_bt⌉` steps
at an `(ε₁, ε₂, lcComplementarityBound)`-KKT pair with probability at least
`1 - (K_bt + 1) * lcSingleStepFailProb d n m ε`. -/
theorem theorem_global_convergence_lc_backtrack (hd : 1 ≤ d) (hn : 1 ≤ n)
    {L ε₀ ε ε₁ ε₂ Uf Ug lamStar fStar h β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hL : 0 < L) (hε₀ : 0 < ε₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hUf_pos : 0 < Uf) (hUg_pos : 0 < Ug) (hlam_pos : 0 < lamStar)
    (hh0 : 0 < h) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hh_cap : h ≤ min ((n : ℝ) / (L * (1 + ε))) (((1 - ε) * lamStar) / ((1 + ε) * L)))
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (haff : ∀ i : Fin m, IsAffineConstraint (g i)) (hx₀ : x₀ ∈ feasibleSet g)
    (hfStar : ∀ x ∈ feasibleSet g, fStar ≤ f x) (hUf : ∀ x ∈ levelSet f g x₀, ‖gradient f x‖ ≤ Uf)
    (hUg : ∀ i : Fin m, ∀ x ∈ levelSet f g x₀, ‖gradient (g i) x‖ ≤ Ug)
    (hlicq : ∀ x ∈ levelSet f g x₀, HasActiveLICQ g ε₀ d x)
    (hlam : ∀ x ∈ levelSet f g x₀, ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue) :
    let δ_bt := min (min h (β * ((ε₀ / Uf) * ((n : ℝ) ^ 2 / ((1 + ε) * (d : ℝ))))) *
        (((d : ℝ) * (1 - ε)) / (2 * (n : ℝ) ^ 2)) * ε₁ ^ 2)
      (min h (β * (((n : ℝ) / (d : ℝ)) * (((1 - ε) * lamStar) / ((1 + ε) * Uf)) * ε₀)) *
        ((d : ℝ) / (2 * (n : ℝ))) * ε₂ ^ 2)
    let K_bt := Nat.ceil ((f x₀ - fStar) / δ_bt)
    let δ₁ := Real.sqrt ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * ε₁
    let step := lcStepBacktrack f g h β ε₀ δ₁ ε₂
    0 < δ_bt ∧ 1 - ((K_bt + 1 : ℕ) : ℝ) * lcSingleStepFailProb d n m ε ≤
      (Measure.pi fun _ : Fin (K_bt + 1) ↦ stdGaussianMatrix d n).real
        {Ps | ∃ k : Fin (K_bt + 1),
          (∀ j : Fin (K_bt + 1), j < k →
            ¬ lcStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps j.1) (Ps j)) ∧
          lcStopCond f g ε₀ δ₁ ε₂ (runIter step x₀ Ps k.1) (Ps k) ∧
          IsApproxKKT f g ε₁ ε₂ (lcComplementarityBound ε₀ ε Uf Ug lamStar)
            (runIter step x₀ Ps k.1) (liftMultiplier g ε₀ (runIter step x₀ Ps k.1)
              (lagrangeMultiplier f g ε₀ (runIter step x₀ Ps k.1) (Ps k)))} := by
  classical
  intro δ_bt K_bt δ₁ step
  have hg_lip : ∀ i : Fin m, TauCeti.HasLipschitzGrad 0 (g i) (gradient (g i)) :=
    fun i ↦ (haff i).hasLipschitzGrad_zero
  obtain ⟨hnorm_m, hv1_m, hv2_m⟩ := measurable_lc_lifted_dirs hf hg_lip d ε₀
  have hdir_m : Measurable (fun p : StateSample d n ↦
      if δ₁ < ‖WithLp.toLp 2 (dirLC1 f g ε₀ p.1 p.2)‖ then
        WithLp.toLp 2 (sketchMatrix p.2 *ᵥ dirLC1 f g ε₀ p.1 p.2)
      else WithLp.toLp 2 (sketchMatrix p.2 *ᵥ dirLC2 f g ε₀ p.1 p.2)) :=
    Measurable.ite (hnorm_m (measurableSet_Ioi (a := δ₁))) hv1_m hv2_m
  have hstep_meas : Measurable (Function.uncurry step) := Measurable.ite
    ((hnorm_m (measurableSet_Iic (a := δ₁))).inter
      (measurableSet_forall_lagrangeMultiplier_ge hf hg_lip ε₀ ε₂))
    continuous_fst.measurable (continuous_fst.measurable.add ((measurable_backtrackStep
      (fun i ↦ (hg_lip i).continuous) h β continuous_fst.measurable hdir_m).smul hdir_m))
  exact lc_convergence_of_branch_steps hd hn hL hε₀ hε0 hε1 hε₁ hε₂ hUf_pos hUg_pos hlam_pos
    (lt_min hh0 (by positivity)) (lt_min hh0 (by positivity)) hf haff hx₀ hfStar hUf hUg
    hlicq hlam hstep_meas
    (fun x P ↦ by dsimp only [step, δ₁]; rw [lcStepBacktrack_def]; split_ifs <;> rfl)
    (fun _ _ _ _ hf1 ↦ by
      obtain ⟨hfeas_bt, hl, hu, _⟩ := backtrackStep_feasible_and_bounds (g := g) hh0 hβ0 hβ1
        (by positivity : 0 < (ε₀ / Uf) * ((n : ℝ) ^ 2 / ((1 + ε) * (d : ℝ)))) hf1
      exact ⟨hfeas_bt, hl, hu.trans (hh_cap.trans (min_le_left _ _))⟩)
    (fun _ _ _ _ hf2 ↦ by
      obtain ⟨hfeas_bt, hl, hu, _⟩ := backtrackStep_feasible_and_bounds (g := g) hh0 hβ0 hβ1
        (by positivity : 0 < ((n : ℝ) / (d : ℝ)) * (((1 - ε) * lamStar) / ((1 + ε) * Uf)) * ε₀) hf2
      exact ⟨hfeas_bt, hl, hu.trans (hh_cap.trans (min_le_right _ _))⟩)

/-- **Remark 2 (`\label{theorem:global convergence}`, large-`n` regime)**: whenever `(d : ℝ) * Uf
/ (L * ε₀) ≤ (n : ℝ)`, `lcDelta` simplifies to the `ε₀`-independent expression
`min (((1 - ε) / (2 * L * (1 + ε))) * (d / n) * ε₁ ^ 2) (((1 - ε) * lamStar / (2 * L * (1 + ε)))
* (d / n) * ε₂ ^ 2)`. -/
theorem lcDelta_large_n_eq (hd : 1 ≤ d) (hn : 1 ≤ n) {L ε₀ ε ε₁ ε₂ Uf lamStar : ℝ}
    (hL : 0 < L) (hε₀ : 0 < ε₀) (hε0 : 0 < ε) (hε1 : ε < 1) (hUf_pos : 0 < Uf)
    (hlam_pos : 0 < lamStar) (hn_large : (d : ℝ) * Uf / (L * ε₀) ≤ (n : ℝ)) :
    lcDelta L ε₀ ε ε₁ ε₂ Uf lamStar d n =
    min (((1 - ε) / (2 * L * (1 + ε))) * ((d : ℝ) / (n : ℝ)) * ε₁ ^ 2)
    (((1 - ε) * lamStar / (2 * L * (1 + ε))) * ((d : ℝ) / (n : ℝ)) * ε₂ ^ 2) := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1pe : 0 < 1 + ε := by linarith
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  have hprod_le : (d : ℝ) * Uf ≤ (n : ℝ) * (L * ε₀) := (div_le_iff₀ (by positivity)).mp hn_large
  have hstep1 : lcDelta1Step L ε₀ ε Uf d n = (n : ℝ) / (L * (1 + ε)) := by
    rw [lcDelta1Step_def, min_eq_left_iff, show (ε₀ / Uf) * ((n : ℝ) ^ 2 / ((1 + ε) * (d : ℝ))) =
        (ε₀ * (n : ℝ) ^ 2) / (Uf * (1 + ε) * (d : ℝ)) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hprod_le (show 0 ≤ (n : ℝ) * (1 + ε) by positivity)
    linarith [show (n : ℝ) * (Uf * (1 + ε) * (d : ℝ)) = (d : ℝ) * Uf * ((n : ℝ) * (1 + ε)) by ring,
      show ε₀ * (n : ℝ) ^ 2 * (L * (1 + ε)) = (n : ℝ) * (L * ε₀) * ((n : ℝ) * (1 + ε)) by ring]
  have hstep2 : lcDelta2Step L ε₀ ε Uf lamStar d n = ((1 - ε) * lamStar) / ((1 + ε) * L) := by
    rw [lcDelta2Step_def, min_eq_left_iff,
      show ((n : ℝ) / (d : ℝ)) * (((1 - ε) * lamStar) / ((1 + ε) * Uf)) * ε₀ =
        ((n : ℝ) * (1 - ε) * lamStar * ε₀) / ((d : ℝ) * (1 + ε) * Uf) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hprod_le (by positivity : 0 ≤ (1 - ε) * lamStar * (1 + ε))
    linarith [show (1 - ε) * lamStar * ((d : ℝ) * (1 + ε) * Uf) =
        (d : ℝ) * Uf * ((1 - ε) * lamStar * (1 + ε)) by ring,
      show (n : ℝ) * (1 - ε) * lamStar * ε₀ * ((1 + ε) * L) =
        (n : ℝ) * (L * ε₀) * ((1 - ε) * lamStar * (1 + ε)) by ring]
  rw [lcDelta_def, hstep1, hstep2]; congr 1 <;> field_simp [hL.ne', h1pe.ne', hn_real.ne']

end LinearConvergenceTheorem

end Papers.arxiv_2307_03335
