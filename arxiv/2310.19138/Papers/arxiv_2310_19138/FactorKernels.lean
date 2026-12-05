module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouman Khan, Kangle Mu, Mehrdad Moharrami,
   Vijay Subramanian, "Backward and Forward Inference in Interacting Independent-Cascade
   Processes: A Scalable and Convergent Message-Passing Approach", arXiv:2310.19138 (v1),
   https://arxiv.org/abs/2310.19138v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2310_19138.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option

/-!
# Within-Factor Optimization Kernels, Bounded Supports, and Global Functions

This module formalizes the relative-timing sign comparison `sigmaCmp`, within-factor optimization
kernels (`zetaNode`, `psiInProcFull`, `psiInProc`, `psiIn`, `psiDirProc`, `psiDir`,
`psiUndirEdge`), bounded infection-time and reduced observation-time supports (`BoundedTime`,
`SmallTime`, `TruncTime`, `ReducedObsTime`), exact and truncated global factorized functions
(`globalGamma`, `globalGammaPrime`), and the `T_max`-resampled probability measure
(`tmaxEvent`, `resampledMeasure`) for two-process interacting independent-cascade inference,
proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2310_19138.sigmaCmp`, `Papers.arxiv_2310_19138.zetaNode`,
  `Papers.arxiv_2310_19138.psiInProcFull`, `Papers.arxiv_2310_19138.psiInProc`,
  `Papers.arxiv_2310_19138.psiIn`, `Papers.arxiv_2310_19138.psiDirProc`,
  `Papers.arxiv_2310_19138.psiDir`, `Papers.arxiv_2310_19138.psiUndirEdge`.
* `Papers.arxiv_2310_19138.BoundedTime`, `Papers.arxiv_2310_19138.SmallTime`,
  `Papers.arxiv_2310_19138.TruncTime`, `Papers.arxiv_2310_19138.ReducedObsTime`,
  `Papers.arxiv_2310_19138.SmallObsTime`, `Papers.arxiv_2310_19138.TruncObsTime`.
* `Papers.arxiv_2310_19138.reducedObsPrior`, `Papers.arxiv_2310_19138.reducedGamma`,
  `Papers.arxiv_2310_19138.smallNodeFactor`, `Papers.arxiv_2310_19138.globalGamma`,
  `Papers.arxiv_2310_19138.truncNodeFactor`, `Papers.arxiv_2310_19138.globalGammaPrime`.
* `Papers.arxiv_2310_19138.tmaxEvent`, `Papers.arxiv_2310_19138.resampledMeasure`.

## Source correspondence

* Section `sec:map`: `sigmaCmp` (`eq:sigmadef`), `delta_inf_eq_prod_sigmaCmp` (`eq:keyidea`),
  `zetaNode` (`eq:zetai`), `psiInProcFull` (`eq:psiii1`), `psiInProc` (`eq:psiii2`),
  `psiIn` (`eq:psii`), `psiDirProc` (`eq:psiiji`), `psiDir` (`eq:psiij`),
  `psiUndirEdge` (`eq:psiijji`), `reducedObsPrior` (`eq:fw1`), `reducedGamma` (`eq:gammai1`).
* Section `sec:inference_1`: `globalGamma` (`eq:biggamma`), `smallNodeFactor` (`eq:fiandfij`).
* Section `sec:inference_2`: `tmaxEvent` and `resampledMeasure` (`assump:tmax`),
  `reducedObsPrior` (`eq:fw2`), `reducedGamma` (`eq:gammai2`),
  `globalGammaPrime` (`eq:biggamma_2`), `truncNodeFactor` (`eq:fiandfij_2`).
-/

namespace Papers.arxiv_2310_19138

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

public section

/-! ### 1. Relative-Timing Sign Comparison and Within-Factor Kernels -/

/-- Sign-comparison function `σ(b; a) = sgn(b - a)` on `ℕ∞` with `σ(⊤; ⊤) = 0`. -/
def sigmaCmp (b a : ℕ∞) : ℤ := if a < b then 1 else if b < a then -1 else 0
/-- Unapplied definitional equality for `sigmaCmp`. -/
theorem sigmaCmp_def :
    sigmaCmp = fun (b a : ℕ∞) ↦ if a < b then 1 else if b < a then -1 else 0 := by rfl
/-- Evaluation of `sigmaCmp`. -/
theorem sigmaCmp_apply (b a : ℕ∞) :
    sigmaCmp b a = if a < b then 1 else if b < a then -1 else 0 := by rfl
/-- Convention `σ(⊤; ⊤) = 0`. -/
@[simp] theorem sigmaCmp_top_self : sigmaCmp ⊤ ⊤ = 0 := by rfl

/-- `0 ≤ sigmaCmp b a` holds if and only if `a ≤ b`. -/
@[simp] theorem sigmaCmp_nonneg_iff {b a : ℕ∞} : 0 ≤ sigmaCmp b a ↔ a ≤ b := by
  rw [sigmaCmp_apply]
  split_ifs with h1 h2 <;> [simp [h1.le]; simp [not_le.mpr h2]; simp [le_of_not_gt h2]]

/-- `sigmaCmp b a = 1` holds if and only if `a < b`. -/
@[simp] theorem sigmaCmp_eq_one_iff {b a : ℕ∞} : sigmaCmp b a = 1 ↔ a < b := by
  rw [sigmaCmp_apply]; split_ifs with h1 <;> simp [h1]

/-- `sigmaCmp b a = 0` holds if and only if `b = a`. -/
@[simp] theorem sigmaCmp_eq_zero_iff {b a : ℕ∞} : sigmaCmp b a = 0 ↔ b = a := by
  rw [sigmaCmp_apply]; split_ifs with h1 h2
  · simp [h1.ne']
  · simp [h2.ne]
  · simp [le_antisymm (not_lt.mp h1) (not_lt.mp h2)]

/-- `sigmaCmp b a = -1` holds if and only if `b < a`. -/
@[simp] theorem sigmaCmp_eq_neg_one_iff {b a : ℕ∞} : sigmaCmp b a = -1 ↔ b < a := by
  rw [sigmaCmp_apply]; split_ifs with h1 h2
  · simp [not_lt.mpr h1.le]
  · simp [h2]
  · simp [h2]

/-- Within-factor difference-of-products decomposition of `1[a = min_{k ∈ S} b_k]` on any nonempty
finite index set `S`. -/
theorem delta_inf_eq_prod_sigmaCmp {α : Type*} {S : Finset α} (hS : S.Nonempty)
    (a : ℕ∞) (b : α → ℕ∞) :
    (if a = S.inf b then (1 : ℝ) else 0) =
      (∏ k ∈ S, if 0 ≤ sigmaCmp (b k) a then (1 : ℝ) else 0) -
        (∏ k ∈ S, if sigmaCmp (b k) a = 1 then (1 : ℝ) else 0) := by
  simp only [sigmaCmp_nonneg_iff, sigmaCmp_eq_one_iff, Finset.prod_boole]
  have hstrict : ¬ (a = S.inf b ∧ ∀ k ∈ S, a < b k) := by
    rintro ⟨heq, hgt⟩
    rcases eq_top_or_lt_top a with rfl | ha
    · obtain ⟨k₀, hk₀⟩ := hS; exact not_top_lt (hgt k₀ hk₀)
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ha.ne
      have hle : ((n + 1 : ℕ) : ℕ∞) ≤ S.inf b := by
        refine Finset.le_inf fun k hk ↦ ?_
        have hk_lt : (n : ℕ∞) < b k := by rw [hn]; exact hgt k hk
        rcases eq_top_or_lt_top (b k) with htop | hbk
        · simp [htop]
        · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hbk.ne
          rw [← hm] at hk_lt ⊢
          exact Nat.cast_le.mpr (Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp hk_lt))
      rw [← heq, ← hn] at hle; exact absurd (Nat.cast_le.mp hle) (by omega)
  have heq_iff : a = S.inf b ↔ (∀ k ∈ S, a ≤ b k) ∧ ¬ (∀ k ∈ S, a < b k) := by
    refine ⟨fun heq ↦ ⟨fun k hk ↦ heq ▸ Finset.inf_le hk, fun hgt ↦ hstrict ⟨heq, hgt⟩⟩, ?_⟩
    rintro ⟨hall, hnot_gt⟩; push Not at hnot_gt; obtain ⟨k₀, hk₀, hbk₀⟩ := hnot_gt
    exact le_antisymm (Finset.le_inf hall) ((Finset.inf_le hk₀).trans hbk₀)
  by_cases hall : ∀ k ∈ S, a ≤ b k <;> by_cases hgt : ∀ k ∈ S, a < b k
  · have hne : a ≠ S.inf b := fun h ↦ (heq_iff.mp h).2 hgt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_left_iff.mpr fun h ↦ absurd hall h,
      ite_eq_left_iff.mpr fun h ↦ absurd hgt h]; ring
  · have heq : a = S.inf b := heq_iff.mpr ⟨hall, hgt⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, ite_eq_left_iff.mpr fun h ↦ absurd hall h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hgt]; ring
  · exact absurd (fun k hk ↦ (hgt k hk).le) hall
  · have hne : a ≠ S.inf b := fun h ↦ hall (heq_iff.mp h).1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hall,
      ite_eq_right_iff.mpr fun h ↦ absurd h hgt]; ring

/-- Initial-state / infection-time consistency kernel `ζ_i(x_i^(0), t_i)`. -/
def zetaNode (x0i : Finset CascadeProcess) (ti : CascadeProcess → ℕ∞) : ℝ :=
  (if x0i = ∅ ∧ 0 < ti .procA ∧ 0 < ti .procB then 1 else 0) +
  (if x0i = {.procA} ∧ ti .procA = 0 ∧ 0 < ti .procB then 1 else 0) +
  (if x0i = {.procB} ∧ ti .procB = 0 ∧ 0 < ti .procA then 1 else 0) +
  (if x0i = {.procA, .procB} ∧ ti .procA = 0 ∧ ti .procB = 0 then 1 else 0)
/-- Unapplied definitional equality for `zetaNode`. -/
theorem zetaNode_def :
    zetaNode = fun (x0i : Finset CascadeProcess) (ti : CascadeProcess → ℕ∞) ↦
      (if x0i = ∅ ∧ 0 < ti .procA ∧ 0 < ti .procB then 1 else 0) +
      (if x0i = {.procA} ∧ ti .procA = 0 ∧ 0 < ti .procB then 1 else 0) +
      (if x0i = {.procB} ∧ ti .procB = 0 ∧ 0 < ti .procA then 1 else 0) +
      (if x0i = {.procA, .procB} ∧ ti .procA = 0 ∧ ti .procB = 0 then 1 else 0) := by rfl
/-- Four-indicator sum formula for `zetaNode`. -/
theorem zetaNode_sum_eq (x0i : Finset CascadeProcess) (ti : CascadeProcess → ℕ∞) :
    zetaNode x0i ti =
      (if x0i = ∅ ∧ 0 < ti .procA ∧ 0 < ti .procB then 1 else 0) +
      (if x0i = {.procA} ∧ ti .procA = 0 ∧ 0 < ti .procB then 1 else 0) +
      (if x0i = {.procB} ∧ ti .procB = 0 ∧ 0 < ti .procA then 1 else 0) +
      (if x0i = {.procA, .procB} ∧ ti .procA = 0 ∧ ti .procB = 0 then 1 else 0) := by rfl
/-- Product characterization of `zetaNode` across `CascadeProcess`. -/
@[simp] theorem zetaNode_eq_prod (x0i : Finset CascadeProcess) (ti : CascadeProcess → ℕ∞) :
    zetaNode x0i ti = ∏ I : CascadeProcess, if (I ∈ x0i ↔ ti I = 0) then 1 else 0 := by
  rw [zetaNode_sum_eq, CascadeProcess.prod_univ]
  have hx0 : x0i = ∅ ∨ x0i = {.procA} ∨ x0i = {.procB} ∨ x0i = {.procA, .procB} := by
    by_cases ha : .procA ∈ x0i <;> by_cases hb : .procB ∈ x0i
    · right; right; right; ext I; cases I <;> simp [ha, hb]
    · right; left; ext I; cases I <;> simp [ha, hb]
    · right; right; left; ext I; cases I <;> simp [ha, hb]
    · left; ext I; cases I <;> simp [ha, hb]
  have h1 : (∅ : Finset CascadeProcess) ≠ {.procA, .procB} := by decide
  have h2 : ({.procA} : Finset CascadeProcess) ≠ {.procA, .procB} := by decide
  have h3 : ({.procB} : Finset CascadeProcess) ≠ {.procA, .procB} := by decide
  have h4 : ({.procA, .procB} : Finset CascadeProcess) ≠ {.procA} := by decide
  have h5 : ({.procA, .procB} : Finset CascadeProcess) ≠ {.procB} := by decide
  rcases hx0 with rfl | rfl | rfl | rfl <;>
    by_cases ha0 : ti .procA = 0 <;> by_cases hb0 : ti .procB = 0 <;>
    simp [pos_iff_ne_zero, ha0, hb0, h1, h2, h3, h4, h5]
/-- Nonnegativity of `zetaNode`. -/
theorem zetaNode_nonneg (x0i : Finset CascadeProcess) (ti : CascadeProcess → ℕ∞) :
    0 ≤ zetaNode x0i ti := by
  rw [zetaNode_eq_prod]; refine Finset.prod_nonneg fun _ _ ↦ ?_; split_ifs <;> norm_num

/-- Ternary incoming-edge consistency kernel `ψ_{→ i}^I` on integer relative-timing signs. -/
noncomputable def psiInProcFull {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : V) (tiI : ℕ∞) (sIn : G.Dart → ℤ) : ℝ := by
  classical
  exact (if tiI = 0 then 1 else 0) +
    (if 0 < tiI then 1 else 0) *
      ((∏ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.snd = i),
          if 0 ≤ sIn e then (1 : ℝ) else 0) -
       (∏ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.snd = i),
          if sIn e = 1 then (1 : ℝ) else 0))
/-- Unapplied definitional equality for `psiInProcFull`. -/
theorem psiInProcFull_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) :
    psiInProcFull G i = fun tiI sIn ↦
      (if tiI = 0 then 1 else 0) + (if 0 < tiI then 1 else 0) *
        ((∏ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.snd = i),
            if 0 ≤ sIn e then (1 : ℝ) else 0) -
         (∏ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.snd = i),
            if sIn e = 1 then (1 : ℝ) else 0)) := by
  ext tiI sIn; unfold psiInProcFull; congr 2; congr 1 <;> convert rfl
/-- Evaluation of `psiInProcFull`. -/
@[simp] theorem psiInProcFull_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) (tiI : ℕ∞) (sIn : G.Dart → ℤ) :
    psiInProcFull G i tiI sIn =
      (if tiI = 0 then 1 else 0) + (if 0 < tiI then 1 else 0) *
        ((∏ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.snd = i),
            if 0 ≤ sIn e then (1 : ℝ) else 0) -
         (∏ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.snd = i),
            if sIn e = 1 then (1 : ℝ) else 0)) :=
  congrFun (congrFun (psiInProcFull_def G i) tiI) sIn

/-- Binary `{0, 1}` incoming-edge consistency kernel `ψ_{→ i}^I`. -/
noncomputable def psiInProc {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : V) (tiI : ℕ∞) (s : G.Dart → CascadeProcess → Fin 2) (I : CascadeProcess) : ℝ := by
  classical
  exact (if tiI = 0 then 1 else 0) + (if 0 < tiI then 1 else 0) *
    (1 - ∏ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.snd = i), if s e I = 1 then (1 : ℝ) else 0)
/-- Unapplied definitional equality for `psiInProc`. -/
theorem psiInProc_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) :
    psiInProc G i = fun tiI s I ↦
      (if tiI = 0 then 1 else 0) + (if 0 < tiI then 1 else 0) *
        (1 - ∏ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.snd = i),
          if s e I = 1 then (1 : ℝ) else 0) := by
  ext tiI s I; unfold psiInProc; congr 3; convert rfl
/-- Evaluation of `psiInProc`. -/
@[simp] theorem psiInProc_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) (tiI : ℕ∞)
    (s : G.Dart → CascadeProcess → Fin 2) (I : CascadeProcess) :
    psiInProc G i tiI s I =
      (if tiI = 0 then 1 else 0) + (if 0 < tiI then 1 else 0) *
        (1 - ∏ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.snd = i),
          if s e I = 1 then (1 : ℝ) else 0) :=
  congrFun (congrFun (congrFun (psiInProc_def G i) tiI) s) I

/-- Equivalence between `psiInProc` on `Fin 2` and `psiInProcFull` on `{0, 1} ⊆ ℤ`. -/
theorem psiInProc_eq_psiInProcFull {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : V) (tiI : ℕ∞) (s : G.Dart → CascadeProcess → Fin 2) (I : CascadeProcess) :
    psiInProc G i tiI s I = psiInProcFull G i tiI (fun e ↦ ((s e I).val : ℤ)) := by
  classical
  rw [psiInProc_apply, psiInProcFull_apply]; congr 2
  have h1 : (∏ e ∈ Finset.univ.filter (fun e : G.Dart ↦ e.snd = i),
      if (0 : ℤ) ≤ ((s e I).val : ℤ) then (1 : ℝ) else 0) = 1 :=
    Finset.prod_eq_one fun e _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Nat.cast_nonneg _) h
  rw [h1]; congr 1
  have hfin2 : ∀ u : Fin 2, ((u.val : ℤ) = 1) ↔ u = 1 := by decide
  exact Finset.prod_congr rfl fun e _ ↦ by simp [hfin2 (s e I)]
/-- `psiInProc` depends on `s` only through incoming darts `e` with `e.snd = i`. -/
theorem psiInProc_congr {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V) (tiI : ℕ∞)
    {s₁ s₂ : G.Dart → CascadeProcess → Fin 2} {I : CascadeProcess}
    (hs : ∀ e : G.Dart, e.snd = i → s₁ e I = s₂ e I) :
    psiInProc G i tiI s₁ I = psiInProc G i tiI s₂ I := by
  classical
  rw [psiInProc_apply, psiInProc_apply]
  congr 3
  exact Finset.prod_congr rfl fun e he ↦ by
    rw [hs e (Finset.mem_filter.mp he).2]
/-- Nonnegativity of `psiInProc`. -/
theorem psiInProc_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : V) (tiI : ℕ∞) (s : G.Dart → CascadeProcess → Fin 2) (I : CascadeProcess) :
    0 ≤ psiInProc G i tiI s I := by
  classical
  rw [psiInProc_apply, Finset.prod_boole]
  refine add_nonneg (by split_ifs <;> norm_num) (mul_nonneg (by split_ifs <;> norm_num) ?_)
  split_ifs <;> norm_num

/-- Node incoming-edge consistency kernel `ψ_{→ i}(t_i, {s_{k → i}})`. -/
noncomputable def psiIn {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : V) (ti : CascadeProcess → ℕ∞) (s : G.Dart → CascadeProcess → Fin 2) : ℝ :=
  ∏ I : CascadeProcess, psiInProc G i (ti I) s I
/-- Unapplied definitional equality for `psiIn`. -/
theorem psiIn_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    psiIn G = fun i ti s ↦ ∏ I : CascadeProcess, psiInProc G i (ti I) s I := by rfl
/-- Evaluation of `psiIn`. -/
@[simp] theorem psiIn_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : V) (ti : CascadeProcess → ℕ∞) (s : G.Dart → CascadeProcess → Fin 2) :
    psiIn G i ti s = ∏ I : CascadeProcess, psiInProc G i (ti I) s I := by rfl
/-- `psiIn` depends on `s` only through incoming darts `e` with `e.snd = i`. -/
theorem psiIn_congr {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V)
    (ti : CascadeProcess → ℕ∞) {s₁ s₂ : G.Dart → CascadeProcess → Fin 2}
    (hs : ∀ e : G.Dart, e.snd = i → s₁ e = s₂ e) :
    psiIn G i ti s₁ = psiIn G i ti s₂ := by
  rw [psiIn_apply, psiIn_apply]
  exact Finset.prod_congr rfl fun I _ ↦
    psiInProc_congr G i (ti I) fun e he ↦ congrFun (hs e he) I
/-- Nonnegativity of `psiIn`. -/
theorem psiIn_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : V) (ti : CascadeProcess → ℕ∞) (s : G.Dart → CascadeProcess → Fin 2) :
    0 ≤ psiIn G i ti s := by
  rw [psiIn_apply]; exact Finset.prod_nonneg fun I _ ↦ psiInProc_nonneg G i (ti I) s I

/-- Single-process directed-edge factor `ψ_{i → j}^I(t_i^I, s_{i → j}^I; t_j^I, t_j^J)`. -/
noncomputable def psiDirProc {V : Type*} {G : SimpleGraph V}
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (e : G.Dart) (I : CascadeProcess)
    (tiI : ℕ∞) (seI : Fin 2) (tjI tjJ : ℕ∞) : ℝ :=
  if tjI < ⊤ ∧ seI = 1 ∧ tiI < tjJ then 1 - (if tiI < tjI then 1 else 0) * lam e I false
  else if tjI < ⊤ ∧ seI = 1 ∧ tjJ ≤ tiI then 1 - (if tiI < tjI then 1 else 0) * lam e I true
  else if tjI < ⊤ ∧ seI = 0 ∧ tiI < tjJ then (if tiI + 1 = tjI then 1 else 0) * lam e I false
  else if tjI < ⊤ ∧ seI = 0 ∧ tjJ ≤ tiI then (if tiI + 1 = tjI then 1 else 0) * lam e I true
  else if tjI = ⊤ ∧ seI = 0 ∧ tiI < tjJ then 1 - (if tiI < ⊤ then 1 else 0) * lam e I false
  else if tjI = ⊤ ∧ seI = 0 ∧ tjJ ≤ tiI then 1 - (if tiI < ⊤ then 1 else 0) * lam e I true
  else 0
/-- Unapplied definitional equality for `psiDirProc`. -/
theorem psiDirProc_def {V : Type*} {G : SimpleGraph V}
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (e : G.Dart) (I : CascadeProcess) :
    psiDirProc lam e I = fun tiI seI tjI tjJ ↦
      if tjI < ⊤ ∧ seI = 1 ∧ tiI < tjJ then 1 - (if tiI < tjI then 1 else 0) * lam e I false
      else if tjI < ⊤ ∧ seI = 1 ∧ tjJ ≤ tiI then 1 - (if tiI < tjI then 1 else 0) * lam e I true
      else if tjI < ⊤ ∧ seI = 0 ∧ tiI < tjJ then (if tiI + 1 = tjI then 1 else 0) * lam e I false
      else if tjI < ⊤ ∧ seI = 0 ∧ tjJ ≤ tiI then (if tiI + 1 = tjI then 1 else 0) * lam e I true
      else if tjI = ⊤ ∧ seI = 0 ∧ tiI < tjJ then 1 - (if tiI < ⊤ then 1 else 0) * lam e I false
      else if tjI = ⊤ ∧ seI = 0 ∧ tjJ ≤ tiI then 1 - (if tiI < ⊤ then 1 else 0) * lam e I true
      else 0 := by rfl
/-- Seven-case piecewise formula for `psiDirProc`. -/
theorem psiDirProc_apply {V : Type*} {G : SimpleGraph V}
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (e : G.Dart) (I : CascadeProcess)
    (tiI : ℕ∞) (seI : Fin 2) (tjI tjJ : ℕ∞) :
    psiDirProc lam e I tiI seI tjI tjJ =
      if tjI < ⊤ ∧ seI = 1 ∧ tiI < tjJ then 1 - (if tiI < tjI then 1 else 0) * lam e I false
      else if tjI < ⊤ ∧ seI = 1 ∧ tjJ ≤ tiI then 1 - (if tiI < tjI then 1 else 0) * lam e I true
      else if tjI < ⊤ ∧ seI = 0 ∧ tiI < tjJ then (if tiI + 1 = tjI then 1 else 0) * lam e I false
      else if tjI < ⊤ ∧ seI = 0 ∧ tjJ ≤ tiI then (if tiI + 1 = tjI then 1 else 0) * lam e I true
      else if tjI = ⊤ ∧ seI = 0 ∧ tiI < tjJ then 1 - (if tiI < ⊤ then 1 else 0) * lam e I false
      else if tjI = ⊤ ∧ seI = 0 ∧ tjJ ≤ tiI then 1 - (if tiI < ⊤ then 1 else 0) * lam e I true
      else 0 := by rfl
/-- Nonnegativity of `psiDirProc` when edge transmission probabilities lie in `[0, 1]`. -/
theorem psiDirProc_nonneg {V : Type*} {G : SimpleGraph V}
    {lam : G.Dart → CascadeProcess → Bool → ℝ} {e : G.Dart} {I : CascadeProcess}
    (hlam : ∀ b, lam e I b ∈ Set.Icc 0 1)
    (tiI : ℕ∞) (seI : Fin 2) (tjI tjJ : ℕ∞) :
    0 ≤ psiDirProc lam e I tiI seI tjI tjJ := by
  have hf0 := (hlam false).1; have hf1 := (hlam false).2
  have ht0 := (hlam true).1; have ht1 := (hlam true).2
  rw [psiDirProc_apply]
  split_ifs <;> linarith

/-- Directed-edge factor `ψ_{i → j}(t_i, s_{i → j}; t_j)`. -/
noncomputable def psiDir {V : Type*} {G : SimpleGraph V}
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (e : G.Dart)
    (ti : CascadeProcess → ℕ∞) (se : CascadeProcess → Fin 2) (tj : CascadeProcess → ℕ∞) : ℝ :=
  ∏ I : CascadeProcess, psiDirProc lam e I (ti I) (se I) (tj I) (tj I.other)
/-- Unapplied definitional equality for `psiDir`. -/
theorem psiDir_def {V : Type*} {G : SimpleGraph V}
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (e : G.Dart) :
    psiDir lam e = fun ti se tj ↦
      ∏ I : CascadeProcess, psiDirProc lam e I (ti I) (se I) (tj I) (tj I.other) := by rfl
/-- Evaluation of `psiDir`. -/
@[simp] theorem psiDir_apply {V : Type*} {G : SimpleGraph V}
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (e : G.Dart)
    (ti : CascadeProcess → ℕ∞) (se : CascadeProcess → Fin 2) (tj : CascadeProcess → ℕ∞) :
    psiDir lam e ti se tj =
      ∏ I : CascadeProcess, psiDirProc lam e I (ti I) (se I) (tj I) (tj I.other) := by rfl
/-- Nonnegativity of `psiDir` when edge transmission probabilities lie in `[0, 1]`. -/
theorem psiDir_nonneg {V : Type*} {G : SimpleGraph V}
    {lam : G.Dart → CascadeProcess → Bool → ℝ} {e : G.Dart}
    (hlam : ∀ I b, lam e I b ∈ Set.Icc 0 1)
    (ti : CascadeProcess → ℕ∞) (se : CascadeProcess → Fin 2) (tj : CascadeProcess → ℕ∞) :
    0 ≤ psiDir lam e ti se tj := by
  rw [psiDir_apply]
  exact Finset.prod_nonneg fun I _ ↦
    psiDirProc_nonneg (hlam I) (ti I) (se I) (tj I) (tj I.other)

private noncomputable def psiPairAux {V : Type*} (G : SimpleGraph V)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (t : V → CascadeProcess → ℕ∞)
    (s : G.Dart → CascadeProcess → Fin 2) (i j : V) : ℝ := by
  classical
  exact if hij : G.Adj i j then
    psiDir lam ⟨(i, j), hij⟩ (t i) (s ⟨(i, j), hij⟩) (t j) *
      psiDir lam ⟨(j, i), hij.symm⟩ (t j) (s ⟨(j, i), hij.symm⟩) (t i)
  else 0

private theorem psiPairAux_symm {V : Type*} (G : SimpleGraph V)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (t : V → CascadeProcess → ℕ∞)
    (s : G.Dart → CascadeProcess → Fin 2) (i j : V) :
    psiPairAux G lam t s i j = psiPairAux G lam t s j i := by
  unfold psiPairAux
  split_ifs with hij hji hji2
  · exact mul_comm _ _
  · exact absurd hij.symm hji
  · exact absurd hji2.symm hij
  · rfl

/-- Undirected-edge factor `ψ_{i ↔ j} = ψ_{i → j} * ψ_{j → i}` lifted to `G.edgeSet`. -/
noncomputable def psiUndirEdge {V : Type*} (G : SimpleGraph V)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (t : V → CascadeProcess → ℕ∞)
    (s : G.Dart → CascadeProcess → Fin 2) (u : G.edgeSet) : ℝ :=
  Sym2.lift ⟨psiPairAux G lam t s, psiPairAux_symm G lam t s⟩ u.1
/-- Evaluation of `psiUndirEdge` on an adjacent vertex pair `s(i, j)`. -/
@[simp] theorem psiUndirEdge_mk {V : Type*} (G : SimpleGraph V)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (t : V → CascadeProcess → ℕ∞)
    (s : G.Dart → CascadeProcess → Fin 2) {i j : V} (hij : G.Adj i j) :
    psiUndirEdge G lam t s ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ =
      psiDir lam ⟨(i, j), hij⟩ (t i) (s ⟨(i, j), hij⟩) (t j) *
        psiDir lam ⟨(j, i), hij.symm⟩ (t j) (s ⟨(j, i), hij.symm⟩) (t i) := by
  change psiPairAux G lam t s i j = _; unfold psiPairAux; simp [hij]
/-- Evaluation of `psiUndirEdge` on the undirected edge of a dart `e`. -/
@[simp] theorem psiUndirEdge_dart {V : Type*} (G : SimpleGraph V)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (t : V → CascadeProcess → ℕ∞)
    (s : G.Dart → CascadeProcess → Fin 2) (e : G.Dart) :
    psiUndirEdge G lam t s ⟨e.edge, e.edge_mem⟩ =
      psiDir lam e (t e.fst) (s e) (t e.snd) *
        psiDir lam e.symm (t e.snd) (s e.symm) (t e.fst) := by
  rcases e with ⟨⟨i, j⟩, hij⟩; exact psiUndirEdge_mk G lam t s hij
/-- `psiUndirEdge` depends only on the endpoints of `u` and the two darts over `u`. -/
theorem psiUndirEdge_congr {V : Type*} (G : SimpleGraph V)
    (lam : G.Dart → CascadeProcess → Bool → ℝ)
    {t₁ t₂ : V → CascadeProcess → ℕ∞} {s₁ s₂ : G.Dart → CascadeProcess → Fin 2}
    (u : G.edgeSet) (ht : ∀ v, v ∈ u.1 → t₁ v = t₂ v)
    (hs : ∀ e : G.Dart, e.edge = u.1 → s₁ e = s₂ e) :
    psiUndirEdge G lam t₁ s₁ u = psiUndirEdge G lam t₂ s₂ u := by
  rcases u with ⟨q, hq⟩
  induction q using Sym2.ind with
  | _ i j =>
    have hij : G.Adj i j := G.mem_edgeSet.mp hq
    have hti : t₁ i = t₂ i := ht i (Sym2.mem_mk_left i j)
    have htj : t₁ j = t₂ j := ht j (Sym2.mem_mk_right i j)
    have hs1 : s₁ ⟨(i, j), hij⟩ = s₂ ⟨(i, j), hij⟩ := hs ⟨(i, j), hij⟩ rfl
    have hs2 : s₁ ⟨(j, i), hij.symm⟩ = s₂ ⟨(j, i), hij.symm⟩ :=
      hs ⟨(j, i), hij.symm⟩ (Sym2.eq_swap)
    rw [show (⟨s(i, j), hq⟩ : G.edgeSet) = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ from rfl,
      psiUndirEdge_mk G lam t₁ s₁ hij, psiUndirEdge_mk G lam t₂ s₂ hij, hti, htj, hs1, hs2]
/-- Nonnegativity of `psiUndirEdge` when edge transmission probabilities lie in `[0, 1]`. -/
theorem psiUndirEdge_nonneg {V : Type*} (G : SimpleGraph V)
    {lam : G.Dart → CascadeProcess → Bool → ℝ} (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (t : V → CascadeProcess → ℕ∞) (s : G.Dart → CascadeProcess → Fin 2)
    (u : G.edgeSet) :
    0 ≤ psiUndirEdge G lam t s u := by
  rcases u with ⟨q, hq⟩
  induction q using Sym2.ind with
  | _ i j =>
    have hij : G.Adj i j := G.mem_edgeSet.mp hq
    rw [show (⟨s(i, j), hq⟩ : G.edgeSet) = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ from rfl,
      psiUndirEdge_mk G lam t s hij]
    exact mul_nonneg (psiDir_nonneg (hlam _) _ _ _) (psiDir_nonneg (hlam _) _ _ _)

/-! ### 2. Bounded Time Domains, Reduced Observation Supports, and Global Factorizations -/

/-- Parametric bounded infection-time type `{0, 1, ..., N - 1, ∞}` modeled as `Option (Fin N)`. -/
abbrev BoundedTime (N : ℕ) : Type := Option (Fin N)

/-- Embedding of `BoundedTime N` into `ℕ∞` sending `none ↦ ⊤` and `some k ↦ (k.val : ℕ∞)`. -/
def BoundedTime.toENat {N : ℕ} : BoundedTime N → ℕ∞ | none => ⊤ | some k => (k.val : ℕ∞)
/-- Unapplied definitional equality for `BoundedTime.toENat`. -/
theorem BoundedTime.toENat_def {N : ℕ} :
    (@BoundedTime.toENat N) = fun x ↦ match x with | none => ⊤ | some k => (k.val : ℕ∞) := by rfl

/-- `none` represents `⊤ = ∞` in `BoundedTime`. -/
@[simp] theorem BoundedTime.toENat_none {N : ℕ} : BoundedTime.toENat (N := N) none = ⊤ := by rfl

/-- `some k` represents `(k.val : ℕ∞)` in `BoundedTime`. -/
@[simp] theorem BoundedTime.toENat_some {N : ℕ} (k : Fin N) :
    BoundedTime.toENat (some k) = (k.val : ℕ∞) := by rfl
/-- Injectivity of `BoundedTime.toENat`. -/
theorem BoundedTime.toENat_injective (N : ℕ) : Function.Injective (@BoundedTime.toENat N) := by
  rintro (_ | x) (_ | y) h
  · rfl
  · exact absurd h.symm (ENat.natCast_ne_top _)
  · exact absurd h (ENat.natCast_ne_top _)
  · exact congrArg some (Fin.ext (Nat.cast_injective h))
/-- Every element of `BoundedTime N` satisfies `toENat ≤ N ∨ toENat = ⊤`. -/
theorem BoundedTime.toENat_le_or_eq_top {N : ℕ} (x : BoundedTime N) :
    BoundedTime.toENat x ≤ (N : ℕ∞) ∨ BoundedTime.toENat x = ⊤ := by
  rcases x with _ | k
  · exact Or.inr rfl
  · exact Or.inl (Nat.cast_le.mpr k.isLt.le)
/-- Cardinality of `BoundedTime N` is `N + 1`. -/
theorem card_boundedTime (N : ℕ) : Fintype.card (BoundedTime N) = N + 1 := by
  simp [BoundedTime]

/-- Exact infection-time support `𝒯 = {0, 1, ..., |V| - 1, ∞}`. -/
abbrev SmallTime (V : Type*) [Fintype V] : Type := BoundedTime (Fintype.card V)

/-- Truncated infection-time support `𝒯' = {0, 1, ..., T_max, ∞}`. -/
abbrev TruncTime (T_max : ℕ) : Type := BoundedTime (T_max + 1)

/-- Parametric reduced observation-time domain `[wMin, (N - 1) ∧ wMax] ∪ {†}`. -/
abbrev ReducedObsTime (wMin : ℕ) (wMax : ℕ∞) (N : ℕ) : Type :=
  Option {w : ℕ // w ∈ (Finset.Ico wMin N).filter (fun w : ℕ ↦ (w : ℕ∞) ≤ wMax)}

/-- Exact reduced observation-time domain `𝒲_1` at threshold `N = |V|`. -/
abbrev SmallObsTime (V : Type*) [Fintype V] (wMin : ℕ) (wMax : ℕ∞) : Type :=
  ReducedObsTime wMin wMax (Fintype.card V)

/-- Truncated reduced observation-time domain `𝒲_2` at threshold `N = T_max + 1`. -/
abbrev TruncObsTime (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ) : Type :=
  ReducedObsTime wMin wMax (T_max + 1)

/-- Reduced observation-time prior (`f̲_W` at `N = |V|`, `f'_W` at `N = T_max + 1`). -/
noncomputable def reducedObsPrior (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (N : ℕ) :
    ReducedObsTime wMin wMax N → ℝ
  | some w => fW w.1
  | none => ∑' w : {w : ℕ // wMin ≤ w ∧ N ≤ w ∧ (w : ℕ∞) ≤ wMax}, fW w.1
/-- Unapplied definitional equality for `reducedObsPrior`. -/
theorem reducedObsPrior_def (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (N : ℕ) :
    reducedObsPrior fW wMin wMax N = fun u ↦ match u with
      | some w => fW w.1
      | none => ∑' w : {w : ℕ // wMin ≤ w ∧ N ≤ w ∧ (w : ℕ∞) ≤ wMax}, fW w.1 := by rfl
/-- Evaluation of `reducedObsPrior` at a finite observation time `some w`. -/
@[simp] theorem reducedObsPrior_some (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (N : ℕ)
    (w : {w : ℕ // w ∈ (Finset.Ico wMin N).filter (fun w : ℕ ↦ (w : ℕ∞) ≤ wMax)}) :
    reducedObsPrior fW wMin wMax N (some w) = fW w.1 := by rfl
/-- Evaluation of `reducedObsPrior` at the tail symbol `none` (`†`). -/
@[simp] theorem reducedObsPrior_none (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (N : ℕ) :
    reducedObsPrior fW wMin wMax N none =
      ∑' w : {w : ℕ // wMin ≤ w ∧ N ≤ w ∧ (w : ℕ∞) ≤ wMax}, fW w.1 := by rfl

/-- When `fW` vanishes below `wMin`, the tail mass `reducedObsPrior ... none` equals the sum over
all `{w : ℕ // N ≤ w ∧ (w : ℕ∞) ≤ wMax}`. -/
theorem reducedObsPrior_none_eq_tsum_ge {fW : ℕ → ℝ} {wMin : ℕ} (wMax : ℕ∞) (N : ℕ)
    (hzero : ∀ w < wMin, fW w = 0) :
    reducedObsPrior fW wMin wMax N none =
      ∑' w : {w : ℕ // N ≤ w ∧ (w : ℕ∞) ≤ wMax}, fW w.1 := by
  rw [reducedObsPrior_none]
  change (∑' w : ↑{w : ℕ | wMin ≤ w ∧ N ≤ w ∧ (w : ℕ∞) ≤ wMax}, fW w.1) =
    ∑' w : ↑{w : ℕ | N ≤ w ∧ (w : ℕ∞) ≤ wMax}, fW w.1
  rw [tsum_subtype, tsum_subtype]; congr 1; ext w
  by_cases hw : wMin ≤ w <;> simp [Set.indicator, hw, fun h : ¬ wMin ≤ w ↦ hzero w (not_le.mp h)]
/-- Nonnegativity of `reducedObsPrior` when `fW` is pointwise nonnegative. -/
theorem reducedObsPrior_nonneg {fW : ℕ → ℝ} (hfW : ∀ w, 0 ≤ fW w)
    (wMin : ℕ) (wMax : ℕ∞) (N : ℕ) (w : ReducedObsTime wMin wMax N) :
    0 ≤ reducedObsPrior fW wMin wMax N w := by
  rcases w with _ | u
  · rw [reducedObsPrior_none]; exact tsum_nonneg fun v ↦ hfW v.1
  · rw [reducedObsPrior_some]; exact hfW u.1

/-- Reduced observation consistency kernel (`γ̲_i` at `N = |V|`, `γ'_i` at `N = T_max + 1`). -/
noncomputable def reducedGamma {V : Type*}
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    {wMin : ℕ} {wMax : ℕ∞} (N : ℕ) (i : V) (w : ReducedObsTime wMin wMax N)
    (ti : CascadeProcess → ℕ∞) (xTilde_i : Finset CascadeProcess) : ℝ :=
  match w with | some u => gammaObs fObs i u.1 ti xTilde_i | none => gammaObs fObs i N ti xTilde_i
/-- Unapplied definitional equality for `reducedGamma`. -/
theorem reducedGamma_def {V : Type*}
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (wMin : ℕ) (wMax : ℕ∞) (N : ℕ) :
    reducedGamma fObs (wMin := wMin) (wMax := wMax) N = fun i w ti xTilde_i ↦ match w with
      | some u => gammaObs fObs i u.1 ti xTilde_i
      | none => gammaObs fObs i N ti xTilde_i := by rfl
/-- Evaluation of `reducedGamma` at `some u`. -/
@[simp] theorem reducedGamma_some {V : Type*}
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    {wMin : ℕ} {wMax : ℕ∞} (N : ℕ) (i : V)
    (u : {w : ℕ // w ∈ (Finset.Ico wMin N).filter (fun w : ℕ ↦ (w : ℕ∞) ≤ wMax)})
    (ti : CascadeProcess → ℕ∞) (xTilde_i : Finset CascadeProcess) :
    reducedGamma fObs N i (some u) ti xTilde_i = gammaObs fObs i u.1 ti xTilde_i := by rfl
/-- Evaluation of `reducedGamma` at `none` (`†`). -/
@[simp] theorem reducedGamma_none {V : Type*}
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (wMin : ℕ) (wMax : ℕ∞) (N : ℕ) (i : V)
    (ti : CascadeProcess → ℕ∞) (xTilde_i : Finset CascadeProcess) :
    reducedGamma fObs N i (none : ReducedObsTime wMin wMax N) ti xTilde_i =
      gammaObs fObs i N ti xTilde_i := by rfl
/-- Nonnegativity of `reducedGamma` when single-node observation kernels are nonnegative. -/
theorem reducedGamma_nonneg {V : Type*}
    {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ}
    (hfObs : ∀ i x y, 0 ≤ fObs i x y) {wMin : ℕ} {wMax : ℕ∞} (N : ℕ) (i : V)
    (w : ReducedObsTime wMin wMax N) (ti : CascadeProcess → ℕ∞)
    (xTilde_i : Finset CascadeProcess) :
    0 ≤ reducedGamma fObs N i w ti xTilde_i := by
  rcases w with _ | u
  · rw [reducedGamma_none]; exact gammaObs_nonneg hfObs i N ti xTilde_i
  · rw [reducedGamma_some]; exact gammaObs_nonneg hfObs i u.1 ti xTilde_i

/-- Inflated node factor `f_i = ζ_i γ̲_i ψ_{→ i}` for small problem instances. -/
noncomputable def smallNodeFactor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    {wMin : ℕ} {wMax : ℕ∞} (xTilde : V → Finset CascadeProcess)
    (i : V) (w : SmallObsTime V wMin wMax) (x0i : Finset CascadeProcess)
    (ti : CascadeProcess → SmallTime V) (s : G.Dart → CascadeProcess → Fin 2) : ℝ :=
  let tiE := fun I ↦ BoundedTime.toENat (ti I)
  zetaNode x0i tiE * reducedGamma fObs (Fintype.card V) i w tiE (xTilde i) * psiIn G i tiE s
/-- Unapplied definitional equality for `smallNodeFactor`. -/
theorem smallNodeFactor_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (wMin : ℕ) (wMax : ℕ∞) (xTilde : V → Finset CascadeProcess) :
    smallNodeFactor G fObs (wMin := wMin) (wMax := wMax) xTilde = fun i w x0i ti s ↦
      let tiE := fun I ↦ BoundedTime.toENat (ti I)
      zetaNode x0i tiE * reducedGamma fObs (Fintype.card V) i w tiE (xTilde i) *
        psiIn G i tiE s := by rfl
/-- Evaluation of `smallNodeFactor`. -/
@[simp] theorem smallNodeFactor_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    {wMin : ℕ} {wMax : ℕ∞} (xTilde : V → Finset CascadeProcess)
    (i : V) (w : SmallObsTime V wMin wMax) (x0i : Finset CascadeProcess)
    (ti : CascadeProcess → SmallTime V) (s : G.Dart → CascadeProcess → Fin 2) :
    smallNodeFactor G fObs xTilde i w x0i ti s =
      zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I)) *
        reducedGamma fObs (Fintype.card V) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        psiIn G i (fun I ↦ BoundedTime.toENat (ti I)) s := by rfl
/-- `smallNodeFactor` depends on `s` only through incoming darts `e` with `e.snd = i`. -/
theorem smallNodeFactor_congr {V : Type*} [Fintype V] (G : SimpleGraph V)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    {wMin : ℕ} {wMax : ℕ∞} (xTilde : V → Finset CascadeProcess)
    (i : V) (w : SmallObsTime V wMin wMax) (x0i : Finset CascadeProcess)
    (ti : CascadeProcess → SmallTime V) {s₁ s₂ : G.Dart → CascadeProcess → Fin 2}
    (hs : ∀ e : G.Dart, e.snd = i → s₁ e = s₂ e) :
    smallNodeFactor G fObs xTilde i w x0i ti s₁ =
      smallNodeFactor G fObs xTilde i w x0i ti s₂ := by
  rw [smallNodeFactor_apply, smallNodeFactor_apply, psiIn_congr G i _ hs]
/-- Nonnegativity of `smallNodeFactor` when single-node observation kernels are nonnegative. -/
theorem smallNodeFactor_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ}
    (hfObs : ∀ i x y, 0 ≤ fObs i x y) {wMin : ℕ} {wMax : ℕ∞}
    (xTilde : V → Finset CascadeProcess) (i : V) (w : SmallObsTime V wMin wMax)
    (x0i : Finset CascadeProcess) (ti : CascadeProcess → SmallTime V)
    (s : G.Dart → CascadeProcess → Fin 2) :
    0 ≤ smallNodeFactor G fObs xTilde i w x0i ti s := by
  rw [smallNodeFactor_apply]
  exact mul_nonneg
    (mul_nonneg (zetaNode_nonneg _ _) (reducedGamma_nonneg hfObs _ _ _ _ _))
    (psiIn_nonneg G i _ s)

/-- Exact global factorized function `Γ` for small problem instances. -/
noncomputable def globalGamma {V : Type*} [Fintype V] (G : SimpleGraph V)
    (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (fX0 : (V → Finset CascadeProcess) → ℝ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) (w : SmallObsTime V wMin wMax)
    (x0 : V → Finset CascadeProcess) (t : V → CascadeProcess → SmallTime V)
    (s : G.Dart → CascadeProcess → Fin 2) : ℝ := by
  classical
  exact reducedObsPrior fW wMin wMax (Fintype.card V) w * fX0 x0 *
    (∏ i : V, smallNodeFactor G fObs xTilde i w (x0 i) (t i) s) *
    (∏ u : G.edgeSet, psiUndirEdge G lam (fun i I ↦ BoundedTime.toENat (t i I)) s u)
/-- Unapplied definitional equality for `globalGamma`. -/
theorem globalGamma_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (fX0 : (V → Finset CascadeProcess) → ℝ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) :
    globalGamma G fW wMin wMax fX0 lam fObs xTilde = fun w x0 t s ↦
      reducedObsPrior fW wMin wMax (Fintype.card V) w * fX0 x0 *
        (∏ i : V, smallNodeFactor G fObs xTilde i w (x0 i) (t i) s) *
        (∏ u : G.edgeSet, psiUndirEdge G lam (fun i I ↦ BoundedTime.toENat (t i I)) s u) := by
  ext w x0 t s; unfold globalGamma; congr 1; convert rfl
/-- Evaluation of `globalGamma`. -/
@[simp] theorem globalGamma_apply {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (fX0 : (V → Finset CascadeProcess) → ℝ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) (w : SmallObsTime V wMin wMax)
    (x0 : V → Finset CascadeProcess) (t : V → CascadeProcess → SmallTime V)
    (s : G.Dart → CascadeProcess → Fin 2) :
    globalGamma G fW wMin wMax fX0 lam fObs xTilde w x0 t s =
      reducedObsPrior fW wMin wMax (Fintype.card V) w * fX0 x0 *
        (∏ i : V, smallNodeFactor G fObs xTilde i w (x0 i) (t i) s) *
        (∏ u : G.edgeSet, psiUndirEdge G lam (fun i I ↦ BoundedTime.toENat (t i I)) s u) :=
  congrFun (congrFun (congrFun (congrFun
    (globalGamma_def G fW wMin wMax fX0 lam fObs xTilde) w) x0) t) s
/-- Nonnegativity of `globalGamma` when all constituent priors and kernels are nonnegative. -/
theorem globalGamma_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    {fW : ℕ → ℝ} (hfW : ∀ w, 0 ≤ fW w) (wMin : ℕ) (wMax : ℕ∞)
    {fX0 : (V → Finset CascadeProcess) → ℝ} (hfX0 : ∀ x0, 0 ≤ fX0 x0)
    {lam : G.Dart → CascadeProcess → Bool → ℝ} (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ}
    (hfObs : ∀ i x y, 0 ≤ fObs i x y)
    (xTilde : V → Finset CascadeProcess) (w : SmallObsTime V wMin wMax)
    (x0 : V → Finset CascadeProcess) (t : V → CascadeProcess → SmallTime V)
    (s : G.Dart → CascadeProcess → Fin 2) :
    0 ≤ globalGamma G fW wMin wMax fX0 lam fObs xTilde w x0 t s := by
  classical
  rw [globalGamma_apply]
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (hfX0 x0)) ?_) ?_
  · exact reducedObsPrior_nonneg hfW wMin wMax (Fintype.card V) w
  · exact Finset.prod_nonneg fun i _ ↦ smallNodeFactor_nonneg G hfObs xTilde i w (x0 i) (t i) s
  · exact Finset.prod_nonneg fun u _ ↦ psiUndirEdge_nonneg G hlam _ s u

/-- Inflated node factor `f'_i = f_{X_i^(0)} ζ_i γ'_i ψ_{→ i}` for large problem instances. -/
noncomputable def truncNodeFactor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (fX0_node : V → Finset CascadeProcess → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    {wMin : ℕ} {wMax : ℕ∞} (T_max : ℕ) (xTilde : V → Finset CascadeProcess)
    (i : V) (w : TruncObsTime wMin wMax T_max) (x0i : Finset CascadeProcess)
    (ti : CascadeProcess → TruncTime T_max) (s : G.Dart → CascadeProcess → Fin 2) : ℝ :=
  let tiE := fun I ↦ BoundedTime.toENat (ti I)
  fX0_node i x0i * zetaNode x0i tiE *
    reducedGamma fObs (T_max + 1) i w tiE (xTilde i) * psiIn G i tiE s
/-- Unapplied definitional equality for `truncNodeFactor`. -/
theorem truncNodeFactor_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (fX0_node : V → Finset CascadeProcess → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ) (xTilde : V → Finset CascadeProcess) :
    truncNodeFactor G fX0_node fObs (wMin := wMin) (wMax := wMax) T_max xTilde =
      fun i w x0i ti s ↦
        let tiE := fun I ↦ BoundedTime.toENat (ti I)
        fX0_node i x0i * zetaNode x0i tiE *
          reducedGamma fObs (T_max + 1) i w tiE (xTilde i) * psiIn G i tiE s := by rfl
/-- Evaluation of `truncNodeFactor`. -/
@[simp] theorem truncNodeFactor_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (fX0_node : V → Finset CascadeProcess → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    {wMin : ℕ} {wMax : ℕ∞} (T_max : ℕ) (xTilde : V → Finset CascadeProcess)
    (i : V) (w : TruncObsTime wMin wMax T_max) (x0i : Finset CascadeProcess)
    (ti : CascadeProcess → TruncTime T_max) (s : G.Dart → CascadeProcess → Fin 2) :
    truncNodeFactor G fX0_node fObs T_max xTilde i w x0i ti s =
      fX0_node i x0i * zetaNode x0i (fun I ↦ BoundedTime.toENat (ti I)) *
        reducedGamma fObs (T_max + 1) i w (fun I ↦ BoundedTime.toENat (ti I)) (xTilde i) *
        psiIn G i (fun I ↦ BoundedTime.toENat (ti I)) s := by rfl
/-- `truncNodeFactor` depends on `s` only through incoming darts `e` with `e.snd = i`. -/
theorem truncNodeFactor_congr {V : Type*} [Fintype V] (G : SimpleGraph V)
    (fX0_node : V → Finset CascadeProcess → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    {wMin : ℕ} {wMax : ℕ∞} (T_max : ℕ) (xTilde : V → Finset CascadeProcess)
    (i : V) (w : TruncObsTime wMin wMax T_max) (x0i : Finset CascadeProcess)
    (ti : CascadeProcess → TruncTime T_max) {s₁ s₂ : G.Dart → CascadeProcess → Fin 2}
    (hs : ∀ e : G.Dart, e.snd = i → s₁ e = s₂ e) :
    truncNodeFactor G fX0_node fObs T_max xTilde i w x0i ti s₁ =
      truncNodeFactor G fX0_node fObs T_max xTilde i w x0i ti s₂ := by
  rw [truncNodeFactor_apply, truncNodeFactor_apply, psiIn_congr G i _ hs]
/-- Nonnegativity of `truncNodeFactor` when node priors and observation kernels are nonnegative. -/
theorem truncNodeFactor_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    {fX0_node : V → Finset CascadeProcess → ℝ} (hfX0 : ∀ i x0i, 0 ≤ fX0_node i x0i)
    {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ}
    (hfObs : ∀ i x y, 0 ≤ fObs i x y) {wMin : ℕ} {wMax : ℕ∞} (T_max : ℕ)
    (xTilde : V → Finset CascadeProcess) (i : V) (w : TruncObsTime wMin wMax T_max)
    (x0i : Finset CascadeProcess) (ti : CascadeProcess → TruncTime T_max)
    (s : G.Dart → CascadeProcess → Fin 2) :
    0 ≤ truncNodeFactor G fX0_node fObs T_max xTilde i w x0i ti s := by
  rw [truncNodeFactor_apply]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (hfX0 i x0i) (zetaNode_nonneg _ _))
      (reducedGamma_nonneg hfObs _ _ _ _ _))
    (psiIn_nonneg G i _ s)

/-- Scalable global factorized function `Γ'` under factorized initial prior and `T_max`
truncation. -/
noncomputable def globalGammaPrime {V : Type*} [Fintype V] (G : SimpleGraph V)
    (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (fX0_node : V → Finset CascadeProcess → ℝ) (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) (w : TruncObsTime wMin wMax T_max)
    (x0 : V → Finset CascadeProcess) (t : V → CascadeProcess → TruncTime T_max)
    (s : G.Dart → CascadeProcess → Fin 2) : ℝ := by
  classical
  exact reducedObsPrior fW wMin wMax (T_max + 1) w *
    (∏ i : V, truncNodeFactor G fX0_node fObs T_max xTilde i w (x0 i) (t i) s) *
    (∏ u : G.edgeSet, psiUndirEdge G lam (fun i I ↦ BoundedTime.toENat (t i I)) s u)
/-- Unapplied definitional equality for `globalGammaPrime`. -/
theorem globalGammaPrime_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (fX0_node : V → Finset CascadeProcess → ℝ) (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) :
    globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde = fun w x0 t s ↦
      reducedObsPrior fW wMin wMax (T_max + 1) w *
        (∏ i : V, truncNodeFactor G fX0_node fObs T_max xTilde i w (x0 i) (t i) s) *
        (∏ u : G.edgeSet, psiUndirEdge G lam (fun i I ↦ BoundedTime.toENat (t i I)) s u) := by
  ext w x0 t s; unfold globalGammaPrime; congr 1; convert rfl
/-- Evaluation of `globalGammaPrime`. -/
@[simp] theorem globalGammaPrime_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (fX0_node : V → Finset CascadeProcess → ℝ) (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) (w : TruncObsTime wMin wMax T_max)
    (x0 : V → Finset CascadeProcess) (t : V → CascadeProcess → TruncTime T_max)
    (s : G.Dart → CascadeProcess → Fin 2) :
    globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s =
      reducedObsPrior fW wMin wMax (T_max + 1) w *
        (∏ i : V, truncNodeFactor G fX0_node fObs T_max xTilde i w (x0 i) (t i) s) *
        (∏ u : G.edgeSet, psiUndirEdge G lam (fun i I ↦ BoundedTime.toENat (t i I)) s u) :=
  congrFun (congrFun (congrFun (congrFun
    (globalGammaPrime_def G fW wMin wMax T_max fX0_node lam fObs xTilde) w) x0) t) s
/-- Nonnegativity of `globalGammaPrime` when all constituent priors and kernels are nonnegative. -/
theorem globalGammaPrime_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    {fW : ℕ → ℝ} (hfW : ∀ w, 0 ≤ fW w) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    {fX0_node : V → Finset CascadeProcess → ℝ} (hfX0 : ∀ i x0i, 0 ≤ fX0_node i x0i)
    {lam : G.Dart → CascadeProcess → Bool → ℝ} (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ}
    (hfObs : ∀ i x y, 0 ≤ fObs i x y)
    (xTilde : V → Finset CascadeProcess) (w : TruncObsTime wMin wMax T_max)
    (x0 : V → Finset CascadeProcess) (t : V → CascadeProcess → TruncTime T_max)
    (s : G.Dart → CascadeProcess → Fin 2) :
    0 ≤ globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde w x0 t s := by
  classical
  rw [globalGammaPrime_apply]
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_
  · exact reducedObsPrior_nonneg hfW wMin wMax (T_max + 1) w
  · exact Finset.prod_nonneg fun i _ ↦
      truncNodeFactor_nonneg G hfX0 hfObs T_max xTilde i w (x0 i) (t i) s
  · exact Finset.prod_nonneg fun u _ ↦ psiUndirEdge_nonneg G hlam _ s u

/-! ### 3. Truncation Event and Resampled Probability Measure -/

/-- Small-world truncation event `⋂_{i ∈ V} {T_i^A, T_i^B ∈ 𝒯'}` where every infection time lies
in `{0, 1, ..., T_max, ∞}`. -/
def tmaxEvent {V : Type*} (G : SimpleGraph V) (T_max : ℕ) : Set (DiffusionSample V G) :=
  {ω | ∀ i I, infectionTime G ω.init ω.delays i I ≤ (T_max : ℕ∞) ∨
    infectionTime G ω.init ω.delays i I = ⊤}
/-- Unapplied definitional equality for `tmaxEvent`. -/
theorem tmaxEvent_def {V : Type*} (G : SimpleGraph V) (T_max : ℕ) :
    tmaxEvent G T_max = {ω | ∀ i I, infectionTime G ω.init ω.delays i I ≤ (T_max : ℕ∞) ∨
      infectionTime G ω.init ω.delays i I = ⊤} := by rfl
/-- Membership in `tmaxEvent G T_max`. -/
@[simp] theorem mem_tmaxEvent_iff {V : Type*} {G : SimpleGraph V} {T_max : ℕ}
    {ω : DiffusionSample V G} :
    ω ∈ tmaxEvent G T_max ↔
      ∀ i I, infectionTime G ω.init ω.delays i I ≤ (T_max : ℕ∞) ∨
        infectionTime G ω.init ω.delays i I = ⊤ := Iff.rfl

/-- Resampled probability measure `ℙ'` obtained by conditioning `diffusionMeasure` on
`tmaxEvent G T_max`. -/
noncomputable def resampledMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (T_max : ℕ) : Measure (DiffusionSample V G) :=
  ProbabilityTheory.cond (diffusionMeasure G P_X0 P_W lam hlam P_obs) (tmaxEvent G T_max)
/-- Unapplied definitional equality for `resampledMeasure`. -/
theorem resampledMeasure_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess)) (T_max : ℕ) :
    resampledMeasure G P_X0 P_W lam hlam P_obs T_max =
      ProbabilityTheory.cond (diffusionMeasure G P_X0 P_W lam hlam P_obs)
        (tmaxEvent G T_max) := by rfl

/-- Under `resampledMeasure`, `tmaxEvent G T_max` holds almost surely. -/
theorem ae_tmaxEvent_resampledMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess)) (T_max : ℕ) :
    ∀ᵐ ω ∂resampledMeasure G P_X0 P_W lam hlam P_obs T_max, ω ∈ tmaxEvent G T_max := by
  rw [resampledMeasure_def]; exact ae_cond_mem trivial

end

end Papers.arxiv_2310_19138
