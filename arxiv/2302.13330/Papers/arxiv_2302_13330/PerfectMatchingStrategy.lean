module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.ConcentrationAndODE
public import Papers.arxiv_2302_13330.DifferentialEquationMethod
public import Papers.arxiv_2302_13330.DifferentialEquationStrategy
public import Papers.arxiv_2302_13330.MatchingCleanupCore

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Adaptive Red-Green Matching Strategy, Deferred-Decision Filtration, and ODE Trend (Section 4.1)

Formalization of the 4-case adaptive strategy for Section 4.1, structural matching invariants,
the deferred-decision equivalence relation and finite quotient filtration `pmDeferredFiltration`,
and exact constancy of `historyPMF` on each deferred-decision equivalence class under standard
Lean axioms for *Power of $k$ Choices in the Semi-Random Graph Process* by Paweł Prałat and
Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `PMState`, `pmStep`, `pmStateOfHist`, `pmAdaptiveStrategy`: state tracker and 4-case adaptive
  strategy (`Cases (a)-(d)`).
* `pmX`, `pmR`, `pmStateOfHist_invariant`, `hasMatchingSizeGe_pmX_div_two`,
  `pmStateInv_card_partition`: matching size, green/red vertex counts, and valid pair-matching
  invariant.
* `pmDeferredEquiv`, `pmDeferredSetoid`, `pmDeferredKey`, `pmDeferredFiltration`:
  deferred-decision equivalence relation hiding unsaturated targets of surviving green edges
  and its filtration.
* `pmAdaptiveStrategy_historyPMF_const_of_deferredEquiv`: exact constancy of `historyPMF` on
  each deferred-decision equivalence class.

## Source correspondence

Source file: `main.tex`:
* Section 4.1 (`\label{sec:pm_upperbound}`, lines 435--453):
  `pmAdaptiveStrategy`, `pmDeferredFiltration`,
  `pmAdaptiveStrategy_historyPMF_const_of_deferredEquiv`.

## Formalization Notes

* None in Section 4.1 (see `Papers.arxiv_2302_13330.Properties` for even-order parity).
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### Section 1: 4-Case Adaptive State, Strategy, and Structural Invariants -/

section AdaptiveStrategy

/-- State tracked along an edge history `Fin t → Fin n × Fin n` in Section 4.1: partial matching
`pairs`, green vertex target map `greenTarget`, and green creation round `greenRound`. -/
@[ext] structure PMState (n : ℕ) where
  /-- Current vertex-disjoint matching edges. -/
  pairs : List (Fin n × Fin n)
  /-- Unsaturated circle target of each active green vertex. -/
  greenTarget : Fin n → Option (Fin n)
  /-- Creation round index of each active green vertex. -/
  greenRound : Fin n → Option ℕ

/-- Initial empty state at round `0`. -/
def pmInitState (n : ℕ) : PMState n where
  pairs := []; greenTarget := fun _ ↦ none; greenRound := fun _ ↦ none

@[simp] theorem pmInitState_pairs (n : ℕ) : (pmInitState n).pairs = [] := (rfl)
@[simp] theorem pmInitState_greenTarget (n : ℕ) (v : Fin n) :
    (pmInitState n).greenTarget v = none := (rfl)
@[simp] theorem pmInitState_greenRound (n : ℕ) (v : Fin n) :
    (pmInitState n).greenRound v = none := (rfl)

/-- First pair in `pairs` containing `v`. -/
def pmFindPair {n : ℕ} (pairs : List (Fin n × Fin n)) (v : Fin n) : Option (Fin n × Fin n) :=
  pairs.find? fun p ↦ decide (p.1 = v ∨ p.2 = v)

theorem pmFindPair_def {n : ℕ} (pairs : List (Fin n × Fin n)) (v : Fin n) :
    pmFindPair pairs v = pairs.find? fun p ↦ decide (p.1 = v ∨ p.2 = v) := (rfl)

/-- Mate of `v` in `pairs`, if `v` appears in `pairs`. -/
def pmMate {n : ℕ} (pairs : List (Fin n × Fin n)) (v : Fin n) : Option (Fin n) :=
  (pmFindPair pairs v).map fun p ↦ if p.1 = v then p.2 else p.1

theorem pmMate_def {n : ℕ} (pairs : List (Fin n × Fin n)) (v : Fin n) :
    pmMate pairs v = (pmFindPair pairs v).map fun p ↦ if p.1 = v then p.2 else p.1 := (rfl)

/-- Boolean test whether `v` is currently green. -/
def pmIsGreen {n : ℕ} (st : PMState n) (v : Fin n) : Bool := (st.greenTarget v).isSome
/-- Boolean test whether `v` is currently red (its matching mate is green). -/
def pmIsRed {n : ℕ} (st : PMState n) (v : Fin n) : Bool :=
  match pmMate st.pairs v with | some x => pmIsGreen st x | none => false
/-- Boolean test whether `v` is currently unsaturated. -/
def pmIsUnsat {n : ℕ} (st : PMState n) (v : Fin n) : Bool := !decide (v ∈ pairVertices st.pairs)
/-- Boolean test whether `v` is matched and neither red nor green. -/
def pmIsUncol {n : ℕ} (st : PMState n) (v : Fin n) : Bool :=
  !pmIsUnsat st v && !pmIsRed st v && !pmIsGreen st v

/-- Finset of unsaturated vertices in `st`. -/
def pmUnsatFinset {n : ℕ} (st : PMState n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ pmIsUnsat st v
/-- Finset of green vertices in `st`. -/
def pmGreenFinset {n : ℕ} (st : PMState n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ pmIsGreen st v
/-- Finset of red vertices in `st`. -/
def pmRedFinset {n : ℕ} (st : PMState n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ pmIsRed st v
/-- Finset of uncoloured matched vertices in `st`. -/
def pmUncolFinset {n : ℕ} (st : PMState n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ pmIsUncol st v

@[simp, grind =] theorem mem_pmUnsatFinset {n : ℕ} (st : PMState n) (v : Fin n) :
    v ∈ pmUnsatFinset st ↔ v ∉ pairVertices st.pairs := by simp [pmUnsatFinset, pmIsUnsat]
@[simp, grind =] theorem mem_pmGreenFinset {n : ℕ} (st : PMState n) (v : Fin n) :
    v ∈ pmGreenFinset st ↔ (st.greenTarget v).isSome = true := by
  rw [pmGreenFinset, Finset.mem_filter]; simp [pmIsGreen]
@[simp, grind =] theorem mem_pmRedFinset {n : ℕ} (st : PMState n) (v : Fin n) :
    v ∈ pmRedFinset st ↔ pmIsRed st v = true := by simp [pmRedFinset]
@[simp, grind =] theorem mem_pmUncolFinset {n : ℕ} (st : PMState n) (v : Fin n) :
    v ∈ pmUncolFinset st ↔ pmIsUncol st v = true := by simp [pmUncolFinset]

/-- Helper erasing green targets equal to `a` or `b` (and optionally `x?`) along with rounds. -/
def pmEraseTargets {n : ℕ} (gt : Fin n → Option (Fin n)) (gr : Fin n → Option ℕ)
    (a b : Fin n) (x? : Option (Fin n)) :
    (Fin n → Option (Fin n)) × (Fin n → Option ℕ) :=
  let gt' : Fin n → Option (Fin n) := fun g ↦
    if x? = some g then none
    else match gt g with | some w => if w = a ∨ w = b then none else some w | none => none
  (gt', fun g ↦ if (gt' g).isSome then gr g else none)

/-- One-step state transition of the 4-case adaptive matching algorithm at round `r` on `uv`. -/
def pmStep {n : ℕ} (st : PMState n) (r : ℕ) (uv : Fin n × Fin n) : PMState n :=
  let u := uv.1; let v := uv.2
  if pmIsUnsat st u then
    if pmIsUnsat st v && decide (v ≠ u) then
      let p := pmEraseTargets st.greenTarget st.greenRound u v none
      ⟨st.pairs ++ [(u, v)], p.1, p.2⟩
    else st
  else if pmIsRed st u then
    match pmMate st.pairs u with
    | some x =>
      match st.greenTarget x with
      | some y =>
        if pmIsUnsat st v && decide (v ≠ y) then
          let pairs' :=
            (st.pairs.filter fun p ↦ !decide (p.1 = x ∨ p.2 = x)) ++ [(y, x), (u, v)]
          let p := pmEraseTargets st.greenTarget st.greenRound y v (some x)
          ⟨pairs', p.1, p.2⟩
        else ⟨st.pairs, (fun g ↦ if g = x then none else st.greenTarget g),
          (fun g ↦ if g = x then none else st.greenRound g)⟩
      | none => st
    | none => st
  else if pmIsUncol st u then
    if pmIsUnsat st v then
      ⟨st.pairs, (fun g ↦ if g = u then some v else st.greenTarget g),
        (fun g ↦ if g = u then some r else st.greenRound g)⟩
    else st
  else st

theorem pmStep_def {n : ℕ} (st : PMState n) (r : ℕ) (uv : Fin n × Fin n) :
    pmStep st r uv =
      if pmIsUnsat st uv.1 then
        if pmIsUnsat st uv.2 && decide (uv.2 ≠ uv.1) then
          ⟨st.pairs ++ [(uv.1, uv.2)],
            (pmEraseTargets st.greenTarget st.greenRound uv.1 uv.2 none).1,
            (pmEraseTargets st.greenTarget st.greenRound uv.1 uv.2 none).2⟩
        else st
      else if pmIsRed st uv.1 then
        match pmMate st.pairs uv.1 with
        | some x => match st.greenTarget x with
          | some y =>
            if pmIsUnsat st uv.2 && decide (uv.2 ≠ y) then
              ⟨(st.pairs.filter fun p ↦ !decide (p.1 = x ∨ p.2 = x)) ++ [(y, x), (uv.1, uv.2)],
                (pmEraseTargets st.greenTarget st.greenRound y uv.2 (some x)).1,
                (pmEraseTargets st.greenTarget st.greenRound y uv.2 (some x)).2⟩
            else ⟨st.pairs, (fun g ↦ if g = x then none else st.greenTarget g),
              (fun g ↦ if g = x then none else st.greenRound g)⟩
          | none => st
        | none => st
      else if pmIsUncol st uv.1 then
        if pmIsUnsat st uv.2 then
          ⟨st.pairs, (fun g ↦ if g = uv.1 then some uv.2 else st.greenTarget g),
            (fun g ↦ if g = uv.1 then some r else st.greenRound g)⟩
        else st
      else st := (rfl)

/-- Replay state `pmStateOfHist hist` computed deterministically from a `t`-round edge history. -/
def pmStateOfHist {n : ℕ} : ∀ {t : ℕ}, (Fin t → Fin n × Fin n) → PMState n
  | 0, _ => pmInitState n
  | t + 1, hist => pmStep (pmStateOfHist (hist ∘ Fin.castSucc)) t (hist (Fin.last t))

@[simp] theorem pmStateOfHist_zero {n : ℕ} (hist : Fin 0 → Fin n × Fin n) :
    pmStateOfHist hist = pmInitState n := (rfl)

theorem pmStateOfHist_snoc {n t : ℕ} (hist : Fin t → Fin n × Fin n) (uv : Fin n × Fin n) :
    pmStateOfHist (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) =
      pmStep (pmStateOfHist hist) t uv := by
  dsimp only [pmStateOfHist]
  have h1 : Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv ∘ Fin.castSucc = hist :=
    funext fun s ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin n × Fin n) uv hist s
  have h2 : Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv (Fin.last t) = uv :=
    Fin.snoc_last (α := fun _ ↦ Fin n × Fin n) uv hist
  rw [h1, h2]

/-- Number of saturated vertices `X(t) = 2 * |M_t|` determined by `hist`. -/
def pmX {n t : ℕ} (hist : Fin t → Fin n × Fin n) : ℕ := 2 * (pmStateOfHist hist).pairs.length
/-- Number of green (equivalently red) vertices `R(t)` determined by `hist`. -/
def pmR {n t : ℕ} (hist : Fin t → Fin n × Fin n) : ℕ := (pmGreenFinset (pmStateOfHist hist)).card

theorem pmX_def {n t : ℕ} (hist : Fin t → Fin n × Fin n) :
    pmX hist = 2 * (pmStateOfHist hist).pairs.length := (rfl)
theorem pmR_def {n t : ℕ} (hist : Fin t → Fin n × Fin n) :
    pmR hist = (pmGreenFinset (pmStateOfHist hist)).card := (rfl)
@[simp] theorem pmX_zero {n : ℕ} (hist : Fin 0 → Fin n × Fin n) : pmX hist = 0 := by
  simp [pmX, pmInitState]
@[simp] theorem pmR_zero {n : ℕ} (hist : Fin 0 → Fin n × Fin n) : pmR hist = 0 := by
  simp [pmR, pmGreenFinset, pmInitState, pmIsGreen]

/-- Uniform PMF placing square `i₀` and a uniformly random circle from `U`. -/
noncomputable def uniformCirclePMF {n k : ℕ} (i₀ : Fin k) (U : Finset (Fin n))
    (hU : U.Nonempty) : PMF (Fin k × Fin n) :=
  PMF.ofFintype (fun iv ↦ if iv.1 = i₀ ∧ iv.2 ∈ U then (U.card : ℝ≥0∞)⁻¹ else 0) (by
    have hcard : (Finset.univ.filter fun iv : Fin k × Fin n ↦ iv.1 = i₀ ∧ iv.2 ∈ U).card =
        U.card := Finset.card_bij (fun iv _ ↦ iv.2)
      (fun iv hiv ↦ (Finset.mem_filter.mp hiv).2.2)
      (fun _ ha _ hb heq ↦ Prod.ext
        ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm) heq)
      (fun v hv ↦ ⟨(i₀, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hv⟩, rfl⟩)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hU.card_pos.ne')
        (ENNReal.natCast_ne_top U.card)])

@[simp, grind =] theorem uniformCirclePMF_apply {n k : ℕ} (i₀ : Fin k) (U : Finset (Fin n))
    (hU : U.Nonempty) (iv : Fin k × Fin n) :
    uniformCirclePMF i₀ U hU iv = if iv.1 = i₀ ∧ iv.2 ∈ U then (U.card : ℝ≥0∞)⁻¹ else 0 := (rfl)

/-- Choice rule for the 4-case adaptive strategy `pmAdaptiveStrategy`. -/
noncomputable def pmAdaptiveChoose (n k : ℕ) [NeZero k] (t : ℕ)
    (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) : PMF (Fin k × Fin n) :=
  let st := pmStateOfHist hist; let U := pmUnsatFinset st
  match (List.finRange k).find? fun i ↦ pmIsUnsat st (sq i) with
  | some i₀ => if hU : U.Nonempty then uniformCirclePMF i₀ U hU else PMF.pure (i₀, sq i₀)
  | none => match (List.finRange k).find? fun i ↦ pmIsRed st (sq i) with
    | some i₀ => if hU : U.Nonempty then uniformCirclePMF i₀ U hU else PMF.pure (i₀, sq i₀)
    | none => match (List.finRange k).find? fun i ↦ pmIsUncol st (sq i) with
      | some i₀ => if hU : U.Nonempty then uniformCirclePMF i₀ U hU else PMF.pure (i₀, sq i₀)
      | none => PMF.pure (⟨0, NeZero.pos k⟩, sq ⟨0, NeZero.pos k⟩)

/-- **4-Case Adaptive Perfect-Matching Strategy** (`main.tex:437-443`). -/
noncomputable def pmAdaptiveStrategy (n k : ℕ) [NeZero k] :
    SemiRandomStrategy n k where
  choose t hist sq := pmAdaptiveChoose n k t hist sq

@[simp, grind =] theorem pmAdaptiveStrategy_choose (n k : ℕ) [NeZero k] (t : ℕ)
    (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) :
    (pmAdaptiveStrategy n k).choose t hist sq = pmAdaptiveChoose n k t hist sq := (rfl)

private lemma pmFindPair_some_spec {n : ℕ} {pairs : List (Fin n × Fin n)}
    (hnd : (pairVertices pairs).Nodup) {v : Fin n} {p : Fin n × Fin n}
    (h : pmFindPair pairs v = some p) :
    p ∈ pairs ∧ (p.1 = v ∨ p.2 = v) ∧ ∀ q ∈ pairs, (q.1 = v ∨ q.2 = v) → p = q := by
  have hp_mem : p ∈ pairs := List.mem_of_find?_eq_some h
  have hp_pred : p.1 = v ∨ p.2 = v := by simpa [pmFindPair] using List.find?_some h
  refine ⟨hp_mem, hp_pred, fun q hq_mem hq_pred ↦ ?_⟩
  obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hp_mem
  obtain ⟨j, hj, hjq⟩ := List.mem_iff_getElem.mp hq_mem
  have hij_val : i = j := congrArg Fin.val (pairVertices_disjoint_indices hnd
    (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
    (hp_pred.imp (fun h1 ↦ h1.symm.trans (congrArg Prod.fst hip.symm))
      (fun h2 ↦ h2.symm.trans (congrArg Prod.snd hip.symm)))
    (hq_pred.imp (fun h1 ↦ h1.symm.trans (congrArg Prod.fst hjq.symm))
      (fun h2 ↦ h2.symm.trans (congrArg Prod.snd hjq.symm))))
  subst hij_val; exact hip.symm.trans hjq

private lemma pmMate_isSome_iff {n : ℕ} (pairs : List (Fin n × Fin n)) (v : Fin n) :
    (pmMate pairs v).isSome ↔ v ∈ pairVertices pairs := by
  rw [pairVertices_def]; simp only [pmMate, Option.isSome_map, pmFindPair, List.find?_isSome,
    List.mem_append, List.mem_map, decide_eq_true_eq]
  exact ⟨fun ⟨p, hp, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨p, hp, h1⟩) (fun h2 ↦ Or.inr ⟨p, hp, h2⟩),
    fun h ↦ h.elim (fun ⟨p, hp, h1⟩ ↦ ⟨p, hp, Or.inl h1⟩) (fun ⟨p, hp, h2⟩ ↦ ⟨p, hp, Or.inr h2⟩)⟩

private lemma pmMate_some_spec {n : ℕ} {pairs : List (Fin n × Fin n)}
    (hnd : (pairVertices pairs).Nodup) {v x : Fin n} (h : pmMate pairs v = some x) :
    x ≠ v ∧ ((v, x) ∈ pairs ∨ (x, v) ∈ pairs) ∧ pmMate pairs x = some v := by
  obtain ⟨p, hp, hif⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hp_mem, hp_pred, hp_uniq⟩ := pmFindPair_some_spec hnd hp
  obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hp_mem
  have hne : p.1 ≠ p.2 := hip ▸ pairVertices_fst_ne_snd hnd ⟨i, hi⟩
  have hx_eq : ((v, x) ∈ pairs ∨ (x, v) ∈ pairs) ∧ x ≠ v := by
    by_cases h1 : p.1 = v
    · simp only [h1, ↓reduceIte] at hif
      exact ⟨Or.inl ((Prod.ext h1 hif : p = (v, x)) ▸ hp_mem),
        fun heq ↦ hne (h1.trans (heq ▸ hif).symm)⟩
    · simp only [h1, ↓reduceIte] at hif
      exact ⟨Or.inr ((Prod.ext hif (hp_pred.resolve_left h1) : p = (x, v)) ▸ hp_mem),
        fun heq ↦ hne (hif.trans (heq.trans (hp_pred.resolve_left h1).symm))⟩
  refine ⟨hx_eq.2, hx_eq.1, ?_⟩
  have hpx : p.1 = x ∨ p.2 = x := hx_eq.1.elim
    (fun hvx ↦ by rw [hp_uniq (v, x) hvx (Or.inl rfl)]; exact Or.inr rfl)
    (fun hxv ↦ by rw [hp_uniq (x, v) hxv (Or.inr rfl)]; exact Or.inl rfl)
  have hfind_x : pmFindPair pairs x = some p := by
    cases hf : pmFindPair pairs x with
    | none => exfalso; have := List.find?_eq_none.mp hf p hp_mem; simp [hpx] at this
    | some q =>
      obtain ⟨hq_mem, hq_pred, _⟩ := pmFindPair_some_spec hnd hf
      obtain ⟨a, ha, hap⟩ := List.mem_iff_getElem.mp hp_mem
      obtain ⟨b, hb, hbq⟩ := List.mem_iff_getElem.mp hq_mem
      have hab_val : a = b := congrArg Fin.val (pairVertices_disjoint_indices hnd
        (i := ⟨a, ha⟩) (j := ⟨b, hb⟩)
        (hpx.imp (fun h1 ↦ h1.symm.trans (congrArg Prod.fst hap.symm))
          (fun h2 ↦ h2.symm.trans (congrArg Prod.snd hap.symm)))
        (hq_pred.imp (fun h1 ↦ h1.symm.trans (congrArg Prod.fst hbq.symm))
          (fun h2 ↦ h2.symm.trans (congrArg Prod.snd hbq.symm))))
      rw [show p = q by subst hab_val; exact hap.symm.trans hbq]
  rw [pmMate, hfind_x, Option.map_some]
  by_cases h1 : p.1 = x
  · simp only [h1, ↓reduceIte]
    exact congrArg some (hp_pred.resolve_left fun h2 ↦ hx_eq.2 (h1.symm.trans h2))
  · simp only [h1, ↓reduceIte]
    exact congrArg some
      (hp_pred.resolve_right fun h2 ↦ hx_eq.2 ((hpx.resolve_left h1).symm.trans h2))

private lemma filter_remove_pair_perm {n : ℕ} {pairs : List (Fin n × Fin n)}
    (hnd : (pairVertices pairs).Nodup) {x u y v : Fin n}
    (hxu : (x, u) ∈ pairs ∨ (u, x) ∈ pairs) :
    let pairs' := (pairs.filter fun p ↦ !decide (p.1 = x ∨ p.2 = x)) ++ [(y, x), (u, v)]
    (pairVertices pairs').Perm (y :: v :: pairVertices pairs) ∧
      pairs'.length = pairs.length + 1 ∧
      ∀ p ∈ pairs', p ∈ pairs ∨ p = (y, x) ∨ p = (u, v) := by
  dsimp only; let pred : Fin n × Fin n → Bool := fun p ↦ decide (p.1 = x ∨ p.2 = x)
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ : ∃ p₀ ∈ pairs, p₀ = (x, u) ∨ p₀ = (u, x) :=
    hxu.elim (fun h ↦ ⟨(x, u), h, Or.inl rfl⟩) (fun h ↦ ⟨(u, x), h, Or.inr rfl⟩)
  obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp₀_mem
  have hsplit : pairs = pairs.take k ++ p₀ :: pairs.drop (k + 1) := by
    rw [← hpk]; conv_lhs => rw [← List.take_append_drop k pairs, List.drop_eq_getElem_cons hk]
  have hpred_p₀ : pred p₀ = true := by rcases hp₀_eq with rfl | rfl <;> simp [pred]
  have hother : ∀ i : ℕ, (hi : i < pairs.length) → i ≠ k → pred pairs[i] = false := by
    intro i hi hik; simp only [pred, decide_eq_false_iff_not, not_or]
    have hx_p₀ : x = pairs[k].1 ∨ x = pairs[k].2 := by
      rw [hpk]; rcases hp₀_eq with rfl | rfl <;> simp
    exact ⟨fun h ↦ hik (congrArg Fin.val (pairVertices_disjoint_indices hnd
        (i := ⟨i, hi⟩) (j := ⟨k, hk⟩) (Or.inl h.symm) hx_p₀)),
      fun h ↦ hik (congrArg Fin.val (pairVertices_disjoint_indices hnd
        (i := ⟨i, hi⟩) (j := ⟨k, hk⟩) (Or.inr h.symm) hx_p₀))⟩
  have htake : (pairs.take k).filter (fun p ↦ !pred p) = pairs.take k := by
    rw [List.filter_eq_self]; intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hi_lt : i < k := by rw [List.length_take] at hi; exact (Nat.lt_min.mp hi).1
    rw [List.getElem_take, hother i (hi_lt.trans hk) hi_lt.ne]; rfl
  have hdrop : (pairs.drop (k + 1)).filter (fun p ↦ !pred p) = pairs.drop (k + 1) := by
    rw [List.filter_eq_self]; intro p hp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hi_len : k + 1 + i < pairs.length := by rw [List.length_drop] at hi; omega
    rw [List.getElem_drop, hother (k + 1 + i) hi_len (by omega)]; rfl
  have hfilt : (pairs.filter fun p ↦ !decide (p.1 = x ∨ p.2 = x)) =
      pairs.take k ++ pairs.drop (k + 1) := by
    change pairs.filter (fun p ↦ !pred p) = _
    conv_lhs => rw [hsplit, List.filter_append, List.filter_cons]
    simp [hpred_p₀, htake, hdrop]
  have hperm_goal : (pairVertices ((pairs.take k ++ pairs.drop (k + 1)) ++ [(y, x), (u, v)])).Perm
      (y :: v :: pairVertices pairs) := by
    conv_rhs => rw [hsplit]
    rw [List.perm_iff_count]; intro a
    rcases hp₀_eq with rfl | rfl <;> simp only [pairVertices_def, List.map_append, List.map_cons,
      List.map_nil, List.count_append, List.count_cons, List.count_nil] <;> omega
  refine ⟨hfilt ▸ hperm_goal, ?_, fun p hp ↦ ?_⟩
  · rw [List.length_append, hfilt, List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left hk.le]; simp; omega
  · rw [List.mem_append, List.mem_cons, List.mem_singleton] at hp
    rcases hp with hm | rfl | rfl
    exacts [Or.inl (List.mem_filter.mp hm).1, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

/-- Structural invariant of `PMState n` along any edge history `hist : Fin t → Fin n × Fin n`. -/
def PMStateInv {n t : ℕ} (hist : Fin t → Fin n × Fin n) (st : PMState n) : Prop :=
  IsPairMatching (semiRandomGraphOfHist hist) st.pairs ∧
  (∀ p ∈ st.pairs, ¬ (pmIsGreen st p.1 = true ∧ pmIsGreen st p.2 = true)) ∧
  (∀ g y, st.greenTarget g = some y →
    g ∈ pairVertices st.pairs ∧ y ∈ pmUnsatFinset st ∧
    ∃ e < t, (semiRandomGraphOfHist hist).IsLink e g y) ∧
  (∀ g, (st.greenTarget g).isSome ↔ (st.greenRound g).isSome) ∧
  (∀ g r, st.greenRound g = some r →
    ∃ h : r < t, (hist ⟨r, h⟩).1 = g ∧ some (hist ⟨r, h⟩).2 = st.greenTarget g)

private lemma snoc_val_lt {n t r : ℕ} (hist : Fin t → Fin n × Fin n) (uv : Fin n × Fin n)
    (hr : r < t) :
    Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv ⟨r, Nat.lt_succ_of_lt hr⟩ = hist ⟨r, hr⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin n × Fin n) uv hist ⟨r, hr⟩

private lemma pmEraseTargets_spec {n : ℕ} (gt : Fin n → Option (Fin n)) (gr : Fin n → Option ℕ)
    (a b : Fin n) (x? : Option (Fin n)) (hiff : ∀ g, (gt g).isSome ↔ (gr g).isSome) :
    let p := pmEraseTargets gt gr a b x?
    (∀ g w, p.1 g = some w → x? ≠ some g ∧ gt g = some w ∧ w ≠ a ∧ w ≠ b) ∧
    (∀ g r, p.2 g = some r → (p.1 g).isSome = true ∧ gr g = some r) ∧
    (∀ g, (p.1 g).isSome ↔ (p.2 g).isSome) := by
  have h1 : ∀ g w, (pmEraseTargets gt gr a b x?).1 g = some w →
      x? ≠ some g ∧ gt g = some w ∧ w ≠ a ∧ w ≠ b := fun g w hw ↦ by
    dsimp only [pmEraseTargets] at hw
    by_cases hx : x? = some g; · simp [hx] at hw
    · simp only [hx, ↓reduceIte] at hw
      cases h0 : gt g with | none => simp [h0] at hw | some z =>
        rw [h0] at hw; dsimp only at hw; split_ifs at hw with hz
        cases hw; exact ⟨hx, rfl, fun h ↦ hz (Or.inl h), fun h ↦ hz (Or.inr h)⟩
  refine ⟨h1, fun g r hr ↦ ?_, fun g ↦ ?_⟩
  · change (if ((pmEraseTargets gt gr a b x?).1 g).isSome then gr g else none) = some r at hr
    by_cases h_is : ((pmEraseTargets gt gr a b x?).1 g).isSome = true
    · simp only [h_is, ↓reduceIte] at hr; exact ⟨h_is, hr⟩
    · simp only [h_is, Bool.false_eq_true, ↓reduceIte] at hr; cases hr
  · change _ ↔ (if ((pmEraseTargets gt gr a b x?).1 g).isSome then gr g else none).isSome = true
    by_cases h_is : ((pmEraseTargets gt gr a b x?).1 g).isSome = true
    · simp only [h_is, ↓reduceIte, true_iff]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h_is
      exact (hiff g).mp (by simp [(h1 g w hw).2.1])
    · simp only [h_is, Bool.false_eq_true, ↓reduceIte]; simp

private lemma pmEraseTargets_inv {n t : ℕ} {hist : Fin t → Fin n × Fin n} {st : PMState n}
    (hinv : PMStateInv hist st) (uv : Fin n × Fin n)
    {pairs' : List (Fin n × Fin n)} {a b : Fin n} {x? : Option (Fin n)}
    (hpm' : IsPairMatching (semiRandomGraphOfHist
      (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv)) pairs')
    (hcol' : ∀ p ∈ pairs',
      ¬ (pmIsGreen ⟨pairs', (pmEraseTargets st.greenTarget st.greenRound a b x?).1,
          (pmEraseTargets st.greenTarget st.greenRound a b x?).2⟩ p.1 = true ∧
        pmIsGreen ⟨pairs', (pmEraseTargets st.greenTarget st.greenRound a b x?).1,
          (pmEraseTargets st.greenTarget st.greenRound a b x?).2⟩ p.2 = true))
    (hsub_pv : ∀ g, g ∈ pairVertices st.pairs → g ∈ pairVertices pairs')
    (hsub_u : ∀ w, w ∉ pairVertices st.pairs → w ≠ a → w ≠ b → w ∉ pairVertices pairs') :
    PMStateInv (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv)
      ⟨pairs', (pmEraseTargets st.greenTarget st.greenRound a b x?).1,
        (pmEraseTargets st.greenTarget st.greenRound a b x?).2⟩ := by
  rcases hinv with ⟨_, _, hgt, hgr_iff, hgr_spec⟩
  have hsub := (semiRandomGraphOfHist_isSpanningSubgraph_snoc hist uv).le
  obtain ⟨hgt_sub, hgr_sub, hgr_new_iff⟩ :=
    pmEraseTargets_spec st.greenTarget st.greenRound a b x? hgr_iff
  refine ⟨hpm', hcol', fun g y hy ↦ ?_, hgr_new_iff, fun g r hr ↦ ?_⟩
  · obtain ⟨_, hg0, hna, hnb⟩ := hgt_sub g y hy
    obtain ⟨hg_pv, hy_u, e, het, he⟩ := hgt g y hg0
    exact ⟨hsub_pv g hg_pv,
      (mem_pmUnsatFinset _ _).mpr (hsub_u y ((mem_pmUnsatFinset _ _).mp hy_u) hna hnb),
      e, Nat.lt_succ_of_lt het, he.mono hsub⟩
  · obtain ⟨hgt_some, hgr0⟩ := hgr_sub g r hr
    obtain ⟨hrt, h1, h2⟩ := hgr_spec g r hgr0
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hgt_some
    refine ⟨Nat.lt_succ_of_lt hrt, (snoc_val_lt hist uv hrt).symm ▸ h1, ?_⟩
    dsimp only; rw [hy, ← (hgt_sub g y hy).2.1, snoc_val_lt hist uv hrt]; exact h2

private lemma pmStep_preserves_inv {n t : ℕ} {hist : Fin t → Fin n × Fin n}
    {st : PMState n} (hinv : PMStateInv hist st) (uv : Fin n × Fin n) :
    PMStateInv (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) (pmStep st t uv) := by
  rcases hinv with ⟨hpm, hcol, hgt, hgr_iff, hgr_spec⟩
  have hinv_full : PMStateInv hist st := ⟨hpm, hcol, hgt, hgr_iff, hgr_spec⟩
  let hist' := Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv
  have hsub := (semiRandomGraphOfHist_isSpanningSubgraph_snoc hist uv).le
  have hlink_new : (semiRandomGraphOfHist hist').IsLink t uv.1 uv.2 := by
    rw [isLink_semiRandomGraphOfHist hist']
    exact ⟨Nat.lt_succ_self t, by
      simp [hist', show (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)) = Fin.last t from rfl]⟩
  have hkeep : PMStateInv hist' st := by
    refine ⟨hpm.mono hsub, hcol, fun g y hy ↦ ?_, hgr_iff, fun g r hr ↦ ?_⟩
    · obtain ⟨hg, hu, e, het, he⟩ := hgt g y hy
      exact ⟨hg, hu, e, Nat.lt_succ_of_lt het, he.mono hsub⟩
    · obtain ⟨hrt, h1, h2⟩ := hgr_spec g r hr
      exact ⟨Nat.lt_succ_of_lt hrt, by dsimp only [hist']; rw [snoc_val_lt]; exact h1,
        by dsimp only [hist']; rw [snoc_val_lt]; exact h2⟩
  dsimp only [pmStep]
  by_cases hu_unsat : pmIsUnsat st uv.1 = true
  · simp only [hu_unsat, ↓reduceIte]
    by_cases hv_unsat : (pmIsUnsat st uv.2 && decide (uv.2 ≠ uv.1)) = true
    · simp only [hv_unsat, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv_unsat
      have hu_nm : uv.1 ∉ pairVertices st.pairs := by simpa [pmIsUnsat] using hu_unsat
      have hv_nm : uv.2 ∉ pairVertices st.pairs := by simpa [pmIsUnsat] using hv_unsat.1
      have hpm' :=
        isPairMatching_append_singleton hpm hsub hu_nm hv_nm hv_unsat.2.symm ⟨t, hlink_new⟩
      have hgt_sub := (pmEraseTargets_spec st.greenTarget st.greenRound uv.1 uv.2 none hgr_iff).1
      refine pmEraseTargets_inv hinv_full uv hpm' (fun p hp ⟨hg1, hg2⟩ ↦ ?_)
        (fun g hg ↦ ?_) (fun w hw hnu hnv hmem ↦ ?_)
      · obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp (by simpa [pmIsGreen] using hg1)
        obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp (by simpa [pmIsGreen] using hg2)
        rcases List.mem_append.mp hp with hp0 | hp1
        · exact hcol p hp0 ⟨by simp [pmIsGreen, (hgt_sub _ _ hy₁).2.1],
            by simp [pmIsGreen, (hgt_sub _ _ hy₂).2.1]⟩
        · rw [List.mem_singleton] at hp1; subst hp1
          exact hu_nm (hgt _ _ (hgt_sub _ _ hy₁).2.1).1
      · rw [pairVertices_def] at hg ⊢; simp only [List.map_append, List.mem_append] at hg ⊢
        exact hg.elim (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ Or.inr (Or.inl h))
      · rw [pairVertices_def] at hw hmem
        simp only [List.map_append, List.map_singleton, List.mem_append,
          List.mem_singleton] at hw hmem
        rcases hmem with (h1 | h1) | (h2 | h2)
        exacts [hw (Or.inl h1), hnu h1, hw (Or.inr h2), hnv h2]
    · simp only [hv_unsat, Bool.false_eq_true, ↓reduceIte]; exact hkeep
  · simp only [hu_unsat, Bool.false_eq_true, ↓reduceIte]
    by_cases hu_red : pmIsRed st uv.1 = true
    · simp only [hu_red, ↓reduceIte]
      cases hmate : pmMate st.pairs uv.1 with
      | none => simp [pmIsRed, hmate] at hu_red
      | some x =>
        dsimp only; cases htx : st.greenTarget x with
        | none => simp [pmIsRed, hmate, pmIsGreen, htx] at hu_red
        | some y =>
          dsimp only; obtain ⟨_, hxu_mem, _⟩ := pmMate_some_spec hpm.nodup hmate
          obtain ⟨_, hy_u, e_xy, _, he_xy⟩ := hgt x y htx
          by_cases hv_aug : (pmIsUnsat st uv.2 && decide (uv.2 ≠ y)) = true
          · simp only [hv_aug, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hv_aug
            have hv_nm : uv.2 ∉ pairVertices st.pairs := by simpa [pmIsUnsat] using hv_aug.1
            have hy_nm : y ∉ pairVertices st.pairs := (mem_pmUnsatFinset st y).mp hy_u
            have hperm := filter_remove_pair_perm (y := y) (v := uv.2) hpm.nodup
              (hxu_mem.elim Or.inr Or.inl)
            have hpm' : IsPairMatching (semiRandomGraphOfHist hist')
                (List.filter (fun p ↦ !decide (p.1 = x ∨ p.2 = x)) st.pairs ++
                  [(y, x), (uv.1, uv.2)]) := by
              rw [isPairMatching_def]
              refine ⟨hperm.1.nodup_iff.mpr (List.nodup_cons.mpr
                ⟨by simp [hv_aug.2.symm, hy_nm], List.nodup_cons.mpr ⟨hv_nm, hpm.nodup⟩⟩),
                fun p hp ↦ ?_⟩
              rcases hperm.2.2 p hp with hp0 | rfl | rfl
              · obtain ⟨e, he⟩ := hpm.exists_isLink hp0; exact ⟨e, he.mono hsub⟩
              · exact ⟨e_xy, (he_xy.mono hsub).symm⟩
              · exact ⟨t, hlink_new⟩
            have hgt_sub :=
              (pmEraseTargets_spec st.greenTarget st.greenRound y uv.2 (some x) hgr_iff).1
            refine pmEraseTargets_inv hinv_full uv hpm' (fun p hp ⟨hg1, hg2⟩ ↦ ?_)
              (fun g hg ↦ hperm.1.mem_iff.mpr (List.mem_cons.mpr
                (Or.inr (List.mem_cons.mpr (Or.inr hg))))) (fun w hw hny hnv hmem ↦ ?_)
            · obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp (by simpa [pmIsGreen] using hg1)
              obtain ⟨w2, hw2⟩ := Option.isSome_iff_exists.mp (by simpa [pmIsGreen] using hg2)
              rcases hperm.2.2 p hp with hp0 | rfl | rfl
              · exact hcol p hp0 ⟨by simp [pmIsGreen, (hgt_sub _ _ hw1).2.1],
                  by simp [pmIsGreen, (hgt_sub _ _ hw2).2.1]⟩
              · exact hy_nm (hgt _ _ (hgt_sub _ _ hw1).2.1).1
              · exact hv_nm (hgt _ _ (hgt_sub _ _ hw2).2.1).1
            · have hmem' := hperm.1.mem_iff.mp hmem; simp only [List.mem_cons] at hmem'
              rcases hmem' with rfl | rfl | h0; exacts [hny rfl, hnv rfl, hw h0]
          · simp only [hv_aug, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hpm.mono hsub, fun p hp ⟨hg1, hg2⟩ ↦ ?_, fun g w hw ↦ ?_,
              fun g ↦ by dsimp only; split_ifs <;> simp [hgr_iff], fun g r hr ↦ ?_⟩
            · obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp (by simpa [pmIsGreen] using hg1)
              obtain ⟨w2, hw2⟩ := Option.isSome_iff_exists.mp (by simpa [pmIsGreen] using hg2)
              split_ifs at hw1; split_ifs at hw2
              exact hcol p hp ⟨by simp [pmIsGreen, hw1], by simp [pmIsGreen, hw2]⟩
            · dsimp only at hw; split_ifs at hw
              obtain ⟨hg_pv, hw_u, e, het, he⟩ := hgt g w hw
              exact ⟨hg_pv, hw_u, e, Nat.lt_succ_of_lt het, he.mono hsub⟩
            · dsimp only at hr ⊢; split_ifs at hr with hgx
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgx]
              obtain ⟨hrt, h1, h2⟩ := hgr_spec g r hr
              exact ⟨Nat.lt_succ_of_lt hrt, (snoc_val_lt hist uv hrt).symm ▸ h1,
                (snoc_val_lt hist uv hrt).symm ▸ h2⟩
    · simp only [hu_red, Bool.false_eq_true, ↓reduceIte]
      by_cases hu_uncol : pmIsUncol st uv.1 = true
      · simp only [hu_uncol, ↓reduceIte]
        by_cases hv_unsat : pmIsUnsat st uv.2 = true
        · simp only [hv_unsat, ↓reduceIte]
          simp only [pmIsUncol, Bool.and_eq_true, Bool.not_eq_true'] at hu_uncol
          have hu_pv : uv.1 ∈ pairVertices st.pairs := by simpa [pmIsUnsat] using hu_uncol.1.1
          obtain ⟨x, hmate_x⟩ :=
            Option.isSome_iff_exists.mp ((pmMate_isSome_iff st.pairs uv.1).mpr hu_pv)
          have htx_none : st.greenTarget x = none := by
            simpa [pmIsRed, hmate_x, pmIsGreen] using hu_uncol.1.2
          obtain ⟨hux_ne, hx_mem, _⟩ := pmMate_some_spec hpm.nodup hmate_x
          refine ⟨hpm.mono hsub, fun p hp ⟨hg1, hg2⟩ ↦ ?_, fun g w hw ↦ ?_,
            fun g ↦ by dsimp only; split_ifs <;> simp [hgr_iff], fun g r hr ↦ ?_⟩
          · obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp (by simpa [pmIsGreen] using hg1)
            obtain ⟨w2, hw2⟩ := Option.isSome_iff_exists.mp (by simpa [pmIsGreen] using hg2)
            obtain ⟨q, hq, _⟩ := Option.map_eq_some_iff.mp hmate_x
            have hq_spec := pmFindPair_some_spec hpm.nodup hq
            have hq_eq : q = (uv.1, x) ∨ q = (x, uv.1) := hx_mem.elim
              (fun h1 ↦ Or.inl (hq_spec.2.2 _ h1 (Or.inl rfl)))
              (fun h2 ↦ Or.inr (hq_spec.2.2 _ h2 (Or.inr rfl)))
            by_cases hp1 : p.1 = uv.1
            · have hp2_x : p.2 = x := by
                have hp_eq := (hq_spec.2.2 p hp (Or.inl hp1)).symm
                rcases hq_eq with rfl | rfl; exacts [congrArg Prod.snd hp_eq,
                  absurd ((congrArg Prod.fst hp_eq).symm.trans hp1) hux_ne]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hp2_x ▸ hux_ne), hp2_x, htx_none] at hw2
              cases hw2
            · by_cases hp2 : p.2 = uv.1
              · have hp1_x : p.1 = x := by
                  have hp_eq := (hq_spec.2.2 p hp (Or.inr hp2)).symm
                  rcases hq_eq with rfl | rfl; exacts [
                    absurd ((congrArg Prod.snd hp_eq).symm.trans hp2) hux_ne,
                    congrArg Prod.fst hp_eq]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hp1_x ▸ hux_ne),
                  hp1_x, htx_none] at hw1; cases hw1
              · simp only [hp1, hp2, ↓reduceIte] at hw1 hw2
                exact hcol p hp ⟨by simp [pmIsGreen, hw1], by simp [pmIsGreen, hw2]⟩
          · dsimp only at hw; by_cases hgu : g = uv.1
            · subst hgu; simp only [↓reduceIte] at hw; cases hw
              exact ⟨hu_pv, (mem_pmUnsatFinset _ _).mpr (by simpa [pmIsUnsat] using hv_unsat),
                t, Nat.lt_succ_self t, hlink_new⟩
            · simp only [hgu, ↓reduceIte] at hw
              obtain ⟨hg_pv, hw_u, e, het, he⟩ := hgt g w hw
              exact ⟨hg_pv, hw_u, e, Nat.lt_succ_of_lt het, he.mono hsub⟩
          · dsimp only at hr ⊢; by_cases hgu : g = uv.1
            · subst hgu; simp only [↓reduceIte] at hr ⊢; cases hr
              have hl : Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv
                  ⟨t, Nat.lt_succ_self t⟩ = uv :=
                Fin.snoc_last (α := fun _ ↦ Fin n × Fin n) uv hist
              exact ⟨Nat.lt_succ_self t, congrArg Prod.fst hl, congrArg (some ∘ Prod.snd) hl⟩
            · simp only [hgu, ↓reduceIte] at hr ⊢
              obtain ⟨hrt, h1, h2⟩ := hgr_spec g r hr
              exact ⟨Nat.lt_succ_of_lt hrt, (snoc_val_lt hist uv hrt).symm ▸ h1,
                (snoc_val_lt hist uv hrt).symm ▸ h2⟩
        · simp only [hv_unsat, Bool.false_eq_true, ↓reduceIte]; exact hkeep
      · simp only [hu_uncol, Bool.false_eq_true, ↓reduceIte]; exact hkeep

/-- **Structural Invariant Theorem**: for every `t` and history `hist : Fin t → Fin n × Fin n`,
`pmStateOfHist hist` satisfies `PMStateInv hist (pmStateOfHist hist)`. -/
theorem pmStateOfHist_invariant {n t : ℕ} (hist : Fin t → Fin n × Fin n) :
    PMStateInv hist (pmStateOfHist hist) := by
  induction t with
  | zero =>
    refine ⟨isPairMatching_nil _, by simp [pmInitState], by simp [pmInitState],
      by simp [pmInitState], by simp [pmInitState]⟩
  | succ t ih =>
    have hsnoc : hist = Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hist ∘ Fin.castSucc)
        (hist (Fin.last t)) := by
      funext s; exact Fin.lastCases (by simp) (fun j ↦ by simp) s
    conv_lhs => rw [hsnoc]
    conv_rhs => dsimp only [pmStateOfHist]
    exact pmStep_preserves_inv (ih (hist ∘ Fin.castSucc)) (hist (Fin.last t))

/-- Every edge history satisfies `hasMatchingSizeGe (pmX hist / 2) (semiRandomGraphOfHist hist)`.
-/
theorem hasMatchingSizeGe_pmX_div_two {n t : ℕ} (hist : Fin t → Fin n × Fin n) :
    hasMatchingSizeGe (pmX hist / 2) (semiRandomGraphOfHist hist) := by
  rw [hasMatchingSizeGe_iff_exists_isPairMatching]
  refine ⟨(pmStateOfHist hist).pairs, (pmStateOfHist_invariant hist).1, ?_⟩
  rw [pmX_def]; omega

/-- Partition and cardinality identities for `PMStateInv`. -/
theorem pmStateInv_card_partition {n t : ℕ} {hist : Fin t → Fin n × Fin n}
    (hinv : PMStateInv hist (pmStateOfHist hist)) :
    let st := pmStateOfHist hist
    (pmUnsatFinset st).card = n - pmX hist ∧
    (pmRedFinset st).card = pmR hist ∧
    (pmGreenFinset st).card = pmR hist ∧
    (pmUncolFinset st).card = pmX hist - 2 * pmR hist ∧
    2 * pmR hist ≤ pmX hist ∧
    pmX hist ≤ n ∧
    (∀ v : Fin n,
      (pmIsUnsat st v = true) ∨ (pmIsRed st v = true) ∨
      (pmIsUncol st v = true) ∨ (pmIsGreen st v = true)) ∧
    Disjoint (pmUnsatFinset st) (pmRedFinset st) ∧
    Disjoint (pmUnsatFinset st) (pmUncolFinset st) ∧
    Disjoint (pmUnsatFinset st) (pmGreenFinset st) ∧
    Disjoint (pmRedFinset st) (pmUncolFinset st) ∧
    Disjoint (pmRedFinset st) (pmGreenFinset st) ∧
    Disjoint (pmUncolFinset st) (pmGreenFinset st) := by
  dsimp only; set st := pmStateOfHist hist
  rcases hinv with ⟨hpm, hcol, hgt, _, _⟩
  have hX_le : pmX hist ≤ n := by
    have := hpm.length_le_div_two; have := Nat.mul_div_le n 2
    change 2 * st.pairs.length ≤ n; omega
  have hU_card : (pmUnsatFinset st).card = n - pmX hist := by
    have hset : pmUnsatFinset st = (pairVertices st.pairs).toFinsetᶜ := by
      ext v; simp [mem_pmUnsatFinset]
    rw [hset, Finset.card_compl, Fintype.card_fin, List.toFinset_card_of_nodup hpm.nodup,
      length_pairVertices, pmX_def]
  have hred_eq : (pmRedFinset st).card = pmR hist := by
    rw [pmR_def]; symm
    refine Finset.card_bij (fun g hg ↦ (pmMate st.pairs g).get ((pmMate_isSome_iff st.pairs g).mpr
      (by
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (by simpa using hg)
        exact (hgt g y hy).1))) (fun g hg ↦ ?_) (fun g₁ hg₁ g₂ hg₂ heq ↦ ?_) (fun r hr ↦ ?_)
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (by simpa using hg)
      obtain ⟨x, hx⟩ :=
        Option.isSome_iff_exists.mp ((pmMate_isSome_iff st.pairs g).mpr (hgt g y hy).1)
      simp only [mem_pmRedFinset, pmIsRed, Option.get_of_eq_some _ hx,
        (pmMate_some_spec hpm.nodup hx).2.2]
      simpa [pmIsGreen] using hg
    · obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp (by simpa using hg₁)
      obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp (by simpa using hg₂)
      obtain ⟨x₁, hx₁⟩ :=
        Option.isSome_iff_exists.mp ((pmMate_isSome_iff st.pairs g₁).mpr (hgt g₁ y₁ hy₁).1)
      obtain ⟨x₂, hx₂⟩ :=
        Option.isSome_iff_exists.mp ((pmMate_isSome_iff st.pairs g₂).mpr (hgt g₂ y₂ hy₂).1)
      have hx_eq : x₁ = x₂ := by simpa [hx₁, hx₂] using heq
      have hm₁ := (pmMate_some_spec hpm.nodup hx₁).2.2
      have hm₂ := (pmMate_some_spec hpm.nodup hx₂).2.2
      rw [hx_eq, hm₂] at hm₁; exact Option.some.inj hm₁.symm
    · simp only [mem_pmRedFinset, pmIsRed] at hr
      cases hm : pmMate st.pairs r with
      | none => simp [hm] at hr
      | some g =>
        rw [hm] at hr
        exact ⟨g, by simpa [pmIsGreen] using hr, by simp [(pmMate_some_spec hpm.nodup hm).2.2]⟩
  have hdisj_UR : Disjoint (pmUnsatFinset st) (pmRedFinset st) := Finset.disjoint_left.mpr
    fun v hv hr ↦ by
      rw [mem_pmUnsatFinset] at hv; simp only [mem_pmRedFinset, pmIsRed] at hr
      cases hm : pmMate st.pairs v with
      | none => simp [hm] at hr
      | some _ => exact hv ((pmMate_isSome_iff st.pairs v).mp (by simp [hm]))
  have hdisj_UN : Disjoint (pmUnsatFinset st) (pmUncolFinset st) := Finset.disjoint_left.mpr
    fun v hv hn ↦ by
      simp only [mem_pmUnsatFinset, mem_pmUncolFinset, pmIsUncol, Bool.and_eq_true,
        Bool.not_eq_true', pmIsUnsat, Bool.not_eq_false', decide_eq_true_eq] at hv hn
      exact hv hn.1.1
  have hdisj_UG : Disjoint (pmUnsatFinset st) (pmGreenFinset st) := Finset.disjoint_left.mpr
    fun v hv hg ↦ by
      rw [mem_pmUnsatFinset] at hv; rw [mem_pmGreenFinset] at hg
      exact hv (hgt v _ (Option.isSome_iff_exists.mp hg).choose_spec).1
  have hdisj_RN : Disjoint (pmRedFinset st) (pmUncolFinset st) := Finset.disjoint_left.mpr
    fun v hr hn ↦ by simp only [mem_pmRedFinset, mem_pmUncolFinset, pmIsUncol,
      Bool.and_eq_true, Bool.not_eq_true'] at hr hn; simp [hr] at hn
  have hdisj_RG : Disjoint (pmRedFinset st) (pmGreenFinset st) := Finset.disjoint_left.mpr
    fun v hr hg ↦ by
      simp only [mem_pmRedFinset, pmIsRed] at hr; rw [mem_pmGreenFinset] at hg
      cases hm : pmMate st.pairs v with
      | none => simp [hm] at hr
      | some x =>
        rw [hm] at hr
        rcases (pmMate_some_spec hpm.nodup hm).2.1 with hvx | hxv
        · exact hcol (v, x) hvx ⟨by simpa [pmIsGreen] using hg, hr⟩
        · exact hcol (x, v) hxv ⟨hr, by simpa [pmIsGreen] using hg⟩
  have hdisj_NG : Disjoint (pmUncolFinset st) (pmGreenFinset st) := Finset.disjoint_left.mpr
    fun v hn hg ↦ by
      simp only [mem_pmUncolFinset, pmIsUncol, Bool.and_eq_true, Bool.not_eq_true'] at hn
      rw [mem_pmGreenFinset] at hg; simp [pmIsGreen, hg] at hn
  have hunion_univ : pmUnsatFinset st ∪ pmRedFinset st ∪ pmUncolFinset st ∪ pmGreenFinset st =
      Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h1 : pmIsUnsat st v = true
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)))
    by_cases h2 : pmIsRed st v = true
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)))
    by_cases h3 : pmIsGreen st v = true
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
    exact Or.inl (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [pmIsUncol, h1, h2, h3]⟩))
  have hcard_univ : (pmUnsatFinset st).card + (pmRedFinset st).card +
      (pmUncolFinset st).card + (pmGreenFinset st).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj_UR,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_UN, hdisj_RN⟩),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj_UG, hdisj_RG⟩, hdisj_NG⟩),
      hunion_univ, Finset.card_univ, Fintype.card_fin]
  have hsum_nat : (n - pmX hist) + pmR hist + (pmUncolFinset st).card + pmR hist = n := by
    simpa [hU_card, hred_eq, pmR_def] using hcard_univ
  refine ⟨hU_card, hred_eq, rfl, by omega, by omega, hX_le, fun v ↦ ?_,
    hdisj_UR, hdisj_UN, hdisj_UG, hdisj_RN, hdisj_RG, hdisj_NG⟩
  by_cases h1 : pmIsUnsat st v = true; · exact Or.inl h1
  by_cases h2 : pmIsRed st v = true; · exact Or.inr (Or.inl h2)
  by_cases h3 : pmIsGreen st v = true; · exact Or.inr (Or.inr (Or.inr h3))
  exact Or.inr (Or.inr (Or.inl (by simp [pmIsUncol, h1, h2, h3])))

private lemma pmStep_pairs_cases {n t : ℕ} {hist : Fin t → Fin n × Fin n} (uv : Fin n × Fin n) :
    let st := pmStateOfHist hist; let pairs' := (pmStep st t uv).pairs
    pairs' = st.pairs ∨
    (pairs' = st.pairs ++ [uv] ∧ pmIsUnsat st uv.1 = true ∧ pmIsUnsat st uv.2 = true ∧
      uv.2 ≠ uv.1) ∨
    (∃ x y, pmIsUnsat st uv.1 = false ∧ pmIsRed st uv.1 = true ∧ pmMate st.pairs uv.1 = some x ∧
      st.greenTarget x = some y ∧ pmIsUnsat st uv.2 = true ∧ uv.2 ≠ y ∧
      pairs' = (st.pairs.filter fun p ↦ !decide (p.1 = x ∨ p.2 = x)) ++ [(y, x), uv]) := by
  dsimp only; set st := pmStateOfHist hist
  by_cases h1 : pmIsUnsat st uv.1 = true
  · by_cases h2 : pmIsUnsat st uv.2 = true <;> by_cases hne : uv.2 ≠ uv.1
    · have hp : (pmStep st t uv).pairs = st.pairs ++ [uv] := by
        rw [pmStep_def]; simp [h1, h2, hne]
      exact Or.inr (Or.inl ⟨hp, h1, h2, hne⟩)
    · exact Or.inl (by rw [pmStep_def]; simp [h1, h2, hne])
    · exact Or.inl (by rw [pmStep_def]; simp [h1, h2, hne])
    · exact Or.inl (by rw [pmStep_def]; simp [h1, h2, hne])
  · have h1f : pmIsUnsat st uv.1 = false := Bool.eq_false_iff.mpr h1
    by_cases h3 : pmIsRed st uv.1 = true
    · cases hm : pmMate st.pairs uv.1 with
      | none => exact Or.inl (by rw [pmStep_def]; simp [h1f, h3, hm])
      | some x =>
        cases htx : st.greenTarget x with
        | none => exact Or.inl (by rw [pmStep_def]; simp [h1f, h3, hm, htx])
        | some y =>
          by_cases h4 : pmIsUnsat st uv.2 = true <;> by_cases hne : uv.2 ≠ y
          · have hp : (pmStep st t uv).pairs =
                (st.pairs.filter fun p ↦ !decide (p.1 = x ∨ p.2 = x)) ++ [(y, x), uv] := by
              rw [pmStep_def]; simp [h1f, h3, hm, htx, h4, hne]
            exact Or.inr (Or.inr ⟨x, y, h1f, h3, rfl, htx, h4, hne, hp⟩)
          · exact Or.inl (by rw [pmStep_def]; simp [h1f, h3, hm, htx, h4, hne])
          · exact Or.inl (by rw [pmStep_def]; simp [h1f, h3, hm, htx, h4, hne])
          · exact Or.inl (by rw [pmStep_def]; simp [h1f, h3, hm, htx, h4, hne])
    · exact Or.inl (by
        rw [pmStep_def]; simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl)

lemma pmX_step_abs_le {n t : ℕ} (hist : Fin t → Fin n × Fin n) (uv : Fin n × Fin n) :
    |(pmX (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) : ℝ) - (pmX hist : ℝ)| ≤ 2 := by
  have hinv := pmStateOfHist_invariant hist
  rw [pmX_def, pmX_def, pmStateOfHist_snoc]; set st := pmStateOfHist hist
  have hlen : (pmStep st t uv).pairs.length = st.pairs.length ∨
      (pmStep st t uv).pairs.length = st.pairs.length + 1 := by
    rcases pmStep_pairs_cases (hist := hist) uv with h | ⟨h, _⟩ | ⟨x, y, _, _, hm, _, _, _, h⟩
    · exact Or.inl (congrArg List.length h)
    · rw [h, List.length_append, List.length_singleton]; exact Or.inr rfl
    · obtain ⟨_, hmem, _⟩ := pmMate_some_spec hinv.1.nodup hm
      exact Or.inr (h ▸ (filter_remove_pair_perm hinv.1.nodup (hmem.elim Or.inr Or.inl)).2.1)
  rcases hlen with h | h <;> rw [h]
  · simp
  · push_cast; rw [show 2 * ((st.pairs.length : ℝ) + 1) - 2 * (st.pairs.length : ℝ) = 2 by ring]
    norm_num

lemma pmR_step_abs_le {n t : ℕ} (hist : Fin t → Fin n × Fin n) (uv : Fin n × Fin n) :
    |(pmR (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) : ℝ) - (pmR hist : ℝ)| ≤ n := by
  have h1 := pmStateInv_card_partition (pmStateOfHist_invariant hist)
  have h2 := pmStateInv_card_partition
    (pmStateOfHist_invariant (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv))
  rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ pmR hist by positivity,
    show (0 : ℝ) ≤ pmR (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) by positivity,
    show (pmR hist : ℝ) ≤ n by exact_mod_cast (by omega : pmR hist ≤ n),
    show (pmR (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) : ℝ) ≤ n by
      exact_mod_cast (by omega : pmR (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) ≤ n)]

/-- Monotonicity of matched vertex sets under `pmStep` on valid histories. -/
theorem pairVertices_subset_pmStep {n t : ℕ} {hist : Fin t → Fin n × Fin n}
    (uv : Fin n × Fin n) {v : Fin n} (hv : v ∈ pairVertices (pmStateOfHist hist).pairs) :
    v ∈ pairVertices (pmStep (pmStateOfHist hist) t uv).pairs := by
  have hinv := pmStateOfHist_invariant hist
  rcases pmStep_pairs_cases (hist := hist) uv with h | ⟨h, _⟩ | ⟨x, y, _, _, hm, _, _, _, h⟩
  · exact h ▸ hv
  · rw [h, pairVertices_def]; rw [pairVertices_def] at hv
    simp only [List.map_append, List.mem_append] at hv ⊢
    exact hv.elim (fun ha ↦ Or.inl (Or.inl ha)) (fun ha ↦ Or.inr (Or.inl ha))
  · obtain ⟨_, hmem, _⟩ := pmMate_some_spec hinv.1.nodup hm
    rw [h]
    exact (filter_remove_pair_perm hinv.1.nodup (hmem.elim Or.inr Or.inl)).1.mem_iff.mpr
      (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hv))))

/-- Unsaturated vertex sets shrink along prefixes: `pmUnsatFinset` at round `t₂` is contained in
`pmUnsatFinset` at any earlier round `t₁ ≤ t₂`. -/
theorem pmUnsatFinset_subset_castLE {n t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hist : Fin t₂ → Fin n × Fin n) :
    pmUnsatFinset (pmStateOfHist hist) ⊆
      pmUnsatFinset (pmStateOfHist (hist ∘ Fin.castLE hle)) := by
  induction t₂, hle using Nat.le_induction with
  | base => intro v hv; simpa using hv
  | succ m hm ih =>
    intro v hv
    have hcomp : (hist ∘ Fin.castSucc) ∘ Fin.castLE hm =
        hist ∘ Fin.castLE (Nat.le_succ_of_le hm) := funext fun _ ↦ rfl
    rw [← hcomp]; refine ih _ ?_; rw [mem_pmUnsatFinset] at hv ⊢
    exact fun hmem ↦ hv (pairVertices_subset_pmStep (hist (Fin.last m)) hmem)

end AdaptiveStrategy

/-! ### Section 2: Deferred-Decision Equivalence, Filtration, and Constancy -/

section DeferredFiltration

/-- Masked history projection hiding unsaturated targets of surviving green vertices at `t`. -/
def pmDeferredSkeleton {n t : ℕ} (hist : Fin t → Fin n × Fin n) :
    Fin t → Fin n × Option (Fin n) :=
  let st := pmStateOfHist hist
  fun s ↦
    if st.greenRound (hist s).1 = some s.1 then ((hist s).1, none)
    else ((hist s).1, some (hist s).2)

theorem pmDeferredSkeleton_def {n t : ℕ} (hist : Fin t → Fin n × Fin n) (s : Fin t) :
    pmDeferredSkeleton hist s =
      if (pmStateOfHist hist).greenRound (hist s).1 = some s.1 then ((hist s).1, none)
      else ((hist s).1, some (hist s).2) := (rfl)

/-- Deferred-decision equivalence `pmDeferredEquiv t hist₁ hist₂`: `hist₁` and `hist₂` differ
only on circle placements of surviving green creation rounds. -/
def pmDeferredEquiv {n : ℕ} (t : ℕ) (hist₁ hist₂ : Fin t → Fin n × Fin n) : Prop :=
  pmDeferredSkeleton hist₁ = pmDeferredSkeleton hist₂

theorem pmDeferredEquiv_def {n : ℕ} (t : ℕ) (hist₁ hist₂ : Fin t → Fin n × Fin n) :
    pmDeferredEquiv t hist₁ hist₂ ↔
      pmDeferredSkeleton hist₁ = pmDeferredSkeleton hist₂ := (Iff.rfl)

/-- Setoid induced by `pmDeferredEquiv t` on `Fin t → Fin n × Fin n`. -/
def pmDeferredSetoid (n t : ℕ) : Setoid (Fin t → Fin n × Fin n) where
  r := pmDeferredEquiv t
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Quotient projection of a trajectory onto its `t`-round deferred-decision class. -/
def pmDeferredKey {n k : ℕ} (t : ℕ) (ω : ℕ → StepSample n k) :
    Quotient (pmDeferredSetoid n t) :=
  Quotient.mk (pmDeferredSetoid n t) (SemiRandomStrategy.trajEdgePrefix t ω)

theorem pmDeferredKey_apply {n k : ℕ} (t : ℕ) (ω : ℕ → StepSample n k) :
    pmDeferredKey t ω =
      Quotient.mk (pmDeferredSetoid n t) (SemiRandomStrategy.trajEdgePrefix t ω) := (rfl)

theorem pmDeferredSetoid_r {n t : ℕ} (h₁ h₂ : Fin t → Fin n × Fin n) :
    (pmDeferredSetoid n t).r h₁ h₂ ↔ pmDeferredEquiv t h₁ h₂ := (Iff.rfl)

theorem pmEraseTargets_apply {n : ℕ} (gt : Fin n → Option (Fin n)) (gr : Fin n → Option ℕ)
    (a b : Fin n) (x? : Option (Fin n)) (g : Fin n) :
    (pmEraseTargets gt gr a b x?).1 g =
      (if x? = some g then none
        else match gt g with | some w => if w = a ∨ w = b then none else some w | none => none) ∧
    (pmEraseTargets gt gr a b x?).2 g =
      (if ((pmEraseTargets gt gr a b x?).1 g).isSome then gr g else none) := ⟨rfl, rfl⟩

theorem pmAdaptiveChoose_def (n k : ℕ) [NeZero k] (t : ℕ)
    (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) :
    pmAdaptiveChoose n k t hist sq =
      match (List.finRange k).find? fun i ↦ pmIsUnsat (pmStateOfHist hist) (sq i) with
      | some i₀ =>
          if hU : (pmUnsatFinset (pmStateOfHist hist)).Nonempty then
            uniformCirclePMF i₀ (pmUnsatFinset (pmStateOfHist hist)) hU
          else PMF.pure (i₀, sq i₀)
      | none => match (List.finRange k).find? fun i ↦ pmIsRed (pmStateOfHist hist) (sq i) with
        | some i₀ =>
            if hU : (pmUnsatFinset (pmStateOfHist hist)).Nonempty then
              uniformCirclePMF i₀ (pmUnsatFinset (pmStateOfHist hist)) hU
            else PMF.pure (i₀, sq i₀)
        | none => match (List.finRange k).find? fun i ↦ pmIsUncol (pmStateOfHist hist) (sq i) with
          | some i₀ =>
              if hU : (pmUnsatFinset (pmStateOfHist hist)).Nonempty then
                uniformCirclePMF i₀ (pmUnsatFinset (pmStateOfHist hist)) hU
              else PMF.pure (i₀, sq i₀)
          | none => PMF.pure (⟨0, NeZero.pos k⟩, sq ⟨0, NeZero.pos k⟩) := (rfl)

theorem pmIsGreen_def {n : ℕ} (st : PMState n) (v : Fin n) :
    pmIsGreen st v = (st.greenTarget v).isSome := (rfl)
theorem pmIsRed_def {n : ℕ} (st : PMState n) (v : Fin n) :
    pmIsRed st v =
      match pmMate st.pairs v with | some x => pmIsGreen st x | none => false := (rfl)
theorem pmIsUnsat_def {n : ℕ} (st : PMState n) (v : Fin n) :
    pmIsUnsat st v = !decide (v ∈ pairVertices st.pairs) := (rfl)
theorem pmIsUncol_def {n : ℕ} (st : PMState n) (v : Fin n) :
    pmIsUncol st v = (!pmIsUnsat st v && !pmIsRed st v && !pmIsGreen st v) := (rfl)

theorem PMStateInv_def {n t : ℕ} (hist : Fin t → Fin n × Fin n) (st : PMState n) :
    PMStateInv hist st ↔
      IsPairMatching (semiRandomGraphOfHist hist) st.pairs ∧
      (∀ p ∈ st.pairs, ¬ (pmIsGreen st p.1 = true ∧ pmIsGreen st p.2 = true)) ∧
      (∀ g y, st.greenTarget g = some y →
        g ∈ pairVertices st.pairs ∧ y ∈ pmUnsatFinset st ∧
        ∃ e < t, (semiRandomGraphOfHist hist).IsLink e g y) ∧
      (∀ g, (st.greenTarget g).isSome ↔ (st.greenRound g).isSome) ∧
      (∀ g r, st.greenRound g = some r →
        ∃ h : r < t, (hist ⟨r, h⟩).1 = g ∧ some (hist ⟨r, h⟩).2 = st.greenTarget g) := (Iff.rfl)

theorem pmStateOfHist_succ {n t : ℕ} (hist : Fin (t + 1) → Fin n × Fin n) :
    pmStateOfHist hist =
      pmStep (pmStateOfHist (hist ∘ Fin.castSucc)) t (hist (Fin.last t)) := (rfl)

theorem pmMate_some_iff {n : ℕ} {pairs : List (Fin n × Fin n)} (hnd : (pairVertices pairs).Nodup)
    {v x : Fin n} (h : pmMate pairs v = some x) :
    x ≠ v ∧ ((v, x) ∈ pairs ∨ (x, v) ∈ pairs) ∧ pmMate pairs x = some v :=
  pmMate_some_spec hnd h

theorem pmStep_red_pairs_length {n : ℕ} {pairs : List (Fin n × Fin n)}
    (hnd : (pairVertices pairs).Nodup) {x u y v : Fin n}
    (hxu : (x, u) ∈ pairs ∨ (u, x) ∈ pairs) :
    ((pairs.filter fun p ↦ !decide (p.1 = x ∨ p.2 = x)) ++ [(y, x), (u, v)]).length =
      pairs.length + 1 := (filter_remove_pair_perm (y := y) (v := v) hnd hxu).2.1

private lemma greenRound_lt_of_eq_some {n t : ℕ} {hist : Fin t → Fin n × Fin n} {g : Fin n}
    {r : ℕ} (hr : (pmStateOfHist hist).greenRound g = some r) : r < t :=
  ((pmStateOfHist_invariant hist).2.2.2.2 g r hr).choose

private lemma greenRound_castSucc_eq_some_of_eq_some {n t : ℕ}
    {hist : Fin (t + 1) → Fin n × Fin n} {g : Fin n} {r : ℕ} (hrt : r < t)
    (hr : (pmStateOfHist hist).greenRound g = some r) :
    (pmStateOfHist (hist ∘ Fin.castSucc)).greenRound g = some r := by
  have hsnoc : hist = Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hist ∘ Fin.castSucc)
      (hist (Fin.last t)) := funext (Fin.lastCases (by simp) fun _ ↦ by simp)
  rw [hsnoc, pmStateOfHist_snoc] at hr
  set st := pmStateOfHist (hist ∘ Fin.castSucc); dsimp only [pmStep] at hr
  split_ifs at hr with h1 h2 h3 h4 h5
  · exact ((pmEraseTargets_spec st.greenTarget st.greenRound _ _ none
      (pmStateOfHist_invariant _).2.2.2.1).2.1 g r hr).2
  · exact hr
  · cases hm : pmMate st.pairs (hist (Fin.last t)).1 with
    | none => simp [pmIsRed, hm] at h3
    | some x =>
      rw [hm] at hr; dsimp only at hr; cases htx : st.greenTarget x with
      | none => simp [pmIsRed, hm, pmIsGreen, htx] at h3
      | some y =>
        rw [htx] at hr; dsimp only at hr; split_ifs at hr with hv
        · exact ((pmEraseTargets_spec st.greenTarget st.greenRound _ _ (some x)
            (pmStateOfHist_invariant _).2.2.2.1).2.1 g r hr).2
        · dsimp only at hr; split_ifs at hr; exact hr
  · dsimp only at hr; split_ifs at hr
    · cases hr; exact absurd hrt (lt_irrefl _)
    · exact hr
  · exact hr
  · exact hr

private lemma greenRound_castLE_eq_some {n t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {hist : Fin t₂ → Fin n × Fin n} {g : Fin n} {r : ℕ} (hr_lt : r < t₁)
    (hr : (pmStateOfHist hist).greenRound g = some r) :
    (pmStateOfHist (hist ∘ Fin.castLE hle)).greenRound g = some r := by
  induction t₂, hle using Nat.le_induction with
  | base => simpa using hr
  | succ m hm ih =>
    have hcomp : (hist ∘ Fin.castSucc) ∘ Fin.castLE hm =
        hist ∘ Fin.castLE (Nat.le_succ_of_le hm) := funext fun _ ↦ rfl
    exact ih (by simpa only [hcomp] using
      greenRound_castSucc_eq_some_of_eq_some (lt_of_lt_of_le hr_lt hm) hr)

private lemma greenRound_step_surviving_case_c {n t : ℕ} (hist : Fin t → Fin n × Fin n)
    (s : Fin t) (hs : (pmStateOfHist hist).greenRound (hist s).1 = some s.1) :
    ∀ r : Fin t, s ≤ r →
      let st_r := pmStateOfHist (hist ∘ Fin.castLE (Nat.succ_le_of_lt r.2))
      (r = s → pmIsUncol (pmStateOfHist (hist ∘ Fin.castLE r.2.le)) (hist s).1 = true ∧
        pmIsUnsat (pmStateOfHist (hist ∘ Fin.castLE r.2.le)) (hist s).2 = true) ∧
      (st_r.greenRound (hist s).1 = some s.1 ∧
        st_r.greenTarget (hist s).1 = some (hist s).2) := by
  intro r hsr; have hm := Nat.succ_le_of_lt r.2
  have hgr_r : (pmStateOfHist (hist ∘ Fin.castLE hm)).greenRound (hist s).1 = some s.1 :=
    greenRound_castLE_eq_some hm (Nat.lt_of_le_of_lt hsr (Nat.lt_succ_self r.1)) hs
  obtain ⟨_, _, hval⟩ := (pmStateOfHist_invariant _).2.2.2.2 (hist s).1 s.1 hgr_r
  refine ⟨fun hrs ↦ ?_, hgr_r, hval.symm⟩
  subst r
  have hsnoc : hist ∘ Fin.castLE (Nat.succ_le_of_lt s.2) =
      Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hist ∘ Fin.castLE s.2.le) (hist s) := by
    funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Fin.castLE]
  have hgr_s := hgr_r; rw [hsnoc, pmStateOfHist_snoc] at hgr_s
  set st := pmStateOfHist (hist ∘ Fin.castLE s.2.le)
  have hnot : st.greenRound (hist s).1 ≠ some s.1 :=
    fun h0 ↦ lt_irrefl s.1 (greenRound_lt_of_eq_some h0)
  dsimp only [pmStep] at hgr_s; split_ifs at hgr_s with h1 h2 h3 h4 h5
  · exact absurd ((pmEraseTargets_spec st.greenTarget st.greenRound _ _ none
      (pmStateOfHist_invariant _).2.2.2.1).2.1 _ _ hgr_s).2 hnot
  · exact absurd hgr_s hnot
  · cases hm0 : pmMate st.pairs (hist s).1 with
    | none => simp [pmIsRed, hm0] at h3
    | some x =>
      rw [hm0] at hgr_s; dsimp only at hgr_s; cases htx : st.greenTarget x with
      | none => simp [pmIsRed, hm0, pmIsGreen, htx] at h3
      | some y =>
        rw [htx] at hgr_s; dsimp only at hgr_s; split_ifs at hgr_s with hv
        · exact absurd ((pmEraseTargets_spec st.greenTarget st.greenRound _ _ (some x)
            (pmStateOfHist_invariant _).2.2.2.1).2.1 _ _ hgr_s).2 hnot
        · dsimp only at hgr_s; split_ifs at hgr_s; exact absurd hgr_s hnot
  · exact ⟨h4, h5⟩
  · exact absurd hgr_s hnot
  · exact absurd hgr_s hnot

private lemma pmDeferredSkeleton_eq_iff_state {n t : ℕ} (hist₁ hist₂ : Fin t → Fin n × Fin n)
    (hskel : pmDeferredSkeleton hist₁ = pmDeferredSkeleton hist₂) :
    ∀ (r : ℕ) (hr : r ≤ t),
      let st₁ := pmStateOfHist (hist₁ ∘ Fin.castLE hr)
      let st₂ := pmStateOfHist (hist₂ ∘ Fin.castLE hr)
      st₁.pairs = st₂.pairs ∧ st₁.greenRound = st₂.greenRound ∧
      (∀ g : Fin n, ∀ s : ℕ, st₁.greenRound g = some s →
        (pmStateOfHist hist₁).greenRound g ≠ some s → st₁.greenTarget g = st₂.greenTarget g) := by
  let S : Set (Fin t) := {s | (pmDeferredSkeleton hist₁ s).2 = none}
  have hS_def₁ : ∀ s : Fin t, s ∈ S ↔
      (pmStateOfHist hist₁).greenRound (hist₁ s).1 = some s.1 := fun s ↦ by
    change (pmDeferredSkeleton hist₁ s).2 = none ↔ _; rw [pmDeferredSkeleton_def]
    split_ifs with h <;> simp [h]
  have hS_def₂ : ∀ s : Fin t, s ∈ S ↔
      (pmStateOfHist hist₂).greenRound (hist₂ s).1 = some s.1 := fun s ↦ by
    change (pmDeferredSkeleton hist₁ s).2 = none ↔ _
    rw [congrFun hskel s, pmDeferredSkeleton_def]; split_ifs with h <;> simp [h]
  have hfst : ∀ s : Fin t, (hist₁ s).1 = (hist₂ s).1 := fun s ↦ by
    have hs := congrFun hskel s; rw [pmDeferredSkeleton_def, pmDeferredSkeleton_def] at hs
    split_ifs at hs <;> exact (Prod.mk.inj hs).1
  have hsnd_nmem : ∀ s : Fin t, s ∉ S → hist₁ s = hist₂ s := fun s hs ↦ by
    have hsk := congrFun hskel s; rw [pmDeferredSkeleton_def, pmDeferredSkeleton_def] at hsk
    simp only [mt (hS_def₁ s).mpr hs, mt (hS_def₂ s).mpr hs, ↓reduceIte] at hsk
    exact Prod.ext (Prod.mk.inj hsk).1 (Option.some.inj (Prod.mk.inj hsk).2)
  intro r; induction r with
  | zero => intro _; exact ⟨rfl, rfl, fun _ _ h0 _ ↦ by simp [pmStateOfHist, pmInitState] at h0⟩
  | succ r ih =>
    intro hr; have hr_le : r ≤ t := Nat.le_of_succ_le hr
    obtain ⟨hp_prev, hgr_prev, hgt_prev⟩ := ih hr_le
    set st₁ := pmStateOfHist (hist₁ ∘ Fin.castLE hr_le)
    set st₂ := pmStateOfHist (hist₂ ∘ Fin.castLE hr_le)
    have hiff₁ := (pmStateOfHist_invariant (hist₁ ∘ Fin.castLE hr_le)).2.2.2.1
    have hiff₂ := (pmStateOfHist_invariant (hist₂ ∘ Fin.castLE hr_le)).2.2.2.1
    have hfinal_inv₁ := pmStateOfHist_invariant hist₁
    have hgreen_iff : ∀ v, pmIsGreen st₁ v = pmIsGreen st₂ v := fun v ↦ by
      simp only [pmIsGreen]; rw [Bool.eq_iff_iff, hiff₁ v, hiff₂ v, hgr_prev]
    have hunsat_eq : ∀ v, pmIsUnsat st₁ v = pmIsUnsat st₂ v := fun v ↦ by
      simp [pmIsUnsat, hp_prev]
    have hred_eq : ∀ v, pmIsRed st₁ v = pmIsRed st₂ v := fun v ↦ by
      simp [pmIsRed, hp_prev, hgreen_iff]
    have huncol_eq : ∀ v, pmIsUncol st₁ v = pmIsUncol st₂ v := fun v ↦ by
      simp [pmIsUncol, hunsat_eq, hred_eq, hgreen_iff]
    have hnone_gt : ∀ g, st₁.greenRound g = none →
        st₁.greenTarget g = none ∧ st₂.greenTarget g = none := fun g hgn ↦
      ⟨Option.eq_none_iff_forall_not_mem.mpr fun w hw ↦ by
          have h0 := (hiff₁ g).mp (by rw [Option.mem_def.mp hw]; rfl)
          change (st₁.greenRound g).isSome = true at h0; simp [hgn] at h0,
       Option.eq_none_iff_forall_not_mem.mpr fun w hw ↦ by
          have h0 := (hiff₂ g).mp (by rw [Option.mem_def.mp hw]; rfl)
          change (st₂.greenRound g).isSome = true at h0; rw [← hgr_prev] at h0
          change (st₁.greenRound g).isSome = true at h0; simp [hgn] at h0⟩
    let sr : Fin t := ⟨r, hr⟩
    have hcast_snoc : ∀ h : Fin t → Fin n × Fin n, h ∘ Fin.castLE hr =
        Fin.snoc (α := fun _ ↦ Fin n × Fin n) (h ∘ Fin.castLE hr_le) (h sr) := fun h ↦ by
      funext j; refine Fin.lastCases (by simp [sr, Fin.castLE]) (fun _ ↦ by simp [Fin.castLE]) j
    have hsn₁ : pmStateOfHist (hist₁ ∘ Fin.castLE hr) = pmStep st₁ r (hist₁ sr) := by
      rw [hcast_snoc hist₁, pmStateOfHist_snoc]
    have hsn₂ : pmStateOfHist (hist₂ ∘ Fin.castLE hr) = pmStep st₂ r (hist₂ sr) := by
      rw [hcast_snoc hist₂, pmStateOfHist_snoc]
    dsimp only; rw [hsn₁, hsn₂]
    by_cases hsr : sr ∈ S
    · have hc₁ :=
        (greenRound_step_surviving_case_c hist₁ sr ((hS_def₁ sr).mp hsr) sr le_rfl).1 rfl
      have hc₂ :=
        (greenRound_step_surviving_case_c hist₂ sr ((hS_def₂ sr).mp hsr) sr le_rfl).1 rfl
      have hfst_r : (hist₁ sr).1 = (hist₂ sr).1 := hfst sr
      change pmIsUncol st₁ (hist₁ sr).1 = true ∧ pmIsUnsat st₁ (hist₁ sr).2 = true at hc₁
      change pmIsUncol st₂ (hist₂ sr).1 = true ∧ pmIsUnsat st₂ (hist₂ sr).2 = true at hc₂
      have hc₁_u : pmIsUnsat st₁ (hist₁ sr).1 = false ∧ pmIsRed st₁ (hist₁ sr).1 = false := by
        have h0 := hc₁.1
        simp only [pmIsUncol, Bool.and_eq_true, Bool.not_eq_true'] at h0; exact h0.1
      have hc₂_u : pmIsUnsat st₂ (hist₂ sr).1 = false ∧ pmIsRed st₂ (hist₂ sr).1 = false := by
        have h0 := hc₂.1
        simp only [pmIsUncol, Bool.and_eq_true, Bool.not_eq_true'] at h0; exact h0.1
      rw [pmStep_def, pmStep_def]
      simp only [hc₁_u.1, hc₁_u.2, hc₁.1, hc₁.2, hc₂_u.1, hc₂_u.2, hc₂.1, hc₂.2,
        ↓reduceIte, Bool.false_eq_true]
      refine ⟨hp_prev, funext fun g ↦ by simp only [hfst_r, hgr_prev], fun g s hgr_s hdiff ↦ ?_⟩
      by_cases hg : g = (hist₁ sr).1
      · subst hg; simp only [↓reduceIte] at hgr_s; cases hgr_s
        exact absurd ((hS_def₁ sr).mp hsr) hdiff
      · have hg2 : g ≠ (hist₂ sr).1 := hfst_r ▸ hg
        simp only [hg, hg2, ↓reduceIte] at hgr_s ⊢; exact hgt_prev g s hgr_s hdiff
    · rw [← hsnd_nmem sr hsr]; set u := (hist₁ sr).1; set v := (hist₁ sr).2
      have huv_eq : hist₁ sr = (u, v) := rfl
      have hsurv_not_erased : ∀ g s, st₁.greenRound g = some s →
          (pmStateOfHist hist₁).greenRound g = some s →
          (pmStep st₁ r (u, v)).greenRound g = some s ∧
          (pmStep st₂ r (u, v)).greenRound g = some s := by
        intro g s hgr_st₁ hgr_fin₁; have hlt_sr : s < r := greenRound_lt_of_eq_some hgr_st₁
        have hs_mem₁ : (⟨s, hlt_sr.trans hr⟩ : Fin t) ∈ S := by
          rw [hS_def₁]; obtain ⟨_, h1, _⟩ := hfinal_inv₁.2.2.2.2 g s hgr_fin₁
          simpa [h1] using hgr_fin₁
        have hg_eq₁ := (hfinal_inv₁.2.2.2.2 g s hgr_fin₁).choose_spec.1
        have hc₁ := (greenRound_step_surviving_case_c hist₁ ⟨s, hlt_sr.trans hr⟩
          ((hS_def₁ _).mp hs_mem₁) sr hlt_sr.le).2.1
        have hc₂ := (greenRound_step_surviving_case_c hist₂ ⟨s, hlt_sr.trans hr⟩
          ((hS_def₂ _).mp hs_mem₁) sr hlt_sr.le).2.1
        rw [hg_eq₁] at hc₁; rw [← hfst ⟨s, hlt_sr.trans hr⟩, hg_eq₁] at hc₂
        change (pmStateOfHist (hist₁ ∘ Fin.castLE hr)).greenRound g = some s at hc₁
        change (pmStateOfHist (hist₂ ∘ Fin.castLE hr)).greenRound g = some s at hc₂
        rw [hsn₁, huv_eq] at hc₁; rw [hsn₂, ← hsnd_nmem sr hsr, huv_eq] at hc₂
        exact ⟨hc₁, hc₂⟩
      rw [huv_eq, pmStep_def, pmStep_def]
      rw [← hunsat_eq u, ← hunsat_eq v, ← hred_eq u, ← huncol_eq u, ← hp_prev]
      by_cases hu_unsat : pmIsUnsat st₁ u = true
      · simp only [hu_unsat, ↓reduceIte]
        by_cases hv_unsat : (pmIsUnsat st₁ v && decide (v ≠ u)) = true
        · simp only [hv_unsat, ↓reduceIte, true_and]
          refine ⟨funext fun g ↦ ?_, fun g s hgr_s hdiff ↦ ?_⟩
          · by_cases hg_none : st₁.greenRound g = none
            · obtain ⟨ht1, ht2⟩ := hnone_gt g hg_none; simp [pmEraseTargets, ht1, ht2]
            · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hg_none
              by_cases hsurv : (pmStateOfHist hist₁).greenRound g = some s
              · obtain ⟨hs1, hs2⟩ := hsurv_not_erased g s hs hsurv
                rw [pmStep_def] at hs1 hs2
                simp only [hu_unsat, hv_unsat, ↓reduceIte] at hs1
                simp only [hunsat_eq u ▸ hu_unsat, hunsat_eq v ▸ hv_unsat, ↓reduceIte] at hs2
                exact hs1.trans hs2.symm
              · simp only [pmEraseTargets, hgt_prev g s hs hsurv, congrFun hgr_prev g]
          · obtain ⟨_, hgr1⟩ :=
              (pmEraseTargets_spec st₁.greenTarget st₁.greenRound u v none hiff₁).2.1 g s hgr_s
            dsimp only [pmEraseTargets]; rw [hgt_prev g s hgr1 hdiff]
        · simp only [hv_unsat, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hp_prev, hgr_prev, hgt_prev⟩
      · simp only [hu_unsat, Bool.false_eq_true, ↓reduceIte]
        by_cases hu_red : pmIsRed st₁ u = true
        · simp only [hu_red, ↓reduceIte]
          cases hm : pmMate st₁.pairs u with
          | none => simp [pmIsRed, hm] at hu_red
          | some x =>
            dsimp only; have hgx_some : (st₁.greenTarget x).isSome = true := by
              simpa [pmIsRed, hm, pmIsGreen] using hu_red
            obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hgx_some
            obtain ⟨s_x, hs_x⟩ := Option.isSome_iff_exists.mp ((hiff₁ x).mp hgx_some)
            have hgx_not_surv : (pmStateOfHist hist₁).greenRound x ≠ some s_x := fun hfin ↦ by
              have hlt : s_x < r := greenRound_lt_of_eq_some hs_x
              have hs_mem : (⟨s_x, hlt.trans hr⟩ : Fin t) ∈ S := by
                rw [hS_def₁]; obtain ⟨_, h1, _⟩ := hfinal_inv₁.2.2.2.2 x s_x hfin
                simpa [h1] using hfin
              have h1 := (hfinal_inv₁.2.2.2.2 x s_x hfin).choose_spec.1
              have hstep_r := (greenRound_step_surviving_case_c hist₁ ⟨s_x, hlt.trans hr⟩
                ((hS_def₁ _).mp hs_mem) sr hlt.le).2.1
              change (pmStateOfHist (hist₁ ∘ Fin.castLE hr)).greenRound (hist₁ ⟨s_x, _⟩).1 =
                some s_x at hstep_r
              rw [h1, hsn₁, huv_eq] at hstep_r
              have hstep_none : (pmStep st₁ r (u, v)).greenRound x = none := by
                rw [pmStep_def]
                simp only [hu_unsat, hu_red, hm, hy, ↓reduceIte, Bool.false_eq_true]
                split_ifs <;> simp [pmEraseTargets]
              rw [hstep_r] at hstep_none; cases hstep_none
            have hy₂ : st₂.greenTarget x = some y := (hgt_prev x s_x hs_x hgx_not_surv) ▸ hy
            rw [hy, hy₂]; dsimp only
            by_cases hv_aug : (pmIsUnsat st₁ v && decide (v ≠ y)) = true
            · simp only [hv_aug, ↓reduceIte, true_and]
              refine ⟨funext fun g ↦ ?_, fun g s hgr_s hdiff ↦ ?_⟩
              · by_cases hg_none : st₁.greenRound g = none
                · obtain ⟨ht1, ht2⟩ := hnone_gt g hg_none
                  dsimp only [pmEraseTargets]; simp only [ht1, ht2, hgr_prev]
                · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hg_none
                  by_cases hsurv : (pmStateOfHist hist₁).greenRound g = some s
                  · obtain ⟨hs1, hs2⟩ := hsurv_not_erased g s hs hsurv
                    rw [pmStep_def] at hs1 hs2
                    simp only [hu_unsat, hu_red, hm, hy, hv_aug, ↓reduceIte,
                      Bool.false_eq_true] at hs1
                    simp only [hunsat_eq u ▸ hu_unsat, hred_eq u ▸ hu_red, ← hp_prev, hm, hy₂,
                      hunsat_eq v ▸ hv_aug, ↓reduceIte, Bool.false_eq_true] at hs2
                    exact hs1.trans hs2.symm
                  · dsimp only [pmEraseTargets]
                    simp only [hgt_prev g s hs hsurv, congrFun hgr_prev g]
              · obtain ⟨_, hgr1⟩ :=
                  (pmEraseTargets_spec st₁.greenTarget st₁.greenRound y v (some x) hiff₁).2.1
                    g s hgr_s
                dsimp only [pmEraseTargets]; rw [hgt_prev g s hgr1 hdiff]
            · simp only [hv_aug, Bool.false_eq_true, ↓reduceIte, true_and]
              refine ⟨funext fun g ↦ by split_ifs <;> simp [hgr_prev], fun g s hgr_s hdiff ↦ ?_⟩
              split_ifs at hgr_s with hgx; simp only [hgx, ↓reduceIte, hgt_prev g s hgr_s hdiff]
        · simp only [hu_red, Bool.false_eq_true, ↓reduceIte]
          by_cases hu_uncol : pmIsUncol st₁ u = true
          · simp only [hu_uncol, ↓reduceIte]
            by_cases hv_unsat : pmIsUnsat st₁ v = true
            · simp only [hv_unsat, ↓reduceIte, true_and]
              refine ⟨funext fun g ↦ by split_ifs <;> simp [hgr_prev], fun g s hgr_s hdiff ↦ ?_⟩
              by_cases hgu : g = u
              · subst hgu; simp only [↓reduceIte] at hgr_s ⊢
              · simp only [hgu, ↓reduceIte] at hgr_s ⊢; exact hgt_prev g s hgr_s hdiff
            · simp only [hv_unsat, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hp_prev, hgr_prev, hgt_prev⟩
          · simp only [hu_uncol, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hp_prev, hgr_prev, hgt_prev⟩

theorem pmDeferredEquiv_pairs_eq {n t : ℕ} {h₁ h₂ : Fin t → Fin n × Fin n}
    (heq : pmDeferredEquiv t h₁ h₂) : (pmStateOfHist h₁).pairs = (pmStateOfHist h₂).pairs := by
  simpa [Function.comp_def] using (pmDeferredSkeleton_eq_iff_state h₁ h₂ heq t le_rfl).1
theorem pmDeferredEquiv_greenRound_eq {n t : ℕ} {h₁ h₂ : Fin t → Fin n × Fin n}
    (heq : pmDeferredEquiv t h₁ h₂) :
    (pmStateOfHist h₁).greenRound = (pmStateOfHist h₂).greenRound := by
  simpa [Function.comp_def] using (pmDeferredSkeleton_eq_iff_state h₁ h₂ heq t le_rfl).2.1
theorem pmDeferredEquiv_pmX_eq {n t : ℕ} {h₁ h₂ : Fin t → Fin n × Fin n}
    (heq : pmDeferredEquiv t h₁ h₂) : pmX h₁ = pmX h₂ := by
  rw [pmX_def, pmX_def, pmDeferredEquiv_pairs_eq heq]
theorem pmDeferredEquiv_pmR_eq {n t : ℕ} {h₁ h₂ : Fin t → Fin n × Fin n}
    (heq : pmDeferredEquiv t h₁ h₂) : pmR h₁ = pmR h₂ := by
  rw [pmR_def, pmR_def]
  have h1 := pmStateOfHist_invariant h₁; have h2 := pmStateOfHist_invariant h₂
  have hset : pmGreenFinset (pmStateOfHist h₁) = pmGreenFinset (pmStateOfHist h₂) := by
    ext v
    simp only [mem_pmGreenFinset, h1.2.2.2.1 v, h2.2.2.2.1 v, pmDeferredEquiv_greenRound_eq heq]
  rw [hset]

theorem pmDeferredEquiv_castSucc {n t : ℕ} {h₁ h₂ : Fin (t + 1) → Fin n × Fin n}
    (heq : pmDeferredEquiv (t + 1) h₁ h₂) :
    pmDeferredEquiv t (h₁ ∘ Fin.castSucc) (h₂ ∘ Fin.castSucc) := by
  have hgr_t : (pmStateOfHist (h₁ ∘ Fin.castSucc)).greenRound =
      (pmStateOfHist (h₂ ∘ Fin.castSucc)).greenRound := by
    have hc : ∀ h : Fin (t + 1) → Fin n × Fin n,
        h ∘ Fin.castLE (Nat.le_succ t) = h ∘ Fin.castSucc := fun _ ↦ funext fun _ ↦ rfl
    simpa only [hc] using (pmDeferredSkeleton_eq_iff_state h₁ h₂ heq t (Nat.le_succ t)).2.1
  rw [pmDeferredEquiv_def]; funext s; have hsk := congrFun heq s.castSucc
  have hfst : (h₁ s.castSucc).1 = (h₂ s.castSucc).1 := by
    rw [pmDeferredSkeleton_def, pmDeferredSkeleton_def] at hsk
    split_ifs at hsk <;> exact (Prod.mk.inj hsk).1
  rw [pmDeferredSkeleton_def, pmDeferredSkeleton_def]
  by_cases hs : (pmStateOfHist (h₂ ∘ Fin.castSucc)).greenRound (h₂ s.castSucc).1 = some s.1
  · have hs1 : (pmStateOfHist (h₁ ∘ Fin.castSucc)).greenRound (h₁ s.castSucc).1 = some s.1 := by
      rw [hgr_t, hfst]; exact hs
    simp only [Function.comp_apply, hs1, hs, ↓reduceIte]; exact Prod.ext hfst rfl
  · have hs1 : (pmStateOfHist (h₁ ∘ Fin.castSucc)).greenRound (h₁ s.castSucc).1 ≠ some s.1 := by
      rw [hgr_t, hfst]; exact hs
    have hn₁ : (pmStateOfHist h₁).greenRound (h₁ s.castSucc).1 ≠ some s.1 :=
      fun h0 ↦ hs1 (greenRound_castSucc_eq_some_of_eq_some s.2 h0)
    have hn₂ : (pmStateOfHist h₂).greenRound (h₂ s.castSucc).1 ≠ some s.1 :=
      fun h0 ↦ hs (greenRound_castSucc_eq_some_of_eq_some s.2 h0)
    rw [pmDeferredSkeleton_def, pmDeferredSkeleton_def] at hsk
    simp only [Fin.val_castSucc, hn₁, hn₂, ↓reduceIte] at hsk
    simp only [Function.comp_apply, hs1, hs, ↓reduceIte]; exact hsk

theorem pmDeferredEquiv_castLE {n t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {h₁ h₂ : Fin t₂ → Fin n × Fin n}
    (heq : pmDeferredEquiv t₂ h₁ h₂) :
    pmDeferredEquiv t₁ (h₁ ∘ Fin.castLE ht) (h₂ ∘ Fin.castLE ht) := by
  induction t₂, ht using Nat.le_induction with
  | base => exact heq
  | succ m hm ih => exact ih (pmDeferredEquiv_castSucc heq)

private lemma measurable_pmDeferredKey {n k : ℕ} (t : ℕ) :
    Measurable (pmDeferredKey (n := n) (k := k) t) := by
  have h1 : SemiRandomStrategy.trajEdgePrefix (n := n) (k := k) t =
      fun ω (s : Fin t) ↦ trajEdges ω s.1 :=
    funext fun ω ↦ funext fun s ↦ SemiRandomStrategy.trajEdgePrefix_apply t ω s
  exact Measurable.of_discrete.comp (h1 ▸ measurable_trajEdges_prefix t)

/-- Deferred-decision filtration on `ℕ → StepSample n k`: at round `t`, reveals
`pmDeferredKey t ω` (all edge choices except unsaturated targets of surviving green edges). -/
def pmDeferredFiltration (n k : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → StepSample n k)) where
  seq t := MeasurableSpace.comap (pmDeferredKey (n := n) (k := k) t) ⊤
  mono' t₁ t₂ ht s := fun ⟨A, _, hA⟩ ↦ by
    let trunc : Quotient (pmDeferredSetoid n t₂) → Quotient (pmDeferredSetoid n t₁) :=
      Quotient.lift (fun h ↦ Quotient.mk (pmDeferredSetoid n t₁) (h ∘ Fin.castLE ht))
        fun _ _ h ↦ Quotient.sound (pmDeferredEquiv_castLE ht h)
    have htr : trunc ∘ pmDeferredKey (n := n) (k := k) t₂ =
        pmDeferredKey (n := n) (k := k) t₁ := funext fun ω ↦ Quotient.sound (by
      change pmDeferredEquiv t₁ _ _; rw [pmDeferredEquiv_def]; congr 1; funext j; simp)
    refine ⟨trunc ⁻¹' A, trivial, ?_⟩; rw [← hA, ← Set.preimage_comp, htr]
  le' t := fun _ ⟨A, _, hA⟩ ↦ hA ▸ MeasurableSet.of_discrete.preimage (measurable_pmDeferredKey t)

theorem pmDeferredFiltration_seq (n k t : ℕ) :
    pmDeferredFiltration n k t = MeasurableSpace.comap (pmDeferredKey (n := n) (k := k) t) ⊤ :=
  (rfl)
theorem stronglyAdapted_pmX (n k : ℕ) :
    StronglyAdapted (pmDeferredFiltration n k)
      (fun t ω ↦ (pmX (SemiRandomStrategy.trajEdgePrefix t ω) : ℝ)) := fun t ↦ by
  let f : Quotient (pmDeferredSetoid n t) → ℝ := Quotient.lift (fun h ↦ (pmX h : ℝ))
    fun _ _ heq ↦ congrArg Nat.cast (pmDeferredEquiv_pmX_eq heq)
  change StronglyMeasurable[pmDeferredFiltration n k t] (f ∘ pmDeferredKey (n := n) (k := k) t)
  exact Measurable.stronglyMeasurable fun A _ ↦ ⟨f ⁻¹' A, trivial, rfl⟩
theorem stronglyAdapted_pmR (n k : ℕ) :
    StronglyAdapted (pmDeferredFiltration n k)
      (fun t ω ↦ (pmR (SemiRandomStrategy.trajEdgePrefix t ω) : ℝ)) := fun t ↦ by
  let f : Quotient (pmDeferredSetoid n t) → ℝ := Quotient.lift (fun h ↦ (pmR h : ℝ))
    fun _ _ heq ↦ congrArg Nat.cast (pmDeferredEquiv_pmR_eq heq)
  change StronglyMeasurable[pmDeferredFiltration n k t] (f ∘ pmDeferredKey (n := n) (k := k) t)
  exact Measurable.stronglyMeasurable fun A _ ↦ ⟨f ⁻¹' A, trivial, rfl⟩

theorem pmAdaptiveChoose_eq_of_state_eq {n k t : ℕ} [NeZero k]
    {h₁ h₂ : Fin t → Fin n × Fin n}
    (hp : (pmStateOfHist h₁).pairs = (pmStateOfHist h₂).pairs)
    (hgr : (pmStateOfHist h₁).greenRound = (pmStateOfHist h₂).greenRound) (sq : Fin k → Fin n) :
    pmAdaptiveChoose n k t h₁ sq = pmAdaptiveChoose n k t h₂ sq := by
  have h1 := pmStateOfHist_invariant h₁; have h2 := pmStateOfHist_invariant h₂
  have hg : ∀ v, pmIsGreen (pmStateOfHist h₁) v = pmIsGreen (pmStateOfHist h₂) v := fun v ↦ by
    simp only [pmIsGreen]; rw [Bool.eq_iff_iff, h1.2.2.2.1 v, h2.2.2.2.1 v, hgr]
  have hu : ∀ v, pmIsUnsat (pmStateOfHist h₁) v = pmIsUnsat (pmStateOfHist h₂) v :=
    fun v ↦ by simp [pmIsUnsat, hp]
  have hr : ∀ v, pmIsRed (pmStateOfHist h₁) v = pmIsRed (pmStateOfHist h₂) v :=
    fun v ↦ by simp [pmIsRed, hp, hg]
  have hc : ∀ v, pmIsUncol (pmStateOfHist h₁) v = pmIsUncol (pmStateOfHist h₂) v :=
    fun v ↦ by simp [pmIsUncol, hu, hr, hg]
  have hU : pmUnsatFinset (pmStateOfHist h₁) = pmUnsatFinset (pmStateOfHist h₂) := by
    ext v; simp [pmUnsatFinset, hu]
  simp only [pmAdaptiveChoose, hu, hr, hc, hU]

theorem historyPMF_pmAdaptiveStrategy_snoc {n k t : ℕ} [NeZero n] [NeZero k]
    (h : Fin t → Fin n × Fin n) (uv : Fin n × Fin n) :
    (pmAdaptiveStrategy n k).historyPMF (t + 1) (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv) =
      (pmAdaptiveStrategy n k).historyPMF t h *
        ∑ sq : Fin k → Fin n, ((n ^ k : ℕ) : ℝ≥0∞)⁻¹ * ∑ iv : Fin k × Fin n,
          if (sq iv.1, iv.2) = uv then pmAdaptiveChoose n k t h sq iv else 0 := by
  rw [SemiRandomStrategy.historyPMF_succ, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single h]
  · congr 1; rw [PMF.bind_apply, tsum_fintype]; refine Finset.sum_congr rfl fun sq _ ↦ ?_
    rw [uniformSquaresPMF_apply]; congr 1; rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun iv _ ↦ ?_; rw [pmAdaptiveStrategy_choose]
    have hiff : (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv =
        Fin.snoc (α := fun _ ↦ Fin n × Fin n) h (sq iv.1, iv.2)) ↔ (sq iv.1, iv.2) = uv := by
      rw [Fin.snoc_inj]; simp [eq_comm]
    by_cases hc : (sq iv.1, iv.2) = uv <;> simp [hiff, hc]
  · intro h' _ hne
    have hz : ((uniformSquaresPMF n k).bind fun sq ↦
        ((pmAdaptiveStrategy n k).choose t h' sq).map fun iv ↦
          Fin.snoc (α := fun _ ↦ Fin n × Fin n) h' (sq iv.1, iv.2))
        (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv) = 0 := by
      rw [PMF.bind_apply, tsum_fintype]; refine Finset.sum_eq_zero fun sq _ ↦ ?_
      have hm0 : (((pmAdaptiveStrategy n k).choose t h' sq).map fun iv ↦
          Fin.snoc (α := fun _ ↦ Fin n × Fin n) h' (sq iv.1, iv.2))
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv) = 0 := by
        rw [PMF.map_apply, tsum_fintype]; refine Finset.sum_eq_zero fun iv _ ↦ ?_
        have hneq : Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv ≠
            Fin.snoc (α := fun _ ↦ Fin n × Fin n) h' (sq iv.1, iv.2) :=
          fun hh ↦ hne ((Fin.snoc_inj.mp hh).1.symm)
        simp [hneq]
      rw [hm0, mul_zero]
    rw [hz, mul_zero]
  · intro hh; exact absurd (Finset.mem_univ h) hh

/-- **Literal Constancy on Deferred-Decision Classes**: `(pmAdaptiveStrategy n k).historyPMF t` is
identically equal on any two histories `h₁, h₂` with `pmDeferredEquiv t h₁ h₂`. -/
theorem pmAdaptiveStrategy_historyPMF_const_of_deferredEquiv {n k t : ℕ} [NeZero n] [NeZero k]
    {h₁ h₂ : Fin t → Fin n × Fin n} (heq : pmDeferredEquiv t h₁ h₂) :
    (pmAdaptiveStrategy n k).historyPMF t h₁ = (pmAdaptiveStrategy n k).historyPMF t h₂ := by
  induction t with
  | zero =>
    rw [show h₁ = Fin.elim0 from funext fun i ↦ i.elim0,
      show h₂ = Fin.elim0 from funext fun i ↦ i.elim0]
  | succ t ih =>
    have heq' := pmDeferredEquiv_castSucc heq
    set h₁' := h₁ ∘ Fin.castSucc; set h₂' := h₂ ∘ Fin.castSucc
    set uv₁ := h₁ (Fin.last t); set uv₂ := h₂ (Fin.last t)
    have hsn₁ : h₁ = Fin.snoc (α := fun _ ↦ Fin n × Fin n) h₁' uv₁ :=
      funext (Fin.lastCases (by simp [uv₁]) fun _ ↦ by simp [h₁'])
    have hsn₂ : h₂ = Fin.snoc (α := fun _ ↦ Fin n × Fin n) h₂' uv₂ :=
      funext (Fin.lastCases (by simp [uv₂]) fun _ ↦ by simp [h₂'])
    rw [hsn₁, hsn₂, historyPMF_pmAdaptiveStrategy_snoc,
      historyPMF_pmAdaptiveStrategy_snoc, ih heq']
    congr 1; have hp_eq := pmDeferredEquiv_pairs_eq heq'
    have hgr_eq := pmDeferredEquiv_greenRound_eq heq'
    refine Finset.sum_congr rfl fun sq _ ↦ congrArg _ ?_
    rw [pmAdaptiveChoose_eq_of_state_eq hp_eq hgr_eq sq]
    by_cases hlast : (pmStateOfHist h₁).greenRound (h₁ (Fin.last t)).1 = some t
    · have hsk := congrFun heq (Fin.last t)
      have hlast₂ : (pmStateOfHist h₂).greenRound (h₂ (Fin.last t)).1 = some t := by
        dsimp only [pmDeferredSkeleton] at hsk; simp only [Fin.val_last, hlast, ↓reduceIte] at hsk
        by_contra hnot; simp only [hnot, ↓reduceIte] at hsk; cases (Prod.mk.inj hsk).2
      have hfst : uv₁.1 = uv₂.1 := by
        dsimp only [pmDeferredSkeleton] at hsk
        simp only [Fin.val_last, hlast, hlast₂, ↓reduceIte] at hsk; exact (Prod.mk.inj hsk).1
      have hc₁ :=
        (greenRound_step_surviving_case_c h₁ (Fin.last t) hlast (Fin.last t) le_rfl).1 rfl
      have hc₂ :=
        (greenRound_step_surviving_case_c h₂ (Fin.last t) hlast₂ (Fin.last t) le_rfl).1 rfl
      have hcast₁ : h₁ ∘ Fin.castLE (Fin.last t).2.le = h₁' := funext fun _ ↦ rfl
      have hcast₂ : h₂ ∘ Fin.castLE (Fin.last t).2.le = h₂' := funext fun _ ↦ rfl
      rw [hcast₁] at hc₁; rw [hcast₂] at hc₂
      have hv₁ : uv₁.2 ∈ pmUnsatFinset (pmStateOfHist h₂') := by
        rw [mem_pmUnsatFinset, ← hp_eq]; simpa [pmIsUnsat, uv₁] using hc₁.2
      have hv₂ : uv₂.2 ∈ pmUnsatFinset (pmStateOfHist h₂') := by
        simpa [pmIsUnsat, uv₂] using hc₂.2
      have hU_ne : (pmUnsatFinset (pmStateOfHist h₂')).Nonempty := ⟨uv₂.2, hv₂⟩
      have hch_form : ∀ (f : PMF (Fin k × Fin n)) (i₀ : Fin k),
          f = uniformCirclePMF i₀ (pmUnsatFinset (pmStateOfHist h₂')) hU_ne →
          (∑ iv : Fin k × Fin n, if (sq iv.1, iv.2) = uv₁ then f iv else 0) =
          (∑ iv : Fin k × Fin n, if (sq iv.1, iv.2) = uv₂ then f iv else 0) := fun f i₀ hch ↦ by
        rw [hch]; by_cases hsq : sq i₀ = uv₁.1
        · have hsum_one : ∀ u_v : Fin n × Fin n, u_v.1 = uv₁.1 →
              u_v.2 ∈ pmUnsatFinset (pmStateOfHist h₂') →
              (∑ iv : Fin k × Fin n, if (sq iv.1, iv.2) = u_v then
                uniformCirclePMF i₀ (pmUnsatFinset (pmStateOfHist h₂')) hU_ne iv else 0) =
              ((pmUnsatFinset (pmStateOfHist h₂')).card : ℝ≥0∞)⁻¹ := fun u_v hu1 hvm ↦ by
            rw [Finset.sum_eq_single (i₀, u_v.2)]
            · have hp : (sq i₀, u_v.2) = u_v := Prod.ext (hsq.trans hu1.symm) rfl
              simp [hp, hvm]
            · intro iv _ hiv; by_cases hc : (sq iv.1, iv.2) = u_v
              · simp only [hc, ↓reduceIte, uniformCirclePMF_apply]
                simp [show iv.1 ≠ i₀ from fun hi ↦ hiv (Prod.ext hi (Prod.mk.inj hc).2)]
              · simp [hc]
            · intro hh; exact absurd (Finset.mem_univ _) hh
          exact (hsum_one uv₁ rfl hv₁).trans (hsum_one uv₂ hfst.symm hv₂).symm
        · have hzero : ∀ u_v : Fin n × Fin n, u_v.1 = uv₁.1 →
              (∑ iv : Fin k × Fin n, if (sq iv.1, iv.2) = u_v then
                uniformCirclePMF i₀ (pmUnsatFinset (pmStateOfHist h₂')) hU_ne iv else 0) = 0 :=
            fun u_v hu1 ↦ Finset.sum_eq_zero fun iv _ ↦ by
              rw [uniformCirclePMF_apply]; split_ifs with h1 h2
              · exact absurd
                  ((congrArg sq h2.1).symm.trans ((congrArg Prod.fst h1).trans hu1)) hsq
              all_goals rfl
          exact (hzero uv₁ rfl).trans (hzero uv₂ hfst.symm).symm
      dsimp only [pmAdaptiveChoose]
      cases hfu : (List.finRange k).find? fun i ↦ pmIsUnsat (pmStateOfHist h₂') (sq i) with
      | some i₀ => exact hch_form _ i₀ (by dsimp only; simp only [hU_ne, ↓reduceDIte])
      | none =>
        cases hfr : (List.finRange k).find? fun i ↦ pmIsRed (pmStateOfHist h₂') (sq i) with
        | some i₀ => exact hch_form _ i₀ (by dsimp only; simp only [hU_ne, ↓reduceDIte])
        | none =>
          cases hfc : (List.finRange k).find? fun i ↦ pmIsUncol (pmStateOfHist h₂') (sq i) with
          | some i₀ => exact hch_form _ i₀ (by dsimp only; simp only [hU_ne, ↓reduceDIte])
          | none =>
            have h0_none := List.find?_eq_none.mp hfc ⟨0, NeZero.pos k⟩ (List.mem_finRange _)
            have hu_uncol : pmIsUncol (pmStateOfHist h₂') uv₁.1 = true := by
              have h1 := pmStateOfHist_invariant h₁'; have h2 := pmStateOfHist_invariant h₂'
              have hg' : ∀ v, pmIsGreen (pmStateOfHist h₁') v =
                  pmIsGreen (pmStateOfHist h₂') v := fun v ↦ by
                simp only [pmIsGreen]; rw [Bool.eq_iff_iff, h1.2.2.2.1 v, h2.2.2.2.1 v, hgr_eq]
              simpa [pmIsUncol, pmIsUnsat, pmIsRed, hp_eq, hg'] using hc₁.1
            have hne0 : sq ⟨0, NeZero.pos k⟩ ≠ uv₁.1 :=
              fun heq0 ↦ by rw [heq0] at h0_none; simp [hu_uncol] at h0_none
            have hpure0 : ∀ u_v : Fin n × Fin n, u_v.1 = uv₁.1 →
                (∑ iv : Fin k × Fin n, if (sq iv.1, iv.2) = u_v then
                  PMF.pure (⟨0, NeZero.pos k⟩, sq ⟨0, NeZero.pos k⟩) iv else 0) = 0 :=
              fun u_v hu1 ↦ Finset.sum_eq_zero fun iv _ ↦ by
                rw [PMF.pure_apply]; split_ifs with h1 h2
                · exact absurd ((congrArg Prod.fst (h2 ▸ h1)).trans hu1) hne0
                all_goals rfl
            exact (hpure0 uv₁ rfl).trans (hpure0 uv₂ hfst.symm).symm
    · have hsk := congrFun heq (Fin.last t)
      have hlast₂ : (pmStateOfHist h₂).greenRound (h₂ (Fin.last t)).1 ≠ some t := fun h2 ↦ by
        dsimp only [pmDeferredSkeleton] at hsk
        simp only [Fin.val_last, hlast, h2, ↓reduceIte] at hsk; cases (Prod.mk.inj hsk).2
      dsimp only [pmDeferredSkeleton] at hsk
      simp only [Fin.val_last, hlast, hlast₂, ↓reduceIte] at hsk
      have huv_eq := Prod.ext (Prod.mk.inj hsk).1 (Option.some.inj (Prod.mk.inj hsk).2)
      dsimp only [uv₁, uv₂]; simp_rw [huv_eq]

end DeferredFiltration

end Papers.arxiv_2302_13330
