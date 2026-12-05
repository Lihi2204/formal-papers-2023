module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Kehagias, "On the Nash
   Equilibria of a Simple Discounted Duel", arXiv:2304.05024 (v1),
   https://arxiv.org/abs/2304.05024. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.TreeMeasure
public import Papers.arxiv_2304_05024.Game

/-!
# Infinite-History Probability Measure and Expected Payoff Identity (Section 2)

This module constructs the canonical probability measure $\Pr(\cdot \mid s(0), \sigma_1, \sigma_2)$
on infinite histories `InfiniteHistory` induced by an initial state $s_0 \in S$ and admissible
strategies $\sigma_1, \sigma_2 \in \Sigma$, using `ProbabilityTheory.treePathMeasure` from
`PaperLib.Probability.TreeMeasure`, and bridges Section 2's path-integral definition of
$\overline{Q}_n(s(0), \sigma_1, \sigma_2) = \mathbb{E}[Q_n(h) \mid s(0), \sigma_1, \sigma_2]$
to `expectedPayoff`.

## Main declarations

- `Papers.arxiv_2304_05024.DuelStep`: One-round trajectory element `(s(t), f(t+1))`.
- `Papers.arxiv_2304_05024.infiniteHistoryMeasEquiv`: Measurable equivalence between
  `InfiniteHistory` and one-sided sequences `ℕ → DuelStep`.
- `Papers.arxiv_2304_05024.historyMeasure`: Probability measure on `InfiniteHistory` induced by
  `(p₁, p₂, s₀, σ₁, σ₂)`.
- `Papers.arxiv_2304_05024.prefixHistory`: Finite history prefix of length `T` from an
  `InfiniteHistory`.
- `Papers.arxiv_2304_05024.ae_isAdmissibleInfiniteHistory_historyMeasure`,
  `Papers.arxiv_2304_05024.ae_isAdmissibleFiniteHistory_historyMeasure`,
  `Papers.arxiv_2304_05024.ae_isAdmissibleAction_historyMeasure`, and
  `Papers.arxiv_2304_05024.ae_dichotomy_historyMeasure`: Almost sure admissibility of infinite
  histories (`IsAdmissibleInfiniteHistory`), finite prefixes, individual round actions
  (`IsAdmissibleAction`), and the path dichotomy under `historyMeasure`.
- `Papers.arxiv_2304_05024.integrable_historyPayoff`: Bochner integrability of `historyPayoff`
  under `historyMeasure`.
- `Papers.arxiv_2304_05024.integral_historyPayoff_eq_expectedPayoff`,
  `Papers.arxiv_2304_05024.duelUtility_eq_integral`, and
  `Papers.arxiv_2304_05024.isDuelNashEquilibrium_iff_integral`: Exact expectation identity
  `∫ h, historyPayoff γ n h ∂(historyMeasure ...) = expectedPayoff γ p₁ p₂ n s₀ σ₁ σ₂` and the
  corresponding Nash equilibrium characterization.
- `Papers.arxiv_2304_05024.historyMeasure_congr_of_isAdmissible` and
  `Papers.arxiv_2304_05024.expectedPayoff_congr_of_isAdmissible`: Invariance of the path measure
  and expected payoffs under strategy modifications off admissible finite histories.
-/

public section

namespace Papers.arxiv_2304_05024

open Finset MeasureTheory ProbabilityTheory

/-- One-round trajectory observation `(s(t), f(t + 1))` pairing the state at round `t` with the
subsequent joint action. -/
abbrev DuelStep : Type := DuelState × (Player → Bool)

instance instMeasurableSpacePlayer : MeasurableSpace Player := ⊤

instance instMeasurableSingletonClassPlayer : MeasurableSingletonClass Player := ⟨fun _ ↦ trivial⟩

instance instMeasurableSpaceDuelState : MeasurableSpace DuelState := ⊤

instance instMeasurableSingletonClassDuelState : MeasurableSingletonClass DuelState :=
  ⟨fun _ ↦ trivial⟩

/-- Canonical bijection between `InfiniteHistory` and `ℕ → DuelStep`. -/
def infiniteHistoryEquivSeq : InfiniteHistory ≃ (ℕ → DuelStep) where
  toFun h t := (h.state t, h.action t)
  invFun ω := ⟨fun t ↦ (ω t).1, fun t ↦ (ω t).2⟩
  left_inv h := by cases h; rfl
  right_inv _ := rfl

instance instMeasurableSpaceInfiniteHistory : MeasurableSpace InfiniteHistory :=
  MeasurableSpace.comap infiniteHistoryEquivSeq inferInstance

/-- Measurable equivalence between `InfiniteHistory` and `ℕ → DuelStep`. -/
def infiniteHistoryMeasEquiv : InfiniteHistory ≃ᵐ (ℕ → DuelStep) where
  toEquiv := infiniteHistoryEquivSeq
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := by
    refine Measurable.of_comap_le ?_
    change MeasurableSpace.comap (⇑infiniteHistoryEquivSeq.symm)
        (MeasurableSpace.comap infiniteHistoryEquivSeq MeasurableSpace.pi) ≤
      MeasurableSpace.pi
    rw [MeasurableSpace.comap_comp]
    have hcomp : (⇑infiniteHistoryEquivSeq ∘ ⇑infiniteHistoryEquivSeq.symm) = id := by
      ext ω t <;> rfl
    rw [hcomp, MeasurableSpace.comap_id]

@[simp]
theorem infiniteHistoryMeasEquiv_state (h : InfiniteHistory) (t : ℕ) :
    (infiniteHistoryMeasEquiv h t).1 = h.state t := by
  unfold infiniteHistoryMeasEquiv infiniteHistoryEquivSeq
  rfl

@[simp]
theorem infiniteHistoryMeasEquiv_action (h : InfiniteHistory) (t : ℕ) :
    (infiniteHistoryMeasEquiv h t).2 = h.action t := by
  unfold infiniteHistoryMeasEquiv infiniteHistoryEquivSeq
  rfl

@[simp]
theorem infiniteHistoryMeasEquiv_symm_state (ω : ℕ → DuelStep) (t : ℕ) :
    (infiniteHistoryMeasEquiv.symm ω).state t = (ω t).1 := by
  unfold infiniteHistoryMeasEquiv infiniteHistoryEquivSeq
  rfl

@[simp]
theorem infiniteHistoryMeasEquiv_symm_action (ω : ℕ → DuelStep) (t : ℕ) :
    (infiniteHistoryMeasEquiv.symm ω).action t = (ω t).2 := by
  unfold infiniteHistoryMeasEquiv infiniteHistoryEquivSeq
  rfl

/-- Extract the transition list `[(f(1), s(1)), ..., (f(T), s(T))]` from a
nonempty prefix `[(s(0), f(1)), ..., (s(T-1), f(T))]` and next state `s(T)`. -/
def stepsFromPairs : List DuelStep → DuelState → List ((Player → Bool) × DuelState)
  | [], _ => []
  | (_, f) :: rest, sNext =>
    match rest with
    | [] => [(f, sNext)]
    | (s₁, _) :: _ => (f, s₁) :: stepsFromPairs rest sNext

private theorem length_stepsFromPairs (w : List DuelStep) (sNext : DuelState) :
    (stepsFromPairs w sNext).length = w.length := by
  induction w with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨sx, fx⟩
    cases rest with
    | nil => rfl
    | cons y rest' =>
      rcases y with ⟨sy, fy⟩
      change (stepsFromPairs ((sy, fy) :: rest') sNext).length + 1 =
        ((sy, fy) :: rest').length + 1
      rw [ih]

private theorem currentState_stepsFromPairs (sHead : DuelState) (f₁ : Player → Bool)
    (rest : List DuelStep) (sNext : DuelState) :
    (FiniteHistory.mk sHead (stepsFromPairs ((sHead, f₁) :: rest) sNext)).currentState =
      sNext := by
  induction rest generalizing sHead f₁ with
  | nil => rfl
  | cons y rest' ih =>
    rcases y with ⟨s₁, f₂⟩
    have hprep :
        (⟨sHead, stepsFromPairs ((sHead, f₁) :: (s₁, f₂) :: rest') sNext⟩ : FiniteHistory) =
          (FiniteHistory.mk s₁ (stepsFromPairs ((s₁, f₂) :: rest') sNext)).prependStep
            sHead f₁ := rfl
    rw [hprep, FiniteHistory.currentState_prependStep]
    exact ih s₁ f₂

/-- Tree-indexed Markov transition kernel weights on `DuelStep = DuelState × (Player → Bool)`
generated by `(p₁, p₂, s₀, σ₁, σ₂)`. -/
noncomputable def duelTreeTransition (p₁ p₂ : ℝ) (s₀ : DuelState) (σ₁ σ₂ : Strategy) :
    List DuelStep → DuelStep → ℝ
  | [], a =>
    if a.1 = s₀ then
      jointActionProb (σ₁ (FiniteHistory.initial s₀)) (σ₂ (FiniteHistory.initial s₀)) a.2
    else 0
  | (sHead, f₁) :: rest, a =>
    let sLast := match rest.getLast? with | none => sHead | some (s, _) => s
    let fLast := match rest.getLast? with | none => f₁ | some (_, f) => f
    let hNext : FiniteHistory := ⟨sHead, stepsFromPairs ((sHead, f₁) :: rest) a.1⟩
    transitionProb p₁ p₂ sLast fLast a.1 * jointActionProb (σ₁ hNext) (σ₂ hNext) a.2

theorem duelTreeTransition_nonneg {p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (s₀ : DuelState) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂)
    (w : List DuelStep) (a : DuelStep) :
    0 ≤ duelTreeTransition p₁ p₂ s₀ σ₁ σ₂ w a := by
  cases w with
  | nil =>
    dsimp [duelTreeTransition]
    split_ifs
    · have h1 := hσ₁.1 (FiniteHistory.initial s₀)
      have h2 := hσ₂.1 (FiniteHistory.initial s₀)
      exact jointActionProb_nonneg h1.1 h1.2 h2.1 h2.2 a.2
    · exact le_rfl
  | cons head rest =>
    rcases head with ⟨sHead, f₁⟩
    dsimp [duelTreeTransition]
    have h1 := hσ₁.1 ⟨sHead, stepsFromPairs ((sHead, f₁) :: rest) a.1⟩
    have h2 := hσ₂.1 ⟨sHead, stepsFromPairs ((sHead, f₁) :: rest) a.1⟩
    exact mul_nonneg (transitionProb_nonneg hp₁₀ hp₁₁ hp₂₀ hp₂₁ _ _ _)
      (jointActionProb_nonneg h1.1 h1.2 h2.1 h2.2 a.2)

theorem sum_duelTreeTransition_eq_one (p₁ p₂ : ℝ) (s₀ : DuelState) (σ₁ σ₂ : Strategy)
    (w : List DuelStep) :
    ∑ a : DuelStep, duelTreeTransition p₁ p₂ s₀ σ₁ σ₂ w a = 1 := by
  rw [Fintype.sum_prod_type]
  cases w with
  | nil =>
    dsimp [duelTreeTransition]
    have hite : ∀ s' : DuelState,
        (∑ f : Player → Bool,
          if s' = s₀ then
            jointActionProb (σ₁ (FiniteHistory.initial s₀))
              (σ₂ (FiniteHistory.initial s₀)) f
          else 0) =
        if s' = s₀ then 1 else 0 := by
      intro s'
      split_ifs
      · exact sum_jointActionProb_eq_one _ _
      · exact sum_const_zero
    simp only [hite, sum_ite_eq', mem_univ, ↓reduceIte]
  | cons head rest =>
    rcases head with ⟨sHead, f₁⟩
    dsimp [duelTreeTransition]
    simp_rw [← mul_sum, sum_jointActionProb_eq_one, mul_one, sum_transitionProb_eq_one]

/-- The sequence-space tree Markov path measure on `ℕ → DuelStep` induced by `(s₀, σ₁, σ₂)`. -/
noncomputable def seqHistoryMeasure (p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (s₀ : DuelState) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    Measure (ℕ → DuelStep) :=
  treePathMeasure (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂)
    (duelTreeTransition_nonneg hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂)
    (sum_duelTreeTransition_eq_one p₁ p₂ s₀ σ₁ σ₂)

instance instIsProbabilityMeasure_seqHistoryMeasure {p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (s₀ : DuelState) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    IsProbabilityMeasure (seqHistoryMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂) := by
  rw [seqHistoryMeasure]
  infer_instance

/-- Probability measure on `InfiniteHistory` induced by initial state `s₀` and admissible strategies
`σ₁, σ₂ ∈ Σ` (Section 2). -/
noncomputable def historyMeasure (p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (s₀ : DuelState) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    Measure InfiniteHistory :=
  (seqHistoryMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂).map infiniteHistoryMeasEquiv.symm

instance instIsProbabilityMeasure_historyMeasure {p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (s₀ : DuelState) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    IsProbabilityMeasure (historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂) := by
  rw [historyMeasure, Measure.isProbabilityMeasure_map_iff
    infiniteHistoryMeasEquiv.symm.measurable.aemeasurable]
  infer_instance

/-- Equivalence splitting a word of length `t + 2` into its first letter and length-`t + 1`
tail. -/
private def wordLengthConsEquiv (α : Type*) (t : ℕ) :
    {w : List α // w.length = t + 1} ≃ α × {w' : List α // w'.length = t} where
  toFun w :=
    match h : w.1 with
    | [] => False.elim (by have := w.2; rw [h] at this; simp at this)
    | a :: rest => (a, ⟨rest, by have := w.2; rw [h] at this; simpa using this⟩)
  invFun p := ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
  left_inv w := by
    rcases w with ⟨_ | ⟨a, rest⟩, hw⟩
    · simp at hw
    · rfl
  right_inv p := by
    rcases p with ⟨a, ⟨rest, hrest⟩⟩
    rfl

private theorem duelTreeTransition_cons_empty (p₁ p₂ : ℝ) (s₀ : DuelState) (σ₁ σ₂ : Strategy)
    (s' : DuelState) (f₁ : Player → Bool) (a : DuelStep) :
    duelTreeTransition p₁ p₂ s₀ σ₁ σ₂ [(s', f₁)] a =
      transitionProb p₁ p₂ s' f₁ a.1 *
        duelTreeTransition p₁ p₂ a.1
          (shiftStrategy σ₁ s' f₁) (shiftStrategy σ₂ s' f₁) [] a := by
  simp only [duelTreeTransition, List.getLast?_nil, ↓reduceIte]
  rfl

private theorem duelTreeTransition_cons_cons (p₁ p₂ : ℝ) (s₀ s₁ : DuelState)
    (σ₁ σ₂ : Strategy) (s' : DuelState) (f₁ : Player → Bool) (x : DuelStep)
    (xs : List DuelStep) (a : DuelStep) :
    duelTreeTransition p₁ p₂ s₀ σ₁ σ₂ ((s', f₁) :: x :: xs) a =
      duelTreeTransition p₁ p₂ s₁ (shiftStrategy σ₁ s' f₁) (shiftStrategy σ₂ s' f₁)
        (x :: xs) a := by
  rcases x with ⟨sx, fx⟩
  cases xs with
  | nil => rfl
  | cons y ys =>
    dsimp [duelTreeTransition]
    rw [List.getLast?_cons_cons]
    rfl

private theorem wordWeight_duelTreeTransition_cons (p₁ p₂ : ℝ) (s₀ : DuelState)
    (σ₁ σ₂ : Strategy) (s' : DuelState) (f₁ : Player → Bool) (w' : List DuelStep)
    (hw' : 0 < w'.length) :
    wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂) ((s', f₁) :: w') =
      duelTreeTransition p₁ p₂ s₀ σ₁ σ₂ [] (s', f₁) *
        transitionProb p₁ p₂ s' f₁ (w'[0]'hw').1 *
        wordWeight (duelTreeTransition p₁ p₂ (w'[0]'hw').1
          (shiftStrategy σ₁ s' f₁) (shiftStrategy σ₂ s' f₁)) w' := by
  rcases w' with _ | ⟨⟨s₁, f₂⟩, rest⟩
  · simp at hw'
  · conv_lhs => rw [wordWeight_def]
    have hlen : ((s', f₁) :: (s₁, f₂) :: rest).length = rest.length + 2 := rfl
    have hlen' : ((s₁, f₂) :: rest).length = rest.length + 1 := rfl
    refine (Fintype.prod_equiv (finCongr hlen) _ (fun k : Fin (rest.length + 2) ↦
      duelTreeTransition p₁ p₂ s₀ σ₁ σ₂
        (((s', f₁) :: (s₁, f₂) :: rest).take k.1)
        (((s', f₁) :: (s₁, f₂) :: rest)[k.1]'k.2)) (fun _ ↦ rfl)).trans ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hrest_eq :
        wordWeight (duelTreeTransition p₁ p₂ s₁
          (shiftStrategy σ₁ s' f₁) (shiftStrategy σ₂ s' f₁)) ((s₁, f₂) :: rest) =
        ∏ k : Fin (rest.length + 1),
          duelTreeTransition p₁ p₂ s₁ (shiftStrategy σ₁ s' f₁) (shiftStrategy σ₂ s' f₁)
            (((s₁, f₂) :: rest).take k.1) (((s₁, f₂) :: rest)[k.1]'k.2) := by
      rw [wordWeight_def]
      exact Fintype.prod_equiv (finCongr hlen') _ _ fun _ ↦ rfl
    dsimp only [List.getElem_cons_zero]
    rw [hrest_eq, Fin.prod_univ_succ]
    have h0 :
        duelTreeTransition p₁ p₂ s₀ σ₁ σ₂
            (((s', f₁) :: (s₁, f₂) :: rest).take 0)
            (((s', f₁) :: (s₁, f₂) :: rest)[0]) =
          duelTreeTransition p₁ p₂ s₀ σ₁ σ₂ [] (s', f₁) := rfl
    have h1 :
        duelTreeTransition p₁ p₂ s₀ σ₁ σ₂
            (((s', f₁) :: (s₁, f₂) :: rest).take 1)
            (((s', f₁) :: (s₁, f₂) :: rest)[1]) =
          transitionProb p₁ p₂ s' f₁ s₁ *
            duelTreeTransition p₁ p₂ s₁ (shiftStrategy σ₁ s' f₁) (shiftStrategy σ₂ s' f₁)
              (((s₁, f₂) :: rest).take 0) (((s₁, f₂) :: rest)[0]) := by
      simpa using duelTreeTransition_cons_empty p₁ p₂ s₀ σ₁ σ₂ s' f₁ (s₁, f₂)
    have htail :
        ∀ j : Fin rest.length,
          duelTreeTransition p₁ p₂ s₀ σ₁ σ₂
              (((s', f₁) :: (s₁, f₂) :: rest).take (j.1 + 2))
              (((s', f₁) :: (s₁, f₂) :: rest)[j.1 + 2]'(by simp)) =
            duelTreeTransition p₁ p₂ s₁ (shiftStrategy σ₁ s' f₁) (shiftStrategy σ₂ s' f₁)
              (((s₁, f₂) :: rest).take (j.1 + 1))
              (((s₁, f₂) :: rest)[j.1 + 1]'(by simp)) := by
      intro j
      have htake : ((s', f₁) :: (s₁, f₂) :: rest).take (j.1 + 2) =
          (s', f₁) :: ((s₁, f₂) :: rest).take (j.1 + 1) := rfl
      have htake' : ((s₁, f₂) :: rest).take (j.1 + 1) = (s₁, f₂) :: rest.take j.1 := rfl
      have hget : ((s', f₁) :: (s₁, f₂) :: rest)[j.1 + 2]'(by simp) =
          ((s₁, f₂) :: rest)[j.1 + 1]'(by simp) := rfl
      rw [htake, htake', hget]
      exact duelTreeTransition_cons_cons p₁ p₂ s₀ s₁ σ₁ σ₂ s' f₁ (s₁, f₂) (rest.take j.1) _
    have hprod_eq :
        (∏ j : Fin rest.length,
          duelTreeTransition p₁ p₂ s₀ σ₁ σ₂
            (((s', f₁) :: (s₁, f₂) :: rest).take (j.1 + 2))
            (((s', f₁) :: (s₁, f₂) :: rest)[j.1 + 2]'(by simp))) =
        ∏ j : Fin rest.length,
          duelTreeTransition p₁ p₂ s₁ (shiftStrategy σ₁ s' f₁) (shiftStrategy σ₂ s' f₁)
            (((s₁, f₂) :: rest).take (j.1 + 1))
            (((s₁, f₂) :: rest)[j.1 + 1]'(by simp)) :=
      Finset.prod_congr rfl fun j _ ↦ htail j
    simp only [Fin.val_zero, Fin.val_succ] at h0 h1 htail ⊢
    change (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂
        (((s', f₁) :: (s₁, f₂) :: rest).take 0)
        (((s', f₁) :: (s₁, f₂) :: rest)[0])) *
      ((duelTreeTransition p₁ p₂ s₀ σ₁ σ₂
        (((s', f₁) :: (s₁, f₂) :: rest).take 1)
        (((s', f₁) :: (s₁, f₂) :: rest)[1])) *
        ∏ j : Fin rest.length,
          duelTreeTransition p₁ p₂ s₀ σ₁ σ₂
            (((s', f₁) :: (s₁, f₂) :: rest).take (j.1 + 2))
            (((s', f₁) :: (s₁, f₂) :: rest)[j.1 + 2]'(by simp))) = _
    rw [h0, h1, hprod_eq]
    dsimp
    ring

private theorem wordWeight_duelTreeTransition_eq_zero_of_head_ne (p₁ p₂ : ℝ) (s₁ : DuelState)
    (τ₁ τ₂ : Strategy) {w' : List DuelStep} (hw' : 0 < w'.length)
    (hne : (w'[0]'hw').1 ≠ s₁) :
    wordWeight (duelTreeTransition p₁ p₂ s₁ τ₁ τ₂) w' = 0 := by
  rcases w' with _ | ⟨⟨sx, fx⟩, rest⟩
  · simp at hw'
  · rw [wordWeight_def]
    have hlen : ((sx, fx) :: rest).length = rest.length + 1 := rfl
    rw [Fintype.prod_equiv (finCongr hlen) _ _ fun _ ↦ rfl, Fin.prod_univ_succ]
    have h0 : duelTreeTransition p₁ p₂ s₁ τ₁ τ₂ [] (sx, fx) = 0 := by
      simp [duelTreeTransition, show sx ≠ s₁ from hne]
    change duelTreeTransition p₁ p₂ s₁ τ₁ τ₂ [] (sx, fx) * _ = 0
    rw [h0, zero_mul]

private theorem sum_wordWeight_stagePayoff_eq_stepExpectedStagePayoff (γ p₁ p₂ : ℝ) (n : Player) :
    ∀ (t : ℕ) (s₀ : DuelState) (σ₁ σ₂ : Strategy),
      ∑ w : {w : List DuelStep // w.length = t + 1},
        wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂) w.1 *
          stagePayoff γ n (w.1[t]'(by rw [w.2]; exact Nat.lt_succ_self t)).1 =
      stepExpectedStagePayoff γ p₁ p₂ n t s₀ σ₁ σ₂
  | 0, s₀, σ₁, σ₂ => by
    rw [Fintype.sum_equiv (wordLengthConsEquiv DuelStep 0) _
      (fun q : DuelStep × {w' : List DuelStep // w'.length = 0} ↦
        wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂) (q.1 :: q.2.1) *
          stagePayoff γ n q.1.1)
      (fun w ↦ by
        rcases w with ⟨_ | ⟨a, rest⟩, hw⟩
        · simp at hw
        · have hnil : rest = [] := List.length_eq_zero_iff.mp (by simpa using hw)
          subst hnil
          rfl)]
    rw [Fintype.sum_prod_type]
    have huniq : ∀ x : DuelStep,
        (∑ y : {w' : List DuelStep // w'.length = 0},
          wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂) (x :: y.1) *
            stagePayoff γ n x.1) =
        wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂) [x] * stagePayoff γ n x.1 := by
      intro x
      rw [Fintype.sum_eq_single ⟨[], rfl⟩]
      intro w hw
      exact False.elim (hw (Subtype.ext (List.length_eq_zero_iff.mp w.2)))
    simp_rw [huniq]
    rw [Fintype.sum_prod_type]
    simp only [wordWeight_singleton, duelTreeTransition]
    have hite : ∀ s' : DuelState,
        ∑ f : Player → Bool,
          (if s' = s₀ then
            jointActionProb (σ₁ (FiniteHistory.initial s₀)) (σ₂ (FiniteHistory.initial s₀)) f
          else 0) * stagePayoff γ n s' =
        if s' = s₀ then stagePayoff γ n s₀ else 0 := by
      intro s'
      split_ifs with hs
      · subst hs
        rw [← sum_mul, sum_jointActionProb_eq_one, one_mul]
      · simp
    simp only [hite, sum_ite_eq', mem_univ, ↓reduceIte, stepExpectedStagePayoff_zero]
  | t + 1, s₀, σ₁, σ₂ => by
    rw [Fintype.sum_equiv (wordLengthConsEquiv DuelStep (t + 1)) _
      (fun q : DuelStep × {w' : List DuelStep // w'.length = t + 1} ↦
        wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂) (q.1 :: q.2.1) *
          stagePayoff γ n (q.2.1[t]'(by rw [q.2.2]; exact Nat.lt_succ_self t)).1)
      (fun w ↦ by
        rcases w with ⟨_ | ⟨a, rest⟩, hw⟩
        · simp at hw
        · rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hs'_collapse : ∀ s' : DuelState,
        ∑ f₁ : Player → Bool, ∑ w' : {w' : List DuelStep // w'.length = t + 1},
          wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂) ((s', f₁) :: w'.1) *
            stagePayoff γ n (w'.1[t]'(by rw [w'.2]; exact Nat.lt_succ_self t)).1 =
        if s' = s₀ then
          ∑ f₁ : Player → Bool, ∑ w' : {w' : List DuelStep // w'.length = t + 1},
            jointActionProb (σ₁ (FiniteHistory.initial s₀))
              (σ₂ (FiniteHistory.initial s₀)) f₁ *
            transitionProb p₁ p₂ s₀ f₁ (w'.1[0]'(by rw [w'.2]; exact Nat.succ_pos t)).1 *
            wordWeight (duelTreeTransition p₁ p₂ (w'.1[0]'(by rw [w'.2]; exact Nat.succ_pos t)).1
              (shiftStrategy σ₁ s₀ f₁) (shiftStrategy σ₂ s₀ f₁)) w'.1 *
            stagePayoff γ n (w'.1[t]'(by rw [w'.2]; exact Nat.lt_succ_self t)).1
        else 0 := by
      intro s'
      split_ifs with hs'
      · rw [hs']
        refine sum_congr rfl fun f₁ _ ↦ sum_congr rfl fun w' _ ↦ ?_
        have hw' : 0 < w'.1.length := by rw [w'.2]; exact Nat.succ_pos t
        rw [wordWeight_duelTreeTransition_cons p₁ p₂ s₀ σ₁ σ₂ s₀ f₁ w'.1 hw']
        simp only [duelTreeTransition, ↓reduceIte]
      · refine sum_eq_zero fun f₁ _ ↦ sum_eq_zero fun w' _ ↦ ?_
        have hw' : 0 < w'.1.length := by rw [w'.2]; exact Nat.succ_pos t
        rw [wordWeight_duelTreeTransition_cons p₁ p₂ s₀ σ₁ σ₂ s' f₁ w'.1 hw']
        have htr0 : duelTreeTransition p₁ p₂ s₀ σ₁ σ₂ [] (s', f₁) = 0 := by
          simp [duelTreeTransition, hs']
        rw [htr0]
        ring
    simp only [hs'_collapse, sum_ite_eq', mem_univ, ↓reduceIte]
    have hs₁_expand : ∀ (f₁ : Player → Bool) (w' : {w' : List DuelStep // w'.length = t + 1}),
        jointActionProb (σ₁ (FiniteHistory.initial s₀)) (σ₂ (FiniteHistory.initial s₀)) f₁ *
          transitionProb p₁ p₂ s₀ f₁ (w'.1[0]'(by rw [w'.2]; exact Nat.succ_pos t)).1 *
          wordWeight (duelTreeTransition p₁ p₂ (w'.1[0]'(by rw [w'.2]; exact Nat.succ_pos t)).1
            (shiftStrategy σ₁ s₀ f₁) (shiftStrategy σ₂ s₀ f₁)) w'.1 *
          stagePayoff γ n (w'.1[t]'(by rw [w'.2]; exact Nat.lt_succ_self t)).1 =
        ∑ s₁ : DuelState,
          jointActionProb (σ₁ (FiniteHistory.initial s₀)) (σ₂ (FiniteHistory.initial s₀)) f₁ *
            transitionProb p₁ p₂ s₀ f₁ s₁ *
            (wordWeight (duelTreeTransition p₁ p₂ s₁
              (shiftStrategy σ₁ s₀ f₁) (shiftStrategy σ₂ s₀ f₁)) w'.1 *
              stagePayoff γ n (w'.1[t]'(by rw [w'.2]; exact Nat.lt_succ_self t)).1) := by
      intro f₁ w'
      have hw' : 0 < w'.1.length := by rw [w'.2]; exact Nat.succ_pos t
      symm
      refine (sum_eq_single (w'.1[0]'hw').1 ?_ ?_).trans (by ring)
      · intro s₁ _ hs₁_ne
        rw [wordWeight_duelTreeTransition_eq_zero_of_head_ne p₁ p₂ s₁ _ _ hw' hs₁_ne.symm]
        ring
      · intro hmem; exact False.elim (hmem (mem_univ _))
    simp_rw [hs₁_expand]
    refine sum_congr rfl fun f₁ _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun s₁ _ ↦ ?_
    rw [← mul_sum, sum_wordWeight_stagePayoff_eq_stepExpectedStagePayoff γ p₁ p₂ n t s₁
      (shiftStrategy σ₁ s₀ f₁) (shiftStrategy σ₂ s₀ f₁)]

private theorem measurable_infiniteHistory_state (t : ℕ) :
    Measurable (fun h : InfiniteHistory ↦ h.state t) := by
  have hcomp : (fun h : InfiniteHistory ↦ h.state t) =
      fun h ↦ (infiniteHistoryMeasEquiv h t).1 := by
    funext h
    exact (infiniteHistoryMeasEquiv_state h t).symm
  rw [hcomp]
  exact measurable_fst.comp ((measurable_pi_apply t).comp infiniteHistoryMeasEquiv.measurable)

private theorem measurable_infiniteHistory_action (t : ℕ) :
    Measurable (fun h : InfiniteHistory ↦ h.action t) := by
  have hcomp : (fun h : InfiniteHistory ↦ h.action t) =
      fun h ↦ (infiniteHistoryMeasEquiv h t).2 := by
    funext h
    exact (infiniteHistoryMeasEquiv_action h t).symm
  rw [hcomp]
  exact measurable_snd.comp ((measurable_pi_apply t).comp infiniteHistoryMeasEquiv.measurable)

/-- Round-`t` expectation identity under `historyMeasure`:
$\mathbb{E}[q_n(s(t)) \mid s_0, \sigma_1, \sigma_2] =$
`stepExpectedStagePayoff γ p₁ p₂ n t s₀ σ₁ σ₂`. -/
theorem integral_stagePayoff_eq_stepExpectedStagePayoff (γ : ℝ) {p₁ p₂ : ℝ}
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (n : Player) (t : ℕ) (s₀ : DuelState) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    ∫ h, stagePayoff γ n (h.state t) ∂(historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂) =
      stepExpectedStagePayoff γ p₁ p₂ n t s₀ σ₁ σ₂ := by
  have hmeas : StronglyMeasurable (fun h : InfiniteHistory ↦ stagePayoff γ n (h.state t)) :=
    ((measurable_of_countable (f := stagePayoff γ n)).comp
      (measurable_infiniteHistory_state t)).stronglyMeasurable
  rw [historyMeasure, integral_map infiniteHistoryMeasEquiv.symm.measurable.aemeasurable
    hmeas.aestronglyMeasurable]
  simp only [infiniteHistoryMeasEquiv_symm_state]
  let g : List DuelStep → ℝ := fun w ↦
    if h : t < w.length then stagePayoff γ n (w[t]'h).1 else 0
  have hcomp : (fun ω : ℕ → DuelStep ↦ stagePayoff γ n (ω t).1) =
      fun ω : ℕ → DuelStep ↦ g (prefixList (t + 1) ω) := by
    ext ω
    dsimp [g]
    split_ifs with hlt
    · rw [getElem_prefixList ω hlt]
    · exact False.elim (hlt (by simp))
  rw [hcomp]
  rw [seqHistoryMeasure, integral_comp_prefixList]
  have hcong : ∀ w : {w : List DuelStep // w.length = t + 1},
      wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂) w.1 * g w.1 =
      wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂) w.1 *
        stagePayoff γ n (w.1[t]'(by rw [w.2]; exact Nat.lt_succ_self t)).1 := by
    intro w
    dsimp [g]
    split_ifs with hlt
    · rfl
    · exact False.elim (hlt (by rw [w.2]; exact Nat.lt_succ_self t))
  simp_rw [hcong]
  exact sum_wordWeight_stagePayoff_eq_stepExpectedStagePayoff γ p₁ p₂ n t s₀ σ₁ σ₂

/-- Bochner integrability of the discounted total history payoff $Q_n(h)$ under `historyMeasure`
for every $\gamma \in [0, 1)$. -/
theorem integrable_historyPayoff {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (n : Player) (s₀ : DuelState) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    Integrable (historyPayoff γ n)
      (historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂) := by
  have hmeas_term : ∀ t : ℕ, Measurable (fun h : InfiniteHistory ↦
      γ ^ t * stagePayoff γ n (h.state t)) := fun t ↦
    measurable_const.mul
      ((measurable_of_countable (f := stagePayoff γ n)).comp (measurable_infiniteHistory_state t))
  have hmeas : Measurable (historyPayoff γ n) := by
    change Measurable (fun h : InfiniteHistory ↦ ∑' t : ℕ, γ ^ t * stagePayoff γ n (h.state t))
    exact Measurable.tsum hmeas_term
  have hsub : 0 < 1 - γ := sub_pos.mpr hγ₁
  let M : ℝ := (1 - γ)⁻¹ * (1 / (1 - γ))
  have hbdd : ∀ h : InfiniteHistory, ‖historyPayoff γ n h‖ ≤ M := by
    intro h
    have hnonneg : 0 ≤ historyPayoff γ n h :=
      tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) (stagePayoff_nonneg hγ₁ n (h.state t))
    have hsum := summable_historyPayoff hγ₀ hγ₁ n h
    have hgeom := (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (1 / (1 - γ))
    have hle : historyPayoff γ n h ≤ M := by
      rw [historyPayoff_def]
      rw [show M = ∑' t : ℕ, γ ^ t * (1 / (1 - γ)) by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁]]
      exact hsum.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left
        (stagePayoff_le_inv_one_sub hγ₀ hγ₁ n (h.state t)) (pow_nonneg hγ₀ t)) hgeom
    rw [Real.norm_of_nonneg hnonneg]
    exact hle
  exact Integrable.of_bound hmeas.aestronglyMeasurable M (Filter.Eventually.of_forall hbdd)

/-- **Section 2 Expectation Identity**: Under the probability measure induced on `InfiniteHistory`
by `(s₀, σ₁, σ₂)`, the expectation $\mathbb{E}[Q_n(h) \mid s_0, \sigma_1, \sigma_2]$ coincides
exactly with `expectedPayoff γ p₁ p₂ n s₀ σ₁ σ₂`. -/
theorem integral_historyPayoff_eq_expectedPayoff {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (n : Player) (s₀ : DuelState) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    ∫ h, historyPayoff γ n h ∂(historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂) =
      expectedPayoff γ p₁ p₂ n s₀ σ₁ σ₂ := by
  let μ := historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂
  have hf : ∀ t : ℕ, AEStronglyMeasurable (fun h : InfiniteHistory ↦
      γ ^ t * stagePayoff γ n (h.state t)) μ := fun t ↦
    (measurable_const.mul
      ((measurable_of_countable (f := stagePayoff γ n)).comp
        (measurable_infiniteHistory_state t))).aestronglyMeasurable
  have hle_lint : ∀ t : ℕ,
      ∫⁻ h : InfiniteHistory, ‖γ ^ t * stagePayoff γ n (h.state t)‖ₑ ∂μ ≤
        ENNReal.ofReal (γ ^ t * (1 / (1 - γ))) := by
    intro t
    calc ∫⁻ h : InfiniteHistory, ‖γ ^ t * stagePayoff γ n (h.state t)‖ₑ ∂μ
        ≤ ∫⁻ _ : InfiniteHistory, ENNReal.ofReal (γ ^ t * (1 / (1 - γ))) ∂μ := by
          refine lintegral_mono fun h ↦ ?_
          rw [← ofReal_norm, Real.norm_of_nonneg
            (mul_nonneg (pow_nonneg hγ₀ t) (stagePayoff_nonneg hγ₁ n (h.state t)))]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (stagePayoff_le_inv_one_sub hγ₀ hγ₁ n (h.state t)) (pow_nonneg hγ₀ t))
      _ = ENNReal.ofReal (γ ^ t * (1 / (1 - γ))) := by simp [measure_univ]
  have hf' : ∑' t : ℕ, ∫⁻ h : InfiniteHistory, ‖γ ^ t * stagePayoff γ n (h.state t)‖ₑ ∂μ ≠ ⊤ := by
    have hlt :
        ∑' t : ℕ, ∫⁻ h : InfiniteHistory, ‖γ ^ t * stagePayoff γ n (h.state t)‖ₑ ∂μ < ⊤ := by
      calc ∑' t : ℕ, ∫⁻ h : InfiniteHistory, ‖γ ^ t * stagePayoff γ n (h.state t)‖ₑ ∂μ
          ≤ ∑' t : ℕ, ENNReal.ofReal (γ ^ t * (1 / (1 - γ))) := tsum_le_tsum hle_lint
        _ = ENNReal.ofReal (∑' t : ℕ, γ ^ t * (1 / (1 - γ))) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t)
            (div_nonneg zero_le_one (sub_nonneg.mpr hγ₁.le)))
            ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right (1 / (1 - γ)))]
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact hlt.ne
  simp_rw [historyPayoff_def]
  rw [expectedPayoff_def, integral_tsum hf hf']
  refine tsum_congr fun t ↦ ?_
  rw [integral_const_mul,
    integral_stagePayoff_eq_stepExpectedStagePayoff γ hp₁₀ hp₁₁ hp₂₀ hp₂₁ n t s₀ hσ₁ hσ₂]

private theorem duelTreeTransition_eq_zero_of_not_adm {p₁ p₂ : ℝ} (s₀ : DuelState)
    {σ₁ σ₂ : Strategy} (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂)
    (w : List DuelStep) (k : Fin w.length)
    (hbad : ¬ IsAdmissibleJointAction (w[k.1]'k.2).1 (w[k.1]'k.2).2) :
    duelTreeTransition p₁ p₂ s₀ σ₁ σ₂ (w.take k.1) (w[k.1]'k.2) = 0 := by
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
  · have htake0 : w.take k.1 = [] := by rw [hk0, List.take_zero]
    rw [htake0]
    dsimp [duelTreeTransition]
    split_ifs with hs
    · have hs_ne : (w[k.1]'k.2).1 ≠ .s11 := by
        intro heq
        apply hbad
        intro hs'
        exact False.elim (hs' heq)
      have h10 : σ₁ (FiniteHistory.initial s₀) = 0 := hσ₁.2 _ (by simpa [hs] using hs_ne)
      have h20 : σ₂ (FiniteHistory.initial s₀) = 0 := hσ₂.2 _ (by simpa [hs] using hs_ne)
      rw [h10, h20]
      simp only [isAdmissibleJointAction_iff, not_forall] at hbad
      obtain ⟨_, m, hm⟩ := hbad
      cases m
      · have htrue : (w[k.1]'k.2).2 .P1 = true := Bool.eq_true_of_not_eq_false hm
        simp [jointActionProb_def, actionProb_def, htrue]
      · have htrue : (w[k.1]'k.2).2 .P2 = true := Bool.eq_true_of_not_eq_false hm
        simp [jointActionProb_def, actionProb_def, htrue]
    · rfl
  · have htake_ne : w.take k.1 ≠ [] := by
      intro hnil
      have hlen0 : (w.take k.1).length = 0 := by rw [hnil]; rfl
      rw [List.length_take, Nat.min_eq_left k.2.le] at hlen0
      omega
    obtain ⟨⟨sx, fx⟩, rest', htake_eq⟩ := List.ne_nil_iff_exists_cons.mp htake_ne
    rw [htake_eq]
    dsimp [duelTreeTransition]
    set a := w[k.1]'k.2
    have hs_ne : a.1 ≠ .s11 := by
      intro heq
      apply hbad
      intro hs'
      exact False.elim (hs' heq)
    have hcur : (FiniteHistory.mk sx (stepsFromPairs ((sx, fx) :: rest') a.1)).currentState =
        a.1 :=
      currentState_stepsFromPairs sx fx rest' a.1
    have h10 : σ₁ ⟨sx, stepsFromPairs ((sx, fx) :: rest') a.1⟩ = 0 :=
      hσ₁.2 _ (by simpa [hcur] using hs_ne)
    have h20 : σ₂ ⟨sx, stepsFromPairs ((sx, fx) :: rest') a.1⟩ = 0 :=
      hσ₂.2 _ (by simpa [hcur] using hs_ne)
    rw [h10, h20]
    simp only [isAdmissibleJointAction_iff, not_forall] at hbad
    obtain ⟨_, m, hm⟩ := hbad
    have hj : jointActionProb 0 0 a.2 = 0 := by
      cases m
      · have htrue : a.2 .P1 = true := Bool.eq_true_of_not_eq_false hm
        simp [jointActionProb_def, actionProb_def, htrue]
      · have htrue : a.2 .P2 = true := Bool.eq_true_of_not_eq_false hm
        simp [jointActionProb_def, actionProb_def, htrue]
    rw [hj, mul_zero]

private theorem wordWeight_eq_zero_of_prefix_last_inadmissible_action {p₁ p₂ : ℝ} (s₀ : DuelState)
    {σ₁ σ₂ : Strategy} (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂)
    (t : ℕ) (w : List DuelStep) (hw : w.length = t + 1)
    (hbad : ¬ IsAdmissibleJointAction (w[t]'(by rw [hw]; exact Nat.lt_succ_self t)).1
      (w[t]'(by rw [hw]; exact Nat.lt_succ_self t)).2) :
    wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂) w = 0 := by
  rw [wordWeight_def]
  have ht_lt : t < w.length := by rw [hw]; exact Nat.lt_succ_self t
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨t, ht_lt⟩ : Fin w.length)) ?_
  exact duelTreeTransition_eq_zero_of_not_adm s₀ hσ₁ hσ₂ w ⟨t, ht_lt⟩ hbad

private theorem wordWeight_eq_zero_of_inadmissible_step {p₁ p₂ : ℝ} (s₀ : DuelState)
    {σ₁ σ₂ : Strategy} (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂)
    (t : ℕ) (w : List DuelStep) (ht1_lt : t + 1 < w.length)
    (hbad : ¬ IsAdmissibleTransition (w[t]'(by omega)).1 (w[t]'(by omega)).2
      (w[t + 1]'ht1_lt).1) :
    wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂) w = 0 := by
  by_cases hadm : IsAdmissibleJointAction (w[t]'(by omega)).1 (w[t]'(by omega)).2
  · rw [wordWeight_def]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨t + 1, ht1_lt⟩ : Fin w.length)) ?_
    have htake_len : (w.take (t + 1)).length = t + 1 := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    have htake_ne : w.take (t + 1) ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at htake_len
      omega
    obtain ⟨⟨sx, fx⟩, rest', htake_eq⟩ := List.ne_nil_iff_exists_cons.mp htake_ne
    have hlast_take : (w.take (t + 1)).getLast htake_ne = w[t]'(by omega) := by
      have hidx : (w.take (t + 1)).length - 1 = t := by rw [htake_len]; omega
      rw [List.getLast_eq_getElem, List.getElem_take]
      congr 1
    have hsLast :
        (match rest'.getLast? with | none => sx | some (s, _) => s) =
          (w[t]'(by omega)).1 := by
      cases rest' with
      | nil =>
        have heq : (sx, fx) = w[t]'(by omega) := by
          simpa [htake_eq] using hlast_take
        rw [List.getLast?_nil, ← heq]
      | cons y ys =>
        have hget : ((sx, fx) :: y :: ys).getLast (by simp) = (y :: ys).getLast (by simp) := rfl
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)]
        have heq : (y :: ys).getLast (by simp) = w[t]'(by omega) := by
          simpa [htake_eq, hget] using hlast_take
        rw [heq]
    have hfLast :
        (match rest'.getLast? with | none => fx | some (_, f) => f) =
          (w[t]'(by omega)).2 := by
      cases rest' with
      | nil =>
        have heq : (sx, fx) = w[t]'(by omega) := by
          simpa [htake_eq] using hlast_take
        rw [List.getLast?_nil, ← heq]
      | cons y ys =>
        have hget : ((sx, fx) :: y :: ys).getLast (by simp) = (y :: ys).getLast (by simp) := rfl
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)]
        have heq : (y :: ys).getLast (by simp) = w[t]'(by omega) := by
          simpa [htake_eq, hget] using hlast_take
        rw [heq]
    dsimp only
    rw [htake_eq]
    dsimp [duelTreeTransition]
    rw [hsLast, hfLast]
    rw [transitionProb_eq_zero_of_not_isAdmissibleTransition hadm hbad, zero_mul]
  · rw [wordWeight_def]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨t, by omega⟩ : Fin w.length))
      (duelTreeTransition_eq_zero_of_not_adm s₀ hσ₁ hσ₂ w ⟨t, by omega⟩ hadm)

/-- Almost surely under `historyMeasure`, every realized trajectory `h : InfiniteHistory`
starts at `s₀` and is an admissible infinite history `h ∈ H^∞` (Section 2). -/
theorem ae_isAdmissibleInfiniteHistory_historyMeasure {p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (s₀ : DuelState) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    ∀ᵐ h ∂(historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂),
      h.state 0 = s₀ ∧ IsAdmissibleInfiniteHistory h := by
  classical
  let μseq := seqHistoryMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂
  have hmeas_adm : MeasurableSet {h : InfiniteHistory |
      h.state 0 = s₀ ∧ IsAdmissibleInfiniteHistory h} := by
    have heq : {h : InfiniteHistory | h.state 0 = s₀ ∧ IsAdmissibleInfiniteHistory h} =
        ((fun h : InfiniteHistory ↦ h.state 0) ⁻¹' {s₀}) ∩
          ⋂ t : ℕ,
            ((fun h : InfiniteHistory ↦ (h.state t, h.action t, h.state (t + 1))) ⁻¹'
              {p | IsAdmissibleTransition p.1 p.2.1 p.2.2}) := by
      ext h
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      rfl
    rw [heq]
    refine ((measurable_infiniteHistory_state 0) (Set.toFinite _).measurableSet).inter
      (MeasurableSet.iInter fun t ↦ ?_)
    exact ((measurable_infiniteHistory_state t).prodMk
      ((measurable_infiniteHistory_action t).prodMk
        (measurable_infiniteHistory_state (t + 1)))) (Set.toFinite _).measurableSet
  rw [historyMeasure, ae_map_iff infiniteHistoryMeasEquiv.symm.measurable.aemeasurable hmeas_adm]
  have hinit : ∀ᵐ ω : ℕ → DuelStep ∂μseq, (ω 0).1 = s₀ := by
    rw [ae_iff]
    have hsub : {ω : ℕ → DuelStep | ¬ (ω 0).1 = s₀} =
        ⋃ w ∈ (Finset.univ.filter (fun w : {w : List DuelStep // w.length = 1} ↦
          (w.1[0]'(by rw [w.2]; decide)).1 ≠ s₀)), wordCylinder w.1 := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_wordCylinder_iff]
      change (ω 0).1 ≠ s₀ ↔ _
      constructor
      · intro hne
        refine ⟨⟨prefixList 1 ω, length_prefixList 1 ω⟩, ?_, by rw [length_prefixList]⟩
        rw [getElem_prefixList ω (by rw [length_prefixList]; exact zero_lt_one)]
        exact hne
      · rintro ⟨w, hne, heq⟩
        have hlen1 : w.1.length = 1 := w.2
        have heq' : prefixList 1 ω = w.1 := by simpa [hlen1] using heq
        have hget : (prefixList 1 ω)[0]'(by rw [length_prefixList]; exact zero_lt_one) =
            w.1[0]'(by omega) :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, heq'])
        rw [getElem_prefixList ω (by rw [length_prefixList]; exact zero_lt_one)] at hget
        exact hget ▸ hne
    rw [hsub]
    refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun w hw ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    dsimp only [μseq]
    rw [seqHistoryMeasure, treePathMeasure_wordCylinder]
    have hww0 : wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂) w.1 = 0 := by
      obtain ⟨⟨sx, fx⟩, hweq⟩ := List.length_eq_one_iff.mp w.2
      rw [hweq, wordWeight_singleton]
      have hsx : sx ≠ s₀ := by simpa [hweq] using hw
      simp [duelTreeTransition, hsx]
    rw [hww0, ENNReal.ofReal_zero]
  have hstep : ∀ t : ℕ, ∀ᵐ ω : ℕ → DuelStep ∂μseq,
      IsAdmissibleTransition (ω t).1 (ω t).2 (ω (t + 1)).1 := by
    intro t
    rw [ae_iff]
    let S : Set {w : List DuelStep // w.length = t + 2} :=
      {w | ¬ IsAdmissibleTransition
        (w.1[t]'(by rw [w.2]; omega)).1
        (w.1[t]'(by rw [w.2]; omega)).2
        (w.1[t + 1]'(by rw [w.2]; omega)).1}
    have hsub : {ω : ℕ → DuelStep |
        ¬ IsAdmissibleTransition (ω t).1 (ω t).2 (ω (t + 1)).1} =
        ⋃ w ∈ S, wordCylinder w.1 := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_wordCylinder_iff]
      constructor
      · intro hbad
        refine ⟨⟨prefixList (t + 2) ω, length_prefixList (t + 2) ω⟩, ?_,
          by rw [length_prefixList]⟩
        change ¬ IsAdmissibleTransition
          ((prefixList (t + 2) ω)[t]'(by rw [length_prefixList]; omega)).1
          ((prefixList (t + 2) ω)[t]'(by rw [length_prefixList]; omega)).2
          ((prefixList (t + 2) ω)[t + 1]'(by rw [length_prefixList]; omega)).1
        rw [getElem_prefixList ω (by rw [length_prefixList]; omega),
          getElem_prefixList ω (by rw [length_prefixList]; omega)]
        exact hbad
      · rintro ⟨w, hw, heq⟩
        have hw' : ¬ IsAdmissibleTransition
            (w.1[t]'(by rw [w.2]; omega)).1
            (w.1[t]'(by rw [w.2]; omega)).2
            (w.1[t + 1]'(by rw [w.2]; omega)).1 := hw
        have heq' : prefixList (t + 2) ω = w.1 := by simpa [w.2] using heq
        have hget0 :
            (prefixList (t + 2) ω)[t]'(by rw [length_prefixList]; omega) =
              w.1[t]'(by rw [w.2]; omega) :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, heq'])
        have hget1 :
            (prefixList (t + 2) ω)[t + 1]'(by rw [length_prefixList]; omega) =
              w.1[t + 1]'(by rw [w.2]; omega) :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, heq'])
        rw [getElem_prefixList ω (by rw [length_prefixList]; omega)] at hget0
        rw [getElem_prefixList ω (by rw [length_prefixList]; omega)] at hget1
        exact hget0 ▸ hget1 ▸ hw'
    rw [hsub, measure_biUnion_null_iff (Set.toFinite S).countable]
    intro w hw
    have hw' : ¬ IsAdmissibleTransition
        (w.1[t]'(by rw [w.2]; omega)).1
        (w.1[t]'(by rw [w.2]; omega)).2
        (w.1[t + 1]'(by rw [w.2]; omega)).1 := hw
    dsimp only [μseq]
    rw [seqHistoryMeasure, treePathMeasure_wordCylinder,
      wordWeight_eq_zero_of_inadmissible_step s₀ hσ₁ hσ₂ t w.1
        (by rw [w.2]; exact Nat.lt_succ_self (t + 1)) hw',
      ENNReal.ofReal_zero]
  filter_upwards [hinit, ae_all_iff.mpr hstep] with ω hω0 hωt
  exact ⟨hω0, hωt⟩

private theorem isAdmissibleStepList_stepsFromPairs :
    ∀ (rest : List DuelStep) (sHead : DuelState) (f₁ : Player → Bool) (sNext : DuelState),
      IsAdmissibleTransition sHead f₁
        (match rest with | [] => sNext | (s₁, _) :: _ => s₁) →
      (∀ k : ℕ, ∀ hk : k + 1 < rest.length,
        IsAdmissibleTransition (rest[k]'(by omega)).1 (rest[k]'(by omega)).2
          (rest[k + 1]'hk).1) →
      (∀ hne : rest ≠ [],
        IsAdmissibleTransition (rest.getLast hne).1 (rest.getLast hne).2 sNext) →
      IsAdmissibleStepList sHead (stepsFromPairs ((sHead, f₁) :: rest) sNext)
  | [], sHead, f₁, sNext, htr, _, _ => ⟨htr, trivial⟩
  | (s₁, f₂) :: rest', sHead, f₁, sNext, htr, htrR, hlast => by
    refine ⟨htr, isAdmissibleStepList_stepsFromPairs rest' s₁ f₂ sNext ?_ ?_ ?_⟩
    · cases rest' with
      | nil => simpa using hlast (by simp)
      | cons z zs => simpa using htrR 0 (by simp)
    · intro k hk
      exact htrR (k + 1) (by simpa using Nat.succ_lt_succ hk)
    · intro hne
      have hne' : ((s₁, f₂) :: rest') ≠ [] := by simp
      simpa [List.getLast_cons hne] using hlast hne'

private theorem wordWeight_duelTreeTransition_congr {p₁ p₂ : ℝ} (s₀ : DuelState)
    {σ₁ σ₁' σ₂ σ₂' : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₁' : IsAdmissibleStrategy σ₁')
    (hσ₂ : IsAdmissibleStrategy σ₂) (hσ₂' : IsAdmissibleStrategy σ₂')
    (heq : ∀ h : FiniteHistory, IsAdmissibleFiniteHistory h → h.s₀ = s₀ →
      σ₁ h = σ₁' h ∧ σ₂ h = σ₂' h)
    (w : List DuelStep) :
    wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁ σ₂) w =
      wordWeight (duelTreeTransition p₁ p₂ s₀ σ₁' σ₂') w := by
  by_cases hlen : w.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp hlen
    simp
  have hw_pos : 0 < w.length := Nat.pos_of_ne_zero hlen
  by_cases hhead : (w[0]'hw_pos).1 ≠ s₀
  · have h0 : ∀ τ₁ τ₂ : Strategy,
        wordWeight (duelTreeTransition p₁ p₂ s₀ τ₁ τ₂) w = 0 := by
      intro τ₁ τ₂
      rw [wordWeight_def]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hw_pos⟩ : Fin w.length)) ?_
      simp [List.take_zero, duelTreeTransition, hhead]
    rw [h0, h0]
  push Not at hhead
  by_cases hstep : ∃ (t : ℕ) (ht : t + 1 < w.length),
      ¬ IsAdmissibleTransition (w[t]'(by omega)).1 (w[t]'(by omega)).2 (w[t + 1]'ht).1
  · obtain ⟨t, ht, hbad⟩ := hstep
    rw [wordWeight_eq_zero_of_inadmissible_step s₀ hσ₁ hσ₂ t w ht hbad,
      wordWeight_eq_zero_of_inadmissible_step s₀ hσ₁' hσ₂' t w ht hbad]
  push Not at hstep
  rw [wordWeight_def, wordWeight_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
  · have htake0 : w.take k.1 = [] := by rw [hk0, List.take_zero]
    rw [htake0]
    have h0 : σ₁ (FiniteHistory.initial s₀) = σ₁' (FiniteHistory.initial s₀) ∧
        σ₂ (FiniteHistory.initial s₀) = σ₂' (FiniteHistory.initial s₀) :=
      heq (FiniteHistory.initial s₀) trivial rfl
    dsimp [duelTreeTransition]
    have hs : (w[k.1]'k.2).1 = s₀ := by
      simpa [hk0] using hhead
    simp only [hs, ↓reduceIte, h0.1, h0.2]
  · have htake_len : (w.take k.1).length = k.1 := List.length_take_of_le k.2.le
    have htake_ne : w.take k.1 ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at htake_len
      omega
    obtain ⟨⟨sx, fx⟩, rest', htake_eq⟩ := List.ne_nil_iff_exists_cons.mp htake_ne
    have h0_eq : (sx, fx) = w[0]'hw_pos := by
      have h0 : (w.take k.1)[0]'(by rw [htake_len]; exact hk_pos) = w[0]'hw_pos :=
        List.getElem_take
      simp only [htake_eq, List.getElem_cons_zero] at h0
      exact h0
    have hsx : sx = s₀ := by
      calc sx = (sx, fx).1 := rfl
        _ = (w[0]'hw_pos).1 := by rw [h0_eq]
        _ = s₀ := hhead
    have hrest_len : rest'.length = k.1 - 1 := by
      have h1 : ((sx, fx) :: rest').length = rest'.length + 1 := rfl
      rw [← htake_eq, htake_len] at h1
      omega
    have hrest_get : ∀ j : Fin rest'.length,
        rest'[j.1]'j.2 = w[j.1 + 1]'(by omega) := by
      intro j
      have h1 : (w.take k.1)[j.1 + 1]'(by rw [htake_len]; omega) =
          w[j.1 + 1]'(by omega) := List.getElem_take
      simpa [htake_eq] using h1
    have htr_head :
        IsAdmissibleTransition sx fx
          (match rest' with | [] => (w[k.1]'k.2).1 | (s₁, _) :: _ => s₁) := by
      have hk0 := hstep 0 (by omega)
      have h0_eq' : w[0]'hw_pos = (sx, fx) := h0_eq.symm
      by_cases hnil : rest' = []
      · have hk1 : k.1 = 1 := by simp [hnil] at hrest_len; omega
        have hw1 : w[k.1]'k.2 = w[1]'(by omega) := by congr 1
        rw [hnil]
        simpa [hw1, h0_eq'] using hk0
      · obtain ⟨⟨s₁, f₂⟩, zs, hrest⟩ := List.ne_nil_iff_exists_cons.mp hnil
        have hk2 : 2 ≤ k.1 := by simp [hrest] at hrest_len; omega
        have h1 : (w.take k.1)[1]'(by rw [htake_len]; omega) = w[1]'(by omega) :=
          List.getElem_take
        simp only [htake_eq, hrest, List.getElem_cons_succ, List.getElem_cons_zero] at h1
        rw [hrest]
        simpa [← h1, h0_eq'] using hk0
    have htr_rest : ∀ j : ℕ, ∀ hj : j + 1 < rest'.length,
        IsAdmissibleTransition (rest'[j]'(by omega)).1 (rest'[j]'(by omega)).2
          (rest'[j + 1]'hj).1 := by
      intro j hj
      have hj1 := hrest_get ⟨j, by omega⟩
      have hj2 := hrest_get ⟨j + 1, hj⟩
      dsimp at hj1 hj2
      rw [hj1, hj2]
      exact hstep (j + 1) (by omega)
    have htr_last : ∀ hne : rest' ≠ [],
        IsAdmissibleTransition (rest'.getLast hne).1 (rest'.getLast hne).2
          (w[k.1]'k.2).1 := by
      intro hne
      have hpos_r : 0 < rest'.length := List.length_pos_of_ne_nil hne
      rw [List.getLast_eq_getElem]
      have hget := hrest_get ⟨rest'.length - 1, Nat.sub_lt hpos_r one_pos⟩
      dsimp at hget
      have hidx : (w[rest'.length - 1 + 1]'(by omega)) = w[k.1 - 1]'(by omega) := by
        congr 1
        omega
      rw [hget, hidx]
      have hstep_k := hstep (k.1 - 1) (by omega)
      have hw_k : (w[k.1 - 1 + 1]'(by omega)) = w[k.1]'k.2 := by
        congr 1
        omega
      simpa [hw_k] using hstep_k
    have hfin_adm : IsAdmissibleFiniteHistory
        ⟨sx, stepsFromPairs ((sx, fx) :: rest') (w[k.1]'k.2).1⟩ :=
      isAdmissibleStepList_stepsFromPairs rest' sx fx (w[k.1]'k.2).1
        htr_head htr_rest htr_last
    have hnext_eq := heq ⟨sx, stepsFromPairs ((sx, fx) :: rest') (w[k.1]'k.2).1⟩ hfin_adm hsx
    rw [htake_eq]
    dsimp [duelTreeTransition]
    rw [hnext_eq.1, hnext_eq.2]

/-- Two admissible strategy profiles that agree on all admissible finite histories starting from
`s₀` induce the exact same probability measure `historyMeasure` on `InfiniteHistory`. -/
theorem historyMeasure_congr_of_isAdmissible {p₁ p₂ : ℝ}
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (s₀ : DuelState) {σ₁ σ₁' σ₂ σ₂' : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₁' : IsAdmissibleStrategy σ₁')
    (hσ₂ : IsAdmissibleStrategy σ₂) (hσ₂' : IsAdmissibleStrategy σ₂')
    (heq : ∀ h : FiniteHistory, IsAdmissibleFiniteHistory h → h.s₀ = s₀ →
      σ₁ h = σ₁' h ∧ σ₂ h = σ₂' h) :
    historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂ =
      historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁' hσ₂' := by
  have hseq :
      seqHistoryMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂ =
        seqHistoryMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁' hσ₂' := by
    rw [seqHistoryMeasure, seqHistoryMeasure]
    refine (eq_treePathMeasure_of_forall_wordCylinder _ _ fun w ↦ ?_).symm
    rw [treePathMeasure_wordCylinder,
      wordWeight_duelTreeTransition_congr s₀ hσ₁ hσ₁' hσ₂ hσ₂' heq w]
  simp only [historyMeasure, hseq]

/-- Two admissible strategy profiles that agree on all admissible finite histories starting from
`s₀` yield the exact same round-`t` expected stage payoff. -/
theorem stepExpectedStagePayoff_congr_of_isAdmissible (γ p₁ p₂ : ℝ) (n : Player) :
    ∀ (t : ℕ) (s₀ : DuelState) {σ₁ σ₁' σ₂ σ₂' : Strategy},
      IsAdmissibleStrategy σ₁ → IsAdmissibleStrategy σ₁' →
      IsAdmissibleStrategy σ₂ → IsAdmissibleStrategy σ₂' →
      (∀ h : FiniteHistory, IsAdmissibleFiniteHistory h → h.s₀ = s₀ →
        σ₁ h = σ₁' h ∧ σ₂ h = σ₂' h) →
      stepExpectedStagePayoff γ p₁ p₂ n t s₀ σ₁ σ₂ =
        stepExpectedStagePayoff γ p₁ p₂ n t s₀ σ₁' σ₂'
  | 0, s₀, _, _, _, _, _, _, _, _, _ => rfl
  | t + 1, s₀, σ₁, σ₁', σ₂, σ₂', hσ₁, hσ₁', hσ₂, hσ₂', heq => by
    dsimp [stepExpectedStagePayoff]
    have h0 := heq (FiniteHistory.initial s₀) trivial rfl
    rw [h0.1, h0.2]
    refine sum_congr rfl fun f _ ↦ sum_congr rfl fun s₁ _ ↦ ?_
    by_cases htr : IsAdmissibleTransition s₀ f s₁
    · rw [stepExpectedStagePayoff_congr_of_isAdmissible γ p₁ p₂ n t s₁
        (hσ₁.shift s₀ f) (hσ₁'.shift s₀ f) (hσ₂.shift s₀ f) (hσ₂'.shift s₀ f)
        fun h' hh' hs' ↦ ?_]
      have hadm_prep : IsAdmissibleFiniteHistory (h'.prependStep s₀ f) := by
        change IsAdmissibleStepList s₀ ((f, h'.s₀) :: h'.steps)
        rw [hs']
        exact ⟨htr, hs' ▸ hh'⟩
      exact heq (h'.prependStep s₀ f) hadm_prep rfl
    · by_cases hadm : IsAdmissibleJointAction s₀ f
      · have htr0 : transitionProb p₁ p₂ s₀ f s₁ = 0 :=
          transitionProb_eq_zero_of_not_isAdmissibleTransition hadm htr
        simp [htr0]
      · have hs₀_ne : s₀ ≠ .s11 := by
          intro heq11
          apply hadm
          intro hne
          exact False.elim (hne heq11)
        have h10 : σ₁' (FiniteHistory.initial s₀) = 0 := hσ₁'.2 _ hs₀_ne
        have h20 : σ₂' (FiniteHistory.initial s₀) = 0 := hσ₂'.2 _ hs₀_ne
        simp only [isAdmissibleJointAction_iff, not_forall] at hadm
        obtain ⟨_, m, hm⟩ := hadm
        have hj : jointActionProb 0 0 f = 0 := by
          cases m
          · have htrue : f .P1 = true := Bool.eq_true_of_not_eq_false hm
            simp [jointActionProb_def, actionProb_def, htrue]
          · have htrue : f .P2 = true := Bool.eq_true_of_not_eq_false hm
            simp [jointActionProb_def, actionProb_def, htrue]
        rw [h10, h20, hj]
        simp

/-- Two admissible strategy profiles that agree on all admissible finite histories starting from
`s₀` yield the exact same total expected payoff. -/
theorem expectedPayoff_congr_of_isAdmissible (γ p₁ p₂ : ℝ) (n : Player) (s₀ : DuelState)
    {σ₁ σ₁' σ₂ σ₂' : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₁' : IsAdmissibleStrategy σ₁')
    (hσ₂ : IsAdmissibleStrategy σ₂) (hσ₂' : IsAdmissibleStrategy σ₂')
    (heq : ∀ h : FiniteHistory, IsAdmissibleFiniteHistory h → h.s₀ = s₀ →
      σ₁ h = σ₁' h ∧ σ₂ h = σ₂' h) :
    expectedPayoff γ p₁ p₂ n s₀ σ₁ σ₂ = expectedPayoff γ p₁ p₂ n s₀ σ₁' σ₂' := by
  rw [expectedPayoff_def, expectedPayoff_def]
  congr 1
  ext t
  rw [stepExpectedStagePayoff_congr_of_isAdmissible γ p₁ p₂ n t s₀ hσ₁ hσ₁' hσ₂ hσ₂' heq]

/-- Finite history prefix $s(0) f(1) s(1) \dots f(T) s(T)$ of length `T` extracted from an
infinite history `h : InfiniteHistory` (Section 2). -/
def prefixHistory (T : ℕ) (h : InfiniteHistory) : FiniteHistory where
  s₀ := h.state 0
  steps := List.ofFn fun t : Fin T ↦ (h.action t.1, h.state (t.1 + 1))

@[simp]
theorem prefixHistory_zero (h : InfiniteHistory) :
    prefixHistory 0 h = FiniteHistory.initial (h.state 0) := by
  unfold prefixHistory
  simp [List.ofFn_zero]
  rfl

@[simp]
theorem prefixHistory_s0 (T : ℕ) (h : InfiniteHistory) :
    (prefixHistory T h).s₀ = h.state 0 := by
  unfold prefixHistory
  rfl

@[simp]
theorem prefixHistory_round (T : ℕ) (h : InfiniteHistory) :
    (prefixHistory T h).round = T := by
  change (prefixHistory T h).steps.length = T
  simp [prefixHistory]

theorem prefixHistory_currentState (T : ℕ) (h : InfiniteHistory) :
    (prefixHistory T h).currentState = h.state T := by
  cases T with
  | zero =>
    rw [prefixHistory_zero, FiniteHistory.currentState_initial]
  | succ T =>
    have hsteps : (prefixHistory (T + 1) h).steps =
        prefixList (T + 1) (fun t ↦ (h.action t, h.state (t + 1))) := rfl
    have hne : (prefixHistory (T + 1) h).steps ≠ [] := by
      rw [hsteps]
      intro hnil
      have hlen := congrArg List.length hnil
      rw [length_prefixList, List.length_nil] at hlen
      omega
    change (match (prefixHistory (T + 1) h).steps.getLast? with
      | none => (prefixHistory (T + 1) h).s₀
      | some (_, s) => s) = h.state (T + 1)
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    have hlen : (prefixHistory (T + 1) h).steps.length = T + 1 := by
      rw [hsteps, length_prefixList]
    have hget : (prefixHistory (T + 1) h).steps[(prefixHistory (T + 1) h).steps.length - 1] =
        (h.action T, h.state (T + 1)) := by
      refine Option.some.inj ?_
      rw [← List.getElem?_eq_getElem, hlen, Nat.add_sub_cancel, hsteps,
        List.getElem?_eq_getElem (by rw [length_prefixList]; exact Nat.lt_succ_self T),
        getElem_prefixList]
    simp [hget]

private theorem isAdmissibleStepList_ofFn_suffix (h : InfiniteHistory)
    (hadm : IsAdmissibleInfiniteHistory h) (T : ℕ) :
    ∀ k ≤ T,
      IsAdmissibleStepList (h.state (T - k))
        (List.ofFn fun j : Fin k ↦ (h.action (T - k + j.1), h.state (T - k + j.1 + 1)))
  | 0, _ => by
    rw [List.ofFn_zero]
    exact trivial
  | k + 1, hk => by
    rw [List.ofFn_succ]
    have hsub : T - (k + 1) + 1 = T - k := by omega
    have hstep := hadm (T - (k + 1))
    have ih := isAdmissibleStepList_ofFn_suffix h hadm T k (by omega)
    have hlist :
        (List.ofFn fun j : Fin k ↦
          (h.action (T - (k + 1) + j.succ.1), h.state (T - (k + 1) + j.succ.1 + 1))) =
        (List.ofFn fun j : Fin k ↦
          (h.action (T - k + j.1), h.state (T - k + j.1 + 1))) := by
      congr 1
      funext j
      have hid : T - (k + 1) + j.succ.1 = T - k + j.1 := by
        change T - (k + 1) + (j.1 + 1) = T - k + j.1
        omega
      rw [hid]
    dsimp only [Fin.val_zero, Nat.add_zero]
    refine ⟨hstep, ?_⟩
    rw [hlist, hsub]
    exact ih

/-- Every finite prefix of an admissible infinite history `h ∈ H^∞` is an admissible finite
history `prefixHistory T h ∈ H`. -/
theorem isAdmissibleFiniteHistory_prefixHistory (h : InfiniteHistory)
    (hadm : IsAdmissibleInfiniteHistory h) (T : ℕ) :
    IsAdmissibleFiniteHistory (prefixHistory T h) := by
  have hs := isAdmissibleStepList_ofFn_suffix h hadm T T le_rfl
  change IsAdmissibleStepList (prefixHistory T h).s₀ (prefixHistory T h).steps
  simpa [prefixHistory] using hs

/-- Almost surely under `historyMeasure`, every finite prefix `prefixHistory T h` starts at `s₀`
and is an admissible finite history in $H$ (Section 2). -/
theorem ae_isAdmissibleFiniteHistory_historyMeasure {p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (s₀ : DuelState) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    ∀ᵐ h ∂(historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂),
      h.state 0 = s₀ ∧ ∀ T : ℕ, IsAdmissibleFiniteHistory (prefixHistory T h) :=
  (ae_isAdmissibleInfiniteHistory_historyMeasure hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂).mono
    fun h ⟨h0, hadm⟩ ↦ ⟨h0, isAdmissibleFiniteHistory_prefixHistory h hadm⟩

/-- Strategic-form utility `duelUtility` equals the path-integral expectation of `historyPayoff`
under `historyMeasure` (Section 2). -/
theorem duelUtility_eq_integral {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (n : Player) {σ : Player → Strategy}
    (hσ₁ : IsAdmissibleStrategy (σ .P1)) (hσ₂ : IsAdmissibleStrategy (σ .P2)) :
    duelUtility γ p₁ p₂ n σ =
      ∫ h, historyPayoff γ n h
        ∂(historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .s11 hσ₁ hσ₂) := by
  change expectedPayoff γ p₁ p₂ n .s11 (σ .P1) (σ .P2) = _
  exact (integral_historyPayoff_eq_expectedPayoff hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ n .s11
    hσ₁ hσ₂).symm

/-- Integral characterization of `IsDuelNashEquilibrium` directly in terms of
$\mathbb{E}(Q_n(h) \mid (1,1), \sigma_1, \sigma_2)$ under `historyMeasure` (Section 2). -/
theorem isDuelNashEquilibrium_iff_integral {γ p₁ p₂ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    {σ₁ σ₂ : Strategy} (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    IsDuelNashEquilibrium γ p₁ p₂ σ₁ σ₂ ↔
      (∀ (σ₁' : Strategy) (hσ₁' : IsAdmissibleStrategy σ₁'),
        ∫ h, historyPayoff γ .P1 h
            ∂(historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .s11 hσ₁' hσ₂) ≤
          ∫ h, historyPayoff γ .P1 h
            ∂(historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .s11 hσ₁ hσ₂)) ∧
      (∀ (σ₂' : Strategy) (hσ₂' : IsAdmissibleStrategy σ₂'),
        ∫ h, historyPayoff γ .P2 h
            ∂(historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .s11 hσ₁ hσ₂') ≤
          ∫ h, historyPayoff γ .P2 h
            ∂(historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .s11 hσ₁ hσ₂)) := by
  rw [isDuelNashEquilibrium_iff]
  simp only [hσ₁, hσ₂, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun σ₁' hσ₁' ↦ ?_, fun σ₂' hσ₂' ↦ ?_⟩
    · rw [integral_historyPayoff_eq_expectedPayoff hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 .s11 hσ₁' hσ₂,
        integral_historyPayoff_eq_expectedPayoff hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P1 .s11 hσ₁ hσ₂]
      exact h1 σ₁' hσ₁'
    · rw [integral_historyPayoff_eq_expectedPayoff hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2 .s11 hσ₁ hσ₂',
        integral_historyPayoff_eq_expectedPayoff hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .P2 .s11 hσ₁ hσ₂]
      exact h2 σ₂' hσ₂'
  · rintro ⟨h1, h2⟩
    refine ⟨fun σ₁' hσ₁' ↦ ?_, fun σ₂' hσ₂' ↦ ?_⟩
    · rw [← integral_historyPayoff_eq_expectedPayoff hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          .P1 .s11 hσ₁' hσ₂,
        ← integral_historyPayoff_eq_expectedPayoff hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          .P1 .s11 hσ₁ hσ₂]
      exact h1 σ₁' hσ₁'
    · rw [← integral_historyPayoff_eq_expectedPayoff hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          .P2 .s11 hσ₁ hσ₂',
        ← integral_historyPayoff_eq_expectedPayoff hγ₀ hγ₁ hp₁₀ hp₁₁ hp₂₀ hp₂₁
          .P2 .s11 hσ₁ hσ₂]
      exact h2 σ₂' hσ₂'

/-- Almost surely under `historyMeasure`, every player's action `h.action t n` at every round `t`
is an admissible action (`IsAdmissibleAction`) in state `h.state t`. -/
theorem ae_isAdmissibleAction_historyMeasure {p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (s₀ : DuelState) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    ∀ᵐ h ∂(historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂),
      ∀ t : ℕ, ∀ n : Player, IsAdmissibleAction (h.state t) (h.action t n) :=
  (ae_isAdmissibleInfiniteHistory_historyMeasure hp₁₀ hp₁₁ hp₂₀ hp₂₁ s₀ hσ₁ hσ₂).mono
    fun _ ⟨_, hadm⟩ t n ↦
      (isAdmissibleJointAction_iff_forall_isAdmissibleAction _ _).mp (hadm t).1 n

/-- Almost surely under `historyMeasure` starting from `.s11`, every infinite history satisfies
the path dichotomy (`IsAdmissibleInfiniteHistory.dichotomy`): either it stays in `.s11` forever,
or there is a last `.s11` round `t'` followed by death in round `t' + 1` and `.sTau` from round
`t' + 2` onward. -/
theorem ae_dichotomy_historyMeasure {p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) {σ₁ σ₂ : Strategy}
    (hσ₁ : IsAdmissibleStrategy σ₁) (hσ₂ : IsAdmissibleStrategy σ₂) :
    ∀ᵐ h ∂(historyMeasure p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ .s11 hσ₁ hσ₂),
      (∀ t : ℕ, h.state t = .s11) ∨
        ∃ t' : ℕ, (∀ t ≤ t', h.state t = .s11) ∧
          (h.state (t' + 1) = .s10 ∨ h.state (t' + 1) = .s01 ∨ h.state (t' + 1) = .s00) ∧
          ∀ t ≥ t' + 2, h.state t = .sTau :=
  (ae_isAdmissibleInfiniteHistory_historyMeasure hp₁₀ hp₁₁ hp₂₀ hp₂₁ .s11 hσ₁ hσ₂).mono
    fun _ ⟨h0, hadm⟩ ↦ hadm.dichotomy h0

end Papers.arxiv_2304_05024
