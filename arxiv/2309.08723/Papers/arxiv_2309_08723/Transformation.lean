module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Radionova, Alexander Okhotin,
   "Sweeping Permutation Automata", arXiv:2309.08723, https://arxiv.org/abs/2309.08723, DOI:
   https://doi.org/10.4204/EPTCS.388.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08723.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# Sweeping Permutation Automata: Transformation to One-Way

Formalizes Section 3 (`main.tex:271-492`) of Maria Radionova and Alexander Okhotin,
*Sweeping Permutation Automata* (`arXiv:2309.08723`): transforming any sweeping permutation
automaton (2PerFA) into an equivalent one-way permutation automaton (1PerFA) and establishing
the upper bounds `G(k, ℓ, m)` and `F(n)`.

## Main definitions

* `Papers.arxiv_2309_08723.SimState`: states `(q, f)` of the constructed 1PerFA
  (`main.tex:293-299`).
* `Papers.arxiv_2309_08723.SweepingPermAutomaton.toOneWayDFA`: the 1PerFA `B` constructed from
  a 2PerFA `A` (`main.tex:302-416`).

## Main results

* `SweepingPermAutomaton.reachable_states_claim`: Claim 1 (`main.tex:333-342`).
* `SweepingPermAutomaton.prefix_behavior_claim`: Claim 2 (`main.tex:366-377`).
* `SweepingPermAutomaton.toOneWayDFA_isPermDFA`: Claim 3 (`main.tex:418-441`).
* `SweepingPermAutomaton.lemma_2PerFA_to_1PerFA`: Lemma 1 (`main.tex:287-300`).
* `card_simState_eq_G`: exact cardinality `|SimState QPlus QMinus m| = G(|Q_+|, |Q_-|, m)`.
* `upper_bound_theorem`: Theorem 1 (`main.tex:447-458`).
* `upper_bound_corollary`: Corollary 1 (`main.tex:486-488`).
-/

public section

namespace Papers.arxiv_2309_08723

/-! ### States `(q, f)` of the one-way simulation automaton -/

/-- A state `(q, f)` of the one-way permutation automaton constructed from a 2PerFA with `m`
left-moving states undefined at `⊢` (`main.tex:293-299`):
* `q ∈ Q_+`,
* `f : Q_- ⇀ Q_+` is a partial function (`QMinus → Option QPlus`),
* `q ∉ Im f`,
* `f` is injective on its domain,
* `f` is undefined on exactly `m` states of `Q_-`. -/
@[ext]
structure SimState (QPlus QMinus : Type*) (m : ℕ) where
  /-- Right-moving exit state `q ∈ Q_+` from the initial configuration. -/
  q : QPlus
  /-- Partial map `f : Q_- ⇀ Q_+` describing left-to-right return sweeps. -/
  f : QMinus → Option QPlus
  /-- `q` does not lie in the image of `f`. -/
  not_mem_range : ∀ r : QMinus, f r ≠ some q
  /-- `f` is injective on its domain. -/
  f_inj : ∀ r₁ r₂ y, f r₁ = some y → f r₂ = some y → r₁ = r₂
  /-- `f` is undefined on exactly `m` elements of `Q_-`. -/
  card_none : Nat.card { r : QMinus // f r = none } = m

/-- Explicit bijection decomposing `SimState QPlus QMinus m` into:
a choice of `q ∈ Q_+`, an `m`-element subset `U ⊆ Q_-` of undefined inputs, and an embedding
`(Q_- \ U) ↪ (Q_+ \ {q})`. -/
noncomputable def simStateEquiv (QPlus QMinus : Type*) [Fintype QMinus]
    [DecidableEq QMinus] (m : ℕ) :
    SimState QPlus QMinus m ≃
      (q : QPlus) × (U : { s : Finset QMinus // s.card = m }) ×
        ({ r : QMinus // r ∉ U.1 } ↪ { y : QPlus // y ≠ q }) where
  toFun s :=
    let U : Finset QMinus := Finset.univ.filter (fun r ↦ s.f r = none)
    have hU : U.card = m := by
      have hcard := s.card_none
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
      exact hcard
    ⟨s.q, ⟨U, hU⟩,
      { toFun := fun ⟨r, hr⟩ ↦
          have hne : s.f r ≠ none := by
            intro hnone
            exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnone⟩)
          have hsome : (s.f r).isSome := Option.isSome_iff_ne_none.mpr hne
          ⟨(s.f r).get hsome, fun hEq ↦
            s.not_mem_range r ((Option.some_get hsome).symm.trans (congrArg some hEq))⟩
        inj' := by
          rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hEq
          have hne₁ : s.f r₁ ≠ none := fun h ↦ hr₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hne₂ : s.f r₂ ≠ none := fun h ↦ hr₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hs₁ : (s.f r₁).isSome := Option.isSome_iff_ne_none.mpr hne₁
          have hs₂ : (s.f r₂).isSome := Option.isSome_iff_ne_none.mpr hne₂
          have hval : (s.f r₁).get hs₁ = (s.f r₂).get hs₂ := congrArg Subtype.val hEq
          have h1 : s.f r₁ = some ((s.f r₁).get hs₁) := (Option.some_get hs₁).symm
          have h2 : s.f r₂ = some ((s.f r₁).get hs₁) := by rw [hval, Option.some_get]
          exact Subtype.ext (s.f_inj r₁ r₂ _ h1 h2) }⟩
  invFun t :=
    let ⟨q, ⟨U, hU⟩, g⟩ := t
    let f : QMinus → Option QPlus := fun r ↦ if h : r ∈ U then none else some (g ⟨r, h⟩).val
    { q := q
      f := f
      not_mem_range := by
        intro r
        by_cases h : r ∈ U
        · simp only [f, h, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true]
        · simp only [f, h, ↓reduceDIte, ne_eq, Option.some.injEq]
          exact (g ⟨r, h⟩).property
      f_inj := by
        intro r₁ r₂ y h₁ h₂
        by_cases hr₁ : r₁ ∈ U
        · simp only [f, hr₁, ↓reduceDIte, reduceCtorEq] at h₁
        · by_cases hr₂ : r₂ ∈ U
          · simp only [f, hr₂, ↓reduceDIte, reduceCtorEq] at h₂
          · simp only [f, hr₁, hr₂, ↓reduceDIte, Option.some.injEq] at h₁ h₂
            have hg : g ⟨r₁, hr₁⟩ = g ⟨r₂, hr₂⟩ := Subtype.ext (h₁.trans h₂.symm)
            exact congrArg Subtype.val (g.injective hg)
      card_none := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hfilt : Finset.univ.filter (fun r ↦ f r = none) = U := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          by_cases h : r ∈ U
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte, reduceCtorEq]
        rw [hfilt, hU] }
  left_inv s := by
    apply SimState.ext
    · rfl
    · funext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : s.f r = none
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]
        exact Option.some_get _
  right_inv := by
    rintro ⟨q, ⟨U, hU⟩, g⟩
    have hfilt : Finset.univ.filter
        (fun r ↦ (if h : r ∈ U then (none : Option QPlus) else some (g ⟨r, h⟩).val) = none) =
        U := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : r ∈ U
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte, reduceCtorEq]
    refine Sigma.ext rfl (heq_of_eq ?_)
    have hpair : ∀ (U' : Finset QMinus) (hU' : U'.card = m) (hEq : U' = U),
        (⟨⟨U', hU'⟩,
          { toFun := fun ⟨r, hr⟩ ↦
              have hne : (if h : r ∈ U then (none : Option QPlus) else some (g ⟨r, h⟩).val) ≠
                  none := by
                intro hnone
                exact hr (hEq ▸ by
                  by_cases hmem : r ∈ U
                  · exact hmem
                  · simp only [hmem, ↓reduceDIte, reduceCtorEq] at hnone)
              have hs := Option.isSome_iff_ne_none.mpr hne
              ⟨((if h : r ∈ U then (none : Option QPlus) else some (g ⟨r, h⟩).val)).get hs,
                fun hq ↦ by
                  by_cases hmem : r ∈ U
                  · simp only [hmem, ↓reduceDIte, ne_eq, not_true_eq_false] at hne
                  · simp only [hmem, ↓reduceDIte, Option.get_some] at hq
                    exact (g ⟨r, hmem⟩).property hq⟩
            inj' := by
              rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hVal
              have hr₁' : r₁ ∉ U := hEq ▸ hr₁
              have hr₂' : r₂ ∉ U := hEq ▸ hr₂
              simp only [hr₁', hr₂', ↓reduceDIte, Option.get_some, Subtype.mk.injEq] at hVal
              have hrEq : r₁ = r₂ := congrArg Subtype.val (g.injective (Subtype.ext hVal))
              exact Subtype.ext hrEq }⟩ :
          (V : { s : Finset QMinus // s.card = m }) ×
            ({ r : QMinus // r ∉ V.1 } ↪ { y : QPlus // y ≠ q })) =
        ⟨⟨U, hU⟩, g⟩ := by
      rintro _ _ rfl
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext ⟨r, hr⟩
      simp only [Function.Embedding.coeFn_mk, hr, ↓reduceDIte, Option.get_some]
    exact hpair _ _ hfilt

/-- Exact cardinality of `SimState QPlus QMinus m`:
`|SimState QPlus QMinus m| = G(|Q_+|, |Q_-|, m)` (`main.tex:469-475`). -/
theorem card_simState_eq_G (QPlus QMinus : Type*) [Fintype QPlus] [Fintype QMinus] (m : ℕ) :
    Nat.card (SimState QPlus QMinus m) = G (Fintype.card QPlus) (Fintype.card QMinus) m := by
  classical
  let e := simStateEquiv QPlus QMinus m
  have : Fintype (SimState QPlus QMinus m) := Fintype.ofEquiv _ e.symm
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e]
  simp only [Fintype.card_sigma, Fintype.card_embedding_eq]
  have hinner : ∀ (q : QPlus) (U : { s : Finset QMinus // s.card = m }),
      (Fintype.card { y : QPlus // y ≠ q }).descFactorial (Fintype.card { r : QMinus // r ∉ U.1 }) =
        (Fintype.card QPlus - 1).choose (Fintype.card QMinus - m) *
          (Fintype.card QMinus - m).factorial := by
    intro q U
    have hq : Fintype.card { y : QPlus // y ≠ q } = Fintype.card QPlus - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hr : Fintype.card { r : QMinus // r ∉ U.1 } = Fintype.card QMinus - m := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, U.2]
    rw [hq, hr, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  simp_rw [hinner]
  have hUcard : Fintype.card { s : Finset QMinus // s.card = m } =
      (Fintype.card QMinus).choose m := by
    have heq : Fintype.card { s : Finset QMinus // s.card = m } =
        (Finset.powersetCard m (Finset.univ : Finset QMinus)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨s, hs⟩ ↦ ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩
          invFun := fun ⟨s, hs⟩ ↦ ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hUcard, G_eq]
  ring

/-! ### Construction and correctness of the one-way simulation automaton (Section 3) -/

namespace SweepingPermAutomaton

variable {α QPlus QMinus : Type*}

/-- Raw initial pair `(δ_⊢(q_0), δ_⊢|_{Q_-})` before restricting to `SimState`
(`main.tex:321`). -/
def rawStart (A : SweepingPermAutomaton α QPlus QMinus) : QPlus × (QMinus → Option QPlus) :=
  (A.deltaLeftStart, A.deltaLeft)

/-- Raw transition step `δ̃_a(q, f) = (δ_a^+(q), δ_a^+ ∘ f ∘ δ_a^-)` (`main.tex:327-330`). -/
def rawStep (A : SweepingPermAutomaton α QPlus QMinus)
    (p : QPlus × (QMinus → Option QPlus)) (a : α) : QPlus × (QMinus → Option QPlus) :=
  (A.deltaPlus a p.1, fun r ↦ (p.2 (A.deltaMinus a r)).map (A.deltaPlus a))

/-- Raw evaluation of a prefix `s ∈ α*` starting from `rawStart A`. -/
def rawEval (A : SweepingPermAutomaton α QPlus QMinus) (s : List α) :
    QPlus × (QMinus → Option QPlus) :=
  s.foldl A.rawStep A.rawStart

/-- Single-step update preserves the five invariants of `SimState`. -/
def simStep (A : SweepingPermAutomaton α QPlus QMinus) {m : ℕ}
    (s : SimState QPlus QMinus m) (a : α) : SimState QPlus QMinus m where
  q := A.deltaPlus a s.q
  f := fun r ↦ (s.f (A.deltaMinus a r)).map (A.deltaPlus a)
  not_mem_range := by
    intro r h
    cases hf : s.f (A.deltaMinus a r) with
    | none => rw [hf] at h; cases h
    | some y =>
      rw [hf, Option.map_some, Option.some.injEq] at h
      exact s.not_mem_range (A.deltaMinus a r)
        (hf.trans (congrArg some ((A.deltaPlus a).injective h)))
  f_inj := by
    intro r₁ r₂ y h₁ h₂
    cases hf₁ : s.f (A.deltaMinus a r₁) with
    | none => rw [hf₁] at h₁; cases h₁
    | some y₁ =>
      cases hf₂ : s.f (A.deltaMinus a r₂) with
      | none => rw [hf₂] at h₂; cases h₂
      | some y₂ =>
        rw [hf₁, Option.map_some, Option.some.injEq] at h₁
        rw [hf₂, Option.map_some, Option.some.injEq] at h₂
        have hy : y₁ = y₂ := (A.deltaPlus a).injective (h₁.trans h₂.symm)
        subst hy
        exact (A.deltaMinus a).injective (s.f_inj _ _ y₁ hf₁ hf₂)
  card_none := by
    have heq : { r : QMinus // (s.f (A.deltaMinus a r)).map (A.deltaPlus a) = none } ≃
        { r : QMinus // s.f r = none } :=
      { toFun := fun ⟨r, hr⟩ ↦ ⟨A.deltaMinus a r, Option.map_eq_none_iff.mp hr⟩
        invFun := fun ⟨r, hr⟩ ↦ ⟨(A.deltaMinus a).symm r, by
          simp only [Equiv.apply_symm_apply, hr, Option.map_none]⟩
        left_inv := fun ⟨r, _⟩ ↦ Subtype.ext ((A.deltaMinus a).symm_apply_apply r)
        right_inv := fun ⟨r, _⟩ ↦ Subtype.ext ((A.deltaMinus a).apply_symm_apply r) }
    rw [Nat.card_congr heq, s.card_none]

/-- First projection of `simStep`. -/
@[simp]
theorem simStep_q (A : SweepingPermAutomaton α QPlus QMinus) {m : ℕ}
    (s : SimState QPlus QMinus m) (a : α) :
    (A.simStep s a).q = A.deltaPlus a s.q := by
  rfl

/-- Second projection of `simStep`. -/
@[simp]
theorem simStep_f (A : SweepingPermAutomaton α QPlus QMinus) {m : ℕ}
    (s : SimState QPlus QMinus m) (a : α) (r : QMinus) :
    (A.simStep s a).f r = (s.f (A.deltaMinus a r)).map (A.deltaPlus a) := by
  rfl

/-- Initial state `q̃_0 = (δ_⊢(q_0), δ_⊢|_{Q_-})` as a `SimState` (`main.tex:321`). -/
noncomputable def simStart (A : SweepingPermAutomaton α QPlus QMinus) :
    SimState QPlus QMinus A.undefLeftCount where
  q := A.deltaLeftStart
  f := A.deltaLeft
  not_mem_range := A.deltaLeft_ne_start
  f_inj := A.deltaLeft_inj
  card_none := A.undefLeftCount_eq_natCard.symm

/-- Claim 1 (`reachable_states_claim`, `main.tex:333-342`): every pair `(q, f)` reachable from
`q̃_0` under `δ̃` satisfies the five conditions of `SimState` with `m = |Q_-^×|`. -/
theorem reachable_states_claim (A : SweepingPermAutomaton α QPlus QMinus) (u : List α) :
    let p := A.rawEval u
    (∀ r : QMinus, p.2 r ≠ some p.1) ∧
    (∀ r₁ r₂ y, p.2 r₁ = some y → p.2 r₂ = some y → r₁ = r₂) ∧
    Nat.card { r : QMinus // p.2 r = none } = A.undefLeftCount := by
  have hsync : ∀ (s : SimState QPlus QMinus A.undefLeftCount) (w : List α),
      w.foldl A.rawStep (s.q, s.f) =
        ((w.foldl A.simStep s).q, (w.foldl A.simStep s).f) := by
    intro s w
    induction w generalizing s with
    | nil => rfl
    | cons a w ih =>
      simp only [List.foldl_cons]
      exact ih (A.simStep s a)
  have h : A.rawEval u =
      ((u.foldl A.simStep A.simStart).q, (u.foldl A.simStep A.simStart).f) :=
    hsync A.simStart u
  dsimp only
  rw [h]
  exact ⟨(u.foldl A.simStep A.simStart).not_mem_range,
    (u.foldl A.simStep A.simStart).f_inj,
    (u.foldl A.simStep A.simStart).card_none⟩

/-- Closed-form formula for `rawEval A s` in terms of `foldl` of `deltaPlus` and `foldr` of
`deltaMinus`. -/
theorem rawEval_eq (A : SweepingPermAutomaton α QPlus QMinus) (s : List α) :
    (A.rawEval s).1 = s.foldl (fun x a ↦ A.deltaPlus a x) A.deltaLeftStart ∧
    ∀ p : QMinus, (A.rawEval s).2 p =
      (A.deltaLeft (s.foldr (fun a x ↦ A.deltaMinus a x) p)).map
        (fun q ↦ s.foldl (fun x a ↦ A.deltaPlus a x) q) := by
  induction s using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun p ↦ ?_⟩
    simp only [rawEval, List.foldl_nil, rawStart, List.foldr_nil, Option.map_id']
  | append_singleton s a ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hstep : A.rawEval (s ++ [a]) = A.rawStep (A.rawEval s) a := by
      simp only [rawEval, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep]
    refine ⟨?_, fun p ↦ ?_⟩
    · simp only [rawStep, ih1, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · simp only [rawStep, ih2 (A.deltaMinus a p), Option.map_map, List.foldr_append,
        List.foldr_cons, List.foldr_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl

/-- Leftward sweep across positions `k, k - 1, ..., 1` of `w` applies `foldr` of `deltaMinus`. -/
theorem runFrom_leftSweep (A : SweepingPermAutomaton α QPlus QMinus) (w : List α) :
    ∀ k (hk : k ≤ w.length) (p : QMinus),
    A.runFrom w ⟨Sum.inr p, ⟨k, by omega⟩⟩ k =
      some ⟨Sum.inr ((w.take k).foldr (fun a x ↦ A.deltaMinus a x) p),
        ⟨0, Nat.zero_lt_succ _⟩⟩ := by
  intro k
  induction k with
  | zero =>
    intro _ p
    simp only [runFrom_zero, List.take_zero, List.foldr_nil]
  | succ k ih =>
    intro hk p
    have hstep : A.runFrom w ⟨Sum.inr p, ⟨k + 1, by omega⟩⟩ (1 + k) =
        some ⟨Sum.inr ((w.take (k + 1)).foldr (fun a x ↦ A.deltaMinus a x) p),
          ⟨0, Nat.zero_lt_succ _⟩⟩ := by
      rw [runFrom_add]
      have h1 : A.runFrom w ⟨Sum.inr p, ⟨k + 1, by omega⟩⟩ 1 =
          some ⟨Sum.inr (A.deltaMinus (w[k]'(by omega)) p), ⟨k, by omega⟩⟩ := by
        simp only [runFrom_succ, runFrom_zero, Option.bind_some]
        rw [A.nextConfig_inr_mid w p ⟨k + 1, by omega⟩ (Nat.succ_ne_zero k) hk]
        simp only [Nat.add_sub_cancel]
      rw [h1, Option.bind_some, ih (by omega)]
      have htake : w.take (k + 1) = w.take k ++ [w[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      simp only [htake, List.foldr_append, List.foldr_cons, List.foldr_nil]
    simpa only [Nat.add_comm 1 k] using hstep

/-- Claim 2 (`main.tex:366-377`): after reading a prefix `s ∈ α*`, the state `(q, f) = rawEval A s`
describes the exact sweeping outcomes of `A` on `⊢s`:
1. starting from the initial configuration `(q_0, 0)`, `A` exits `⊢s` to the right at step
   `s.length + 1` in state `q`;
2. starting at the rightmost symbol of `⊢s` in state `p ∈ Q_-`:
   * if `f p = some y`, `A` exits `⊢s` to the right at step `2 * s.length + 1` in state `y`;
   * if `f p = none`, `A` reaches an undefined transition at `⊢` at step `s.length` and halts at
     step `s.length + 1`. -/
theorem prefix_behavior_claim (A : SweepingPermAutomaton α QPlus QMinus) (s : List α) :
    let q := (A.rawEval s).1
    let f := (A.rawEval s).2
    A.runSteps s (s.length + 1) = some ⟨Sum.inl q, ⟨s.length + 1, by omega⟩⟩ ∧
    (∀ p y, f p = some y →
      A.runFrom s ⟨Sum.inr p, ⟨s.length, by omega⟩⟩ (2 * s.length + 1) =
        some ⟨Sum.inl y, ⟨s.length + 1, by omega⟩⟩) ∧
    (∀ p, f p = none →
      A.runFrom s ⟨Sum.inr p, ⟨s.length, by omega⟩⟩ (s.length + 1) = none) := by
  obtain ⟨hq, hf⟩ := A.rawEval_eq s
  refine ⟨?_, ?_, ?_⟩
  · rw [hq]
    exact A.runSteps_first_reach_right s
  · intro p y hfp
    rw [hf p] at hfp
    cases hL : A.deltaLeft (s.foldr (fun a x ↦ A.deltaMinus a x) p) with
    | none => rw [hL] at hfp; cases hfp
    | some q' =>
      rw [hL, Option.map_some, Option.some.injEq] at hfp
      have hdecomp : 2 * s.length + 1 = (s.length + 1) + s.length := by omega
      rw [hdecomp, runFrom_add, runFrom_succ]
      have hleft := A.runFrom_leftSweep s s.length le_rfl p
      rw [List.take_length] at hleft
      rw [hleft, Option.bind_some, nextConfig_inr_zero, hL, Option.map_some, Option.bind_some]
      rw [A.runFrom_rightSweep s q' s.length le_rfl, List.take_length, hfp]
  · intro p hfp
    rw [hf p] at hfp
    have hL : A.deltaLeft (s.foldr (fun a x ↦ A.deltaMinus a x) p) = none :=
      Option.map_eq_none_iff.mp hfp
    rw [runFrom_succ]
    have hleft := A.runFrom_leftSweep s s.length le_rfl p
    rw [List.take_length] at hleft
    rw [hleft, Option.bind_some, nextConfig_inr_zero, hL, Option.map_none]

/-! ### Bounce sequence at `⊣` and the constructed 1PerFA (`main.tex:406-441`) -/

/-- One bounce at `⊣` induced by a simulation state `f : Q_- ⇀ Q_+`: apply `δ_⊣` then `f`
(`main.tex:408-411`). -/
def bounceStep (A : SweepingPermAutomaton α QPlus QMinus) (f : QMinus → Option QPlus)
    (q : QPlus) : Option QPlus :=
  (A.deltaRight q).bind f

/-- Equation lemma for `bounceStep`. -/
theorem bounceStep_eq (A : SweepingPermAutomaton α QPlus QMinus) (f : QMinus → Option QPlus)
    (q : QPlus) : A.bounceStep f q = (A.deltaRight q).bind f := by
  rfl

/-- The sequence `{q_i}` of right-moving states visited at `⊣` (`main.tex:406-411`), indexed from
`0` (`q_0 = s.q`, `q_{i+1} = f(δ_⊣(q_i))`). -/
def bounceSeq (A : SweepingPermAutomaton α QPlus QMinus) {m : ℕ}
    (s : SimState QPlus QMinus m) : ℕ → Option QPlus
  | 0 => some s.q
  | i + 1 => (A.bounceSeq s i).bind (A.bounceStep s.f)

/-- `bounceSeq` at index `0` is `some s.q`. -/
@[simp]
theorem bounceSeq_zero (A : SweepingPermAutomaton α QPlus QMinus) {m : ℕ}
    (s : SimState QPlus QMinus m) : A.bounceSeq s 0 = some s.q := by
  rfl

/-- `bounceSeq` at `i + 1` applies `bounceStep`. -/
@[simp]
theorem bounceSeq_succ (A : SweepingPermAutomaton α QPlus QMinus) {m : ℕ}
    (s : SimState QPlus QMinus m) (i : ℕ) :
    A.bounceSeq s (i + 1) = (A.bounceSeq s i).bind (A.bounceStep s.f) := by
  rfl

/-- No element of `Q_+` repeats in `bounceSeq A s` (`main.tex:412`). -/
theorem bounceSeq_inj (A : SweepingPermAutomaton α QPlus QMinus) {m : ℕ}
    (s : SimState QPlus QMinus m) {i j : ℕ} {q : QPlus}
    (hi : A.bounceSeq s i = some q) (hj : A.bounceSeq s j = some q) : i = j := by
  have hstep_ne : ∀ x : QPlus, A.bounceStep s.f x ≠ some s.q := by
    intro x h
    simp only [bounceStep] at h
    cases hR : A.deltaRight x with
    | none => rw [hR] at h; cases h
    | some r =>
      rw [hR, Option.bind_some] at h
      exact s.not_mem_range r h
  have hstep_inj : ∀ x₁ x₂ y, A.bounceStep s.f x₁ = some y →
      A.bounceStep s.f x₂ = some y → x₁ = x₂ := by
    intro x₁ x₂ y h₁ h₂
    simp only [bounceStep] at h₁ h₂
    cases hR₁ : A.deltaRight x₁ with
    | none => rw [hR₁] at h₁; cases h₁
    | some r₁ =>
      cases hR₂ : A.deltaRight x₂ with
      | none => rw [hR₂] at h₂; cases h₂
      | some r₂ =>
        rw [hR₁, Option.bind_some] at h₁
        rw [hR₂, Option.bind_some] at h₂
        have hr : r₁ = r₂ := s.f_inj r₁ r₂ y h₁ h₂
        subst hr
        exact A.deltaRight_inj x₁ x₂ r₁ hR₁ hR₂
  induction i generalizing j q with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [bounceSeq_zero, Option.some.injEq] at hi
      rw [bounceSeq_succ] at hj
      cases hp : A.bounceSeq s j with
      | none => rw [hp] at hj; cases hj
      | some x =>
        rw [hp, Option.bind_some, ← hi] at hj
        exact absurd hj (hstep_ne x)
  | succ i ih =>
    cases j with
    | zero =>
      rw [bounceSeq_zero, Option.some.injEq] at hj
      rw [bounceSeq_succ] at hi
      cases hp : A.bounceSeq s i with
      | none => rw [hp] at hi; cases hi
      | some x =>
        rw [hp, Option.bind_some, ← hj] at hi
        exact absurd hi (hstep_ne x)
    | succ j =>
      rw [bounceSeq_succ] at hi hj
      cases hp₁ : A.bounceSeq s i with
      | none => rw [hp₁] at hi; cases hi
      | some x₁ =>
        cases hp₂ : A.bounceSeq s j with
        | none => rw [hp₂] at hj; cases hj
        | some x₂ =>
          rw [hp₁, Option.bind_some] at hi
          rw [hp₂, Option.bind_some] at hj
          have hx : x₁ = x₂ := hstep_inj x₁ x₂ q hi hj
          subst hx
          exact congrArg Nat.succ (ih hp₁ hp₂)

/-- When `Q_+` is finite, `bounceSeq A s` terminates in finitely many steps (`main.tex:412`). -/
theorem exists_bounceSeq_none (A : SweepingPermAutomaton α QPlus QMinus) [Finite QPlus]
    {m : ℕ} (s : SimState QPlus QMinus m) :
    ∃ N : ℕ, A.bounceSeq s N = none := by
  by_contra h
  push Not at h
  let g : ℕ → QPlus := fun i ↦ (A.bounceSeq s i).get (Option.isSome_iff_ne_none.mpr (h i))
  have hg_inj : Function.Injective g := by
    intro i j hEq
    have hi : A.bounceSeq s i = some (g i) := (Option.some_get _).symm
    have hj : A.bounceSeq s j = some (g i) := by rw [hEq]; exact (Option.some_get _).symm
    exact A.bounceSeq_inj s hi hj
  have : Finite ℕ := Finite.of_injective g hg_inj
  exact not_finite ℕ

/-- Accepting states of the constructed 1PerFA: those `(q, f)` whose bounce sequence reaches
(and therefore terminates at) an accepting state in `F` (`main.tex:414`). -/
def isAcceptingSimState (A : SweepingPermAutomaton α QPlus QMinus) {m : ℕ}
    (s : SimState QPlus QMinus m) : Prop :=
  ∃ i : ℕ, ∃ q ∈ A.accept, A.bounceSeq s i = some q

/-- Characterization of `isAcceptingSimState`. -/
theorem isAcceptingSimState_iff (A : SweepingPermAutomaton α QPlus QMinus) {m : ℕ}
    (s : SimState QPlus QMinus m) :
    A.isAcceptingSimState s ↔ ∃ i : ℕ, ∃ q ∈ A.accept, A.bounceSeq s i = some q := by
  rfl

/-- The one-way permutation automaton `B` constructed from a 2PerFA `A` in Lemma 1
(`main.tex:302-416`). -/
noncomputable def toOneWayDFA (A : SweepingPermAutomaton α QPlus QMinus) :
    DFA α (SimState QPlus QMinus A.undefLeftCount) where
  step := A.simStep
  start := A.simStart
  accept := { s | A.isAcceptingSimState s }

/-- Transition function of `A.toOneWayDFA`. -/
@[simp]
theorem toOneWayDFA_step (A : SweepingPermAutomaton α QPlus QMinus)
    (s : SimState QPlus QMinus A.undefLeftCount) (a : α) :
    A.toOneWayDFA.step s a = A.simStep s a := by
  rfl

/-- Acceptance predicate of `A.toOneWayDFA`. -/
theorem mem_toOneWayDFA_accept (A : SweepingPermAutomaton α QPlus QMinus)
    (s : SimState QPlus QMinus A.undefLeftCount) :
    s ∈ A.toOneWayDFA.accept ↔ ∃ i : ℕ, ∃ q ∈ A.accept, A.bounceSeq s i = some q := by
  rfl

/-- Explicit evaluation of `A.toOneWayDFA` agrees with `rawEval A`. -/
theorem toOneWayDFA_eval_eq_rawEval (A : SweepingPermAutomaton α QPlus QMinus) (w : List α) :
    ((A.toOneWayDFA.eval w).q, (A.toOneWayDFA.eval w).f) = A.rawEval w := by
  have hsync : ∀ (s : SimState QPlus QMinus A.undefLeftCount) (u : List α),
      ((A.toOneWayDFA.evalFrom s u).q, (A.toOneWayDFA.evalFrom s u).f) =
        u.foldl A.rawStep (s.q, s.f) := by
    intro s u
    induction u generalizing s with
    | nil => rfl
    | cons a u ih =>
      simp only [DFA.evalFrom_cons, List.foldl_cons]
      exact ih (A.simStep s a)
  simpa only [DFA.eval, toOneWayDFA, simStart, rawEval, rawStart] using hsync A.simStart w

/-- Claim 3 (`main.tex:418-441`): the constructed one-way automaton `A.toOneWayDFA` is a
permutation automaton (1PerFA). -/
theorem toOneWayDFA_isPermDFA (A : SweepingPermAutomaton α QPlus QMinus) :
    IsPermDFA A.toOneWayDFA := by
  rw [isPermDFA_iff]
  intro a
  let inv : SimState QPlus QMinus A.undefLeftCount → SimState QPlus QMinus A.undefLeftCount :=
    fun s ↦
      { q := (A.deltaPlus a).symm s.q
        f := fun r ↦ (s.f ((A.deltaMinus a).symm r)).map (A.deltaPlus a).symm
        not_mem_range := by
          intro r h
          cases hf : s.f ((A.deltaMinus a).symm r) with
          | none => rw [hf] at h; cases h
          | some y =>
            rw [hf, Option.map_some, Option.some.injEq] at h
            exact s.not_mem_range _ (hf.trans (congrArg some ((A.deltaPlus a).symm.injective h)))
        f_inj := by
          intro r₁ r₂ y h₁ h₂
          cases hf₁ : s.f ((A.deltaMinus a).symm r₁) with
          | none => rw [hf₁] at h₁; cases h₁
          | some y₁ =>
            cases hf₂ : s.f ((A.deltaMinus a).symm r₂) with
            | none => rw [hf₂] at h₂; cases h₂
            | some y₂ =>
              rw [hf₁, Option.map_some, Option.some.injEq] at h₁
              rw [hf₂, Option.map_some, Option.some.injEq] at h₂
              have hy : y₁ = y₂ := (A.deltaPlus a).symm.injective (h₁.trans h₂.symm)
              subst hy
              exact (A.deltaMinus a).symm.injective (s.f_inj _ _ y₁ hf₁ hf₂)
        card_none := by
          have heq :
              { r : QMinus // (s.f ((A.deltaMinus a).symm r)).map (A.deltaPlus a).symm = none } ≃
              { r : QMinus // s.f r = none } :=
            { toFun := fun ⟨r, hr⟩ ↦ ⟨(A.deltaMinus a).symm r, Option.map_eq_none_iff.mp hr⟩
              invFun := fun ⟨r, hr⟩ ↦ ⟨A.deltaMinus a r, by
                simp only [Equiv.symm_apply_apply, hr, Option.map_none]⟩
              left_inv := fun ⟨r, _⟩ ↦ Subtype.ext ((A.deltaMinus a).apply_symm_apply r)
              right_inv := fun ⟨r, _⟩ ↦ Subtype.ext ((A.deltaMinus a).symm_apply_apply r) }
          rw [Nat.card_congr heq, s.card_none] }
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro s
    apply SimState.ext
    · exact (A.deltaPlus a).symm_apply_apply s.q
    · funext r
      simp only [toOneWayDFA, simStep, inv, Equiv.apply_symm_apply, Option.map_map]
      cases h : s.f r with
      | none => rfl
      | some y => simp only [Option.map_some, Function.comp_apply, Equiv.symm_apply_apply]
  · intro s
    apply SimState.ext
    · exact (A.deltaPlus a).apply_symm_apply s.q
    · funext r
      simp only [toOneWayDFA, simStep, inv, Equiv.symm_apply_apply, Option.map_map]
      cases h : s.f r with
      | none => rfl
      | some y => simp only [Option.map_some, Function.comp_apply, Equiv.apply_symm_apply]

/-- Helper: `runFrom` of a `none` state stays `none`. -/
private theorem runFrom_none_add (A : SweepingPermAutomaton α QPlus QMinus) (w : List α)
    {c : Config QPlus QMinus w.length} {n₁ : ℕ} (h : A.runFrom w c n₁ = none) (n₂ : ℕ) :
    A.runFrom w c (n₁ + n₂) = none := by
  rw [runFrom_add, h, Option.bind_none]

/-- During a single bounce starting at `⟨Sum.inl q, w.length + 1⟩`, no intermediate step
`0 < t < 2 * w.length + 2` visits position `w.length + 1`. -/
private theorem runFrom_bounce_intermediate_pos_lt (A : SweepingPermAutomaton α QPlus QMinus)
    (w : List α) (q : QPlus) {t : ℕ} (ht0 : 0 < t) (ht : t < 2 * w.length + 2)
    {c : Config QPlus QMinus w.length}
    (hrun : A.runFrom w ⟨Sum.inl q, ⟨w.length + 1, by omega⟩⟩ t = some c) :
    c.pos.val < w.length + 1 := by
  obtain ⟨t', rfl⟩ : ∃ t', t = 1 + t' := ⟨t - 1, by omega⟩
  rw [runFrom_add] at hrun
  have h1 : A.runFrom w ⟨Sum.inl q, ⟨w.length + 1, by omega⟩⟩ 1 =
      (A.deltaRight q).map (fun r ↦ ⟨Sum.inr r, ⟨w.length, by omega⟩⟩) := by
    simp only [runFrom_succ, runFrom_zero, Option.bind_some, nextConfig_inl_right]
  rw [h1] at hrun
  cases hR : A.deltaRight q with
  | none => rw [hR, Option.map_none, Option.bind_none] at hrun; cases hrun
  | some r =>
    rw [hR, Option.map_some, Option.bind_some] at hrun
    by_cases hle : t' ≤ w.length
    · have hpart : ∀ j (hj : j ≤ w.length) (p : QMinus),
          ∃ p', A.runFrom w ⟨Sum.inr p, ⟨w.length, by omega⟩⟩ j =
            some ⟨Sum.inr p', ⟨w.length - j, by omega⟩⟩ := by
        intro j
        induction j with
        | zero => intro _ p; exact ⟨p, by simp only [runFrom_zero, Nat.sub_zero]⟩
        | succ j ih =>
          intro hj p
          obtain ⟨p', hp'⟩ := ih (by omega) p
          refine ⟨A.deltaMinus (w[w.length - j - 1]'(by omega)) p', ?_⟩
          rw [runFrom_succ, hp', Option.bind_some]
          rw [A.nextConfig_inr_mid w p' ⟨w.length - j, by omega⟩
            (show w.length - j ≠ 0 by omega) (show w.length - j ≤ w.length by omega)]
          have hsub : w.length - j - 1 = w.length - (j + 1) := by omega
          exact congrArg some (Config.ext rfl (Fin.ext hsub))
      obtain ⟨p', hp'⟩ := hpart t' hle r
      rw [hp', Option.some.injEq] at hrun
      rw [← hrun]
      simp only
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, t' = (w.length + 1) + k := ⟨t' - (w.length + 1), by omega⟩
      rw [runFrom_add, runFrom_succ] at hrun
      have hleft := A.runFrom_leftSweep w w.length le_rfl r
      rw [List.take_length] at hleft
      rw [hleft, Option.bind_some, nextConfig_inr_zero] at hrun
      cases hL : A.deltaLeft (w.foldr (fun a x ↦ A.deltaMinus a x) r) with
      | none => rw [hL, Option.map_none, Option.bind_none] at hrun; cases hrun
      | some q' =>
        rw [hL, Option.map_some, Option.bind_some] at hrun
        rw [A.runFrom_rightSweep w q' k (by omega), Option.some.injEq] at hrun
        rw [← hrun]
        simp only
        omega

/-- Correspondence between the `i`-th bounce state `bounceSeq A (toOneWayDFA.eval w) i` and the
configuration of `A` at step `w.length + 1 + i * (2 * w.length + 2)` (`main.tex:416`). -/
theorem runSteps_bounce_eq (A : SweepingPermAutomaton α QPlus QMinus) (w : List α) :
    ∀ i : ℕ,
      (∀ q, A.bounceSeq (A.toOneWayDFA.eval w) i = some q →
        A.runSteps w (w.length + 1 + i * (2 * w.length + 2)) =
          some ⟨Sum.inl q, ⟨w.length + 1, by omega⟩⟩) ∧
      (A.bounceSeq (A.toOneWayDFA.eval w) i = none →
        A.runSteps w (w.length + 1 + i * (2 * w.length + 2)) = none) := by
  have heval := A.toOneWayDFA_eval_eq_rawEval w
  have hbeh := A.prefix_behavior_claim w
  have hq0 : (A.toOneWayDFA.eval w).q = (A.rawEval w).1 := congrArg Prod.fst heval
  have hf0 : (A.toOneWayDFA.eval w).f = (A.rawEval w).2 := congrArg Prod.snd heval
  intro i
  induction i with
  | zero =>
    refine ⟨fun q hq ↦ ?_, fun hnone ↦ ?_⟩
    · simp only [bounceSeq_zero, Option.some.injEq] at hq
      simp only [Nat.zero_mul, Nat.add_zero, ← hq, hq0]
      exact hbeh.1
    · simp only [bounceSeq_zero, reduceCtorEq] at hnone
  | succ i ih =>
    obtain ⟨ih_some, ih_none⟩ := ih
    have hidx : w.length + 1 + (i + 1) * (2 * w.length + 2) =
        (w.length + 1 + i * (2 * w.length + 2)) + (1 + (2 * w.length + 1)) := by ring
    refine ⟨fun q hq ↦ ?_, fun hnone ↦ ?_⟩
    · rw [bounceSeq_succ] at hq
      cases hprev : A.bounceSeq (A.toOneWayDFA.eval w) i with
      | none => rw [hprev] at hq; cases hq
      | some qprev =>
        rw [hprev, Option.bind_some, bounceStep] at hq
        cases hR : A.deltaRight qprev with
        | none => rw [hR] at hq; cases hq
        | some r =>
          rw [hR, Option.bind_some, hf0] at hq
          rw [hidx, runSteps_add, ih_some qprev hprev, Option.bind_some, runFrom_add]
          have h1 : A.runFrom w ⟨Sum.inl qprev, ⟨w.length + 1, by omega⟩⟩ 1 =
              some ⟨Sum.inr r, ⟨w.length, by omega⟩⟩ := by
            simp only [runFrom_succ, runFrom_zero, Option.bind_some, nextConfig_inl_right, hR,
              Option.map_some]
          rw [h1, Option.bind_some]
          exact hbeh.2.1 r q hq
    · rw [bounceSeq_succ] at hnone
      cases hprev : A.bounceSeq (A.toOneWayDFA.eval w) i with
      | none =>
        rw [hidx, runSteps_add, ih_none hprev, Option.bind_none]
      | some qprev =>
        rw [hprev, Option.bind_some, bounceStep] at hnone
        rw [hidx, runSteps_add, ih_some qprev hprev, Option.bind_some, runFrom_add]
        have h1 : A.runFrom w ⟨Sum.inl qprev, ⟨w.length + 1, by omega⟩⟩ 1 =
            (A.deltaRight qprev).map (fun r ↦ ⟨Sum.inr r, ⟨w.length, by omega⟩⟩) := by
          simp only [runFrom_succ, runFrom_zero, Option.bind_some, nextConfig_inl_right]
        rw [h1]
        cases hR : A.deltaRight qprev with
        | none =>
          rw [Option.map_none, Option.bind_none]
        | some r =>
          rw [hR, Option.bind_some, hf0] at hnone
          rw [Option.map_some, Option.bind_some]
          have hsplit : 2 * w.length + 1 = (w.length + 1) + w.length := by omega
          rw [hsplit]
          exact A.runFrom_none_add w (hbeh.2.2 r hnone) w.length

/-- The constructed 1PerFA `A.toOneWayDFA` recognizes the exact same language as `A`
(`main.tex:416`). -/
theorem toOneWayDFA_accepts (A : SweepingPermAutomaton α QPlus QMinus) :
    A.toOneWayDFA.accepts = A.accepts := by
  ext w
  rw [DFA.mem_accepts, mem_accepts_iff]
  change A.isAcceptingSimState (A.toOneWayDFA.eval w) ↔
    ∃ n c, A.runSteps w n = some c ∧ A.IsAccepting w c
  constructor
  · rintro ⟨i, q, hqAcc, hbi⟩
    refine ⟨w.length + 1 + i * (2 * w.length + 2), ⟨Sum.inl q, ⟨w.length + 1, by omega⟩⟩,
      (A.runSteps_bounce_eq w i).1 q hbi, (A.isAccepting_iff w _).mpr ⟨q, hqAcc, rfl⟩⟩
  · rintro ⟨n, c, hrun, hcAcc⟩
    obtain ⟨q, hqAcc, rfl⟩ := (A.isAccepting_iff w c).mp hcAcc
    by_cases hlt : n < w.length + 1
    · cases n with
      | zero =>
        rw [runSteps_zero, Option.some.injEq] at hrun
        have hpos := congrArg (fun x ↦ x.pos.val) hrun
        rw [A.initConfig_pos] at hpos
        simp only at hpos
        omega
      | succ k =>
        rw [A.runSteps_rightSweep w k (by omega), Option.some.injEq] at hrun
        have hpos := congrArg (fun x ↦ x.pos.val) hrun
        simp only at hpos
        omega
    · set d := n - (w.length + 1)
      set i := d / (2 * w.length + 2)
      set t := d % (2 * w.length + 2)
      have hn : n = (w.length + 1 + i * (2 * w.length + 2)) + t := by
        have hdiv : (2 * w.length + 2) * i + t = d := Nat.div_add_mod d (2 * w.length + 2)
        have hmul : (2 * w.length + 2) * i = i * (2 * w.length + 2) := Nat.mul_comm _ _
        omega
      have ht_lt : t < 2 * w.length + 2 := Nat.mod_lt d (by omega)
      cases hbi : A.bounceSeq (A.toOneWayDFA.eval w) i with
      | none =>
        rw [hn, runSteps_add, (A.runSteps_bounce_eq w i).2 hbi, Option.bind_none] at hrun
        cases hrun
      | some qi =>
        rw [hn, runSteps_add, (A.runSteps_bounce_eq w i).1 qi hbi, Option.bind_some] at hrun
        by_cases ht0 : t = 0
        · rw [ht0, runFrom_zero, Option.some.injEq] at hrun
          have hqEq : qi = q := Sum.inl.inj (congrArg Config.state hrun)
          exact ⟨i, q, hqAcc, hqEq ▸ hbi⟩
        · have hpos := A.runFrom_bounce_intermediate_pos_lt w qi (by omega) ht_lt hrun
          simp only at hpos
          omega

/-- Lemma 1 (`2PerFA_to_1PerFA_lemma`, `main.tex:287-300`): for every 2PerFA `A` with
`|Q_+| = k`, `|Q_-| = ℓ`, and `|Q_-^×| = m`, there exists a 1PerFA recognizing `L(A)` whose state
space is `SimState QPlus QMinus m` (pairs `(q, f)` with `q ∈ Q_+`, `f : Q_- ⇀ Q_+` injective,
`q ∉ Im f`, and `f` undefined on exactly `m` states). -/
theorem lemma_2PerFA_to_1PerFA (A : SweepingPermAutomaton α QPlus QMinus) {m : ℕ}
    (hm : A.undefLeftCount = m) :
    ∃ M : DFA α (SimState QPlus QMinus m), IsPermDFA M ∧ M.accepts = A.accepts := by
  subst hm
  exact ⟨A.toOneWayDFA, A.toOneWayDFA_isPermDFA, A.toOneWayDFA_accepts⟩

end SweepingPermAutomaton

/-! ### Theorem 1 and Corollary 1 (`main.tex:447-488`) -/

/-- Theorem 1 (`upper_bound_theorem`, `main.tex:447-458`): for every 2PerFA `A` with
`|Q_+| = k`, `|Q_-| = ℓ`, and `|Q_-^×| = m`, there exists a 1PerFA with at most (in fact exactly)
`G(k, ℓ, m) = k * C(ℓ, m) * C(k - 1, ℓ - m) * (ℓ - m)!` states recognizing `L(A)`. -/
theorem upper_bound_theorem {α QPlus QMinus : Type*} [Fintype QPlus] [Fintype QMinus]
    (A : SweepingPermAutomaton α QPlus QMinus) {k l m : ℕ}
    (hk : Fintype.card QPlus = k) (hl : Fintype.card QMinus = l) (hm : A.undefLeftCount = m) :
    ∃ M : DFA α (Fin (G k l m)), IsPermDFA M ∧ M.accepts = A.accepts := by
  classical
  have hcard : Nat.card (SimState QPlus QMinus A.undefLeftCount) = G k l m := by
    rw [card_simState_eq_G, hk, hl, hm]
  let eSim := simStateEquiv QPlus QMinus A.undefLeftCount
  have : Fintype (SimState QPlus QMinus A.undefLeftCount) := Fintype.ofEquiv _ eSim.symm
  have hcardF : Fintype.card (SimState QPlus QMinus A.undefLeftCount) = G k l m := by
    rw [← Nat.card_eq_fintype_card, hcard]
  exact exists_permDFA_fin_of_le A.toOneWayDFA_isPermDFA (le_of_eq hcardF) |>.imp fun M hM ↦
    ⟨hM.1, hM.2.trans A.toOneWayDFA_accepts⟩

/-- Corollary 1 (`upper_bound_corollary`, `main.tex:486-488`): for every `n`-state 2PerFA `A`,
there exists a 1PerFA with `F(n)` states recognizing `L(A)`. -/
theorem upper_bound_corollary {α QPlus QMinus : Type*} [Fintype QPlus] [Fintype QMinus]
    (A : SweepingPermAutomaton α QPlus QMinus) {n : ℕ}
    (hn : Fintype.card QPlus + Fintype.card QMinus = n) :
    ∃ M : DFA α (Fin (F n)), IsPermDFA M ∧ M.accepts = A.accepts := by
  have hvalid : IsValidTriple n (Fintype.card QPlus) (Fintype.card QMinus) A.undefLeftCount :=
    isValidTriple_iff.mpr ⟨hn, Fintype.card_pos_iff.mpr ⟨A.start⟩, A.undefLeftCount_le,
      A.card_QMinus_le_card_QPlus_pred_add_undefLeftCount⟩
  obtain ⟨M, hperm, hacc⟩ := upper_bound_theorem A rfl rfl rfl
  have hle : Fintype.card (Fin (G (Fintype.card QPlus) (Fintype.card QMinus) A.undefLeftCount)) ≤
      F n := by
    rw [Fintype.card_fin]
    exact G_le_F hvalid
  obtain ⟨M', hperm', hacc'⟩ := exists_permDFA_fin_of_le hperm hle
  exact ⟨M', hperm', hacc'.trans hacc⟩

end Papers.arxiv_2309_08723
