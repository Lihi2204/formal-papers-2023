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

public import Papers.arxiv_2309_08723.Transformation

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sweeping Permutation Automata: Generalized Acceptance at Both End-Markers

Formalizes Section 6 (`main.tex:769-814`) of Maria Radionova and Alexander Okhotin,
*Sweeping Permutation Automata* (`arXiv:2309.08723`), where acceptance is permitted at both the
right end-marker `⊣` (in `F ∩ Q_+`) and the left end-marker `⊢` (in `F ∩ Q_-`).

## Main definitions

* `Papers.arxiv_2309_08723.GenSweepingPermAutomaton`: generalized 2PerFA allowing acceptance
  in `F = F_+ ∪ F_- ⊆ Q_+ ∪ Q_-` (`main.tex:771, 807`).
* `Papers.arxiv_2309_08723.GenOutcome`, `GenSimState`: outcomes `Q_+ ∪ {ACC, REJ}` and states
  `(q, f)` of the generalized one-way simulation automaton (`main.tex:771`).
* `Papers.arxiv_2309_08723.GenSweepingPermAutomaton.toOneWayDFA`: the 1PerFA recognizing
  `L(A)` (`main.tex:771-803`).

## Main results

* `GenSweepingPermAutomaton.toOneWayDFA_isPermDFA`: bijectivity of transitions (`main.tex:773-802`).
* `GenSweepingPermAutomaton.toOneWayDFA_accepts`: language equivalence `L(B) = L(A)`.
* `card_genSimState`: exact state count
  `k * C(ℓ, m) * C(m, e) * C(k - 1, ℓ - m) * (ℓ - m)!` (`main.tex:811`).
* `general_definition_upper_bound_theorem`: repaired Theorem 5 (`main.tex:806-814`), where `m`
  counts all states in `Q_-` without a `⊢`-transition (both accepting and rejecting).
* `general_definition_upper_bound_literal_false`: counterexample showing that the literal wording
  at `main.tex:809` restricting `Q_-^×` to *rejecting* states makes the bound `0` whenever
  `m_rej < e`.
* `sweepingPermAutomaton_nonvacuous`, `genSweepingPermAutomaton_nonvacuous`: non-degenerate
  intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2309_08723

/-! ### Generalized sweeping permutation automata (`main.tex:769-814`) -/

/-- A generalized sweeping permutation automaton allowing acceptance at both `⊣` (via `acceptPlus`)
and `⊢` (via `acceptMinus`) (`main.tex:771, 807`). -/
structure GenSweepingPermAutomaton (α QPlus QMinus : Type*)
    extends SweepingPermAutomaton α QPlus QMinus where
  /-- Set of accepting left-moving states `F ∩ Q_-` at the left end-marker `⊢`. -/
  acceptMinus : Set QMinus
  /-- Accepting left-moving states halt at `⊢`, so `δ_⊢` is undefined on them. -/
  deltaLeft_none_of_acceptMinus : ∀ r ∈ acceptMinus, deltaLeft r = none

namespace GenSweepingPermAutomaton

variable {α QPlus QMinus : Type*}

/-- Accepting configurations of a generalized 2PerFA: either at `⊣` in `F ∩ Q_+`, or at `⊢` in
`F ∩ Q_-` (`main.tex:771`). -/
def IsAccepting (A : GenSweepingPermAutomaton α QPlus QMinus) (w : List α)
    (c : SweepingPermAutomaton.Config QPlus QMinus w.length) : Prop :=
  A.toSweepingPermAutomaton.IsAccepting w c ∨
    ∃ r ∈ A.acceptMinus, c = ⟨Sum.inr r, ⟨0, Nat.zero_lt_succ _⟩⟩

/-- Characterization of `GenSweepingPermAutomaton.IsAccepting`. -/
theorem isAccepting_iff (A : GenSweepingPermAutomaton α QPlus QMinus) (w : List α)
    (c : SweepingPermAutomaton.Config QPlus QMinus w.length) :
    A.IsAccepting w c ↔
      A.toSweepingPermAutomaton.IsAccepting w c ∨
        ∃ r ∈ A.acceptMinus, c = ⟨Sum.inr r, ⟨0, Nat.zero_lt_succ _⟩⟩ := by
  rfl

/-- Language recognized by a generalized 2PerFA `A`. -/
def accepts (A : GenSweepingPermAutomaton α QPlus QMinus) : Language α :=
  { w : List α | ∃ n : ℕ, ∃ c, A.toSweepingPermAutomaton.runSteps w n = some c ∧ A.IsAccepting w c }

/-- Membership characterization for `GenSweepingPermAutomaton.accepts`. -/
theorem mem_accepts_iff (A : GenSweepingPermAutomaton α QPlus QMinus) (w : List α) :
    w ∈ A.accepts ↔
      ∃ n : ℕ, ∃ c, A.toSweepingPermAutomaton.runSteps w n = some c ∧ A.IsAccepting w c := by
  rfl

/-- Number `e = |F ∩ Q_-|` of accepting left-moving states (`main.tex:804, 808`). -/
noncomputable def acceptMinusCount (A : GenSweepingPermAutomaton α QPlus QMinus) : ℕ :=
  Nat.card { r : QMinus // r ∈ A.acceptMinus }

/-- Number of *rejecting* states in `Q_-` with no `⊢`-transition (literal reading of
`main.tex:809`). -/
noncomputable def rejectUndefLeftCount (A : GenSweepingPermAutomaton α QPlus QMinus) : ℕ :=
  Nat.card { r : QMinus // A.deltaLeft r = none ∧ r ∉ A.acceptMinus }

/-- Total number `m = |{r ∈ Q_- | δ_⊢(r) = none}|` of states in `Q_-` with no `⊢`-transition
(both accepting and rejecting). -/
noncomputable def totalUndefLeftCount (A : GenSweepingPermAutomaton α QPlus QMinus) : ℕ :=
  A.toSweepingPermAutomaton.undefLeftCount

/-- Characterization of `acceptMinusCount` as `Nat.card`. -/
theorem acceptMinusCount_eq_natCard (A : GenSweepingPermAutomaton α QPlus QMinus) :
    A.acceptMinusCount = Nat.card { r : QMinus // r ∈ A.acceptMinus } := by
  rfl

/-- Characterization of `rejectUndefLeftCount` as `Nat.card`. -/
theorem rejectUndefLeftCount_eq_natCard (A : GenSweepingPermAutomaton α QPlus QMinus) :
    A.rejectUndefLeftCount =
      Nat.card { r : QMinus // A.deltaLeft r = none ∧ r ∉ A.acceptMinus } := by
  rfl

/-- Characterization of `totalUndefLeftCount` as `Nat.card`. -/
theorem totalUndefLeftCount_eq_natCard (A : GenSweepingPermAutomaton α QPlus QMinus) :
    A.totalUndefLeftCount = Nat.card { r : QMinus // A.deltaLeft r = none } := by
  exact A.toSweepingPermAutomaton.undefLeftCount_eq_natCard

end GenSweepingPermAutomaton

/-! ### Simulation states `GenOutcome` and `GenSimState` (`main.tex:771`) -/

/-- Outcome of a left-to-right sweep from `Q_-` on `⊢u` in a generalized 2PerFA: either exiting
to the right in a state `q ∈ Q_+`, or accepting (`acc`) or rejecting (`rej`) at `⊢`
(`main.tex:771`). -/
inductive GenOutcome (QPlus : Type*) where
  /-- Returns right-moving in state `q ∈ Q_+`. -/
  | state (q : QPlus)
  /-- Accepts at the left end-marker `⊢` (`ACC`). -/
  | acc
  /-- Rejects at the left end-marker `⊢` (`REJ`). -/
  | rej
  deriving DecidableEq

/-- Map a function `g : QPlus → QPlus'` over `GenOutcome QPlus`, fixing `acc` and `rej`. -/
def GenOutcome.map {QPlus QPlus' : Type*} (g : QPlus → QPlus') :
    GenOutcome QPlus → GenOutcome QPlus'
  | .state q => .state (g q)
  | .acc => .acc
  | .rej => .rej

@[simp]
theorem GenOutcome.map_state {QPlus QPlus' : Type*} (g : QPlus → QPlus') (q : QPlus) :
    GenOutcome.map g (.state q) = .state (g q) := by
  rfl

@[simp]
theorem GenOutcome.map_acc {QPlus QPlus' : Type*} (g : QPlus → QPlus') :
    GenOutcome.map g .acc = .acc := by
  rfl

@[simp]
theorem GenOutcome.map_rej {QPlus QPlus' : Type*} (g : QPlus → QPlus') :
    GenOutcome.map g .rej = .rej := by
  rfl

@[simp]
theorem GenOutcome.map_id {QPlus : Type*} (o : GenOutcome QPlus) :
    GenOutcome.map id o = o := by
  cases o <;> rfl

theorem GenOutcome.map_comp {A B C : Type*} (g : B → C) (f : A → B) (o : GenOutcome A) :
    GenOutcome.map g (GenOutcome.map f o) = GenOutcome.map (g ∘ f) o := by
  cases o <;> rfl

/-- Extract the underlying `QPlus` state from a `GenOutcome` known not to be `.acc` or `.rej`. -/
def GenOutcome.getState {QPlus : Type*} :
    (o : GenOutcome QPlus) → ¬ (o = .acc ∨ o = .rej) → QPlus
  | .state y, _ => y
  | .acc, h => absurd (Or.inl rfl) h
  | .rej, h => absurd (Or.inr rfl) h

@[simp]
theorem GenOutcome.getState_state {QPlus : Type*} (y : QPlus)
    (h : ¬ (GenOutcome.state y = .acc ∨ GenOutcome.state y = .rej)) :
    GenOutcome.getState (.state y) h = y := by
  rfl

theorem GenOutcome.state_getState {QPlus : Type*} (o : GenOutcome QPlus)
    (h : ¬ (o = .acc ∨ o = .rej)) :
    GenOutcome.state (GenOutcome.getState o h) = o := by
  cases o with
  | state y => rfl
  | acc => exact absurd (Or.inl rfl) h
  | rej => exact absurd (Or.inr rfl) h

/-- A state `(q, f)` of the generalized 1PerFA with `m` non-state outcomes (`ACC` or `REJ`), of
which `e` are `ACC` (`main.tex:771, 804-812`). -/
@[ext]
structure GenSimState (QPlus QMinus : Type*) (m e : ℕ) where
  /-- Right-moving exit state `q ∈ Q_+` from `(q_0, 0)`. -/
  q : QPlus
  /-- Sweep outcome map `f : Q_- → Q_+ ∪ {ACC, REJ}`. -/
  f : QMinus → GenOutcome QPlus
  /-- `q` does not appear as a `.state` value of `f`. -/
  not_mem_range : ∀ r : QMinus, f r ≠ .state q
  /-- `f` is injective on inputs mapping to `.state _`. -/
  f_inj : ∀ r₁ r₂ y, f r₁ = .state y → f r₂ = .state y → r₁ = r₂
  /-- Exactly `m` states of `Q_-` map to `ACC` or `REJ`. -/
  card_undef : Nat.card { r : QMinus // f r = .acc ∨ f r = .rej } = m
  /-- Exactly `e` states of `Q_-` map to `ACC`. -/
  card_acc : Nat.card { r : QMinus // f r = .acc } = e

/-- Explicit bijection decomposing `GenSimState QPlus QMinus m e` into:
* `q ∈ Q_+` (`k` choices),
* `U ⊆ Q_-` of size `m` (`C(ℓ, m)` choices),
* `E ⊆ U` of size `e` (`C(m, e)` choices),
* embedding `(Q_- \ U) ↪ (Q_+ \ {q})` (`C(k - 1, ℓ - m) * (ℓ - m)!` choices). -/
noncomputable def genSimStateEquiv (QPlus QMinus : Type*) [Fintype QMinus]
    [DecidableEq QPlus] [DecidableEq QMinus] (m e : ℕ) :
    GenSimState QPlus QMinus m e ≃
      (q : QPlus) ×
      (U : { s : Finset QMinus // s.card = m }) ×
      (_ : { t : Finset { r : QMinus // r ∈ U.1 } // t.card = e }) ×
      ({ r : QMinus // r ∉ U.1 } ↪ { y : QPlus // y ≠ q }) where
  toFun s :=
    let U : Finset QMinus := Finset.univ.filter (fun r ↦ s.f r = .acc ∨ s.f r = .rej)
    have hU : U.card = m := by
      have hc := s.card_undef
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
      exact hc
    let E : Finset { r : QMinus // r ∈ U } := Finset.univ.filter (fun r ↦ s.f r.val = .acc)
    have hE : E.card = e := by
      have heq : { r : { r : QMinus // r ∈ U } // s.f r.val = .acc } ≃
          { r : QMinus // s.f r = .acc } :=
        { toFun := fun ⟨⟨r, _⟩, hr⟩ ↦ ⟨r, hr⟩
          invFun := fun ⟨r, hr⟩ ↦
            ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inl hr⟩⟩, hr⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hc := s.card_acc
      rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
      exact hc
    let emb : { r : QMinus // r ∉ U } ↪ { y : QPlus // y ≠ s.q } :=
      { toFun := fun ⟨r, hr⟩ ↦
          have hnot : ¬ (s.f r = .acc ∨ s.f r = .rej) := fun h ↦
            hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
          ⟨GenOutcome.getState (s.f r) hnot, fun hEq ↦
            s.not_mem_range r ((GenOutcome.state_getState (s.f r) hnot).symm.trans
              (congrArg GenOutcome.state hEq))⟩
        inj' := by
          rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hEq
          have hnot₁ : ¬ (s.f r₁ = .acc ∨ s.f r₁ = .rej) := fun h ↦
            hr₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, h⟩)
          have hnot₂ : ¬ (s.f r₂ = .acc ∨ s.f r₂ = .rej) := fun h ↦
            hr₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ r₂, h⟩)
          have hval : GenOutcome.getState (s.f r₁) hnot₁ = GenOutcome.getState (s.f r₂) hnot₂ :=
            congrArg Subtype.val hEq
          have hf₁ := (GenOutcome.state_getState (s.f r₁) hnot₁).symm
          have hf₂ := (GenOutcome.state_getState (s.f r₂) hnot₂).symm
          rw [hval] at hf₁
          exact Subtype.ext (s.f_inj r₁ r₂ _ hf₁ hf₂) }
    ⟨s.q, ⟨U, hU⟩, ⟨E, hE⟩, emb⟩
  invFun t :=
    let ⟨q, ⟨U, hU⟩, ⟨E, hE⟩, g⟩ := t
    let f : QMinus → GenOutcome QPlus := fun r ↦
      if h : r ∈ U then
        if ⟨r, h⟩ ∈ E then .acc else .rej
      else
        .state (g ⟨r, h⟩).val
    { q := q
      f := f
      not_mem_range := by
        intro r
        by_cases h : r ∈ U
        · simp only [f, h, ↓reduceDIte]
          split_ifs <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true]
        · simp only [f, h, ↓reduceDIte, ne_eq, GenOutcome.state.injEq]
          exact (g ⟨r, h⟩).property
      f_inj := by
        intro r₁ r₂ y h₁ h₂
        by_cases hr₁ : r₁ ∈ U
        · simp only [f, hr₁, ↓reduceDIte] at h₁
          by_cases hE₁ : ⟨r₁, hr₁⟩ ∈ E <;> simp only [hE₁, ↓reduceIte, reduceCtorEq] at h₁
        · by_cases hr₂ : r₂ ∈ U
          · simp only [f, hr₂, ↓reduceDIte] at h₂
            by_cases hE₂ : ⟨r₂, hr₂⟩ ∈ E <;> simp only [hE₂, ↓reduceIte, reduceCtorEq] at h₂
          · simp only [f, hr₁, hr₂, ↓reduceDIte, GenOutcome.state.injEq] at h₁ h₂
            exact congrArg Subtype.val (g.injective (Subtype.ext (h₁.trans h₂.symm)))
      card_undef := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hfilt : Finset.univ.filter (fun r ↦ f r = .acc ∨ f r = .rej) = U := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          by_cases h : r ∈ U
          · simp only [h, ↓reduceDIte, iff_true]
            split_ifs
            · exact Or.inl rfl
            · exact Or.inr rfl
          · simp only [h, ↓reduceDIte, reduceCtorEq, or_self]
        rw [hfilt, hU]
      card_acc := by
        have heq : { r : QMinus // f r = .acc } ≃ { r : { r : QMinus // r ∈ U } // r ∈ E } :=
          { toFun := fun ⟨r, hr⟩ ↦
              have hrU : r ∈ U := by
                by_contra hnot
                simp only [f, hnot, ↓reduceDIte, reduceCtorEq] at hr
              have hrE : ⟨r, hrU⟩ ∈ E := by
                by_contra hnotE
                simp only [f, hrU, hnotE, ↓reduceDIte, ↓reduceIte, reduceCtorEq] at hr
              ⟨⟨r, hrU⟩, hrE⟩
            invFun := fun ⟨⟨r, hrU⟩, hrE⟩ ↦
              ⟨r, by simp only [f, hrU, hrE, ↓reduceDIte, ↓reduceIte]⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
        rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hE] }
  left_inv s := by
    apply GenSimState.ext
    · rfl
    · funext r
      cases h : s.f r with
      | state y =>
        have hnotU : r ∉ Finset.univ.filter (fun x ↦ s.f x = .acc ∨ s.f x = .rej) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, reduceCtorEq, or_self,
            not_false_eq_true]
        simp only [hnotU, ↓reduceDIte]
        exact (GenOutcome.state_getState (s.f r) _).trans h
      | acc =>
        have hU : r ∈ Finset.univ.filter (fun x ↦ s.f x = .acc ∨ s.f x = .rej) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inl h⟩
        simp only [hU, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, h, ↓reduceIte]
      | rej =>
        have hU : r ∈ Finset.univ.filter (fun x ↦ s.f x = .acc ∨ s.f x = .rej) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inr h⟩
        simp only [hU, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, h, reduceCtorEq,
          ↓reduceIte]
  right_inv := by
    rintro ⟨q, ⟨U, hU⟩, ⟨E, hE⟩, g⟩
    let f : QMinus → GenOutcome QPlus := fun r ↦
      if h : r ∈ U then
        if ⟨r, h⟩ ∈ E then .acc else .rej
      else
        .state (g ⟨r, h⟩).val
    have hfilt : Finset.univ.filter (fun r ↦ f r = .acc ∨ f r = .rej) = U := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      by_cases h : r ∈ U
      · simp only [h, ↓reduceDIte, iff_true]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp only [h, ↓reduceDIte, reduceCtorEq, or_self]
    refine Sigma.ext rfl (heq_of_eq ?_)
    have hrest : ∀ (U' : Finset QMinus) (hU' : U'.card = m) (hEq : U' = U)
        (E' : Finset { r : QMinus // r ∈ U' }) (hE' : E'.card = e)
        (hE_eq : ∀ x : { r : QMinus // r ∈ U' },
          x ∈ E' ↔ (⟨x.val, hEq ▸ x.property⟩ : { r // r ∈ U }) ∈ E)
        (g' : { r : QMinus // r ∉ U' } ↪ { y : QPlus // y ≠ q })
        (hg_eq : ∀ x : { r : QMinus // r ∉ U' }, g' x = g ⟨x.val, hEq ▸ x.property⟩),
        (⟨⟨U', hU'⟩, ⟨E', hE'⟩, g'⟩ :
          (V : { s : Finset QMinus // s.card = m }) ×
          (F : { t : Finset { r : QMinus // r ∈ V.1 } // t.card = e }) ×
          ({ r : QMinus // r ∉ V.1 } ↪ { y : QPlus // y ≠ q })) =
        ⟨⟨U, hU⟩, ⟨E, hE⟩, g⟩ := by
      rintro _ _ rfl E' hE' hE_eq g' hg_eq
      have hEE : E' = E := by
        ext x
        exact hE_eq x
      subst hEE
      have hgg : g' = g := by
        ext x
        exact congrArg Subtype.val (hg_eq x)
      subst hgg
      rfl
    refine hrest _ _ hfilt _ _ ?_ _ ?_
    · intro ⟨r, hr⟩
      have hrU : r ∈ U := hfilt ▸ hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hrU, ↓reduceDIte]
      by_cases hmem : ⟨r, hrU⟩ ∈ E
      · simp only [hmem, ↓reduceIte]
      · simp only [hmem, ↓reduceIte, reduceCtorEq]
    · intro ⟨r, hr⟩
      have hrU : r ∉ U := hfilt ▸ hr
      simp only [Function.Embedding.coeFn_mk]
      have hf : f r = .state (g ⟨r, hrU⟩).val := by simp only [f, hrU, ↓reduceDIte]
      exact Subtype.ext (GenOutcome.state.inj ((GenOutcome.state_getState (f r)
        (fun h ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩))).trans hf))

/-- Exact cardinality of `GenSimState QPlus QMinus m e`:
`k * C(ℓ, m) * C(m, e) * C(k - 1, ℓ - m) * (ℓ - m)!` (`main.tex:811`). -/
theorem card_genSimState (QPlus QMinus : Type*) [Fintype QPlus] [Fintype QMinus] (m e : ℕ) :
    Nat.card (GenSimState QPlus QMinus m e) =
      Fintype.card QPlus * (Fintype.card QMinus).choose m * m.choose e *
        (Fintype.card QPlus - 1).choose (Fintype.card QMinus - m) *
        (Fintype.card QMinus - m).factorial := by
  classical
  let eqv := genSimStateEquiv QPlus QMinus m e
  have : Fintype (GenSimState QPlus QMinus m e) := Fintype.ofEquiv _ eqv.symm
  rw [Nat.card_eq_fintype_card, Fintype.card_congr eqv]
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
  have hEcard : ∀ (U : { s : Finset QMinus // s.card = m }),
      Fintype.card { t : Finset { r : QMinus // r ∈ U.1 } // t.card = e } = m.choose e := by
    intro U
    have heq : Fintype.card { t : Finset { r : QMinus // r ∈ U.1 } // t.card = e } =
        (Finset.powersetCard e (Finset.univ : Finset { r : QMinus // r ∈ U.1 })).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨t, ht⟩ ↦ ⟨t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, ht⟩⟩
          invFun := fun ⟨t, ht⟩ ↦ ⟨t, (Finset.mem_powersetCard.mp ht).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, U.2]
  have hUcard : Fintype.card { s : Finset QMinus // s.card = m } =
      (Fintype.card QMinus).choose m := by
    have heq : Fintype.card { s : Finset QMinus // s.card = m } =
        (Finset.powersetCard m (Finset.univ : Finset QMinus)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨s, hs⟩ ↦ ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩
          invFun := fun ⟨s, hs⟩ ↦ ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hEcard, hUcard]
  ring

/-! ### Generalized 1PerFA construction and proofs (`main.tex:771-814`) -/

namespace GenSweepingPermAutomaton

variable {α QPlus QMinus : Type*}

/-- Initial outcome map `f_0 : Q_- → Q_+ ∪ {ACC, REJ}` at `⊢` (`main.tex:771`). -/
noncomputable def initOutcome (A : GenSweepingPermAutomaton α QPlus QMinus) (r : QMinus) :
    GenOutcome QPlus := by
  classical
  match A.deltaLeft r with
  | some q => exact .state q
  | none => exact if r ∈ A.acceptMinus then .acc else .rej

/-- Initial state of the generalized 1PerFA. -/
noncomputable def genSimStart (A : GenSweepingPermAutomaton α QPlus QMinus) :
    GenSimState QPlus QMinus A.totalUndefLeftCount A.acceptMinusCount where
  q := A.deltaLeftStart
  f := A.initOutcome
  not_mem_range := by
    classical
    intro r h
    simp only [initOutcome] at h
    cases hL : A.deltaLeft r with
    | none =>
      rw [hL] at h
      by_cases hacc : r ∈ A.acceptMinus <;> simp only [hacc, ↓reduceIte, reduceCtorEq] at h
    | some y =>
      rw [hL, GenOutcome.state.injEq] at h
      exact A.deltaLeft_ne_start r (hL.trans (congrArg some h))
  f_inj := by
    classical
    intro r₁ r₂ y h₁ h₂
    simp only [initOutcome] at h₁ h₂
    cases hL₁ : A.deltaLeft r₁ with
    | none =>
      rw [hL₁] at h₁
      by_cases hacc : r₁ ∈ A.acceptMinus <;> simp only [hacc, ↓reduceIte, reduceCtorEq] at h₁
    | some y₁ =>
      cases hL₂ : A.deltaLeft r₂ with
      | none =>
        rw [hL₂] at h₂
        by_cases hacc : r₂ ∈ A.acceptMinus <;> simp only [hacc, ↓reduceIte, reduceCtorEq] at h₂
      | some y₂ =>
        rw [hL₁, GenOutcome.state.injEq] at h₁
        rw [hL₂, GenOutcome.state.injEq] at h₂
        exact A.deltaLeft_inj r₁ r₂ y (hL₁.trans (congrArg some h₁)) (hL₂.trans (congrArg some h₂))
  card_undef := by
    classical
    rw [A.totalUndefLeftCount_eq_natCard]
    refine Nat.card_congr
      { toFun := fun ⟨r, hr⟩ ↦
          ⟨r, by
            simp only [initOutcome] at hr
            cases hL : A.deltaLeft r with
            | none => rfl
            | some y => rw [hL] at hr; rcases hr with h | h <;> cases h⟩
        invFun := fun ⟨r, hr⟩ ↦
          ⟨r, by
            simp only [initOutcome, hr]
            by_cases hacc : r ∈ A.acceptMinus
            · simp only [hacc, ↓reduceIte, true_or]
            · simp only [hacc, ↓reduceIte, or_true]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  card_acc := by
    classical
    rw [A.acceptMinusCount_eq_natCard]
    refine Nat.card_congr
      { toFun := fun ⟨r, hr⟩ ↦
          ⟨r, by
            simp only [initOutcome] at hr
            cases hL : A.deltaLeft r with
            | none =>
              rw [hL] at hr
              by_contra hnot
              simp only [hnot, ↓reduceIte, reduceCtorEq] at hr
            | some y => rw [hL] at hr; cases hr⟩
        invFun := fun ⟨r, hr⟩ ↦
          ⟨r, by
            simp only [initOutcome, A.deltaLeft_none_of_acceptMinus r hr, hr, ↓reduceIte]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Transition function `δ̃_a(q, f) = (δ_a^+(q), δ_a^+ ∘ f ∘ δ_a^-)` on `GenSimState`
(`main.tex:778`). -/
def genSimStep (A : GenSweepingPermAutomaton α QPlus QMinus) {m e : ℕ}
    (s : GenSimState QPlus QMinus m e) (a : α) : GenSimState QPlus QMinus m e where
  q := A.deltaPlus a s.q
  f := fun r ↦ GenOutcome.map (A.deltaPlus a) (s.f (A.deltaMinus a r))
  not_mem_range := by
    intro r h
    cases hf : s.f (A.deltaMinus a r) with
    | acc => rw [hf, GenOutcome.map_acc] at h; cases h
    | rej => rw [hf, GenOutcome.map_rej] at h; cases h
    | state y =>
      rw [hf, GenOutcome.map_state, GenOutcome.state.injEq] at h
      exact s.not_mem_range (A.deltaMinus a r)
        (hf.trans (congrArg GenOutcome.state ((A.deltaPlus a).injective h)))
  f_inj := by
    intro r₁ r₂ y h₁ h₂
    cases hf₁ : s.f (A.deltaMinus a r₁) with
    | acc => rw [hf₁, GenOutcome.map_acc] at h₁; cases h₁
    | rej => rw [hf₁, GenOutcome.map_rej] at h₁; cases h₁
    | state y₁ =>
      cases hf₂ : s.f (A.deltaMinus a r₂) with
      | acc => rw [hf₂, GenOutcome.map_acc] at h₂; cases h₂
      | rej => rw [hf₂, GenOutcome.map_rej] at h₂; cases h₂
      | state y₂ =>
        rw [hf₁, GenOutcome.map_state, GenOutcome.state.injEq] at h₁
        rw [hf₂, GenOutcome.map_state, GenOutcome.state.injEq] at h₂
        have hy : y₁ = y₂ := (A.deltaPlus a).injective (h₁.trans h₂.symm)
        subst hy
        exact (A.deltaMinus a).injective (s.f_inj _ _ y₁ hf₁ hf₂)
  card_undef := by
    have heq :
        { r : QMinus //
            GenOutcome.map (A.deltaPlus a) (s.f (A.deltaMinus a r)) = .acc ∨
            GenOutcome.map (A.deltaPlus a) (s.f (A.deltaMinus a r)) = .rej } ≃
        { r : QMinus // s.f r = .acc ∨ s.f r = .rej } :=
      { toFun := fun ⟨r, hr⟩ ↦
          ⟨A.deltaMinus a r, by
            cases hf : s.f (A.deltaMinus a r) with
            | state y => rw [hf, GenOutcome.map_state] at hr; rcases hr with h | h <;> cases h
            | acc => exact Or.inl rfl
            | rej => exact Or.inr rfl⟩
        invFun := fun ⟨r, hr⟩ ↦
          ⟨(A.deltaMinus a).symm r, by
            rw [Equiv.apply_symm_apply]
            rcases hr with h | h <;> rw [h]
            · exact Or.inl rfl
            · exact Or.inr rfl⟩
        left_inv := fun ⟨r, _⟩ ↦ Subtype.ext ((A.deltaMinus a).symm_apply_apply r)
        right_inv := fun ⟨r, _⟩ ↦ Subtype.ext ((A.deltaMinus a).apply_symm_apply r) }
    rw [Nat.card_congr heq, s.card_undef]
  card_acc := by
    have heq :
        { r : QMinus // GenOutcome.map (A.deltaPlus a) (s.f (A.deltaMinus a r)) = .acc } ≃
        { r : QMinus // s.f r = .acc } :=
      { toFun := fun ⟨r, hr⟩ ↦
          ⟨A.deltaMinus a r, by
            cases hf : s.f (A.deltaMinus a r) with
            | state y => rw [hf, GenOutcome.map_state] at hr; cases hr
            | acc => rfl
            | rej => rw [hf, GenOutcome.map_rej] at hr; cases hr⟩
        invFun := fun ⟨r, hr⟩ ↦
          ⟨(A.deltaMinus a).symm r, by rw [Equiv.apply_symm_apply, hr]; rfl⟩
        left_inv := fun ⟨r, _⟩ ↦ Subtype.ext ((A.deltaMinus a).symm_apply_apply r)
        right_inv := fun ⟨r, _⟩ ↦ Subtype.ext ((A.deltaMinus a).apply_symm_apply r) }
    rw [Nat.card_congr heq, s.card_acc]

/-- Project a generalized outcome `GenOutcome QPlus` to `Option QPlus` (keeping `.state q`). -/
def GenOutcome.toOption {QPlus : Type*} : GenOutcome QPlus → Option QPlus
  | .state q => some q
  | .acc => none
  | .rej => none

/-- Bounce sequence `{q_i}` at `⊣` induced by a `GenSimState`. -/
def genBounceSeq (A : GenSweepingPermAutomaton α QPlus QMinus) {m e : ℕ}
    (s : GenSimState QPlus QMinus m e) : ℕ → Option QPlus
  | 0 => some s.q
  | i + 1 => (A.genBounceSeq s i).bind fun q ↦
      (A.deltaRight q).bind fun r ↦ GenOutcome.toOption (s.f r)

/-- Accepting states of the generalized 1PerFA: either the bounce sequence reaches a state in
`F ∩ Q_+` at `⊣`, or it transitions from some `q_i` via `δ_⊣(q_i) = r` with `f(r) = ACC` at `⊢`. -/
def isAcceptingGenSimState (A : GenSweepingPermAutomaton α QPlus QMinus) {m e : ℕ}
    (s : GenSimState QPlus QMinus m e) : Prop :=
  (∃ i q, A.genBounceSeq s i = some q ∧ q ∈ A.accept) ∨
  (∃ i q r, A.genBounceSeq s i = some q ∧ A.deltaRight q = some r ∧ s.f r = .acc)

/-- The generalized 1PerFA constructed in Section 6 (`main.tex:771-803`). -/
noncomputable def toOneWayDFA (A : GenSweepingPermAutomaton α QPlus QMinus) :
    DFA α (GenSimState QPlus QMinus A.totalUndefLeftCount A.acceptMinusCount) where
  step := A.genSimStep
  start := A.genSimStart
  accept := { s | A.isAcceptingGenSimState s }

/-- The generalized one-way automaton `A.toOneWayDFA` is a 1PerFA (`main.tex:773-802`). -/
theorem toOneWayDFA_isPermDFA (A : GenSweepingPermAutomaton α QPlus QMinus) :
    IsPermDFA A.toOneWayDFA := by
  rw [isPermDFA_iff]
  intro a
  let inv : GenSimState QPlus QMinus A.totalUndefLeftCount A.acceptMinusCount →
      GenSimState QPlus QMinus A.totalUndefLeftCount A.acceptMinusCount := fun s ↦
    { q := (A.deltaPlus a).symm s.q
      f := fun r ↦ GenOutcome.map (A.deltaPlus a).symm (s.f ((A.deltaMinus a).symm r))
      not_mem_range := by
        intro r h
        cases hf : s.f ((A.deltaMinus a).symm r) with
        | acc => rw [hf, GenOutcome.map_acc] at h; cases h
        | rej => rw [hf, GenOutcome.map_rej] at h; cases h
        | state y =>
          rw [hf, GenOutcome.map_state, GenOutcome.state.injEq] at h
          exact s.not_mem_range _ (hf.trans (congrArg GenOutcome.state
            ((A.deltaPlus a).symm.injective h)))
      f_inj := by
        intro r₁ r₂ y h₁ h₂
        cases hf₁ : s.f ((A.deltaMinus a).symm r₁) with
        | acc => rw [hf₁, GenOutcome.map_acc] at h₁; cases h₁
        | rej => rw [hf₁, GenOutcome.map_rej] at h₁; cases h₁
        | state y₁ =>
          cases hf₂ : s.f ((A.deltaMinus a).symm r₂) with
          | acc => rw [hf₂, GenOutcome.map_acc] at h₂; cases h₂
          | rej => rw [hf₂, GenOutcome.map_rej] at h₂; cases h₂
          | state y₂ =>
            rw [hf₁, GenOutcome.map_state, GenOutcome.state.injEq] at h₁
            rw [hf₂, GenOutcome.map_state, GenOutcome.state.injEq] at h₂
            have hy : y₁ = y₂ := (A.deltaPlus a).symm.injective (h₁.trans h₂.symm)
            subst hy
            exact (A.deltaMinus a).symm.injective (s.f_inj _ _ y₁ hf₁ hf₂)
      card_undef := by
        have heq :
            { r : QMinus //
                GenOutcome.map (A.deltaPlus a).symm (s.f ((A.deltaMinus a).symm r)) = .acc ∨
                GenOutcome.map (A.deltaPlus a).symm (s.f ((A.deltaMinus a).symm r)) = .rej } ≃
            { r : QMinus // s.f r = .acc ∨ s.f r = .rej } :=
          { toFun := fun ⟨r, hr⟩ ↦
              ⟨(A.deltaMinus a).symm r, by
                cases hf : s.f ((A.deltaMinus a).symm r) with
                | state y => rw [hf, GenOutcome.map_state] at hr; rcases hr with h | h <;> cases h
                | acc => exact Or.inl rfl
                | rej => exact Or.inr rfl⟩
            invFun := fun ⟨r, hr⟩ ↦
              ⟨A.deltaMinus a r, by
                rw [Equiv.symm_apply_apply]
                rcases hr with h | h <;> rw [h]
                · exact Or.inl rfl
                · exact Or.inr rfl⟩
            left_inv := fun ⟨r, _⟩ ↦ Subtype.ext ((A.deltaMinus a).apply_symm_apply r)
            right_inv := fun ⟨r, _⟩ ↦ Subtype.ext ((A.deltaMinus a).symm_apply_apply r) }
        rw [Nat.card_congr heq, s.card_undef]
      card_acc := by
        have heq :
            { r : QMinus //
                GenOutcome.map (A.deltaPlus a).symm (s.f ((A.deltaMinus a).symm r)) = .acc } ≃
            { r : QMinus // s.f r = .acc } :=
          { toFun := fun ⟨r, hr⟩ ↦
              ⟨(A.deltaMinus a).symm r, by
                cases hf : s.f ((A.deltaMinus a).symm r) with
                | state y => rw [hf, GenOutcome.map_state] at hr; cases hr
                | acc => rfl
                | rej => rw [hf, GenOutcome.map_rej] at hr; cases hr⟩
            invFun := fun ⟨r, hr⟩ ↦
              ⟨A.deltaMinus a r, by rw [Equiv.symm_apply_apply, hr]; rfl⟩
            left_inv := fun ⟨r, _⟩ ↦ Subtype.ext ((A.deltaMinus a).apply_symm_apply r)
            right_inv := fun ⟨r, _⟩ ↦ Subtype.ext ((A.deltaMinus a).symm_apply_apply r) }
        rw [Nat.card_congr heq, s.card_acc] }
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro s
    apply GenSimState.ext
    · exact (A.deltaPlus a).symm_apply_apply s.q
    · funext r
      simp only [toOneWayDFA, genSimStep, inv, Equiv.apply_symm_apply, GenOutcome.map_comp]
      cases s.f r <;> simp only [GenOutcome.map_state, GenOutcome.map_acc, GenOutcome.map_rej,
        Function.comp_apply, Equiv.symm_apply_apply]
  · intro s
    apply GenSimState.ext
    · exact (A.deltaPlus a).apply_symm_apply s.q
    · funext r
      simp only [toOneWayDFA, genSimStep, inv, Equiv.symm_apply_apply, GenOutcome.map_comp]
      cases s.f r <;> simp only [GenOutcome.map_state, GenOutcome.map_acc, GenOutcome.map_rej,
        Function.comp_apply, Equiv.apply_symm_apply]

/-- Closed-form evaluation of `A.toOneWayDFA` on `w`. -/
private theorem toOneWayDFA_eval_eq (A : GenSweepingPermAutomaton α QPlus QMinus) (w : List α) :
    (A.toOneWayDFA.eval w).q = w.foldl (fun x a ↦ A.deltaPlus a x) A.deltaLeftStart ∧
    ∀ r : QMinus, (A.toOneWayDFA.eval w).f r =
      GenOutcome.map (fun q ↦ w.foldl (fun x a ↦ A.deltaPlus a x) q)
        (A.initOutcome (w.foldr (fun a x ↦ A.deltaMinus a x) r)) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun r ↦ ?_⟩
    simp only [DFA.eval_nil, toOneWayDFA, genSimStart, List.foldr_nil, List.foldl_nil]
    exact (GenOutcome.map_id _).symm
  | append_singleton w a ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [DFA.eval_append_singleton]
    have hstep : A.toOneWayDFA.step (A.toOneWayDFA.eval w) a =
        A.genSimStep (A.toOneWayDFA.eval w) a := rfl
    rw [hstep]
    refine ⟨?_, fun r ↦ ?_⟩
    · simp only [genSimStep, ih1, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · simp only [genSimStep, ih2 (A.deltaMinus a r), GenOutcome.map_comp,
        List.foldr_append, List.foldr_cons, List.foldr_nil, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rfl

/-- Relating `A.genBounceSeq (A.toOneWayDFA.eval w)` to `A.toSweepingPermAutomaton.bounceSeq`. -/
private theorem genBounceSeq_eq_base (A : GenSweepingPermAutomaton α QPlus QMinus) (w : List α) :
    ∀ i : ℕ, A.genBounceSeq (A.toOneWayDFA.eval w) i =
      A.toSweepingPermAutomaton.bounceSeq (A.toSweepingPermAutomaton.toOneWayDFA.eval w) i := by
  have hev := A.toOneWayDFA_eval_eq w
  have hbase_ev := A.toSweepingPermAutomaton.toOneWayDFA_eval_eq_rawEval w
  have hbase_raw := A.toSweepingPermAutomaton.rawEval_eq w
  have hbase_q : (A.toSweepingPermAutomaton.toOneWayDFA.eval w).q =
      (A.toSweepingPermAutomaton.rawEval w).1 := congrArg Prod.fst hbase_ev
  have hbase_f : (A.toSweepingPermAutomaton.toOneWayDFA.eval w).f =
      (A.toSweepingPermAutomaton.rawEval w).2 := congrArg Prod.snd hbase_ev
  have hq : (A.toOneWayDFA.eval w).q = (A.toSweepingPermAutomaton.toOneWayDFA.eval w).q := by
    rw [hev.1, hbase_q, hbase_raw.1]
  have hf : ∀ r, GenOutcome.toOption ((A.toOneWayDFA.eval w).f r) =
      (A.toSweepingPermAutomaton.toOneWayDFA.eval w).f r := by
    classical
    intro r
    rw [hev.2 r, hbase_f, hbase_raw.2 r]
    simp only [initOutcome]
    cases hL : A.deltaLeft (w.foldr (fun a x ↦ A.deltaMinus a x) r) with
    | none =>
      split_ifs <;> rfl
    | some q => rfl
  intro i
  induction i with
  | zero =>
    simp only [genBounceSeq, SweepingPermAutomaton.bounceSeq_zero, hq]
  | succ i ih =>
    simp only [genBounceSeq, SweepingPermAutomaton.bounceSeq_succ,
      SweepingPermAutomaton.bounceStep_eq, ih]
    cases A.toSweepingPermAutomaton.bounceSeq (A.toSweepingPermAutomaton.toOneWayDFA.eval w) i with
    | none => rfl
    | some q =>
      simp only [Option.bind_some]
      cases A.deltaRight q with
      | none => rfl
      | some r => simp only [Option.bind_some, hf r]

/-- The generalized 1PerFA `A.toOneWayDFA` recognizes `L(A)` (`main.tex:771`). -/
theorem toOneWayDFA_accepts (A : GenSweepingPermAutomaton α QPlus QMinus) :
    A.toOneWayDFA.accepts = A.accepts := by
  classical
  let B := A.toSweepingPermAutomaton
  have hev_acc : ∀ (w : List α) (r : QMinus),
      (A.toOneWayDFA.eval w).f r = .acc ↔
        w.foldr (fun a x ↦ A.deltaMinus a x) r ∈ A.acceptMinus := by
    intro w r
    rw [(A.toOneWayDFA_eval_eq w).2 r]
    simp only [initOutcome]
    cases hL : A.deltaLeft (w.foldr (fun a x ↦ A.deltaMinus a x) r) with
    | some q =>
      simp only [GenOutcome.map_state, reduceCtorEq, false_iff]
      intro hmem
      have hnone := A.deltaLeft_none_of_acceptMinus _ hmem
      rw [hL] at hnone
      cases hnone
    | none =>
      by_cases hmem : w.foldr (fun a x ↦ A.deltaMinus a x) r ∈ A.acceptMinus
      · simp only [hmem, ↓reduceIte, GenOutcome.map_acc]
      · simp only [hmem, ↓reduceIte, GenOutcome.map_rej, reduceCtorEq]
  ext w
  rw [DFA.mem_accepts, mem_accepts_iff]
  change A.isAcceptingGenSimState (A.toOneWayDFA.eval w) ↔
    ∃ n c, B.runSteps w n = some c ∧ A.IsAccepting w c
  constructor
  · rintro (⟨i, q, hbi, hqAcc⟩ | ⟨i, q, r, hbi, hR, hfAcc⟩)
    · rw [A.genBounceSeq_eq_base w i] at hbi
      have hrun := (B.runSteps_bounce_eq w i).1 q hbi
      exact ⟨w.length + 1 + i * (2 * w.length + 2), _, hrun,
        Or.inl ((B.isAccepting_iff w _).mpr ⟨q, hqAcc, rfl⟩)⟩
    · rw [A.genBounceSeq_eq_base w i] at hbi
      have hrun := (B.runSteps_bounce_eq w i).1 q hbi
      have hrAcc : w.foldr (fun a x ↦ A.deltaMinus a x) r ∈ A.acceptMinus :=
        (hev_acc w r).mp hfAcc
      have hleft := B.runFrom_leftSweep w w.length le_rfl r
      rw [List.take_length] at hleft
      have hsteps : B.runSteps w ((w.length + 1 + i * (2 * w.length + 2)) + (1 + w.length)) =
          some ⟨Sum.inr (w.foldr (fun a x ↦ A.deltaMinus a x) r), ⟨0, Nat.zero_lt_succ _⟩⟩ := by
        rw [B.runSteps_add, hrun, Option.bind_some, B.runFrom_add]
        have h1 : B.runFrom w ⟨Sum.inl q, ⟨w.length + 1, by omega⟩⟩ 1 =
            some ⟨Sum.inr r, ⟨w.length, by omega⟩⟩ := by
          have hR' : B.deltaRight q = some r := hR
          simp only [SweepingPermAutomaton.runFrom_succ, SweepingPermAutomaton.runFrom_zero,
            Option.bind_some, SweepingPermAutomaton.nextConfig_inl_right, hR', Option.map_some]
        rw [h1, Option.bind_some]
        exact hleft
      exact ⟨_, _, hsteps, Or.inr ⟨_, hrAcc, rfl⟩⟩
  · rintro ⟨n, c, hrun, hcAcc⟩
    rcases (A.isAccepting_iff w c).mp hcAcc with hbaseAcc | ⟨r', hr'Acc, rfl⟩
    · have hwB : w ∈ B.accepts := (B.mem_accepts_iff w).mpr ⟨n, c, hrun, hbaseAcc⟩
      rw [← B.toOneWayDFA_accepts, DFA.mem_accepts, B.mem_toOneWayDFA_accept] at hwB
      obtain ⟨i, q, hqAcc, hbi⟩ := hwB
      exact Or.inl ⟨i, q, (A.genBounceSeq_eq_base w i).trans hbi, hqAcc⟩
    · by_cases hlt : n < w.length + 1
      · cases n with
        | zero =>
          rw [B.runSteps_zero, Option.some.injEq] at hrun
          have hst := congrArg SweepingPermAutomaton.Config.state hrun
          rw [B.initConfig_state] at hst
          cases hst
        | succ k =>
          rw [B.runSteps_rightSweep w k (by omega), Option.some.injEq] at hrun
          have hst := congrArg SweepingPermAutomaton.Config.state hrun
          cases hst
      · set d := n - (w.length + 1)
        set i := d / (2 * w.length + 2)
        set t := d % (2 * w.length + 2)
        have hn : n = (w.length + 1 + i * (2 * w.length + 2)) + t := by
          have hdiv : (2 * w.length + 2) * i + t = d := Nat.div_add_mod d (2 * w.length + 2)
          have hmul : (2 * w.length + 2) * i = i * (2 * w.length + 2) := Nat.mul_comm _ _
          omega
        have ht_lt : t < 2 * w.length + 2 := Nat.mod_lt d (by omega)
        cases hbi : B.bounceSeq (B.toOneWayDFA.eval w) i with
        | none =>
          rw [hn, B.runSteps_add, (B.runSteps_bounce_eq w i).2 hbi, Option.bind_none] at hrun
          cases hrun
        | some qi =>
          rw [hn, B.runSteps_add, (B.runSteps_bounce_eq w i).1 qi hbi, Option.bind_some] at hrun
          cases ht_eq : t with
          | zero =>
            rw [ht_eq, B.runFrom_zero, Option.some.injEq] at hrun
            have hst := congrArg SweepingPermAutomaton.Config.state hrun
            cases hst
          | succ t' =>
            rw [ht_eq] at hrun
            have hstep1 : B.runFrom w ⟨Sum.inl qi, ⟨w.length + 1, by omega⟩⟩ (1 + t') =
                some ⟨Sum.inr r', ⟨0, Nat.zero_lt_succ _⟩⟩ := by
              simpa only [Nat.add_comm 1 t'] using hrun
            rw [B.runFrom_add] at hstep1
            have h1 : B.runFrom w ⟨Sum.inl qi, ⟨w.length + 1, by omega⟩⟩ 1 =
                (B.deltaRight qi).map (fun r ↦ ⟨Sum.inr r, ⟨w.length, by omega⟩⟩) := by
              simp only [SweepingPermAutomaton.runFrom_succ, SweepingPermAutomaton.runFrom_zero,
                Option.bind_some, SweepingPermAutomaton.nextConfig_inl_right]
            rw [h1] at hstep1
            cases hR : B.deltaRight qi with
            | none => rw [hR, Option.map_none, Option.bind_none] at hstep1; cases hstep1
            | some r =>
              rw [hR, Option.map_some, Option.bind_some] at hstep1
              have ht'_eq : t' = w.length := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt' | hgt'
                · have hpart : ∀ j (hj : j ≤ w.length) (p : QMinus),
                      ∃ p', B.runFrom w ⟨Sum.inr p, ⟨w.length, by omega⟩⟩ j =
                        some ⟨Sum.inr p', ⟨w.length - j, by omega⟩⟩ := by
                    intro j
                    induction j with
                    | zero =>
                      intro _ p
                      exact ⟨p, by simp only [SweepingPermAutomaton.runFrom_zero, Nat.sub_zero]⟩
                    | succ j ih =>
                      intro hj p
                      obtain ⟨p', hp'⟩ := ih (by omega) p
                      refine ⟨B.deltaMinus (w[w.length - j - 1]'(by omega)) p', ?_⟩
                      rw [B.runFrom_succ, hp', Option.bind_some]
                      rw [B.nextConfig_inr_mid w p' ⟨w.length - j, by omega⟩
                        (show w.length - j ≠ 0 by omega) (show w.length - j ≤ w.length by omega)]
                      exact congrArg some (SweepingPermAutomaton.Config.ext rfl
                        (Fin.ext (by dsimp only; omega)))
                  obtain ⟨p', hp'⟩ := hpart t' (le_of_lt hlt') r
                  rw [hp', Option.some.injEq] at hstep1
                  have hpos := congrArg (fun x ↦ x.pos.val) hstep1
                  simp only at hpos
                  omega
                · obtain ⟨k, rfl⟩ : ∃ k, t' = (w.length + 1) + k :=
                    ⟨t' - (w.length + 1), by omega⟩
                  rw [B.runFrom_add, B.runFrom_succ] at hstep1
                  have hleft := B.runFrom_leftSweep w w.length le_rfl r
                  rw [List.take_length] at hleft
                  rw [hleft, Option.bind_some, B.nextConfig_inr_zero] at hstep1
                  cases hL : B.deltaLeft (w.foldr (fun a x ↦ B.deltaMinus a x) r) with
                  | none => rw [hL, Option.map_none, Option.bind_none] at hstep1; cases hstep1
                  | some q' =>
                    rw [hL, Option.map_some, Option.bind_some, B.runFrom_rightSweep w q' k
                      (by omega), Option.some.injEq] at hstep1
                    have hst := congrArg SweepingPermAutomaton.Config.state hstep1
                    cases hst
              subst ht'_eq
              have hleft := B.runFrom_leftSweep w w.length le_rfl r
              rw [List.take_length] at hleft
              rw [hleft, Option.some.injEq] at hstep1
              have hrEq : w.foldr (fun a x ↦ A.deltaMinus a x) r = r' :=
                Sum.inr.inj (congrArg SweepingPermAutomaton.Config.state hstep1)
              have hfAcc : (A.toOneWayDFA.eval w).f r = .acc := (hev_acc w r).mpr (hrEq ▸ hr'Acc)
              exact Or.inr ⟨i, qi, r, (A.genBounceSeq_eq_base w i).trans hbi, hR, hfAcc⟩

end GenSweepingPermAutomaton

/-! ### Repaired Theorem 5 and counterexample to literal `main.tex:809` -/

/-- Repaired Theorem 5 (`general_definition_upper_bound_theorem`, `main.tex:806-814`):
for every generalized 2PerFA `A` with `|Q_+| = k`, `|Q_-| = ℓ`, `|F ∩ Q_-| = e`, and
`m = |{r ∈ Q_- | δ_⊢(r) = none}|` (all left-moving states with no `⊢`-transition, both accepting
and rejecting), there exists a 1PerFA recognizing `L(A)` with at most (in fact exactly)
`k * C(ℓ, m) * C(m, e) * C(k - 1, ℓ - m) * (ℓ - m)!` states. -/
theorem general_definition_upper_bound_theorem {α QPlus QMinus : Type*}
    [Fintype QPlus] [Fintype QMinus]
    (A : GenSweepingPermAutomaton α QPlus QMinus) {k l m e : ℕ}
    (hk : Fintype.card QPlus = k) (hl : Fintype.card QMinus = l)
    (hm : A.totalUndefLeftCount = m) (he : A.acceptMinusCount = e) :
    ∃ M : DFA α (Fin (k * l.choose m * m.choose e * (k - 1).choose (l - m) * (l - m).factorial)),
      IsPermDFA M ∧ M.accepts = A.accepts := by
  classical
  let eqv := genSimStateEquiv QPlus QMinus A.totalUndefLeftCount A.acceptMinusCount
  have : Fintype (GenSimState QPlus QMinus A.totalUndefLeftCount A.acceptMinusCount) :=
    Fintype.ofEquiv _ eqv.symm
  have hcard : Fintype.card (GenSimState QPlus QMinus A.totalUndefLeftCount A.acceptMinusCount) =
      k * l.choose m * m.choose e * (k - 1).choose (l - m) * (l - m).factorial := by
    rw [← Nat.card_eq_fintype_card, card_genSimState, hk, hl, hm, he]
  obtain ⟨M, hperm, hacc⟩ := exists_permDFA_fin_of_le A.toOneWayDFA_isPermDFA (le_of_eq hcard)
  exact ⟨M, hperm, hacc.trans A.toOneWayDFA_accepts⟩

/-- Concrete non-degenerate generalized 2PerFA witness (`k = 3`, `ℓ = 2`, `e = 1`, `m_rej = 0`,
`m_total = 1`) accepting at both end-markers and having nontrivial permutations. -/
def genWitnessAutomaton : GenSweepingPermAutomaton (Fin 2) (Fin 3) (Fin 2) where
  start := 0
  deltaPlus := fun a ↦
    if a = 0 then
      { toFun := fun i ↦ ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
        invFun := fun i ↦ ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun i ↦ by fin_cases i <;> decide }
    else
      Equiv.swap 0 1
  deltaMinus := fun a ↦ if a = 0 then Equiv.swap 0 1 else 1
  deltaLeftStart := 0
  deltaLeft := fun r ↦ if r = 0 then some 1 else none
  deltaRight := fun q ↦
    if q = 0 then some 0
    else if q = 1 then some 1
    else none
  accept := {2}
  acceptMinus := {1}
  deltaLeft_ne_start := by decide
  deltaLeft_inj := by decide
  deltaRight_inj := by decide
  deltaRight_none_of_accept := by
    intro q hq
    have hq2 : q = 2 := hq
    subst hq2
    rfl
  deltaLeft_none_of_acceptMinus := by
    intro r hr
    have hr1 : r = 1 := hr
    subst hr1
    rfl

/-- Disproof of the literal statement of Theorem 5 (`main.tex:806-814`) under the literal wording
at `main.tex:809` where `Q_-^×` denotes only *rejecting* states in `Q_-` without a `⊢`-transition:
on `genWitnessAutomaton` (`k = 3`, `ℓ = 2`, `e = 1`, `m_rej = 0`), the literal formula evaluates
to `0`, whereas every 1PerFA (indeed every `DFA`) has at least `1` state. -/
theorem general_definition_upper_bound_literal_false.{u} :
    ∃ (A : GenSweepingPermAutomaton (Fin 2) (Fin 3) (Fin 2)),
      A.acceptMinusCount = 1 ∧
      A.rejectUndefLeftCount = 0 ∧
      ¬ ∃ (S : Type u) (_ : Fintype S) (M : DFA (Fin 2) S),
        IsPermDFA M ∧ M.accepts = A.accepts ∧
        Fintype.card S ≤
          Fintype.card (Fin 3) * (Fintype.card (Fin 2)).choose A.rejectUndefLeftCount *
            A.rejectUndefLeftCount.choose A.acceptMinusCount *
            (Fintype.card (Fin 3) - 1).choose (Fintype.card (Fin 2) - A.rejectUndefLeftCount) *
            (Fintype.card (Fin 2) - A.rejectUndefLeftCount).factorial := by
  classical
  have he : genWitnessAutomaton.acceptMinusCount = 1 := by
    rw [GenSweepingPermAutomaton.acceptMinusCount_eq_natCard, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have hfilt :
        Finset.univ.filter (fun r : Fin 2 ↦ r ∈ genWitnessAutomaton.acceptMinus) = {1} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        genWitnessAutomaton, Set.mem_singleton_iff]
    rw [hfilt, Finset.card_singleton]
  have hm : genWitnessAutomaton.rejectUndefLeftCount = 0 := by
    rw [GenSweepingPermAutomaton.rejectUndefLeftCount_eq_natCard, Nat.card_eq_fintype_card,
      Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨r, hnone, hnotAcc⟩ ↦ ?_⟩
    fin_cases r
    · exact absurd hnone (by decide)
    · exact hnotAcc rfl
  refine ⟨genWitnessAutomaton, he, hm, ?_⟩
  rintro ⟨S, _, M, _, _, hle⟩
  rw [he, hm] at hle
  have hzero :
      Fintype.card (Fin 3) * (Fintype.card (Fin 2)).choose 0 *
        (0 : ℕ).choose 1 * (Fintype.card (Fin 3) - 1).choose (Fintype.card (Fin 2) - 0) *
        (Fintype.card (Fin 2) - 0).factorial = 0 := by
    decide
  rw [hzero] at hle
  have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨M.start⟩
  omega

/-! ### Non-vacuity witnesses on intended-domain automata -/

/-- Non-vacuity witness for `SweepingPermAutomaton`: the `(3, 2, 1)` sweeping permutation
automaton `A = genWitnessAutomaton.toSweepingPermAutomaton` accepts `[0, 0]` and rejects `[1]`,
demonstrating non-degenerate joint satisfiability of the 2PerFA axioms. -/
theorem sweepingPermAutomaton_nonvacuous :
    ∃ (A : SweepingPermAutomaton (Fin 2) (Fin 3) (Fin 2)),
      A.undefLeftCount = 1 ∧
      ([0, 0] : List (Fin 2)) ∈ A.accepts ∧
      ([1] : List (Fin 2)) ∉ A.accepts := by
  classical
  let A := genWitnessAutomaton.toSweepingPermAutomaton
  have hm : A.undefLeftCount = 1 := by
    rw [SweepingPermAutomaton.undefLeftCount_eq_card, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun r : Fin 2 ↦ A.deltaLeft r = none) = {1} := by
      ext r
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, A, genWitnessAutomaton]
      fin_cases r <;> decide
    rw [hfilt, Finset.card_singleton]
  have hacc : ([0, 0] : List (Fin 2)) ∈ A.accepts := by
    rw [← A.toOneWayDFA_accepts, DFA.mem_accepts, A.mem_toOneWayDFA_accept]
    refine ⟨0, 2, rfl, ?_⟩
    rw [A.bounceSeq_zero]
    have hq : (A.toOneWayDFA.eval [0, 0]).q = (A.rawEval [0, 0]).1 :=
      congrArg Prod.fst (A.toOneWayDFA_eval_eq_rawEval [0, 0])
    rw [hq, (A.rawEval_eq [0, 0]).1]
    rfl
  have hrej : ([1] : List (Fin 2)) ∉ A.accepts := by
    rw [← A.toOneWayDFA_accepts, DFA.mem_accepts, A.mem_toOneWayDFA_accept]
    rintro ⟨i, q, hqAcc, hbi⟩
    have hq2 : q = 2 := hqAcc
    subst hq2
    have hq0 : (A.toOneWayDFA.eval [1]).q = 1 := by
      have hq : (A.toOneWayDFA.eval [1]).q = (A.rawEval [1]).1 :=
        congrArg Prod.fst (A.toOneWayDFA_eval_eq_rawEval [1])
      rw [hq, (A.rawEval_eq [1]).1]
      rfl
    have hf1 : (A.toOneWayDFA.eval [1]).f 1 = none := by
      have hf : (A.toOneWayDFA.eval [1]).f 1 = (A.rawEval [1]).2 1 :=
        congrFun (congrArg Prod.snd (A.toOneWayDFA_eval_eq_rawEval [1])) 1
      rw [hf, (A.rawEval_eq [1]).2 1]
      rfl
    cases i with
    | zero =>
      rw [A.bounceSeq_zero, hq0, Option.some.injEq] at hbi
      exact absurd hbi (by decide)
    | succ j =>
      have h1 : A.bounceSeq (A.toOneWayDFA.eval [1]) 1 = none := by
        rw [A.bounceSeq_succ, A.bounceSeq_zero, Option.bind_some, A.bounceStep_eq, hq0]
        change Option.bind (some 1) (A.toOneWayDFA.eval [1]).f = none
        rw [Option.bind_some, hf1]
      have hnone : ∀ k, A.bounceSeq (A.toOneWayDFA.eval [1]) (1 + k) = none := by
        intro k
        induction k with
        | zero => exact h1
        | succ k ih => rw [← Nat.add_assoc, A.bounceSeq_succ, ih, Option.bind_none]
      have hj := hnone j
      rw [Nat.add_comm] at hj
      rw [hj] at hbi
      cases hbi
  exact ⟨A, hm, hacc, hrej⟩

/-- Non-vacuity witness for `GenSweepingPermAutomaton`: a `(3, 2, 2, 1)` generalized 2PerFA
that accepts `[0, 0]` at `⊣`, accepts `[1]` at `⊢`, and rejects `[]` at `⊢`. -/
theorem genSweepingPermAutomaton_nonvacuous :
    ∃ (A : GenSweepingPermAutomaton (Fin 2) (Fin 3) (Fin 2)),
      A.totalUndefLeftCount = 2 ∧
      A.acceptMinusCount = 1 ∧
      ([0, 0] : List (Fin 2)) ∈ A.accepts ∧
      ([1] : List (Fin 2)) ∈ A.accepts ∧
      ([] : List (Fin 2)) ∉ A.accepts := by
  classical
  let A : GenSweepingPermAutomaton (Fin 2) (Fin 3) (Fin 2) :=
    { start := 0
      deltaPlus := genWitnessAutomaton.deltaPlus
      deltaMinus := genWitnessAutomaton.deltaMinus
      deltaLeftStart := 0
      deltaLeft := fun _ ↦ none
      deltaRight := genWitnessAutomaton.deltaRight
      accept := {2}
      acceptMinus := {1}
      deltaLeft_ne_start := fun _ h ↦ nomatch h
      deltaLeft_inj := fun _ _ _ h _ ↦ nomatch h
      deltaRight_inj := genWitnessAutomaton.deltaRight_inj
      deltaRight_none_of_accept := fun q hq ↦ genWitnessAutomaton.deltaRight_none_of_accept q hq
      deltaLeft_none_of_acceptMinus := fun _ _ ↦ rfl }
  have hR1 : A.deltaRight 1 = some 1 := by
    simp only [A, genWitnessAutomaton]
    decide
  have hR0 : A.deltaRight 0 = some 0 := by
    simp only [A, genWitnessAutomaton]
    decide
  have hm : A.totalUndefLeftCount = 2 := by
    rw [GenSweepingPermAutomaton.totalUndefLeftCount_eq_natCard, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun r : Fin 2 ↦ A.deltaLeft r = none) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; rfl
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have he : A.acceptMinusCount = 1 := by
    rw [GenSweepingPermAutomaton.acceptMinusCount_eq_natCard, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun r : Fin 2 ↦ r ∈ A.acceptMinus) = {1} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, A,
        Set.mem_singleton_iff]
    rw [hfilt, Finset.card_singleton]
  have hacc1 : ([0, 0] : List (Fin 2)) ∈ A.accepts := by
    rw [← A.toOneWayDFA_accepts, DFA.mem_accepts]
    refine Or.inl ⟨0, 2, ?_, rfl⟩
    change some (A.toOneWayDFA.eval [0, 0]).q = some 2
    rw [(A.toOneWayDFA_eval_eq [0, 0]).1]
    rfl
  have hacc2 : ([1] : List (Fin 2)) ∈ A.accepts := by
    rw [← A.toOneWayDFA_accepts, DFA.mem_accepts]
    refine Or.inr ⟨0, 1, 1, ?_, hR1, ?_⟩
    · change some (A.toOneWayDFA.eval [1]).q = some 1
      rw [(A.toOneWayDFA_eval_eq [1]).1]
      rfl
    · rw [(A.toOneWayDFA_eval_eq [1]).2 1]
      change GenOutcome.map _ (A.initOutcome 1) = .acc
      simp only [GenSweepingPermAutomaton.initOutcome, A, Set.mem_singleton_iff, ↓reduceIte,
        GenOutcome.map_acc]
  have hrej : ([] : List (Fin 2)) ∉ A.accepts := by
    rw [← A.toOneWayDFA_accepts, DFA.mem_accepts]
    have hq0 : (A.toOneWayDFA.eval []).q = 0 := (A.toOneWayDFA_eval_eq []).1
    have hf0 : (A.toOneWayDFA.eval []).f 0 = .rej := by
      rw [(A.toOneWayDFA_eval_eq []).2 0]
      simp only [List.foldr_nil, List.foldl_nil, GenSweepingPermAutomaton.initOutcome, A]
      have hne : (0 : Fin 2) ∉ ({1} : Set (Fin 2)) := by decide
      simp only [hne, ↓reduceIte, GenOutcome.map_rej]
    have hseq1 : A.genBounceSeq (A.toOneWayDFA.eval []) 1 = none := by
      change Option.bind (some (A.toOneWayDFA.eval []).q) _ = none
      rw [hq0, Option.bind_some, hR0, Option.bind_some, hf0]
      rfl
    have hnone : ∀ k, A.genBounceSeq (A.toOneWayDFA.eval []) (1 + k) = none := by
      intro k
      induction k with
      | zero => exact hseq1
      | succ k ih =>
        rw [← Nat.add_assoc]
        change Option.bind (A.genBounceSeq (A.toOneWayDFA.eval []) (1 + k)) _ = none
        rw [ih, Option.bind_none]
    rintro (⟨i, q, hbi, hqAcc⟩ | ⟨i, q, r, hbi, hR, hfAcc⟩)
    · cases i with
      | zero =>
        change some (A.toOneWayDFA.eval []).q = some q at hbi
        rw [hq0, Option.some.injEq] at hbi
        have hq2 : q = 2 := hqAcc
        rw [hq2] at hbi
        exact absurd hbi (by decide)
      | succ j =>
        have hj := hnone j
        rw [Nat.add_comm] at hj
        rw [hj] at hbi
        cases hbi
    · cases i with
      | zero =>
        change some (A.toOneWayDFA.eval []).q = some q at hbi
        rw [hq0, Option.some.injEq] at hbi
        subst hbi
        rw [hR0] at hR
        have hr0 : r = 0 := (Option.some.inj hR).symm
        rw [hr0, hf0] at hfAcc
        cases hfAcc
      | succ j =>
        have hj := hnone j
        rw [Nat.add_comm] at hj
        rw [hj] at hbi
        cases hbi
  exact ⟨A, hm, he, hacc1, hacc2, hrej⟩

end Papers.arxiv_2309_08723
