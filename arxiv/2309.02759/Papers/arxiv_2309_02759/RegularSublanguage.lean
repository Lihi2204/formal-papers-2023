module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "State-deterministic Finite
   Automata with Translucent Letters and Finite Automata with Nondeterministically Translucent
   Letters", arXiv:2309.02759, https://arxiv.org/abs/2309.02759, DOI:
   https://doi.org/10.4204/EPTCS.386.14. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02759.Defs
import Mathlib.Basic.Finite.Sum
import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Perm.Basic

/-!
# Regular Sublanguages, Semi-Linearity, and Union Closure for NFAwntl

This module formalizes the regular-sublanguage, semi-linearity, and union-closure results from
Section 4 of Benedek Nagy, *"State-deterministic Finite Automata with Translucent Letters and
Finite Automata with Nondeterministically Translucent Letters"* (`arXiv:2309.02759`, `main.tex`).

## Main results

* `Papers.arxiv_2309_02759.exists_regular_sublanguage_letterEquiv`: Lemma (`main.tex:503-505`),
  every language accepted by an NFAwntl has a letter-equivalent regular sublanguage.
* `Papers.arxiv_2309_02759.exists_nfawtl_sublanguage_letterEquiv` and
  `Papers.arxiv_2309_02759.exists_dfawtl_sublanguage_letterEquiv`: Lemma (`main.tex:487-489`),
  every language accepted by an NFAwntl (resp. DFAwntl) has a letter-equivalent sublanguage
  accepted by an NFAwtl (resp. DFAwtl).
* `Papers.arxiv_2309_02759.isSemilinear_of_isNFAwntlLanguage`: Corollary (`main.tex:508-510`),
  all languages accepted by NFAwntl are semi-linear.
* `Papers.arxiv_2309_02759.isNFAwntlLanguage_add`: Proposition (`main.tex:570-589`), the class
  of languages accepted by NFAwntl is closed under union.
-/

public section

namespace Papers.arxiv_2309_02759

/-! ### Regular letter-equivalent sublanguage of an NFAwntl -/

section RegularSublanguage

variable {Q α : Type*}

/-- Given an NFAwntl `A`, construct an ordinary `NFA` over `Q ⊕ Q` that simulates runs of `A`
reading letters directly in the order consumed (in `Sum.inl`), and then optionally reads any
residual translucent tail at an accepting state (in `Sum.inr`). -/
private def regularSublanguageNFA (A : FAwntl Q α) : NFA α (Q ⊕ Q) where
  start := Sum.inl '' A.initial
  accept := Sum.inl '' A.accept ∪ Sum.inr '' A.accept
  step s a :=
    match s with
    | Sum.inl q =>
      { s' | (∃ q' ∈ A.delta q a, s' = Sum.inl q') ∨
             (q ∈ A.accept ∧ a ∈ A.tau q ∧ s' = Sum.inr q) }
    | Sum.inr q =>
      { s' | q ∈ A.accept ∧ a ∈ A.tau q ∧ s' = Sum.inr q }

private lemma regularSublanguageNFA_inr_accepts_iff (A : FAwntl Q α) (q : Q) (w : List α) :
    w ∈ (regularSublanguageNFA A).acceptsFrom {Sum.inr q} ↔
      q ∈ A.accept ∧ ∀ a ∈ w, a ∈ A.tau q := by
  induction w with
  | nil =>
    simp [regularSublanguageNFA]
  | cons a v ih =>
    rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton]
    constructor
    · intro h
      rw [NFA.mem_acceptsFrom] at h
      rcases h with ⟨s, hs, hs'⟩
      rw [NFA.mem_evalFrom_iff_exists] at hs'
      rcases hs' with ⟨t, ht, hst⟩
      rcases ht with ⟨hq, ha, rfl⟩
      have hv : v ∈ (regularSublanguageNFA A).acceptsFrom {Sum.inr q} := ⟨s, hs, hst⟩
      have ⟨_, hvt⟩ := ih.mp hv
      exact ⟨hq, fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hvt x hx'⟩
    · rintro ⟨hq, hw⟩
      have ha : a ∈ A.tau q := hw a List.mem_cons_self
      have hv : v ∈ (regularSublanguageNFA A).acceptsFrom {Sum.inr q} :=
        ih.mpr ⟨hq, fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)⟩
      rcases hv with ⟨s, hs, hst⟩
      refine ⟨s, hs, ?_⟩
      rw [NFA.mem_evalFrom_iff_exists]
      exact ⟨Sum.inr q, ⟨hq, ha, rfl⟩, hst⟩

private lemma regularSublanguageNFA_inl_accepts_of_tau (A : FAwntl Q α) {q : Q} {w : List α}
    (hq : q ∈ A.accept) (hw : ∀ a ∈ w, a ∈ A.tau q) :
    w ∈ (regularSublanguageNFA A).acceptsFrom {Sum.inl q} := by
  cases w with
  | nil =>
    simp [regularSublanguageNFA, hq]
  | cons a v =>
    rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton]
    have hv : v ∈ (regularSublanguageNFA A).acceptsFrom {Sum.inr q} :=
      (regularSublanguageNFA_inr_accepts_iff A q v).mpr
        ⟨hq, fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)⟩
    rcases hv with ⟨s, hs, hst⟩
    refine ⟨s, hs, ?_⟩
    rw [NFA.mem_evalFrom_iff_exists]
    exact ⟨Sum.inr q, Or.inr ⟨hq, hw a List.mem_cons_self, rfl⟩, hst⟩

private lemma acceptsFrom_of_regularSublanguageNFA_inl (A : FAwntl Q α) (q : Q) (w : List α)
    (hw : w ∈ (regularSublanguageNFA A).acceptsFrom {Sum.inl q}) :
    A.AcceptsFrom q w := by
  induction w generalizing q with
  | nil =>
    simp only [NFA.nil_mem_acceptsFrom, Set.mem_singleton_iff, exists_eq_left] at hw
    rcases hw with ⟨q', hq', heq⟩ | ⟨q', -, heq⟩
    · cases heq
      exact FAwntl.acceptsFrom_of_isAcceptingConfig hq' (by simp)
    · cases heq
  | cons a v ih =>
    rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton, NFA.mem_acceptsFrom] at hw
    rcases hw with ⟨s, hs, hs'⟩
    rw [NFA.mem_evalFrom_iff_exists] at hs'
    rcases hs' with ⟨t, ht, hst⟩
    rcases ht with ⟨q', hδ, rfl⟩ | ⟨hq, ha, rfl⟩
    · have hv : A.AcceptsFrom q' v := ih q' ⟨s, hs, hst⟩
      exact hv.of_step (FAwntl.step_iff.mpr ⟨[], v, a, by simp, hδ, rfl, rfl⟩)
    · have hv : v ∈ (regularSublanguageNFA A).acceptsFrom {Sum.inr q} := ⟨s, hs, hst⟩
      have ⟨_, hvt⟩ := (regularSublanguageNFA_inr_accepts_iff A q v).mp hv
      exact FAwntl.acceptsFrom_of_isAcceptingConfig hq (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hvt x hx')

private lemma regularSublanguageNFA_accepts_le (A : FAwntl Q α) :
    (regularSublanguageNFA A).accepts ≤ A.language := by
  intro w hw
  have hw' : w ∈ (regularSublanguageNFA A).accepts := hw
  rw [NFA.mem_accepts] at hw'
  rcases hw' with ⟨s, hs, hs'⟩
  rw [NFA.mem_evalFrom_iff_exists] at hs'
  rcases hs' with ⟨t, ⟨q₀, hq₀, rfl⟩, hst⟩
  exact FAwntl.mem_language_iff.mpr
    ⟨q₀, hq₀, acceptsFrom_of_regularSublanguageNFA_inl A q₀ w ⟨s, hs, hst⟩⟩

private lemma exists_perm_regularSublanguageNFA_of_steps (A : FAwntl Q α)
    {c₁ c₂ : Q × List α} (hsteps : A.Steps c₁ c₂) (hacc : A.IsAcceptingConfig c₂) :
    ∃ y ∈ (regularSublanguageNFA A).acceptsFrom {Sum.inl c₁.1}, List.Perm c₁.2 y := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have hacc' := FAwntl.isAcceptingConfig_iff.mp hacc
    exact ⟨c₂.2, regularSublanguageNFA_inl_accepts_of_tau A hacc'.1 hacc'.2, List.Perm.refl _⟩
  | @head c₁ c₂ hstep _ ih =>
    rcases ih with ⟨y', hy', hperm⟩
    rcases FAwntl.step_iff.mp hstep with ⟨u, v, b, -, hδ, h1, h2⟩
    refine ⟨b :: y', ?_, ?_⟩
    · rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton]
      rcases hy' with ⟨s, hs, hst⟩
      refine ⟨s, hs, ?_⟩
      rw [NFA.mem_evalFrom_iff_exists]
      exact ⟨Sum.inl c₂.1, Or.inl ⟨c₂.1, hδ, rfl⟩, hst⟩
    · rw [h1]
      have hmid : List.Perm (u ++ b :: v) (b :: (u ++ v)) := List.perm_middle
      exact hmid.trans ((h2 ▸ hperm).cons b)

private lemma regularSublanguageNFA_letterEquiv (A : FAwntl Q α) :
    LetterEquiv A.language (regularSublanguageNFA A).accepts := by
  rw [letterEquiv_iff]
  refine ⟨?_, fun x hx ↦ ⟨x, regularSublanguageNFA_accepts_le A hx, List.Perm.refl _⟩⟩
  intro w hw
  rcases FAwntl.mem_language_iff.mp hw with ⟨q₀, hq₀, hacc⟩
  rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨c, hsteps, hc⟩
  obtain ⟨y, hy, hperm⟩ := exists_perm_regularSublanguageNFA_of_steps A hsteps hc
  refine ⟨y, ?_, hperm⟩
  rw [NFA.mem_accepts]
  rcases hy with ⟨s, hs, hst⟩
  refine ⟨s, hs, ?_⟩
  rw [NFA.mem_evalFrom_iff_exists]
  exact ⟨Sum.inl q₀, ⟨q₀, hq₀, rfl⟩, hst⟩

/-- Lemma (`main.tex:503-505`): every language accepted by an NFAwntl has a letter-equivalent
regular sublanguage. -/
theorem exists_regular_sublanguage_letterEquiv {L : Language α} (hL : IsNFAwntlLanguage L) :
    ∃ R : Language α, R ≤ L ∧ R.IsRegular ∧ LetterEquiv L R := by
  rcases isNFAwntlLanguage_iff.mp hL with ⟨Q, hQ, A, rfl⟩
  let M := regularSublanguageNFA A
  let _ : Fintype Q := Fintype.ofFinite Q
  have hreg : M.accepts.IsRegular := by
    refine ⟨Set (Q ⊕ Q), inferInstance, M.toDFA, M.toDFA_correct⟩
  exact ⟨M.accepts, regularSublanguageNFA_accepts_le A, hreg,
    regularSublanguageNFA_letterEquiv A⟩

/-- Lemma (`main.tex:487-489`, NFAwntl part): every language accepted by an NFAwntl has a
letter-equivalent sublanguage accepted by an NFAwtl. -/
theorem exists_nfawtl_sublanguage_letterEquiv {L : Language α} (hL : IsNFAwntlLanguage L) :
    ∃ R : Language α, R ≤ L ∧ IsNFAwtlLanguage R ∧ LetterEquiv L R := by
  obtain ⟨R, hsub, hreg, heq⟩ := exists_regular_sublanguage_letterEquiv hL
  exact ⟨R, hsub, isNFAwtlLanguage_of_isDFAwtlLanguage (isDFAwtlLanguage_of_isRegular hreg), heq⟩

/-- Lemma (`main.tex:487-489`, DFAwntl part): every language accepted by a DFAwntl has a
letter-equivalent sublanguage accepted by a DFAwtl. -/
theorem exists_dfawtl_sublanguage_letterEquiv {L : Language α} (hL : IsDFAwntlLanguage L) :
    ∃ R : Language α, R ≤ L ∧ IsDFAwtlLanguage R ∧ LetterEquiv L R := by
  obtain ⟨R, hsub, hreg, heq⟩ :=
    exists_regular_sublanguage_letterEquiv (isNFAwntlLanguage_of_isDFAwntlLanguage hL)
  exact ⟨R, hsub, isDFAwtlLanguage_of_isRegular hreg, heq⟩

/-- Corollary (`main.tex:508-510`): all languages accepted by NFAwntl are semi-linear. -/
theorem isSemilinear_of_isNFAwntlLanguage {L : Language α} (hL : IsNFAwntlLanguage L) :
    IsSemilinear L := by
  obtain ⟨R, -, hreg, heq⟩ := exists_regular_sublanguage_letterEquiv hL
  exact isSemilinear_iff.mpr ⟨R, hreg, heq⟩

end RegularSublanguage

/-! ### Union closure of NFAwntl (Proposition, `main.tex:570-589`) -/

section UnionClosure

variable {Q₁ Q₂ α : Type*}

/-- Disjoint union of two `FAwntl` automata over state space `Q₁ ⊕ Q₂` (`main.tex:573-587`). -/
def FAwntl.union (A₁ : FAwntl Q₁ α) (A₂ : FAwntl Q₂ α) : FAwntl (Q₁ ⊕ Q₂) α where
  tau
    | Sum.inl q => A₁.tau q
    | Sum.inr q => A₂.tau q
  initial := Sum.inl '' A₁.initial ∪ Sum.inr '' A₂.initial
  accept := Sum.inl '' A₁.accept ∪ Sum.inr '' A₂.accept
  delta s a :=
    match s with
    | Sum.inl q => Sum.inl '' A₁.delta q a
    | Sum.inr q => Sum.inr '' A₂.delta q a

/-- Disjoint union preserves disjointness (`IsNFAwtl`). -/
theorem FAwntl.union_isDisjoint {A₁ : FAwntl Q₁ α} {A₂ : FAwntl Q₂ α}
    (h₁ : A₁.IsDisjoint) (h₂ : A₂.IsDisjoint) : (A₁.union A₂).IsDisjoint := by
  rw [FAwntl.isDisjoint_iff]
  rintro (q | q) a ha
  · simp [FAwntl.union, FAwntl.isDisjoint_iff.mp h₁ q a ha]
  · simp [FAwntl.union, FAwntl.isDisjoint_iff.mp h₂ q a ha]

private lemma union_step_inl_iff (A₁ : FAwntl Q₁ α) (A₂ : FAwntl Q₂ α)
    {q₁ : Q₁} {w₁ w₂ : List α} {s₂ : Q₁ ⊕ Q₂} :
    (A₁.union A₂).Step (Sum.inl q₁, w₁) (s₂, w₂) ↔
      ∃ q₂, s₂ = Sum.inl q₂ ∧ A₁.Step (q₁, w₁) (q₂, w₂) := by
  simp only [FAwntl.step_iff, FAwntl.union]
  constructor
  · rintro ⟨u, v, b, hu, ⟨q₂, hδ, rfl⟩, h1, h2⟩
    exact ⟨q₂, rfl, u, v, b, hu, hδ, h1, h2⟩
  · rintro ⟨q₂, rfl, u, v, b, hu, hδ, h1, h2⟩
    exact ⟨u, v, b, hu, ⟨q₂, hδ, rfl⟩, h1, h2⟩

private lemma union_step_inr_iff (A₁ : FAwntl Q₁ α) (A₂ : FAwntl Q₂ α)
    {q₁ : Q₂} {w₁ w₂ : List α} {s₂ : Q₁ ⊕ Q₂} :
    (A₁.union A₂).Step (Sum.inr q₁, w₁) (s₂, w₂) ↔
      ∃ q₂, s₂ = Sum.inr q₂ ∧ A₂.Step (q₁, w₁) (q₂, w₂) := by
  simp only [FAwntl.step_iff, FAwntl.union]
  constructor
  · rintro ⟨u, v, b, hu, ⟨q₂, hδ, rfl⟩, h1, h2⟩
    exact ⟨q₂, rfl, u, v, b, hu, hδ, h1, h2⟩
  · rintro ⟨q₂, rfl, u, v, b, hu, hδ, h1, h2⟩
    exact ⟨u, v, b, hu, ⟨q₂, hδ, rfl⟩, h1, h2⟩

private lemma union_acceptsFrom_inl_iff (A₁ : FAwntl Q₁ α) (A₂ : FAwntl Q₂ α)
    (q : Q₁) (w : List α) :
    (A₁.union A₂).AcceptsFrom (Sum.inl q) w ↔ A₁.AcceptsFrom q w := by
  constructor
  · intro hacc
    rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨c, hsteps, hc⟩
    have haux : ∀ c₁ c₂ : (Q₁ ⊕ Q₂) × List α, (A₁.union A₂).Steps c₁ c₂ →
        ∀ q₁, c₁.1 = Sum.inl q₁ → (A₁.union A₂).IsAcceptingConfig c₂ → A₁.AcceptsFrom q₁ c₁.2 := by
      intro c₁ c₂ h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro q₁ hq₁ hacc'
        rcases c₂ with ⟨s, w'⟩
        subst hq₁
        rcases (FAwntl.isAcceptingConfig_iff.mp hacc').1 with ⟨q', hq', heq⟩ | ⟨q', -, heq⟩
        · cases heq
          exact FAwntl.acceptsFrom_of_isAcceptingConfig hq'
            (FAwntl.isAcceptingConfig_iff.mp hacc').2
        · cases heq
      | @head c₁ c₂ hstep _ ih =>
        intro q₁ hq₁ hacc'
        rcases c₁ with ⟨s₁, w₁⟩
        rcases c₂ with ⟨s₂, w₂⟩
        subst hq₁
        obtain ⟨q₂, rfl, hstep₁⟩ := (union_step_inl_iff A₁ A₂).mp hstep
        exact (ih q₂ rfl hacc').of_step hstep₁
    exact haux (Sum.inl q, w) c hsteps q rfl hc
  · intro hacc
    rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨⟨q', w'⟩, hsteps, hc⟩
    have hc' := FAwntl.isAcceptingConfig_iff.mp hc
    refine FAwntl.acceptsFrom_iff.mpr ⟨(Sum.inl q', w'), ?_,
      FAwntl.isAcceptingConfig_iff.mpr ⟨Or.inl ⟨q', hc'.1, rfl⟩, hc'.2⟩⟩
    have hlift : ∀ c₁ c₂ : Q₁ × List α, A₁.Steps c₁ c₂ →
        (A₁.union A₂).Steps (Sum.inl c₁.1, c₁.2) (Sum.inl c₂.1, c₂.2) := by
      intro c₁ c₂ h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail ((union_step_inl_iff A₁ A₂).mpr ⟨_, rfl, hstep⟩)
    exact hlift (q, w) (q', w') hsteps

private lemma union_acceptsFrom_inr_iff (A₁ : FAwntl Q₁ α) (A₂ : FAwntl Q₂ α)
    (q : Q₂) (w : List α) :
    (A₁.union A₂).AcceptsFrom (Sum.inr q) w ↔ A₂.AcceptsFrom q w := by
  constructor
  · intro hacc
    rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨c, hsteps, hc⟩
    have haux : ∀ c₁ c₂ : (Q₁ ⊕ Q₂) × List α, (A₁.union A₂).Steps c₁ c₂ →
        ∀ q₁, c₁.1 = Sum.inr q₁ → (A₁.union A₂).IsAcceptingConfig c₂ → A₂.AcceptsFrom q₁ c₁.2 := by
      intro c₁ c₂ h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro q₁ hq₁ hacc'
        rcases c₂ with ⟨s, w'⟩
        subst hq₁
        rcases (FAwntl.isAcceptingConfig_iff.mp hacc').1 with ⟨q', -, heq⟩ | ⟨q', hq', heq⟩
        · cases heq
        · cases heq
          exact FAwntl.acceptsFrom_of_isAcceptingConfig hq'
            (FAwntl.isAcceptingConfig_iff.mp hacc').2
      | @head c₁ c₂ hstep _ ih =>
        intro q₁ hq₁ hacc'
        rcases c₁ with ⟨s₁, w₁⟩
        rcases c₂ with ⟨s₂, w₂⟩
        subst hq₁
        obtain ⟨q₂, rfl, hstep₂⟩ := (union_step_inr_iff A₁ A₂).mp hstep
        exact (ih q₂ rfl hacc').of_step hstep₂
    exact haux (Sum.inr q, w) c hsteps q rfl hc
  · intro hacc
    rcases FAwntl.acceptsFrom_iff.mp hacc with ⟨⟨q', w'⟩, hsteps, hc⟩
    have hc' := FAwntl.isAcceptingConfig_iff.mp hc
    refine FAwntl.acceptsFrom_iff.mpr ⟨(Sum.inr q', w'), ?_,
      FAwntl.isAcceptingConfig_iff.mpr ⟨Or.inr ⟨q', hc'.1, rfl⟩, hc'.2⟩⟩
    have hlift : ∀ c₁ c₂ : Q₂ × List α, A₂.Steps c₁ c₂ →
        (A₁.union A₂).Steps (Sum.inr c₁.1, c₁.2) (Sum.inr c₂.1, c₂.2) := by
      intro c₁ c₂ h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail ((union_step_inr_iff A₁ A₂).mpr ⟨_, rfl, hstep⟩)
    exact hlift (q, w) (q', w') hsteps

/-- The disjoint union accepts the union of the two languages. -/
theorem FAwntl.language_union (A₁ : FAwntl Q₁ α) (A₂ : FAwntl Q₂ α) :
    (A₁.union A₂).language = A₁.language + A₂.language := by
  ext w
  rw [Language.mem_add, FAwntl.mem_language_iff, FAwntl.mem_language_iff, FAwntl.mem_language_iff]
  constructor
  · rintro ⟨s, (⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩), hacc⟩
    · exact Or.inl ⟨q₁, hq₁, (union_acceptsFrom_inl_iff A₁ A₂ q₁ w).mp hacc⟩
    · exact Or.inr ⟨q₂, hq₂, (union_acceptsFrom_inr_iff A₁ A₂ q₂ w).mp hacc⟩
  · rintro (⟨q₁, hq₁, hacc⟩ | ⟨q₂, hq₂, hacc⟩)
    · exact ⟨Sum.inl q₁, Or.inl ⟨q₁, hq₁, rfl⟩, (union_acceptsFrom_inl_iff A₁ A₂ q₁ w).mpr hacc⟩
    · exact ⟨Sum.inr q₂, Or.inr ⟨q₂, hq₂, rfl⟩, (union_acceptsFrom_inr_iff A₁ A₂ q₂ w).mpr hacc⟩

/-- Proposition (`main.tex:570-589`): the class of languages accepted by NFAwntl is closed under
union. -/
theorem isNFAwntlLanguage_add {L₁ L₂ : Language α}
    (h₁ : IsNFAwntlLanguage L₁) (h₂ : IsNFAwntlLanguage L₂) :
    IsNFAwntlLanguage (L₁ + L₂) := by
  rcases isNFAwntlLanguage_iff.mp h₁ with ⟨Q₁, hQ₁, A₁, rfl⟩
  rcases isNFAwntlLanguage_iff.mp h₂ with ⟨Q₂, hQ₂, A₂, rfl⟩
  have : Finite Q₁ := hQ₁
  have : Finite Q₂ := hQ₂
  exact isNFAwntlLanguage_iff.mpr ⟨Q₁ ⊕ Q₂, inferInstance, A₁.union A₂, FAwntl.language_union A₁ A₂⟩

/-- The class of languages accepted by NFAwtl is also closed under union (used for Example 1). -/
theorem isNFAwtlLanguage_add {L₁ L₂ : Language α}
    (h₁ : IsNFAwtlLanguage L₁) (h₂ : IsNFAwtlLanguage L₂) :
    IsNFAwtlLanguage (L₁ + L₂) := by
  rcases isNFAwtlLanguage_iff.mp h₁ with ⟨Q₁, hQ₁, A₁, hd₁, rfl⟩
  rcases isNFAwtlLanguage_iff.mp h₂ with ⟨Q₂, hQ₂, A₂, hd₂, rfl⟩
  have : Finite Q₁ := hQ₁
  have : Finite Q₂ := hQ₂
  exact isNFAwtlLanguage_iff.mpr
    ⟨Q₁ ⊕ Q₂, inferInstance, A₁.union A₂,
      FAwntl.isNFAwtl_iff.mpr
        (FAwntl.union_isDisjoint (FAwntl.isNFAwtl_iff.mp hd₁) (FAwntl.isNFAwtl_iff.mp hd₂)),
      FAwntl.language_union A₁ A₂⟩

end UnionClosure

end Papers.arxiv_2309_02759
