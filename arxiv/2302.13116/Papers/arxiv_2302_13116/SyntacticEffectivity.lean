module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.DVPAParikh
public import Papers.arxiv_2302_13116.ExtRecognition
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Effective DVPA Equivalence and Computation of the Syntactic Ext-Algebra

This module formalizes the first part of Section 6 of *"The $\mathsf{AC}^0$-Complexity Of Visibly
Pushdown Languages"* (Göller & Grosshans, `arXiv:2302.13116`):

* Effective Boolean operations (`dvpaInter`, `dvpaComplement`, `dvpaDiff`) and decidability of DVPA
  language equivalence (`decideDVPAEquiv`) and finite $\mathrm{Ext}$-algebra equivalence
  (`decideExtAlgEquiv`, Claim in Section 6).
* Effective computation of the syntactic $\mathrm{Ext}$-algebra $(R_L, O_L)$, its syntactic
  morphism $(\varphi_L, \psi_L)$, and the accepting image $\varphi_L(L)$ from any DVPA $A$ via
  reachable-subalgebra closure and Moore partition refinement (Proposition `prop ext alg` /
  Point 1 of Proposition `prop effectivity`).

## Main definitions

* `dvpaInter`, `dvpaComplement`, `dvpaDiff`, `decideDVPAEquiv`, `decideExtAlgEquiv`
* `ComputedSyntacticR`, `computedSyntacticExtAlgebra`, `computedSyntacticHom`,
  `computedSyntacticAccept`

## Main results

* `dvpaInter_language`, `dvpaComplement_language`, `decideDVPAEquiv_iff`,
  `decideExtAlgEquiv_iff` (Section 6 Claim)
* `computedSyntactic_iso`: bijective `ExtAlgHom` isomorphism from `computedSyntacticExtAlgebra A`
  to `syntacticExtAlgebra V A.language` intertwining `computedSyntacticHom A` with
  `syntacticHom V A.language` and matching `computedSyntacticAccept A` with $\varphi_L(L)$
  (Proposition `prop ext alg`)
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Effective DVPA Boolean operations and equivalence (`Claim`, Section 6) -/

/-- Effective product intersection of two DVPAs over the same visibly pushdown alphabet `V`. -/
def dvpaInter {α Q₁ Q₂ Γ₁ Γ₂ : Type*} {V : VPAlphabet α}
    (A₁ : DVPA V Q₁ Γ₁) (A₂ : DVPA V Q₂ Γ₂) : DVPA V (Q₁ × Q₂) (Γ₁ × Γ₂) where
  q0 := (A₁.q0, A₂.q0)
  final q := A₁.final q.1 && A₂.final q.2
  bot := (A₁.bot, A₂.bot)
  delta q a γ :=
    let r₁ := A₁.delta q.1 a γ.1
    let r₂ := A₂.delta q.2 a γ.2
    match V.kind a with
    | .call =>
      match r₁.2, r₂.2 with
      | γ₁' :: _, γ₂' :: _ => ((r₁.1, r₂.1), [(γ₁', γ₂'), γ])
      | _, _ => ((r₁.1, r₂.1), [γ])
    | .ret => ((r₁.1, r₂.1), [])
    | .int => ((r₁.1, r₂.1), [γ])
  call_spec := fun q a γ ha => by
    obtain ⟨q₁', γ₁', hne₁, hδ₁⟩ := A₁.call_spec q.1 a γ.1 ha
    obtain ⟨q₂', γ₂', hne₂, hδ₂⟩ := A₂.call_spec q.2 a γ.2 ha
    refine ⟨(q₁', q₂'), (γ₁', γ₂'), fun h => hne₁ (congrArg Prod.fst h), ?_⟩
    have hka : V.kind a = .call := ha
    simp [hδ₁, hδ₂, hka]
  ret_spec := fun q a γ ha => by
    obtain ⟨q₁', hδ₁⟩ := A₁.ret_spec q.1 a γ.1 ha
    obtain ⟨q₂', hδ₂⟩ := A₂.ret_spec q.2 a γ.2 ha
    have hka : V.kind a = .ret := ha
    exact ⟨(q₁', q₂'), by simp [hδ₁, hδ₂, hka]⟩
  int_spec := fun q a γ ha => by
    obtain ⟨q₁', hδ₁⟩ := A₁.int_spec q.1 a γ.1 ha
    obtain ⟨q₂', hδ₂⟩ := A₂.int_spec q.2 a γ.2 ha
    have hka : V.kind a = .int := ha
    exact ⟨(q₁', q₂'), by simp [hδ₁, hδ₂, hka]⟩

/-- Run invariant of `dvpaInter` on synchronized stacks `β₁.zip β₂` of equal length. -/
theorem dvpaInter_run {α Q₁ Q₂ Γ₁ Γ₂ : Type*} {V : VPAlphabet α}
    (A₁ : DVPA V Q₁ Γ₁) (A₂ : DVPA V Q₂ Γ₂) (w : List α) :
    ∀ (q₁ : Q₁) (q₂ : Q₂) (β₁ : List Γ₁) (β₂ : List Γ₂), β₁.length = β₂.length →
      (dvpaInter A₁ A₂).run (q₁, q₂) w (β₁.zip β₂) =
        let r₁ := A₁.run q₁ w β₁
        let r₂ := A₂.run q₂ w β₂
        ((r₁.1, r₂.1), r₁.2.zip r₂.2) := by
  induction w with
  | nil =>
    intro q₁ q₂ β₁ β₂ _
    simp [DVPA.run_nil]
  | cons a w ih =>
    intro q₁ q₂ β₁ β₂ hlen
    cases β₁ with
    | nil =>
      cases β₂ with
      | nil => simp [DVPA.run_empty_stack]
      | cons _ _ => simp at hlen
    | cons γ₁ β₁ =>
      cases β₂ with
      | nil => simp at hlen
      | cons γ₂ β₂ =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.zip_cons_cons, DVPA.run_cons_cons]
        cases hka : V.kind a with
        | call =>
          obtain ⟨q₁', γ₁', _, hδ₁⟩ := A₁.call_spec q₁ a γ₁ hka
          obtain ⟨q₂', γ₂', _, hδ₂⟩ := A₂.call_spec q₂ a γ₂ hka
          have hδ : (dvpaInter A₁ A₂).delta (q₁, q₂) a (γ₁, γ₂) =
              ((q₁', q₂'), [(γ₁', γ₂'), (γ₁, γ₂)]) := by
            unfold dvpaInter; dsimp only; simp [hδ₁, hδ₂, hka]
          rw [hδ, hδ₁, hδ₂]
          have hzip : [(γ₁', γ₂'), (γ₁, γ₂)] ++ β₁.zip β₂ =
              ([γ₁', γ₁] ++ β₁).zip ([γ₂', γ₂] ++ β₂) := rfl
          rw [hzip]
          exact ih q₁' q₂' ([γ₁', γ₁] ++ β₁) ([γ₂', γ₂] ++ β₂) (by simp [hlen])
        | ret =>
          obtain ⟨q₁', hδ₁⟩ := A₁.ret_spec q₁ a γ₁ hka
          obtain ⟨q₂', hδ₂⟩ := A₂.ret_spec q₂ a γ₂ hka
          have hδ : (dvpaInter A₁ A₂).delta (q₁, q₂) a (γ₁, γ₂) = ((q₁', q₂'), []) := by
            unfold dvpaInter; dsimp only; simp [hδ₁, hδ₂, hka]
          rw [hδ, hδ₁, hδ₂]
          simpa using ih q₁' q₂' β₁ β₂ hlen
        | int =>
          obtain ⟨q₁', hδ₁⟩ := A₁.int_spec q₁ a γ₁ hka
          obtain ⟨q₂', hδ₂⟩ := A₂.int_spec q₂ a γ₂ hka
          have hδ : (dvpaInter A₁ A₂).delta (q₁, q₂) a (γ₁, γ₂) =
              ((q₁', q₂'), [(γ₁, γ₂)]) := by
            unfold dvpaInter; dsimp only; simp [hδ₁, hδ₂, hka]
          rw [hδ, hδ₁, hδ₂]
          have hzip : [(γ₁, γ₂)] ++ β₁.zip β₂ = ([γ₁] ++ β₁).zip ([γ₂] ++ β₂) := rfl
          rw [hzip]
          exact ih q₁' q₂' ([γ₁] ++ β₁) ([γ₂] ++ β₂) (by simp [hlen])

/-- Language of `dvpaInter A₁ A₂` equals `A₁.language ∩ A₂.language`. -/
theorem dvpaInter_language {α Q₁ Q₂ Γ₁ Γ₂ : Type*} {V : VPAlphabet α}
    (A₁ : DVPA V Q₁ Γ₁) (A₂ : DVPA V Q₂ Γ₂) (w : List α) :
    w ∈ (dvpaInter A₁ A₂).language ↔ w ∈ A₁.language ∧ w ∈ A₂.language := by
  constructor
  · intro hw
    have hwm := (dvpaInter A₁ A₂).mem_language_wellMatched hw
    rw [DVPA.mem_language] at hw
    have hrun := dvpaInter_run A₁ A₂ w A₁.q0 A₂.q0 [A₁.bot] [A₂.bot] rfl
    change (dvpaInter A₁ A₂).final ((dvpaInter A₁ A₂).run (A₁.q0, A₂.q0) w
        ([A₁.bot].zip [A₂.bot])).1 = true ∧ _ at hw
    rw [hrun] at hw
    have hfin : A₁.final (A₁.run A₁.q0 w [A₁.bot]).1 = true ∧
        A₂.final (A₂.run A₂.q0 w [A₂.bot]).1 = true := by
      simpa [dvpaInter] using hw.1
    exact ⟨(A₁.mem_language).mpr ⟨hfin.1, A₁.run_wellMatched_singleton hwm A₁.q0 A₁.bot⟩,
      (A₂.mem_language).mpr ⟨hfin.2, A₂.run_wellMatched_singleton hwm A₂.q0 A₂.bot⟩⟩
  · rintro ⟨hw₁, hw₂⟩
    rw [DVPA.mem_language] at hw₁ hw₂ ⊢
    have hrun := dvpaInter_run A₁ A₂ w A₁.q0 A₂.q0 [A₁.bot] [A₂.bot] rfl
    change (dvpaInter A₁ A₂).final ((dvpaInter A₁ A₂).run (A₁.q0, A₂.q0) w
        ([A₁.bot].zip [A₂.bot])).1 = true ∧
      ((dvpaInter A₁ A₂).run (A₁.q0, A₂.q0) w ([A₁.bot].zip [A₂.bot])).2 = [(A₁.bot, A₂.bot)]
    rw [hrun]
    dsimp only
    rw [hw₁.2, hw₂.2]
    exact ⟨by simp [dvpaInter, hw₁.1, hw₂.1], rfl⟩

/-- Complement of a DVPA inside $\Sigma^\triangle$ (flipping final states). -/
def dvpaComplement {α Q Γ : Type*} {V : VPAlphabet α} (A : DVPA V Q Γ) : DVPA V Q Γ where
  q0 := A.q0
  final q := !A.final q
  bot := A.bot
  delta := A.delta
  call_spec := A.call_spec
  ret_spec := A.ret_spec
  int_spec := A.int_spec

private theorem dvpaComplement_run {α Q Γ : Type*} {V : VPAlphabet α} (A : DVPA V Q Γ)
    (q : Q) (w : List α) (β : List Γ) :
    (dvpaComplement A).run q w β = A.run q w β := by
  induction w generalizing q β with
  | nil => simp [DVPA.run_nil]
  | cons a w ih =>
    cases β with
    | nil => simp [DVPA.run_empty_stack]
    | cons γ β =>
      rw [DVPA.run_cons_cons, DVPA.run_cons_cons]
      exact ih _ _

/-- Language of `dvpaComplement A` is `{ w ∈ Σ^\triangle | w ∉ A.language }`. -/
theorem dvpaComplement_language {α Q Γ : Type*} {V : VPAlphabet α} (A : DVPA V Q Γ) (w : List α) :
    w ∈ (dvpaComplement A).language ↔ WellMatched V w ∧ w ∉ A.language := by
  constructor
  · intro hw
    have hwm := (dvpaComplement A).mem_language_wellMatched hw
    rw [DVPA.mem_language] at hw
    change !(A.final ((dvpaComplement A).run A.q0 w [A.bot]).1) = true ∧ _ at hw
    rw [dvpaComplement_run] at hw
    refine ⟨hwm, fun hmem => ?_⟩
    rw [DVPA.mem_language] at hmem
    rw [hmem.1] at hw
    simp at hw
  · rintro ⟨hwm, hnot⟩
    rw [DVPA.mem_language]
    change !(A.final ((dvpaComplement A).run A.q0 w [A.bot]).1) = true ∧
      ((dvpaComplement A).run A.q0 w [A.bot]).2 = [A.bot]
    rw [dvpaComplement_run]
    have hstack := A.run_wellMatched_singleton hwm A.q0 A.bot
    refine ⟨?_, hstack⟩
    cases hfin : A.final (A.run A.q0 w [A.bot]).1 with
    | false => rfl
    | true => exact absurd ((A.mem_language).mpr ⟨hfin, hstack⟩) hnot

/-- Set-difference DVPA accepting `A₁.language \ A₂.language`. -/
def dvpaDiff {α Q₁ Q₂ Γ₁ Γ₂ : Type*} {V : VPAlphabet α}
    (A₁ : DVPA V Q₁ Γ₁) (A₂ : DVPA V Q₂ Γ₂) : DVPA V (Q₁ × Q₂) (Γ₁ × Γ₂) :=
  dvpaInter A₁ (dvpaComplement A₂)

/-- Language of `dvpaDiff A₁ A₂` equals `A₁.language \ A₂.language`. -/
theorem dvpaDiff_language {α Q₁ Q₂ Γ₁ Γ₂ : Type*} {V : VPAlphabet α}
    (A₁ : DVPA V Q₁ Γ₁) (A₂ : DVPA V Q₂ Γ₂) (w : List α) :
    w ∈ (dvpaDiff A₁ A₂).language ↔ w ∈ A₁.language ∧ w ∉ A₂.language := by
  rw [dvpaDiff, dvpaInter_language, dvpaComplement_language]
  exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, A₁.mem_language_wellMatched h1, h2⟩⟩

/-- Computable language equivalence test for two DVPAs over the same alphabet `V`. -/
def decideDVPAEquiv {α Q₁ Q₂ Γ₁ Γ₂ : Type} [FinEnum α]
    [FinEnum Q₁] [DecidableEq Q₁] [FinEnum Q₂] [DecidableEq Q₂]
    [FinEnum Γ₁] [DecidableEq Γ₁] [FinEnum Γ₂] [DecidableEq Γ₂]
    {V : VPAlphabet α} (A₁ : DVPA V Q₁ Γ₁) (A₂ : DVPA V Q₂ Γ₂) : Bool :=
  !decideDVPANonempty (dvpaDiff A₁ A₂) && !decideDVPANonempty (dvpaDiff A₂ A₁)

/-- Soundness and completeness of `decideDVPAEquiv` (Alur–Madhusudan 2004). -/
theorem decideDVPAEquiv_iff {α Q₁ Q₂ Γ₁ Γ₂ : Type} [FinEnum α]
    [FinEnum Q₁] [DecidableEq Q₁] [FinEnum Q₂] [DecidableEq Q₂]
    [FinEnum Γ₁] [DecidableEq Γ₁] [FinEnum Γ₂] [DecidableEq Γ₂]
    {V : VPAlphabet α} (A₁ : DVPA V Q₁ Γ₁) (A₂ : DVPA V Q₂ Γ₂) :
    decideDVPAEquiv A₁ A₂ = true ↔ A₁.language = A₂.language := by
  simp only [decideDVPAEquiv, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, decideDVPANonempty_iff, dvpaDiff_language, not_exists]
  constructor
  · rintro ⟨h12, h21⟩
    ext w
    constructor
    · intro h1; by_contra h2; exact h12 w ⟨h1, h2⟩
    · intro h2; by_contra h1; exact h21 w ⟨h2, h1⟩
  · intro heq
    rw [heq]
    exact ⟨fun w h => h.2 h.1, fun w h => h.2 h.1⟩

/-- Section 6 Claim (`longversion.tex:6966`): computable equivalence test for two languages
recognized by finite $\mathrm{Ext}$-algebras. -/
def decideExtAlgEquiv {α R₁ R₂ : Type} [FinEnum α] [DecidableEq α]
    [Monoid R₁] [FinEnum R₁] [DecidableEq R₁]
    [Monoid R₂] [FinEnum R₂] [DecidableEq R₂]
    {V : VPAlphabet α} {E₁ : ExtAlgebra R₁} {E₂ : ExtAlgebra R₂}
    (f₁ : FreeExtHom V E₁) (F₁ : R₁ → Bool) (f₂ : FreeExtHom V E₂) (F₂ : R₂ → Bool) : Bool :=
  let feΓ₁ : FinEnum (Option (R₁ × α)) := finEnumOption
  let feΓ₂ : FinEnum (Option (R₂ × α)) := finEnumOption
  @decideDVPAEquiv α R₁ R₂ (Option (R₁ × α)) (Option (R₂ × α)) _ _ _ _ _ feΓ₁ _ feΓ₂ _ V
    (extAlgebraToDVPA f₁ F₁) (extAlgebraToDVPA f₂ F₂)

/-- Soundness and completeness of `decideExtAlgEquiv` (Section 6 Claim). -/
theorem decideExtAlgEquiv_iff {α R₁ R₂ : Type} [FinEnum α] [DecidableEq α]
    [Monoid R₁] [FinEnum R₁] [DecidableEq R₁]
    [Monoid R₂] [FinEnum R₂] [DecidableEq R₂]
    {V : VPAlphabet α} {E₁ : ExtAlgebra R₁} {E₂ : ExtAlgebra R₂}
    (f₁ : FreeExtHom V E₁) (F₁ : R₁ → Bool) (f₂ : FreeExtHom V E₂) (F₂ : R₂ → Bool) :
    decideExtAlgEquiv f₁ F₁ f₂ F₂ = true ↔
      (∀ w : WellMatchedWord V, F₁ (f₁.toFunR w) = F₂ (f₂.toFunR w)) := by
  let feΓ₁ : FinEnum (Option (R₁ × α)) := finEnumOption
  let feΓ₂ : FinEnum (Option (R₂ × α)) := finEnumOption
  have hiff := @decideDVPAEquiv_iff α R₁ R₂ (Option (R₁ × α)) (Option (R₂ × α))
    _ _ _ _ _ feΓ₁ _ feΓ₂ _ V (extAlgebraToDVPA f₁ F₁) (extAlgebraToDVPA f₂ F₂)
  rw [decideExtAlgEquiv, hiff, extAlgebraToDVPA_language, extAlgebraToDVPA_language]
  constructor
  · intro heq w
    have hw := Set.ext_iff.mp heq w.val
    simp only [Set.mem_ofPred_eq] at hw
    cases h1 : F₁ (f₁.toFunR w) <;> cases h2 : F₂ (f₂.toFunR w)
    · rfl
    · exfalso
      obtain ⟨_, h⟩ := hw.mpr ⟨w.prop, h2⟩
      rw [h1] at h; cases h
    · exfalso
      obtain ⟨_, h⟩ := hw.mp ⟨w.prop, h1⟩
      rw [h2] at h; cases h
    · rfl
  · intro hall
    ext w
    constructor
    · rintro ⟨hwm, h1⟩; exact ⟨hwm, by rw [← hall ⟨w, hwm⟩]; exact h1⟩
    · rintro ⟨hwm, h2⟩; exact ⟨hwm, by rw [hall ⟨w, hwm⟩]; exact h2⟩

/-! ### Generic bounded fixpoint closure on finite types -/

/-- Bounded fixpoint closure on duplicate-free lists over a finite type `β`. -/
def listClosure {β : Type*} [DecidableEq β] (step : List β → List β) :
    ℕ → List β → List β
  | 0, cur => cur
  | k + 1, cur =>
    let nxt := (cur ++ step cur).dedup
    if nxt.length = cur.length then cur else listClosure step k nxt

theorem listClosure_subset {β : Type*} [DecidableEq β] (step : List β → List β) :
    ∀ (k : ℕ) (cur : List β) {x : β}, x ∈ cur → x ∈ listClosure step k cur
  | 0, _, _, hx => hx
  | k + 1, cur, x, hx => by
    dsimp only [listClosure]
    split_ifs
    · exact hx
    · exact listClosure_subset step k _ (List.mem_dedup.mpr (List.mem_append_left _ hx))

theorem listClosure_nodup {β : Type*} [DecidableEq β] (step : List β → List β) :
    ∀ (k : ℕ) (cur : List β), cur.Nodup → (listClosure step k cur).Nodup
  | 0, _, hnd => hnd
  | k + 1, cur, hnd => by
    dsimp only [listClosure]
    split_ifs
    · exact hnd
    · exact listClosure_nodup step k _ (List.nodup_dedup _)

theorem listClosure_invariant {β : Type*} [DecidableEq β] (step : List β → List β)
    (P : β → Prop) (hstep : ∀ L, (∀ x ∈ L, P x) → ∀ x ∈ step L, P x) :
    ∀ (k : ℕ) (cur : List β), (∀ x ∈ cur, P x) → ∀ x ∈ listClosure step k cur, P x
  | 0, _, hP, _, hx => hP _ hx
  | k + 1, cur, hP, x, hx => by
    dsimp only [listClosure] at hx
    split_ifs at hx
    · exact hP x hx
    · refine listClosure_invariant step P hstep k _ (fun y hy => ?_) x hx
      rcases List.mem_append.mp (List.mem_dedup.mp hy) with h1 | h2
      · exact hP y h1
      · exact hstep cur hP y h2

theorem listClosure_closed {β : Type*} [Fintype β] [DecidableEq β]
    (step : List β → List β) :
    ∀ (k : ℕ) (cur : List β), cur.Nodup → Fintype.card β - cur.length ≤ k →
      ∀ x ∈ step (listClosure step k cur), x ∈ listClosure step k cur := by
  intro k
  induction k with
  | zero =>
    intro cur hnd hk x _
    have hcard : cur.toFinset.card = cur.length := List.toFinset_card_of_nodup hnd
    have hle : cur.toFinset.card ≤ Fintype.card β := Finset.card_le_univ _
    have heq : cur.toFinset = Finset.univ :=
      Finset.eq_univ_of_card cur.toFinset (by omega)
    exact List.mem_toFinset.mp (heq ▸ Finset.mem_univ x)
  | succ k ih =>
    intro cur hnd hk x hx
    dsimp only [listClosure] at hx ⊢
    set nxt := (cur ++ step cur).dedup
    have hsub : cur.toFinset ⊆ nxt.toFinset := by
      intro y hy
      exact List.mem_toFinset.mpr
        (List.mem_dedup.mpr (List.mem_append_left _ (List.mem_toFinset.mp hy)))
    have hcard_cur : cur.toFinset.card = cur.length := List.toFinset_card_of_nodup hnd
    have hcard_nxt : nxt.toFinset.card = nxt.length :=
      List.toFinset_card_of_nodup (List.nodup_dedup _)
    have hle_len : cur.length ≤ nxt.length := by
      rw [← hcard_cur, ← hcard_nxt]; exact Finset.card_le_card hsub
    split_ifs at hx ⊢ with heq
    · have hfs : cur.toFinset = nxt.toFinset :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hmem_nxt : x ∈ nxt := List.mem_dedup.mpr (List.mem_append_right _ hx)
      exact List.mem_toFinset.mp (hfs.symm ▸ List.mem_toFinset.mpr hmem_nxt)
    · have hgt : cur.length < nxt.length := lt_of_le_of_ne hle_len (Ne.symm heq)
      exact ih nxt (List.nodup_dedup _) (by omega) x hx

/-! ### Proposition `prop ext alg`: computing the syntactic Ext-algebra from a DVPA -/

/-- Explicit `FinEnum` instance on `DVPAFuncMonoid Q Γ` via `Q → Γ → Q`. -/
@[instance_reducible]
def finEnumDVPAFuncMonoid (Q Γ : Type) [FinEnum Q] [FinEnum Γ] :
    FinEnum (DVPAFuncMonoid Q Γ) :=
  FinEnum.ofEquiv (Q → Γ → Q)
    { toFun := DVPAFuncMonoid.run
      invFun := DVPAFuncMonoid.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Call-return wrapper action of `(a, b)` on `DVPAFuncMonoid Q Γ`. -/
private def dvpaWrapOp {α Q Γ : Type*} {V : VPAlphabet α} (A : DVPA V Q Γ) (a b : α)
    (f : DVPAFuncMonoid Q Γ) : DVPAFuncMonoid Q Γ :=
  ⟨fun q γ =>
    let res := A.delta q a γ
    match res.2 with
    | γ' :: _ => (A.delta (f.run res.1 γ') b γ').1
    | [] => res.1⟩

private theorem dvpaWrapOp_apply {α Q Γ : Type*} {V : VPAlphabet α} (A : DVPA V Q Γ)
    {a b : α} (ha : V.IsCall a) (hb : V.IsRet b) (w : WellMatchedWord V) :
    dvpaWrapOp A a b ((dvpaExtHom A).toFunR w) =
      (dvpaExtHom A).toFunR ((Context.ofCallRet ha hb).apply w) := by
  rw [dvpaExtHom_apply, dvpaExtHom_apply]
  ext q γ
  obtain ⟨p, γ', _, hδa⟩ := A.call_spec q a γ ha
  have h1 : ((Context.ofCallRet ha hb).apply w).val = a :: (w.val ++ [b]) := by
    rw [Context.ofCallRet_apply]; simp
  have hrun1 : A.run q ((Context.ofCallRet ha hb).apply w).val [γ] =
      A.run (A.run p w.val [γ']).1 [b] [γ', γ] := by
    rw [h1, DVPA.run_cons_cons, hδa, List.append_nil, DVPA.run_append,
      A.run_wellMatched w.prop p γ' [γ]]
  obtain ⟨p₂, hδb⟩ := A.ret_spec (A.run p w.val [γ']).1 b γ' hb
  change (match (A.delta q a γ).2 with
    | γ' :: _ => (A.delta (A.run (A.delta q a γ).1 w.val [γ']).1 b γ').1
    | [] => (A.delta q a γ).1) = (A.run q ((Context.ofCallRet ha hb).apply w).val [γ]).1
  rw [hrun1, DVPA.run_cons_cons, hδb]
  simp [hδa, hδb]

/-- Computable list of all elements of `DVPAFuncMonoid Q Γ` reachable by `dvpaExtHom A` from
well-matched words $\Sigma^\triangle$. -/
def dvpaReachableR {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) : List (DVPAFuncMonoid Q Γ) :=
  let : FinEnum (DVPAFuncMonoid Q Γ) := finEnumDVPAFuncMonoid Q Γ
  let allα := FinEnum.toList α
  let intOps : List (DVPAFuncMonoid Q Γ) :=
    (allα.filter fun c => decide (V.IsInt c)).map fun c => ⟨fun q γ => (A.run q [c] [γ]).1⟩
  let calls := allα.filter fun a => decide (V.IsCall a)
  let rets := allα.filter fun b => decide (V.IsRet b)
  let init : List (DVPAFuncMonoid Q Γ) := ((1 : DVPAFuncMonoid Q Γ) :: intOps).dedup
  let step : List (DVPAFuncMonoid Q Γ) → List (DVPAFuncMonoid Q Γ) := fun cur =>
    (cur.flatMap fun r₁ => cur.map fun r₂ => r₁ * r₂) ++
    (calls.flatMap fun a => rets.flatMap fun b => cur.map fun r => dvpaWrapOp A a b r)
  listClosure step (FinEnum.card (DVPAFuncMonoid Q Γ)) init

private theorem dvpaReachableR_nodup {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) : (dvpaReachableR A).Nodup := by
  unfold dvpaReachableR
  exact listClosure_nodup _ _ _ (List.nodup_dedup _)

private theorem dvpaReachableR_mem_iff {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) (r : DVPAFuncMonoid Q Γ) :
    r ∈ dvpaReachableR A ↔ ∃ w : WellMatchedWord V, (dvpaExtHom A).toFunR w = r := by
  let _ : FinEnum (DVPAFuncMonoid Q Γ) := finEnumDVPAFuncMonoid Q Γ
  let allα := FinEnum.toList α
  let intOps : List (DVPAFuncMonoid Q Γ) :=
    (allα.filter fun c => decide (V.IsInt c)).map fun c => ⟨fun q γ => (A.run q [c] [γ]).1⟩
  let calls := allα.filter fun a => decide (V.IsCall a)
  let rets := allα.filter fun b => decide (V.IsRet b)
  let init : List (DVPAFuncMonoid Q Γ) := ((1 : DVPAFuncMonoid Q Γ) :: intOps).dedup
  let step : List (DVPAFuncMonoid Q Γ) → List (DVPAFuncMonoid Q Γ) := fun cur =>
    (cur.flatMap fun r₁ => cur.map fun r₂ => r₁ * r₂) ++
    (calls.flatMap fun a => rets.flatMap fun b => cur.map fun r => dvpaWrapOp A a b r)
  have hdef : dvpaReachableR A = listClosure step (FinEnum.card (DVPAFuncMonoid Q Γ)) init := rfl
  rw [hdef]
  constructor
  · intro hr
    refine listClosure_invariant step
      (fun x => ∃ w : WellMatchedWord V, (dvpaExtHom A).toFunR w = x) ?_ _ init ?_ r hr
    · intro L hL x hx
      simp only [step, List.mem_append, List.mem_flatMap, List.mem_map, calls, rets,
        List.mem_filter, decide_eq_true_eq] at hx
      rcases hx with ⟨r₁, hr₁, r₂, hr₂, rfl⟩ | ⟨a, ⟨_, ha⟩, b, ⟨_, hb⟩, r', hr', rfl⟩
      · obtain ⟨w₁, rfl⟩ := hL r₁ hr₁
        obtain ⟨w₂, rfl⟩ := hL r₂ hr₂
        exact ⟨w₁ * w₂, map_mul _ _ _⟩
      · obtain ⟨w', rfl⟩ := hL r' hr'
        exact ⟨(Context.ofCallRet ha hb).apply w', (dvpaWrapOp_apply A ha hb w').symm⟩
    · intro x hx
      simp only [init, List.mem_dedup, List.mem_cons, intOps, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hx
      rcases hx with rfl | ⟨c, ⟨_, hc⟩, rfl⟩
      · exact ⟨1, map_one _⟩
      · exact ⟨⟨[c], .int hc⟩, dvpaExtHom_apply A ⟨[c], .int hc⟩⟩
  · rintro ⟨⟨val, prop⟩, rfl⟩
    have hclosed : ∀ x ∈ step (listClosure step (FinEnum.card (DVPAFuncMonoid Q Γ)) init),
        x ∈ listClosure step (FinEnum.card (DVPAFuncMonoid Q Γ)) init :=
      listClosure_closed step _ init (List.nodup_dedup _)
        (by rw [FinEnum.card_eq_fintypeCard]; omega)
    induction prop with
    | nil =>
      rw [show (⟨[], .nil⟩ : WellMatchedWord V) = 1 from rfl, map_one]
      exact listClosure_subset step _ init (List.mem_dedup.mpr List.mem_cons_self)
    | @int c hc =>
      rw [dvpaExtHom_apply]
      apply listClosure_subset step _ init
      refine List.mem_dedup.mpr (List.mem_cons_of_mem _ ?_)
      simp only [intOps, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨c, ⟨FinEnum.mem_toList c, hc⟩, rfl⟩
    | @wrap a b u ha hb hu ih =>
      have hw : (⟨[a] ++ u ++ [b], .wrap ha hb hu⟩ : WellMatchedWord V) =
          (Context.ofCallRet ha hb).apply ⟨u, hu⟩ :=
        WellMatchedWord.ext (Context.ofCallRet_apply ha hb ⟨u, hu⟩).symm
      rw [hw, ← dvpaWrapOp_apply A ha hb ⟨u, hu⟩]
      apply hclosed
      simp only [step, List.mem_append, List.mem_flatMap, List.mem_map, calls, rets,
        List.mem_filter, decide_eq_true_eq]
      right
      exact ⟨a, ⟨FinEnum.mem_toList a, ha⟩, b, ⟨FinEnum.mem_toList b, hb⟩,
        (dvpaExtHom A).toFunR ⟨u, hu⟩, ih, rfl⟩
    | @append u v hu hv ih1 ih2 =>
      have hw : (⟨u ++ v, .append hu hv⟩ : WellMatchedWord V) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
      rw [hw, map_mul]
      apply hclosed
      simp only [step, List.mem_append, List.mem_flatMap, List.mem_map]
      left
      exact ⟨_, ih1, _, ih2, rfl⟩

/-- `k`-step Moore syntactic equivalence relation on `DVPAFuncMonoid Q Γ` for a DVPA `A`. -/
def dvpaMooreEquiv {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    ℕ → DVPAFuncMonoid Q Γ → DVPAFuncMonoid Q Γ → Bool
  | 0, r₁, r₂ => decide (A.final (r₁.run A.q0 A.bot) = A.final (r₂.run A.q0 A.bot))
  | k + 1, r₁, r₂ =>
    let reach := dvpaReachableR A
    let calls := (FinEnum.toList α).filter fun a => decide (V.IsCall a)
    let rets := (FinEnum.toList α).filter fun b => decide (V.IsRet b)
    dvpaMooreEquiv A k r₁ r₂ &&
      (reach.all fun r =>
        dvpaMooreEquiv A k (r * r₁) (r * r₂) && dvpaMooreEquiv A k (r₁ * r) (r₂ * r)) &&
      (calls.all fun a => rets.all fun b =>
        dvpaMooreEquiv A k (dvpaWrapOp A a b r₁) (dvpaWrapOp A a b r₂))

/-- Stabilized Moore equivalence relation at step `N = (dvpaReachableR A).length ^ 2`. -/
def dvpaSynEquivBool {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) (r₁ r₂ : DVPAFuncMonoid Q Γ) : Bool :=
  dvpaMooreEquiv A ((dvpaReachableR A).length * (dvpaReachableR A).length) r₁ r₂

private theorem dvpaMooreEquiv_mono {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) (k : ℕ) (r₁ r₂ : DVPAFuncMonoid Q Γ)
    (h : dvpaMooreEquiv A (k + 1) r₁ r₂ = true) :
    dvpaMooreEquiv A k r₁ r₂ = true := by
  simp only [dvpaMooreEquiv, Bool.and_eq_true] at h
  exact h.1.1

private theorem dvpaMooreEquiv_stable_step {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) (k : ℕ)
    (hstab : ∀ r₁ ∈ dvpaReachableR A, ∀ r₂ ∈ dvpaReachableR A,
      dvpaMooreEquiv A (k + 1) r₁ r₂ = dvpaMooreEquiv A k r₁ r₂) :
    ∀ r₁ ∈ dvpaReachableR A, ∀ r₂ ∈ dvpaReachableR A,
      dvpaMooreEquiv A (k + 2) r₁ r₂ = dvpaMooreEquiv A (k + 1) r₁ r₂ := by
  have hmul_mem : ∀ r₁ ∈ dvpaReachableR A, ∀ r₂ ∈ dvpaReachableR A,
      r₁ * r₂ ∈ dvpaReachableR A := by
    intro r₁ h1 r₂ h2
    obtain ⟨w₁, rfl⟩ := (dvpaReachableR_mem_iff A r₁).mp h1
    obtain ⟨w₂, rfl⟩ := (dvpaReachableR_mem_iff A r₂).mp h2
    exact (dvpaReachableR_mem_iff A _).mpr ⟨w₁ * w₂, map_mul _ _ _⟩
  have hwrap_mem : ∀ a b, V.IsCall a → V.IsRet b → ∀ r ∈ dvpaReachableR A,
      dvpaWrapOp A a b r ∈ dvpaReachableR A := by
    intro a b ha hb r hr
    obtain ⟨w, rfl⟩ := (dvpaReachableR_mem_iff A r).mp hr
    exact (dvpaReachableR_mem_iff A _).mpr
      ⟨(Context.ofCallRet ha hb).apply w, (dvpaWrapOp_apply A ha hb w).symm⟩
  intro r₁ h1 r₂ h2
  change (dvpaMooreEquiv A (k + 1) r₁ r₂ &&
      ((dvpaReachableR A).all fun r =>
        dvpaMooreEquiv A (k + 1) (r * r₁) (r * r₂) &&
          dvpaMooreEquiv A (k + 1) (r₁ * r) (r₂ * r)) &&
      (((FinEnum.toList α).filter fun a => decide (V.IsCall a)).all fun a =>
        ((FinEnum.toList α).filter fun b => decide (V.IsRet b)).all fun b =>
          dvpaMooreEquiv A (k + 1) (dvpaWrapOp A a b r₁) (dvpaWrapOp A a b r₂))) =
    (dvpaMooreEquiv A k r₁ r₂ &&
      ((dvpaReachableR A).all fun r =>
        dvpaMooreEquiv A k (r * r₁) (r * r₂) &&
          dvpaMooreEquiv A k (r₁ * r) (r₂ * r)) &&
      (((FinEnum.toList α).filter fun a => decide (V.IsCall a)).all fun a =>
        ((FinEnum.toList α).filter fun b => decide (V.IsRet b)).all fun b =>
          dvpaMooreEquiv A k (dvpaWrapOp A a b r₁) (dvpaWrapOp A a b r₂)))
  have hL1 : dvpaMooreEquiv A (k + 1) r₁ r₂ = dvpaMooreEquiv A k r₁ r₂ := hstab r₁ h1 r₂ h2
  have hL2 : ((dvpaReachableR A).all fun r =>
        dvpaMooreEquiv A (k + 1) (r * r₁) (r * r₂) &&
          dvpaMooreEquiv A (k + 1) (r₁ * r) (r₂ * r)) =
      ((dvpaReachableR A).all fun r =>
        dvpaMooreEquiv A k (r * r₁) (r * r₂) &&
          dvpaMooreEquiv A k (r₁ * r) (r₂ * r)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, Bool.and_eq_true]
    constructor <;> intro h r hr
    · rw [← hstab _ (hmul_mem r hr r₁ h1) _ (hmul_mem r hr r₂ h2),
        ← hstab _ (hmul_mem r₁ h1 r hr) _ (hmul_mem r₂ h2 r hr)]
      exact h r hr
    · rw [hstab _ (hmul_mem r hr r₁ h1) _ (hmul_mem r hr r₂ h2),
        hstab _ (hmul_mem r₁ h1 r hr) _ (hmul_mem r₂ h2 r hr)]
      exact h r hr
  have hL3 : (((FinEnum.toList α).filter fun a => decide (V.IsCall a)).all fun a =>
        ((FinEnum.toList α).filter fun b => decide (V.IsRet b)).all fun b =>
          dvpaMooreEquiv A (k + 1) (dvpaWrapOp A a b r₁) (dvpaWrapOp A a b r₂)) =
      (((FinEnum.toList α).filter fun a => decide (V.IsCall a)).all fun a =>
        ((FinEnum.toList α).filter fun b => decide (V.IsRet b)).all fun b =>
          dvpaMooreEquiv A k (dvpaWrapOp A a b r₁) (dvpaWrapOp A a b r₂)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_filter, decide_eq_true_eq]
    constructor <;> intro h a ha b hb
    · rw [← hstab _ (hwrap_mem a b ha.2 hb.2 r₁ h1) _ (hwrap_mem a b ha.2 hb.2 r₂ h2)]
      exact h a ha b hb
    · rw [hstab _ (hwrap_mem a b ha.2 hb.2 r₁ h1) _ (hwrap_mem a b ha.2 hb.2 r₂ h2)]
      exact h a ha b hb
  rw [hL1, hL2, hL3]

private theorem dvpaSynEquivBool_stable {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    ∀ r₁ ∈ dvpaReachableR A, ∀ r₂ ∈ dvpaReachableR A,
      dvpaMooreEquiv A ((dvpaReachableR A).length * (dvpaReachableR A).length + 1) r₁ r₂ =
        dvpaSynEquivBool A r₁ r₂ := by
  let _ : DecidableEq (DVPAFuncMonoid Q Γ) := (finEnumDVPAFuncMonoid Q Γ).decEq
  let reach := dvpaReachableR A
  let pairs : Finset (DVPAFuncMonoid Q Γ × DVPAFuncMonoid Q Γ) :=
    reach.toFinset ×ˢ reach.toFinset
  let cnt : ℕ → ℕ := fun k => (pairs.filter fun p => dvpaMooreEquiv A k p.1 p.2 = true).card
  have hcnt0 : cnt 0 ≤ reach.length * reach.length := by
    calc cnt 0 ≤ pairs.card := Finset.card_filter_le _ _
      _ = reach.toFinset.card * reach.toFinset.card := Finset.card_product _ _
      _ = reach.length * reach.length := by
        rw [List.toFinset_card_of_nodup (dvpaReachableR_nodup A)]
  -- Show there exists `k ≤ reach.length * reach.length` where `dvpaMooreEquiv A (k+1) = k` on reach
  have hex_stab : ∃ k ≤ reach.length * reach.length,
      ∀ r₁ ∈ reach, ∀ r₂ ∈ reach, dvpaMooreEquiv A (k + 1) r₁ r₂ = dvpaMooreEquiv A k r₁ r₂ := by
    by_contra hnone
    push Not at hnone
    have hdrop : ∀ k ≤ reach.length * reach.length, cnt (k + 1) + 1 ≤ cnt k := by
      intro k hk
      obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := hnone k hk
      have hsub : (pairs.filter fun p => dvpaMooreEquiv A (k + 1) p.1 p.2 = true) ⊂
          (pairs.filter fun p => dvpaMooreEquiv A k p.1 p.2 = true) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, dvpaMooreEquiv_mono A k p.1 p.2 hp.2⟩
        · have hiff : dvpaMooreEquiv A (k + 1) r₁ r₂ = true ↔ dvpaMooreEquiv A k r₁ r₂ = true := by
            have hmem : (r₁, r₂) ∈ pairs :=
              Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hr₁, List.mem_toFinset.mpr hr₂⟩
            have h := Finset.ext_iff.mp heq (r₁, r₂)
            simpa [Finset.mem_filter, hmem] using h
          exact hne (Bool.eq_iff_iff.mpr hiff)
      exact Finset.card_lt_card hsub
    have hsum : ∀ j ≤ reach.length * reach.length + 1, cnt j + j ≤ cnt 0 := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ih =>
        have h1 := ih (by omega)
        have h2 := hdrop j (by omega)
        omega
    have hbot := hsum (reach.length * reach.length + 1) (le_refl _)
    omega
  obtain ⟨k, hk_le, hstab_k⟩ := hex_stab
  have hall : ∀ m : ℕ, ∀ r₁ ∈ reach, ∀ r₂ ∈ reach,
      dvpaMooreEquiv A (k + m + 1) r₁ r₂ = dvpaMooreEquiv A (k + m) r₁ r₂ := by
    intro m
    induction m with
    | zero => exact hstab_k
    | succ m ih => exact dvpaMooreEquiv_stable_step A (k + m) ih
  have hfinal := hall (reach.length * reach.length - k)
  have hadd : k + (reach.length * reach.length - k) = reach.length * reach.length :=
    Nat.add_sub_of_le hk_le
  rw [hadd] at hfinal
  exact hfinal

/-- Exact soundness and completeness of Moore partition refinement: on well-matched words,
`dvpaSynEquivBool A (φ_A w₁) (φ_A w₂) = true` iff `w₁` and `w₂` are syntactically equivalent for
`A.language`. -/
theorem dvpaSynEquivBool_iff_wordEquiv {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) (w₁ w₂ : WellMatchedWord V) :
    dvpaSynEquivBool A ((dvpaExtHom A).toFunR w₁) ((dvpaExtHom A).toFunR w₂) = true ↔
      ∀ c : Context V, (c.apply w₁).val ∈ A.language ↔ (c.apply w₂).val ∈ A.language := by
  have hacc : ∀ w : WellMatchedWord V,
      A.final (((dvpaExtHom A).toFunR w).run A.q0 A.bot) = true ↔ w.val ∈ A.language := by
    intro w
    rw [dvpaExtHom_apply, DVPA.mem_language]
    simp [A.run_wellMatched_singleton w.prop A.q0 A.bot]
  constructor
  · intro hsyn c
    have hstep_ctx : ∀ (s : StairFactorization V) (u₁ u₂ : WellMatchedWord V),
        dvpaSynEquivBool A ((dvpaExtHom A).toFunR u₁) ((dvpaExtHom A).toFunR u₂) = true →
        dvpaSynEquivBool A ((dvpaExtHom A).toFunR (s.toContext.apply u₁))
          ((dvpaExtHom A).toFunR (s.toContext.apply u₂)) = true := by
      have hmul_l : ∀ (x u₁ u₂ : WellMatchedWord V),
          dvpaSynEquivBool A ((dvpaExtHom A).toFunR u₁) ((dvpaExtHom A).toFunR u₂) = true →
          dvpaSynEquivBool A ((dvpaExtHom A).toFunR (x * u₁))
            ((dvpaExtHom A).toFunR (x * u₂)) = true := by
        intro x u₁ u₂ h
        have h1 := dvpaSynEquivBool_stable A _
          ((dvpaReachableR_mem_iff A _).mpr ⟨u₁, rfl⟩) _
          ((dvpaReachableR_mem_iff A _).mpr ⟨u₂, rfl⟩)
        rw [h] at h1
        simp only [dvpaMooreEquiv, Bool.and_eq_true, List.all_eq_true] at h1
        have hx : (dvpaExtHom A).toFunR x ∈ dvpaReachableR A :=
          (dvpaReachableR_mem_iff A _).mpr ⟨x, rfl⟩
        simpa [map_mul, dvpaSynEquivBool] using (h1.1.2 _ hx).1
      have hmul_r : ∀ (y u₁ u₂ : WellMatchedWord V),
          dvpaSynEquivBool A ((dvpaExtHom A).toFunR u₁) ((dvpaExtHom A).toFunR u₂) = true →
          dvpaSynEquivBool A ((dvpaExtHom A).toFunR (u₁ * y))
            ((dvpaExtHom A).toFunR (u₂ * y)) = true := by
        intro y u₁ u₂ h
        have h1 := dvpaSynEquivBool_stable A _
          ((dvpaReachableR_mem_iff A _).mpr ⟨u₁, rfl⟩) _
          ((dvpaReachableR_mem_iff A _).mpr ⟨u₂, rfl⟩)
        rw [h] at h1
        simp only [dvpaMooreEquiv, Bool.and_eq_true, List.all_eq_true] at h1
        have hy : (dvpaExtHom A).toFunR y ∈ dvpaReachableR A :=
          (dvpaReachableR_mem_iff A _).mpr ⟨y, rfl⟩
        simpa [map_mul, dvpaSynEquivBool] using (h1.1.2 _ hy).2
      have hwrap : ∀ {a b : α} (ha : V.IsCall a) (hb : V.IsRet b) (u₁ u₂ : WellMatchedWord V),
          dvpaSynEquivBool A ((dvpaExtHom A).toFunR u₁) ((dvpaExtHom A).toFunR u₂) = true →
          dvpaSynEquivBool A ((dvpaExtHom A).toFunR ((Context.ofCallRet ha hb).apply u₁))
            ((dvpaExtHom A).toFunR ((Context.ofCallRet ha hb).apply u₂)) = true := by
        intro a b ha hb u₁ u₂ h
        have h1 := dvpaSynEquivBool_stable A _
          ((dvpaReachableR_mem_iff A _).mpr ⟨u₁, rfl⟩) _
          ((dvpaReachableR_mem_iff A _).mpr ⟨u₂, rfl⟩)
        rw [h] at h1
        simp only [dvpaMooreEquiv, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
          decide_eq_true_eq] at h1
        have hw := h1.2 a ⟨FinEnum.mem_toList a, ha⟩ b ⟨FinEnum.mem_toList b, hb⟩
        rw [dvpaWrapOp_apply A ha hb u₁, dvpaWrapOp_apply A ha hb u₂] at hw
        exact hw
      intro s
      induction s with
      | base x y =>
        intro u₁ u₂ h
        have hctx : ∀ u : WellMatchedWord V,
            (StairFactorization.base x y).toContext.apply u = x * u * y := fun u => by
          ext; simp
        rw [hctx, hctx]
        exact hmul_r y _ _ (hmul_l x u₁ u₂ h)
      | step x y a b ha hb rest ih =>
        intro u₁ u₂ h
        have hctx : ∀ u : WellMatchedWord V,
            (StairFactorization.step x y a b ha hb rest).toContext.apply u =
              x * (Context.ofCallRet ha hb).apply (rest.toContext.apply u) * y := fun u => by
          ext; simp [
            List.append_assoc]
        rw [hctx, hctx]
        exact hmul_r y _ _ (hmul_l x _ _ (hwrap ha hb _ _ (ih u₁ u₂ h)))
    have hmc := hstep_ctx (stairFactor c) w₁ w₂ hsyn
    rw [stairFactor_toContext] at hmc
    have h0 : ∀ k r₁ r₂, dvpaMooreEquiv A k r₁ r₂ = true → dvpaMooreEquiv A 0 r₁ r₂ = true := by
      intro k
      induction k with
      | zero => intro _ _ h; exact h
      | succ k ih => intro r₁ r₂ h; exact ih r₁ r₂ (dvpaMooreEquiv_mono A k r₁ r₂ h)
    have h0' := h0 _ _ _ hmc
    simp only [dvpaMooreEquiv, decide_eq_true_eq] at h0'
    rw [← hacc, ← hacc, h0']
  · intro hweq
    have hall : ∀ k (u₁ u₂ : WellMatchedWord V),
        (∀ c : Context V, (c.apply u₁).val ∈ A.language ↔ (c.apply u₂).val ∈ A.language) →
        dvpaMooreEquiv A k ((dvpaExtHom A).toFunR u₁) ((dvpaExtHom A).toFunR u₂) = true := by
      intro k
      induction k with
      | zero =>
        intro u₁ u₂ hu
        simp only [dvpaMooreEquiv, decide_eq_true_eq]
        have h1 : (u₁.val ∈ A.language) ↔ (u₂.val ∈ A.language) := by
          simpa using hu 1
        rw [← hacc u₁, ← hacc u₂] at h1
        exact Bool.eq_iff_iff.mpr h1
      | succ k ih =>
        intro u₁ u₂ hu
        simp only [dvpaMooreEquiv, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
          decide_eq_true_eq]
        refine ⟨⟨ih u₁ u₂ hu, fun r hr => ?_⟩, fun a ha b hb => ?_⟩
        · obtain ⟨x, rfl⟩ := (dvpaReachableR_mem_iff A r).mp hr
          refine ⟨?_, ?_⟩
          · rw [← map_mul, ← map_mul]
            exact ih (x * u₁) (x * u₂) (fun c => by
              have h := hu (c * Context.ofLeft x)
              simpa [Context.mul_apply, Context.ofLeft_apply] using h)
          · rw [← map_mul, ← map_mul]
            exact ih (u₁ * x) (u₂ * x) (fun c => by
              have h := hu (c * Context.ofRight x)
              simpa [Context.mul_apply, Context.ofRight_apply] using h)
        · rw [dvpaWrapOp_apply A ha.2 hb.2 u₁, dvpaWrapOp_apply A ha.2 hb.2 u₂]
          exact ih _ _ (fun c => by
            have h := hu (c * Context.ofCallRet ha.2 hb.2)
            simpa [Context.mul_apply] using h)
    exact hall _ w₁ w₂ hweq

/-- Canonical representatives of the syntactic congruence classes in `dvpaReachableR A`. -/
def canonSyntacticReps {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) : List (DVPAFuncMonoid Q Γ) :=
  (dvpaReachableR A).foldr
    (fun r acc => if acc.any (fun r' => dvpaSynEquivBool A r r') then acc else r :: acc) []

private theorem canonSyntacticReps_sub {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    ∀ r ∈ canonSyntacticReps A, r ∈ dvpaReachableR A := by
  have hgen : ∀ L : List (DVPAFuncMonoid Q Γ),
      ∀ r ∈ L.foldr (fun x acc => if acc.any (dvpaSynEquivBool A x) then acc else x :: acc) [],
        r ∈ L := by
    intro L
    induction L with
    | nil => intro r hr; simp at hr
    | cons x xs ih =>
      intro r hr
      dsimp only [List.foldr] at hr
      split_ifs at hr
      · exact List.mem_cons_of_mem _ (ih r hr)
      · rcases List.mem_cons.mp hr with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih r hrest)
  exact hgen (dvpaReachableR A)

private theorem canonSyntacticReps_complete {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    ∀ r ∈ dvpaReachableR A, ∃ r' ∈ canonSyntacticReps A, dvpaSynEquivBool A r r' = true := by
  have hrefl : ∀ x ∈ dvpaReachableR A, dvpaSynEquivBool A x x = true := by
    intro x hx
    obtain ⟨w, rfl⟩ := (dvpaReachableR_mem_iff A x).mp hx
    exact (dvpaSynEquivBool_iff_wordEquiv A w w).mpr (fun _ => Iff.rfl)
  have hgen : ∀ L : List (DVPAFuncMonoid Q Γ),
      (∀ x ∈ L, dvpaSynEquivBool A x x = true) →
      ∀ r ∈ L, ∃ r' ∈ L.foldr
        (fun x acc => if acc.any (dvpaSynEquivBool A x) then acc else x :: acc) [],
        dvpaSynEquivBool A r r' = true := by
    intro L
    induction L with
    | nil => intro _ r hr; simp at hr
    | cons x xs ih =>
      intro hrf r hr
      dsimp only [List.foldr]
      split_ifs with hany
      · rcases List.mem_cons.mp hr with rfl | hmem
        · exact List.any_eq_true.mp hany
        · exact ih (fun y hy => hrf y (List.mem_cons_of_mem _ hy)) r hmem
      · rcases List.mem_cons.mp hr with rfl | hmem
        · exact ⟨r, List.mem_cons_self, hrf r List.mem_cons_self⟩
        · obtain ⟨r', hr', heq⟩ := ih (fun y hy => hrf y (List.mem_cons_of_mem _ hy)) r hmem
          exact ⟨r', List.mem_cons_of_mem _ hr', heq⟩
  exact hgen (dvpaReachableR A) hrefl

private theorem canonSyntacticReps_distinct {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    (canonSyntacticReps A).Pairwise fun r₁ r₂ => dvpaSynEquivBool A r₁ r₂ = false := by
  have hgen : ∀ L : List (DVPAFuncMonoid Q Γ),
      (L.foldr (fun x acc => if acc.any (dvpaSynEquivBool A x) then acc else x :: acc) []).Pairwise
        fun r₁ r₂ => dvpaSynEquivBool A r₁ r₂ = false := by
    intro L
    induction L with
    | nil => exact .nil
    | cons x xs ih =>
      dsimp only [List.foldr]
      split_ifs with hany
      · exact ih
      · refine List.Pairwise.cons (fun y hy => ?_) ih
        by_contra hne
        have htrue : dvpaSynEquivBool A x y = true := by
          cases h : dvpaSynEquivBool A x y <;> simp_all
        exact hany (List.any_eq_true.mpr ⟨y, hy, htrue⟩)
  exact hgen (dvpaReachableR A)

private theorem canonSyntacticReps_nonempty {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    0 < (canonSyntacticReps A).length := by
  have h1 : (1 : DVPAFuncMonoid Q Γ) ∈ dvpaReachableR A :=
    (dvpaReachableR_mem_iff A 1).mpr ⟨1, map_one _⟩
  obtain ⟨r', hr', _⟩ := canonSyntacticReps_complete A 1 h1
  exact List.length_pos_of_mem hr'

/-- Canonical carrier type `ComputedSyntacticR A` of the computed syntactic monoid of a DVPA `A`,
explicitly indexed by `Fin (canonSyntacticReps A).length`. -/
@[ext]
structure ComputedSyntacticR {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) where
  /-- Index into `canonSyntacticReps A`. -/
  idx : Fin (canonSyntacticReps A).length

/-- Explicit `DecidableEq` instance on `ComputedSyntacticR A`. -/
instance instDecidableEqComputedSyntacticR {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) : DecidableEq (ComputedSyntacticR A) :=
  fun x y => decidable_of_iff (x.idx = y.idx)
    ⟨fun h => ComputedSyntacticR.ext h, fun h => congrArg ComputedSyntacticR.idx h⟩

/-- Explicit `FinEnum` instance on `ComputedSyntacticR A`. -/
instance instFinEnumComputedSyntacticR {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) : FinEnum (ComputedSyntacticR A) :=
  FinEnum.ofEquiv (Fin (canonSyntacticReps A).length)
    { toFun := ComputedSyntacticR.idx
      invFun := ComputedSyntacticR.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Representative element in `DVPAFuncMonoid Q Γ` for `x : ComputedSyntacticR A`. -/
def ComputedSyntacticR.rep {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} {A : DVPA V Q Γ} (x : ComputedSyntacticR A) : DVPAFuncMonoid Q Γ :=
  (canonSyntacticReps A)[x.idx.val]'x.idx.isLt

private theorem ComputedSyntacticR.rep_mem_reach {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} {A : DVPA V Q Γ} (x : ComputedSyntacticR A) :
    x.rep ∈ dvpaReachableR A :=
  canonSyntacticReps_sub A _ (List.getElem_mem x.idx.isLt)

/-- Map any reachable `r : DVPAFuncMonoid Q Γ` to its canonical class in `ComputedSyntacticR A`. -/
def toComputedSyntacticR {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) (r : DVPAFuncMonoid Q Γ) : ComputedSyntacticR A :=
  match ((List.finRange (canonSyntacticReps A).length).find? fun i =>
      dvpaSynEquivBool A r (canonSyntacticReps A)[i.val]) with
  | some i => ⟨i⟩
  | none => ⟨⟨0, canonSyntacticReps_nonempty A⟩⟩

private theorem dvpaSynEquivBool_symm_reach {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) {r₁ r₂ : DVPAFuncMonoid Q Γ}
    (h1 : r₁ ∈ dvpaReachableR A) (h2 : r₂ ∈ dvpaReachableR A) :
    dvpaSynEquivBool A r₁ r₂ = true ↔ dvpaSynEquivBool A r₂ r₁ = true := by
  obtain ⟨w₁, rfl⟩ := (dvpaReachableR_mem_iff A r₁).mp h1
  obtain ⟨w₂, rfl⟩ := (dvpaReachableR_mem_iff A r₂).mp h2
  rw [dvpaSynEquivBool_iff_wordEquiv, dvpaSynEquivBool_iff_wordEquiv]
  exact ⟨fun h c => (h c).symm, fun h c => (h c).symm⟩

private theorem dvpaSynEquivBool_trans_reach {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) {r₁ r₂ r₃ : DVPAFuncMonoid Q Γ}
    (h1 : r₁ ∈ dvpaReachableR A) (h2 : r₂ ∈ dvpaReachableR A) (h3 : r₃ ∈ dvpaReachableR A) :
    dvpaSynEquivBool A r₁ r₂ = true → dvpaSynEquivBool A r₂ r₃ = true →
    dvpaSynEquivBool A r₁ r₃ = true := by
  obtain ⟨w₁, rfl⟩ := (dvpaReachableR_mem_iff A r₁).mp h1
  obtain ⟨w₂, rfl⟩ := (dvpaReachableR_mem_iff A r₂).mp h2
  obtain ⟨w₃, rfl⟩ := (dvpaReachableR_mem_iff A r₃).mp h3
  rw [dvpaSynEquivBool_iff_wordEquiv, dvpaSynEquivBool_iff_wordEquiv,
    dvpaSynEquivBool_iff_wordEquiv]
  exact fun h12 h23 c => (h12 c).trans (h23 c)

private theorem toComputedSyntacticR_spec {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) {r : DVPAFuncMonoid Q Γ}
    (hr : r ∈ dvpaReachableR A) :
    dvpaSynEquivBool A r (toComputedSyntacticR A r).rep = true := by
  unfold toComputedSyntacticR
  cases hf : (List.finRange (canonSyntacticReps A).length).find?
      (fun i => dvpaSynEquivBool A r (canonSyntacticReps A)[i.val]) with
  | some i =>
    have hs := List.find?_some hf
    exact hs
  | none =>
    exfalso
    obtain ⟨r', hr', heq⟩ := canonSyntacticReps_complete A r hr
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr'
    have hnone := List.find?_eq_none.mp hf ⟨idx, hidx⟩ (List.mem_finRange _)
    rw [heq] at hnone
    simp at hnone

private theorem computedSyntacticR_eq_of_synEquiv {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} {A : DVPA V Q Γ} {x y : ComputedSyntacticR A}
    (h : dvpaSynEquivBool A x.rep y.rep = true) : x = y := by
  by_contra hne
  have hidx_ne : x.idx.val ≠ y.idx.val := fun hval => hne (ComputedSyntacticR.ext (Fin.ext hval))
  have hpw := List.pairwise_iff_getElem.mp (canonSyntacticReps_distinct A)
  rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
  · have hf := hpw x.idx.val y.idx.val x.idx.isLt y.idx.isLt hlt
    change dvpaSynEquivBool A x.rep y.rep = false at hf
    rw [h] at hf; cases hf
  · have hsym := (dvpaSynEquivBool_symm_reach A x.rep_mem_reach y.rep_mem_reach).mp h
    have hf := hpw y.idx.val x.idx.val y.idx.isLt x.idx.isLt hgt
    change dvpaSynEquivBool A y.rep x.rep = false at hf
    rw [hsym] at hf; cases hf

private theorem toComputedSyntacticR_eq_iff {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) {r₁ r₂ : DVPAFuncMonoid Q Γ}
    (h1 : r₁ ∈ dvpaReachableR A) (h2 : r₂ ∈ dvpaReachableR A) :
    toComputedSyntacticR A r₁ = toComputedSyntacticR A r₂ ↔ dvpaSynEquivBool A r₁ r₂ = true := by
  constructor
  · intro heq
    have hs1 := toComputedSyntacticR_spec A h1
    have hs2 := toComputedSyntacticR_spec A h2
    rw [heq] at hs1
    exact dvpaSynEquivBool_trans_reach A h1 (toComputedSyntacticR A r₂).rep_mem_reach h2 hs1
      ((dvpaSynEquivBool_symm_reach A h2 (toComputedSyntacticR A r₂).rep_mem_reach).mp hs2)
  · intro heq
    apply computedSyntacticR_eq_of_synEquiv
    have hs1 := toComputedSyntacticR_spec A h1
    have hs2 := toComputedSyntacticR_spec A h2
    exact dvpaSynEquivBool_trans_reach A (toComputedSyntacticR A r₁).rep_mem_reach h2
      (toComputedSyntacticR A r₂).rep_mem_reach
      (dvpaSynEquivBool_trans_reach A (toComputedSyntacticR A r₁).rep_mem_reach h1 h2
        ((dvpaSynEquivBool_symm_reach A h1 (toComputedSyntacticR A r₁).rep_mem_reach).mp hs1) heq)
      hs2

private theorem toComputedSyntacticR_rep {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} {A : DVPA V Q Γ} (x : ComputedSyntacticR A) :
    toComputedSyntacticR A x.rep = x := by
  apply computedSyntacticR_eq_of_synEquiv
  exact (dvpaSynEquivBool_symm_reach A x.rep_mem_reach
    (toComputedSyntacticR A x.rep).rep_mem_reach).mp (toComputedSyntacticR_spec A x.rep_mem_reach)

private theorem dvpaSynEquivBool_mul_congr {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) {r₁ r₂ s₁ s₂ : DVPAFuncMonoid Q Γ}
    (hr₁ : r₁ ∈ dvpaReachableR A) (hr₂ : r₂ ∈ dvpaReachableR A)
    (hs₁ : s₁ ∈ dvpaReachableR A) (hs₂ : s₂ ∈ dvpaReachableR A)
    (hr : dvpaSynEquivBool A r₁ r₂ = true) (hs : dvpaSynEquivBool A s₁ s₂ = true) :
    dvpaSynEquivBool A (r₁ * s₁) (r₂ * s₂) = true := by
  obtain ⟨wr₁, rfl⟩ := (dvpaReachableR_mem_iff A r₁).mp hr₁
  obtain ⟨wr₂, rfl⟩ := (dvpaReachableR_mem_iff A r₂).mp hr₂
  obtain ⟨ws₁, rfl⟩ := (dvpaReachableR_mem_iff A s₁).mp hs₁
  obtain ⟨ws₂, rfl⟩ := (dvpaReachableR_mem_iff A s₂).mp hs₂
  rw [dvpaSynEquivBool_iff_wordEquiv] at hr hs
  rw [← map_mul, ← map_mul, dvpaSynEquivBool_iff_wordEquiv]
  intro c
  have h1 := hr (c * Context.ofRight ws₁)
  have h2 := hs (c * Context.ofLeft wr₂)
  simp only [Context.mul_apply, Context.ofRight_apply, Context.ofLeft_apply] at h1 h2
  exact h1.trans h2

/-- Monoid structure on `ComputedSyntacticR A`. -/
instance instMonoidComputedSyntacticR {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) : Monoid (ComputedSyntacticR A) where
  one := toComputedSyntacticR A 1
  mul x y := toComputedSyntacticR A (x.rep * y.rep)
  mul_assoc x y z := by
    have hmul : ∀ u v, u ∈ dvpaReachableR A → v ∈ dvpaReachableR A →
        u * v ∈ dvpaReachableR A := by
      intro u v hu hv
      obtain ⟨wu, rfl⟩ := (dvpaReachableR_mem_iff A u).mp hu
      obtain ⟨wv, rfl⟩ := (dvpaReachableR_mem_iff A v).mp hv
      exact (dvpaReachableR_mem_iff A _).mpr ⟨wu * wv, map_mul _ _ _⟩
    have hxy := hmul x.rep y.rep x.rep_mem_reach y.rep_mem_reach
    have hyz := hmul y.rep z.rep y.rep_mem_reach z.rep_mem_reach
    change toComputedSyntacticR A ((toComputedSyntacticR A (x.rep * y.rep)).rep * z.rep) =
      toComputedSyntacticR A (x.rep * (toComputedSyntacticR A (y.rep * z.rep)).rep)
    rw [toComputedSyntacticR_eq_iff A
      (hmul _ z.rep (toComputedSyntacticR A (x.rep * y.rep)).rep_mem_reach z.rep_mem_reach)
      (hmul x.rep _ x.rep_mem_reach (toComputedSyntacticR A (y.rep * z.rep)).rep_mem_reach)]
    have h1 := dvpaSynEquivBool_mul_congr A
      (toComputedSyntacticR A (x.rep * y.rep)).rep_mem_reach hxy
      z.rep_mem_reach z.rep_mem_reach
      ((dvpaSynEquivBool_symm_reach A hxy
        (toComputedSyntacticR A (x.rep * y.rep)).rep_mem_reach).mp
        (toComputedSyntacticR_spec A hxy))
      (by
        obtain ⟨wz, hwz⟩ := (dvpaReachableR_mem_iff A z.rep).mp z.rep_mem_reach
        rw [← hwz, dvpaSynEquivBool_iff_wordEquiv]; exact fun _ => Iff.rfl)
    have h2 := dvpaSynEquivBool_mul_congr A
      x.rep_mem_reach x.rep_mem_reach
      hyz (toComputedSyntacticR A (y.rep * z.rep)).rep_mem_reach
      (by
        obtain ⟨wx, hwx⟩ := (dvpaReachableR_mem_iff A x.rep).mp x.rep_mem_reach
        rw [← hwx, dvpaSynEquivBool_iff_wordEquiv]; exact fun _ => Iff.rfl)
      (toComputedSyntacticR_spec A hyz)
    rw [mul_assoc] at h1
    exact dvpaSynEquivBool_trans_reach A
      (hmul _ _ (toComputedSyntacticR A (x.rep * y.rep)).rep_mem_reach z.rep_mem_reach)
      (hmul x.rep _ x.rep_mem_reach hyz)
      (hmul x.rep _ x.rep_mem_reach (toComputedSyntacticR A (y.rep * z.rep)).rep_mem_reach) h1 h2
  one_mul x := by
    have h1 : (1 : DVPAFuncMonoid Q Γ) ∈ dvpaReachableR A :=
      (dvpaReachableR_mem_iff A 1).mpr ⟨1, map_one _⟩
    have hmul : (toComputedSyntacticR A 1).rep * x.rep ∈ dvpaReachableR A := by
      obtain ⟨w1, hw1⟩ := (dvpaReachableR_mem_iff A _).mp (toComputedSyntacticR A 1).rep_mem_reach
      obtain ⟨wx, hwx⟩ := (dvpaReachableR_mem_iff A _).mp x.rep_mem_reach
      exact (dvpaReachableR_mem_iff A _).mpr ⟨w1 * wx, by rw [map_mul, hw1, hwx]⟩
    calc toComputedSyntacticR A ((toComputedSyntacticR A 1).rep * x.rep)
        = toComputedSyntacticR A (1 * x.rep) := by
          rw [toComputedSyntacticR_eq_iff A hmul (by simpa using x.rep_mem_reach)]
          exact dvpaSynEquivBool_mul_congr A (toComputedSyntacticR A 1).rep_mem_reach h1
            x.rep_mem_reach x.rep_mem_reach
            ((dvpaSynEquivBool_symm_reach A h1 (toComputedSyntacticR A 1).rep_mem_reach).mp
              (toComputedSyntacticR_spec A h1))
            (by
              obtain ⟨wx, hwx⟩ := (dvpaReachableR_mem_iff A x.rep).mp x.rep_mem_reach
              rw [← hwx, dvpaSynEquivBool_iff_wordEquiv]; exact fun _ => Iff.rfl)
      _ = x := by rw [one_mul, toComputedSyntacticR_rep]
  mul_one x := by
    have h1 : (1 : DVPAFuncMonoid Q Γ) ∈ dvpaReachableR A :=
      (dvpaReachableR_mem_iff A 1).mpr ⟨1, map_one _⟩
    have hmul : x.rep * (toComputedSyntacticR A 1).rep ∈ dvpaReachableR A := by
      obtain ⟨wx, hwx⟩ := (dvpaReachableR_mem_iff A _).mp x.rep_mem_reach
      obtain ⟨w1, hw1⟩ := (dvpaReachableR_mem_iff A _).mp (toComputedSyntacticR A 1).rep_mem_reach
      exact (dvpaReachableR_mem_iff A _).mpr ⟨wx * w1, by rw [map_mul, hwx, hw1]⟩
    calc toComputedSyntacticR A (x.rep * (toComputedSyntacticR A 1).rep)
        = toComputedSyntacticR A (x.rep * 1) := by
          rw [toComputedSyntacticR_eq_iff A hmul (by simpa using x.rep_mem_reach)]
          exact dvpaSynEquivBool_mul_congr A x.rep_mem_reach x.rep_mem_reach
            (toComputedSyntacticR A 1).rep_mem_reach h1
            (by
              obtain ⟨wx, hwx⟩ := (dvpaReachableR_mem_iff A x.rep).mp x.rep_mem_reach
              rw [← hwx, dvpaSynEquivBool_iff_wordEquiv]; exact fun _ => Iff.rfl)
            ((dvpaSynEquivBool_symm_reach A h1 (toComputedSyntacticR A 1).rep_mem_reach).mp
              (toComputedSyntacticR_spec A h1))
      _ = x := by rw [mul_one, toComputedSyntacticR_rep]

/-- Call-return operator induced on `ComputedSyntacticR A` by `(a, b)`. -/
private def synWrapFn {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) (a b : α) :
    Function.End (ComputedSyntacticR A) :=
  fun x => toComputedSyntacticR A (dvpaWrapOp A a b x.rep)

/-- Explicit `FinEnum` structure on `Function.End X` from `FinEnum X` (avoiding orphan instances
on `Function.End`). -/
@[instance_reducible]
def finEnumEnd (X : Type) [FinEnum X] : FinEnum (Function.End X) :=
  FinEnum.ofEquiv (X → X) (Equiv.refl _)

/-- Computable list of all reachable context operators on `ComputedSyntacticR A`. -/
def dvpaReachableOList {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) : List (Function.End (ComputedSyntacticR A)) :=
  let : FinEnum (Function.End (ComputedSyntacticR A)) := finEnumEnd (ComputedSyntacticR A)
  let allR := FinEnum.toList (ComputedSyntacticR A)
  let calls := (FinEnum.toList α).filter fun a => decide (V.IsCall a)
  let rets := (FinEnum.toList α).filter fun b => decide (V.IsRet b)
  let gens : List (Function.End (ComputedSyntacticR A)) :=
    (1 : Function.End (ComputedSyntacticR A)) ::
    (allR.map leftMul) ++ (allR.map rightMul) ++
    (calls.flatMap fun a => rets.map fun b => synWrapFn A a b)
  let step : List (Function.End (ComputedSyntacticR A)) →
      List (Function.End (ComputedSyntacticR A)) := fun cur =>
    cur.flatMap fun f => cur.map fun g => f * g
  listClosure step (FinEnum.card (Function.End (ComputedSyntacticR A))) gens.dedup

/-- The computed syntactic $\mathrm{Ext}$-algebra on `ComputedSyntacticR A`. -/
@[expose] def computedSyntacticExtAlgebra {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) : ExtAlgebra (ComputedSyntacticR A) where
  O := {
    carrier := { f | f ∈ dvpaReachableOList A }
    one_mem' := by
      let _ : FinEnum (Function.End (ComputedSyntacticR A)) := finEnumEnd (ComputedSyntacticR A)
      unfold dvpaReachableOList
      exact listClosure_subset _ _ _ (List.mem_dedup.mpr List.mem_cons_self)
    mul_mem' := by
      let _ : FinEnum (Function.End (ComputedSyntacticR A)) := finEnumEnd (ComputedSyntacticR A)
      intro f g hf hg
      unfold dvpaReachableOList at hf hg ⊢
      apply listClosure_closed _ _ _ (List.nodup_dedup _)
        (by rw [FinEnum.card_eq_fintypeCard]; omega)
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨f, hf, g, hg, rfl⟩
  }
  leftMul_mem r := by
    let _ : FinEnum (Function.End (ComputedSyntacticR A)) := finEnumEnd (ComputedSyntacticR A)
    unfold dvpaReachableOList
    apply listClosure_subset _ _ _
    refine List.mem_dedup.mpr ?_
    simp [FinEnum.mem_toList]
  rightMul_mem r := by
    let _ : FinEnum (Function.End (ComputedSyntacticR A)) := finEnumEnd (ComputedSyntacticR A)
    unfold dvpaReachableOList
    apply listClosure_subset _ _ _
    refine List.mem_dedup.mpr ?_
    simp [FinEnum.mem_toList]

/-- Explicit `FinEnum` instance on `(computedSyntacticExtAlgebra A).O`. -/
instance instFinEnumComputedSyntacticO {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    FinEnum (computedSyntacticExtAlgebra A).O :=
  let : FinEnum (Function.End (ComputedSyntacticR A)) := finEnumEnd (ComputedSyntacticR A)
  FinEnum.Subtype.finEnum (fun f => f ∈ dvpaReachableOList A)

/-- Computable accepting predicate $\varphi_L(L)$ on `ComputedSyntacticR A`. -/
def computedSyntacticAccept {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) (x : ComputedSyntacticR A) : Bool :=
  A.final (x.rep.run A.q0 A.bot)

/-- Computable syntactic morphism $(\varphi_L, \psi_L)$ into `computedSyntacticExtAlgebra A`. -/
def computedSyntacticHom {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    FreeExtHom V (computedSyntacticExtAlgebra A) :=
  freeExtHomOfGenerators
    (fun c => toComputedSyntacticR A ⟨fun q γ => (A.run q [c.1] [γ]).1⟩)
    (fun a b => ⟨synWrapFn A a.1 b.1, by
      let _ : FinEnum (Function.End (ComputedSyntacticR A)) := finEnumEnd (ComputedSyntacticR A)
      change synWrapFn A a.1 b.1 ∈ dvpaReachableOList A
      unfold dvpaReachableOList
      apply listClosure_subset _ _ _
      refine List.mem_dedup.mpr ?_
      simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_filter,
        decide_eq_true_eq]
      right
      exact ⟨a.1, ⟨FinEnum.mem_toList a.1, a.2⟩, b.1, ⟨FinEnum.mem_toList b.1, b.2⟩, rfl⟩⟩)

/-- `computedSyntacticHom A` maps every well-matched word `w` to
`toComputedSyntacticR A ((dvpaExtHom A).toFunR w)`. -/
private theorem computedSyntacticHom_toFunR {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) (w : WellMatchedWord V) :
    (computedSyntacticHom A).toFunR w = toComputedSyntacticR A ((dvpaExtHom A).toFunR w) := by
  rcases w with ⟨val, prop⟩
  induction prop with
  | nil =>
    rw [show (⟨[], .nil⟩ : WellMatchedWord V) = 1 from rfl, map_one, map_one]
    rfl
  | @int c hc =>
    unfold computedSyntacticHom
    rw [freeExtHomOfGenerators_int _ _ c hc, dvpaExtHom_apply]
  | @wrap a b u ha hb hu ih =>
    have hw : (⟨[a] ++ u ++ [b], .wrap ha hb hu⟩ : WellMatchedWord V) =
        (Context.ofCallRet ha hb).apply ⟨u, hu⟩ :=
      WellMatchedWord.ext (Context.ofCallRet_apply ha hb ⟨u, hu⟩).symm
    rw [hw, ← (computedSyntacticHom A).map_apply, ih, ← dvpaWrapOp_apply A ha hb ⟨u, hu⟩]
    unfold computedSyntacticHom
    rw [freeExtHomOfGenerators_callRet _ _ a b ha hb]
    dsimp only [synWrapFn]
    have hu_reach : (dvpaExtHom A).toFunR ⟨u, hu⟩ ∈ dvpaReachableR A :=
      (dvpaReachableR_mem_iff A _).mpr ⟨⟨u, hu⟩, rfl⟩
    have hrep_reach : (toComputedSyntacticR A ((dvpaExtHom A).toFunR ⟨u, hu⟩)).rep ∈
        dvpaReachableR A := (toComputedSyntacticR A _).rep_mem_reach
    have hwrap_r : ∀ r ∈ dvpaReachableR A, dvpaWrapOp A a b r ∈ dvpaReachableR A := by
      intro r hr
      obtain ⟨wr, rfl⟩ := (dvpaReachableR_mem_iff A r).mp hr
      exact (dvpaReachableR_mem_iff A _).mpr
        ⟨(Context.ofCallRet ha hb).apply wr, (dvpaWrapOp_apply A ha hb wr).symm⟩
    rw [toComputedSyntacticR_eq_iff A (hwrap_r _ hrep_reach) (hwrap_r _ hu_reach)]
    have hsym := (dvpaSynEquivBool_symm_reach A hu_reach hrep_reach).mp
      (toComputedSyntacticR_spec A hu_reach)
    have hst := dvpaSynEquivBool_stable A _ hrep_reach _ hu_reach
    rw [hsym] at hst
    simp only [dvpaMooreEquiv, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
      decide_eq_true_eq] at hst
    exact hst.2 a ⟨FinEnum.mem_toList a, ha⟩ b ⟨FinEnum.mem_toList b, hb⟩
  | @append u v hu hv ih1 ih2 =>
    have hw : (⟨u ++ v, .append hu hv⟩ : WellMatchedWord V) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
    rw [hw, map_mul, map_mul, ih1, ih2]
    change toComputedSyntacticR A
      ((toComputedSyntacticR A ((dvpaExtHom A).toFunR ⟨u, hu⟩)).rep *
        (toComputedSyntacticR A ((dvpaExtHom A).toFunR ⟨v, hv⟩)).rep) =
      toComputedSyntacticR A ((dvpaExtHom A).toFunR ⟨u, hu⟩ * (dvpaExtHom A).toFunR ⟨v, hv⟩)
    have hu_r : (dvpaExtHom A).toFunR ⟨u, hu⟩ ∈ dvpaReachableR A :=
      (dvpaReachableR_mem_iff A _).mpr ⟨⟨u, hu⟩, rfl⟩
    have hv_r : (dvpaExtHom A).toFunR ⟨v, hv⟩ ∈ dvpaReachableR A :=
      (dvpaReachableR_mem_iff A _).mpr ⟨⟨v, hv⟩, rfl⟩
    have hmul_r : ∀ r₁ r₂, r₁ ∈ dvpaReachableR A → r₂ ∈ dvpaReachableR A →
        r₁ * r₂ ∈ dvpaReachableR A := by
      intro r₁ r₂ h1 h2
      obtain ⟨w1, rfl⟩ := (dvpaReachableR_mem_iff A r₁).mp h1
      obtain ⟨w2, rfl⟩ := (dvpaReachableR_mem_iff A r₂).mp h2
      exact (dvpaReachableR_mem_iff A _).mpr ⟨w1 * w2, map_mul _ _ _⟩
    rw [toComputedSyntacticR_eq_iff A
      (hmul_r _ _ (toComputedSyntacticR A _).rep_mem_reach (toComputedSyntacticR A _).rep_mem_reach)
      (hmul_r _ _ hu_r hv_r)]
    exact dvpaSynEquivBool_mul_congr A
      (toComputedSyntacticR A _).rep_mem_reach hu_r
      (toComputedSyntacticR A _).rep_mem_reach hv_r
      ((dvpaSynEquivBool_symm_reach A hu_r (toComputedSyntacticR A _).rep_mem_reach).mp
        (toComputedSyntacticR_spec A hu_r))
      ((dvpaSynEquivBool_symm_reach A hv_r (toComputedSyntacticR A _).rep_mem_reach).mp
        (toComputedSyntacticR_spec A hv_r))

/-- `computedSyntacticHom A` is surjective on both components `R` and `O`. -/
theorem computedSyntacticHom_surjective {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    (computedSyntacticHom A).Surjective := by
  let _ : FinEnum (Function.End (ComputedSyntacticR A)) := finEnumEnd (ComputedSyntacticR A)
  have hsurjR : Function.Surjective (computedSyntacticHom A).toFunR := by
    intro x
    obtain ⟨w, hw⟩ := (dvpaReachableR_mem_iff A x.rep).mp x.rep_mem_reach
    exact ⟨w, by rw [computedSyntacticHom_toFunR, hw, toComputedSyntacticR_rep]⟩
  refine ⟨hsurjR, ?_⟩
  rintro ⟨f, hf⟩
  have hmem : ∀ g ∈ dvpaReachableOList A,
      ∃ c : Context V, ((computedSyntacticHom A).toFunO c).1 = g := by
    unfold dvpaReachableOList
    refine listClosure_invariant _
      (fun g => ∃ c : Context V, ((computedSyntacticHom A).toFunO c).1 = g)
      (fun L hL g hg => ?_) _ _ (fun g hg => ?_)
    · simp only [List.mem_flatMap, List.mem_map] at hg
      obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hg
      obtain ⟨c₁, rfl⟩ := hL g₁ hg₁
      obtain ⟨c₂, rfl⟩ := hL g₂ hg₂
      exact ⟨c₁ * c₂, by rw [map_mul]; rfl⟩
    · simp only [List.mem_dedup, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hg
      rcases hg with ((rfl | ⟨r, _, rfl⟩) | ⟨r, _, rfl⟩) | ⟨a, ⟨_, ha⟩, b, ⟨_, hb⟩, rfl⟩
      · exact ⟨1, by rw [map_one]; rfl⟩
      · obtain ⟨w, rfl⟩ := hsurjR r
        exact ⟨Context.ofLeft w, by rw [(computedSyntacticHom A).map_leftMul]; rfl⟩
      · obtain ⟨w, rfl⟩ := hsurjR r
        exact ⟨Context.ofRight w, by rw [(computedSyntacticHom A).map_rightMul]; rfl⟩
      · exact ⟨Context.ofCallRet ha hb, by
          unfold computedSyntacticHom
          rw [freeExtHomOfGenerators_callRet _ _ a b ha hb]⟩
  obtain ⟨c, hc⟩ := hmem f hf
  exact ⟨c, Subtype.ext hc⟩

/-- `computedSyntacticExtAlgebra A` recognizes `A.language` via `computedSyntacticHom A` and
accepting predicate `computedSyntacticAccept A`. -/
theorem computedSyntacticHom_recognizes {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    ∀ w : WellMatchedWord V,
      computedSyntacticAccept A ((computedSyntacticHom A).toFunR w) = true ↔
        w.val ∈ A.language := by
  intro w
  rw [computedSyntacticHom_toFunR]
  have h1 := toComputedSyntacticR_spec A ((dvpaReachableR_mem_iff A _).mpr ⟨w, rfl⟩)
  have h0 : ∀ k r₁ r₂, dvpaMooreEquiv A k r₁ r₂ = true → dvpaMooreEquiv A 0 r₁ r₂ = true := by
    intro k
    induction k with
    | zero => intro _ _ h; exact h
    | succ k ih => intro r₁ r₂ h; exact ih r₁ r₂ (dvpaMooreEquiv_mono A k r₁ r₂ h)
  have h0' := h0 _ _ _ h1
  simp only [dvpaMooreEquiv, decide_eq_true_eq] at h0'
  unfold computedSyntacticAccept
  rw [← h0', dvpaExtHom_apply, DVPA.mem_language]
  simp [A.run_wellMatched_singleton w.prop A.q0 A.bot]

/-- Proposition `prop ext alg` (Point 1 of Proposition `prop effectivity`): given a DVPA `A` with
$L = L(A)$, `computedSyntacticExtAlgebra A`, `computedSyntacticHom A`, and
`computedSyntacticAccept A` form a computable isomorphic presentation of $(R_L, O_L)$,
$(\varphi_L, \psi_L)$, and $\varphi_L(L)$ on the canonical finite carrier
`ComputedSyntacticR A ≃ Fin |R_L|`. -/
theorem computedSyntactic_iso {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) :
    ∃ iso : ExtAlgHom (computedSyntacticExtAlgebra A) (syntacticExtAlgebra V A.language),
      Function.Bijective iso.toFunR ∧
      Function.Bijective iso.toFunO ∧
      (computedSyntacticHom A).compExt iso = syntacticHom V A.language ∧
      ∀ x : ComputedSyntacticR A,
        computedSyntacticAccept A x = true ↔
          iso.toFunR x ∈ (syntacticHom V A.language).toFunR ''
            { w : WellMatchedWord V | w.val ∈ A.language } := by
  have hLwm : ∀ w ∈ A.language, WellMatched V w := fun _ hw => A.mem_language_wellMatched hw
  obtain ⟨_, F_L, hFL⟩ := syntacticHom_recognizes hLwm
  have hsyn_rel : ∀ w₁ w₂ : WellMatchedWord V,
      (syntacticHom V A.language).toFunR w₁ = (syntacticHom V A.language).toFunR w₂ →
      ∀ c : Context V, (c.apply w₁).val ∈ A.language ↔ (c.apply w₂).val ∈ A.language := by
    intro w₁ w₂ heq c
    rw [hFL (c.apply w₁), hFL (c.apply w₂), ← (syntacticHom V A.language).map_apply,
      ← (syntacticHom V A.language).map_apply, heq]
  have hrec : RecognizesVia (computedSyntacticExtAlgebra A) (computedSyntacticHom A) A.language :=
    ⟨hLwm, { x | computedSyntacticAccept A x = true },
      fun w => (computedSyntacticHom_recognizes A w).symm⟩
  have hsurj := computedSyntacticHom_surjective A
  obtain ⟨iso, hiso_surj, hcomp⟩ :=
    (RecognizesVia.iff_factors_syntactic hLwm hsurj).mp hrec
  have hinjR : Function.Injective iso.toFunR := by
    intro x₁ x₂ h12
    obtain ⟨w₁, rfl⟩ := hsurj.1 x₁
    obtain ⟨w₂, rfl⟩ := hsurj.1 x₂
    have hs : (syntacticHom V A.language).toFunR w₁ = (syntacticHom V A.language).toFunR w₂ := by
      rw [← hcomp]; exact h12
    rw [computedSyntacticHom_toFunR, computedSyntacticHom_toFunR,
      toComputedSyntacticR_eq_iff A ((dvpaReachableR_mem_iff A _).mpr ⟨w₁, rfl⟩)
        ((dvpaReachableR_mem_iff A _).mpr ⟨w₂, rfl⟩),
      dvpaSynEquivBool_iff_wordEquiv]
    exact hsyn_rel w₁ w₂ hs
  have hinjO : Function.Injective iso.toFunO := by
    intro e₁ e₂ h12
    apply Subtype.ext
    funext x
    apply hinjR
    rw [← iso.map_apply, ← iso.map_apply, h12]
  refine ⟨iso, ⟨hinjR, hiso_surj.1⟩, ⟨hinjO, hiso_surj.2⟩, hcomp, fun x => ?_⟩
  obtain ⟨w, rfl⟩ := hsurj.1 x
  have h1 : iso.toFunR ((computedSyntacticHom A).toFunR w) =
      (syntacticHom V A.language).toFunR w := by
    rw [← hcomp]; rfl
  rw [computedSyntacticHom_recognizes A w, h1]
  constructor
  · intro hw; exact ⟨w, hw, rfl⟩
  · rintro ⟨w', hw', hww'⟩
    have h1 := (hsyn_rel w' w hww' 1).mp (by simpa using hw')
    simpa using h1

end Papers.arxiv_2302_13116
