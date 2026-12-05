module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Zsolt Fazekas, Shinnosuke Seki,
   "Freezing 1-Tag Systems with States", arXiv:2309.02753, https://arxiv.org/abs/2309.02753,
   DOI: https://doi.org/10.4204/EPTCS.386.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02753.Defs
public import Papers.arxiv_2309_02753.NormalForms
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Prod.Lex.Basic

/-!
# Boolean Closure Properties of Fr1TASS Languages

This module formalizes Section 4 (`main.tex:443-468`) of Fazekas and Seki (`arXiv:2309.02753`),
showing that the class of languages accepted by finite Fr1TASS forms a Boolean algebra: it is
closed under intersection, union, and complement.

## Main definitions

* `Fr1TASS.productFr1TASS`: Parallel product Fr1TASS over `WithBot Γ₁ × WithBot Γ₂` ordered
  lexicographically (a canonical linear extension of the product partial order, `main.tex:450`).
* `ordRank`, `tapePotential`: Order-rank potential function decreasing strictly whenever a
  freezing transition modifies a tape cell.
* `ComplState`, `Fr1TASS.complOfTotal`: Complement Fr1TASS (`main.tex:462-468`) using `|Q| + 1`
  sweep-counter copies and a marked start position to detect infinite unchanged-tape loops.

## Main results

* `theorem_closure_inter`: Fr1TASS languages are closed under intersection (`main.tex:446-456`).
* `theorem_closure_union`: Fr1TASS languages are closed under union (`main.tex:446-456`).
* `theorem_closure_compl`: Fr1TASS languages are closed under complement (`main.tex:458-468`).

## References

* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

/-! ### Lexicographic product order and parallel simulation -/

@[instance_reducible]
private def prodLexOrd {β₁ β₂ : Type*} (o₁ : LinearOrder β₁) (o₂ : LinearOrder β₂) :
    LinearOrder (β₁ × β₂) :=
  let : LinearOrder β₁ := o₁
  let : LinearOrder β₂ := o₂
  LinearOrder.lift' toLex (fun _ _ h => congrArg ofLex h)

private theorem prodLexOrd_le {β₁ β₂ : Type*} (o₁ : LinearOrder β₁) (o₂ : LinearOrder β₂)
    {x₁ y₁ : β₁} {x₂ y₂ : β₂} (h₁ : o₁.le x₁ y₁) (h₂ : o₂.le x₂ y₂) :
    (prodLexOrd o₁ o₂).le (x₁, x₂) (y₁, y₂) := by
  let : LinearOrder β₁ := o₁
  let : LinearOrder β₂ := o₂
  change toLex (x₁, x₂) ≤ toLex (y₁, y₂)
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h₁ with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, h₂⟩

namespace Fr1TASS

private theorem toTotalSticky_total {α Γ Q : Type*} (A : Fr1TASS α Γ Q) (s : Option Q)
    (x : WithBot Γ) :
    ∃ s' y, A.toTotalNonErasing.toStickyAccept.delta s x = some (s', some y) := by
  classical
  by_cases hs : s ∈ A.toTotalNonErasing.accept
  · exact ⟨s, x, toStickyAccept_delta_of_mem hs x⟩
  · obtain ⟨s', y, hd⟩ := A.toTotalNonErasing_total s x
    exact ⟨s', y, (toStickyAccept_delta_of_not_mem hs x).trans hd⟩

private theorem toTotalSticky_run_isSome {α Γ Q : Type*} (A : Fr1TASS α Γ Q) {s : Option Q}
    {u : List (WithBot Γ)} (hu : u ≠ []) (n : ℕ) :
    ∃ d, A.toTotalNonErasing.toStickyAccept.run n ⟨s, u⟩ = some d ∧ d.tape.length = u.length := by
  induction n generalizing s u with
  | zero => exact ⟨⟨s, u⟩, rfl, rfl⟩
  | succ n ih =>
    cases u with
    | nil => exact absurd rfl hu
    | cons x rest =>
      obtain ⟨s', y, hd⟩ := A.toTotalSticky_total s x
      have hstep : A.toTotalNonErasing.toStickyAccept.step? ⟨s, x :: rest⟩ =
          some ⟨s', rest ++ [y]⟩ := step?_cons_write hd
      have hne : rest ++ [y] ≠ [] := by simp
      obtain ⟨d, hdrun, hlen⟩ := ih hne
      refine ⟨d, ?_, by simpa [List.length_append] using hlen⟩
      rw [run_succ, hstep, Option.bind_some, hdrun]

/-- Parallel product Fr1TASS simulating `A` and `B` via their total non-erasing sticky-accepting
normal forms, with tape alphabet `WithBot Γ₁ × WithBot Γ₂` ordered lexicographically. -/
noncomputable def productFr1TASS {α Γ₁ Γ₂ Q₁ Q₂ : Type*}
    (A : Fr1TASS α Γ₁ Q₁) (B : Fr1TASS α Γ₂ Q₂)
    (acc : Set (Option Q₁ × Option Q₂)) (accNil : Bool) :
    Fr1TASS α (WithBot Γ₁ × WithBot Γ₂) (Option Q₁ × Option Q₂) where
  ord := prodLexOrd A.toTotalNonErasing.toStickyAccept.ord B.toTotalNonErasing.toStickyAccept.ord
  embed :=
    ⟨fun a => (A.toTotalNonErasing.toStickyAccept.embed a,
               B.toTotalNonErasing.toStickyAccept.embed a),
     fun _ _ h => A.toTotalNonErasing.toStickyAccept.embed.injective (Prod.mk.inj h).1⟩
  start := (A.toTotalNonErasing.toStickyAccept.start, B.toTotalNonErasing.toStickyAccept.start)
  accept := acc
  delta p xy :=
    match A.toTotalNonErasing.toStickyAccept.delta p.1 xy.1,
          B.toTotalNonErasing.toStickyAccept.delta p.2 xy.2 with
    | some (q₁', some y₁), some (q₂', some y₂) => some ((q₁', q₂'), some (y₁, y₂))
    | _, _ => none
  freezing := by
    intro p xy p' uv h
    cases hA : A.toTotalNonErasing.toStickyAccept.delta p.1 xy.1 with
    | none => simp [hA] at h
    | some r₁ =>
      rcases r₁ with ⟨q₁', oy₁⟩
      cases oy₁ with
      | none => simp [hA] at h
      | some y₁ =>
        cases hB : B.toTotalNonErasing.toStickyAccept.delta p.2 xy.2 with
        | none => simp [hA, hB] at h
        | some r₂ =>
          rcases r₂ with ⟨q₂', oy₂⟩
          cases oy₂ with
          | none => simp [hA, hB] at h
          | some y₂ =>
            simp only [hA, hB, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            exact prodLexOrd_le _ _
              (A.toTotalNonErasing.toStickyAccept.freezing p.1 xy.1 q₁' y₁ hA)
              (B.toTotalNonErasing.toStickyAccept.freezing p.2 xy.2 q₂' y₂ hB)
  acceptEmpty := accNil

theorem productFr1TASS_embed {α Γ₁ Γ₂ Q₁ Q₂ : Type*}
    (A : Fr1TASS α Γ₁ Q₁) (B : Fr1TASS α Γ₂ Q₂)
    (acc : Set (Option Q₁ × Option Q₂)) (accNil : Bool) (a : α) :
    (productFr1TASS A B acc accNil).embed a =
      (A.toTotalNonErasing.toStickyAccept.embed a,
       B.toTotalNonErasing.toStickyAccept.embed a) := by rfl

theorem productFr1TASS_start {α Γ₁ Γ₂ Q₁ Q₂ : Type*}
    (A : Fr1TASS α Γ₁ Q₁) (B : Fr1TASS α Γ₂ Q₂)
    (acc : Set (Option Q₁ × Option Q₂)) (accNil : Bool) :
    (productFr1TASS A B acc accNil).start =
      (A.toTotalNonErasing.toStickyAccept.start,
       B.toTotalNonErasing.toStickyAccept.start) := by rfl

theorem productFr1TASS_accept {α Γ₁ Γ₂ Q₁ Q₂ : Type*}
    (A : Fr1TASS α Γ₁ Q₁) (B : Fr1TASS α Γ₂ Q₂)
    (acc : Set (Option Q₁ × Option Q₂)) (accNil : Bool) :
    (productFr1TASS A B acc accNil).accept = acc := by rfl

theorem productFr1TASS_acceptEmpty {α Γ₁ Γ₂ Q₁ Q₂ : Type*}
    (A : Fr1TASS α Γ₁ Q₁) (B : Fr1TASS α Γ₂ Q₂)
    (acc : Set (Option Q₁ × Option Q₂)) (accNil : Bool) :
    (productFr1TASS A B acc accNil).acceptEmpty = accNil := by rfl

theorem productFr1TASS_delta {α Γ₁ Γ₂ Q₁ Q₂ : Type*}
    (A : Fr1TASS α Γ₁ Q₁) (B : Fr1TASS α Γ₂ Q₂)
    (acc : Set (Option Q₁ × Option Q₂)) (accNil : Bool)
    (p : Option Q₁ × Option Q₂) (xy : WithBot Γ₁ × WithBot Γ₂) :
    (productFr1TASS A B acc accNil).delta p xy =
      match A.toTotalNonErasing.toStickyAccept.delta p.1 xy.1,
            B.toTotalNonErasing.toStickyAccept.delta p.2 xy.2 with
      | some (q₁', some y₁), some (q₂', some y₂) => some ((q₁', q₂'), some (y₁, y₂))
      | _, _ => none := by rfl

private theorem productFr1TASS_run_zip {α Γ₁ Γ₂ Q₁ Q₂ : Type*}
    (A : Fr1TASS α Γ₁ Q₁) (B : Fr1TASS α Γ₂ Q₂)
    (acc : Set (Option Q₁ × Option Q₂)) (accNil : Bool) (n : ℕ) :
    ∀ {q₁ q₂} {u₁ u₂}, u₁.length = u₂.length → ∀ {d₁ d₂},
      A.toTotalNonErasing.toStickyAccept.run n ⟨q₁, u₁⟩ = some d₁ →
      B.toTotalNonErasing.toStickyAccept.run n ⟨q₂, u₂⟩ = some d₂ →
      (productFr1TASS A B acc accNil).run n ⟨(q₁, q₂), u₁.zip u₂⟩ =
        some ⟨(d₁.state, d₂.state), d₁.tape.zip d₂.tape⟩ := by
  induction n with
  | zero =>
    intro q₁ q₂ u₁ u₂ _ d₁ d₂ h1 h2
    simp only [run_zero, Option.some.injEq] at h1 h2 ⊢
    subst h1 h2
    rfl
  | succ n ih =>
    intro q₁ q₂ u₁ u₂ hlen d₁ d₂ h1 h2
    cases u₁ with
    | nil =>
      simp only [run_succ, step?_nil, Option.bind_none] at h1
      exact nomatch h1
    | cons x₁ r₁ =>
      cases u₂ with
      | nil => simp at hlen
      | cons x₂ r₂ =>
        have hrlen : r₁.length = r₂.length := by simpa using hlen
        obtain ⟨q₁', y₁, hd₁⟩ := A.toTotalSticky_total q₁ x₁
        obtain ⟨q₂', y₂, hd₂⟩ := B.toTotalSticky_total q₂ x₂
        have hs1 : A.toTotalNonErasing.toStickyAccept.step? ⟨q₁, x₁ :: r₁⟩ =
            some ⟨q₁', r₁ ++ [y₁]⟩ := step?_cons_write hd₁
        have hs2 : B.toTotalNonErasing.toStickyAccept.step? ⟨q₂, x₂ :: r₂⟩ =
            some ⟨q₂', r₂ ++ [y₂]⟩ := step?_cons_write hd₂
        rw [run_succ, hs1, Option.bind_some] at h1
        rw [run_succ, hs2, Option.bind_some] at h2
        have hdC : (productFr1TASS A B acc accNil).delta (q₁, q₂) (x₁, x₂) =
            some ((q₁', q₂'), some (y₁, y₂)) := by
          simp [productFr1TASS, hd₁, hd₂]
        have hsC : (productFr1TASS A B acc accNil).step? ⟨(q₁, q₂), (x₁ :: r₁).zip (x₂ :: r₂)⟩ =
            some ⟨(q₁', q₂'), (r₁ ++ [y₁]).zip (r₂ ++ [y₂])⟩ := by
          rw [List.zip_cons_cons, step?_cons_write hdC, List.zip_append hrlen]
          rfl
        rw [run_succ, hsC, Option.bind_some]
        exact ih (by simp [hrlen]) h1 h2

private theorem productFr1TASS_initial_eq_zip {α Γ₁ Γ₂ Q₁ Q₂ : Type*}
    (A : Fr1TASS α Γ₁ Q₁) (B : Fr1TASS α Γ₂ Q₂)
    (acc : Set (Option Q₁ × Option Q₂)) (accNil : Bool) (w : List α) :
    (productFr1TASS A B acc accNil).initial w =
      ⟨(A.toTotalNonErasing.toStickyAccept.start, B.toTotalNonErasing.toStickyAccept.start),
       (w.map A.toTotalNonErasing.toStickyAccept.embed).zip
         (w.map B.toTotalNonErasing.toStickyAccept.embed)⟩ := by
  simp only [initial_eq, productFr1TASS, Config.mk.injEq, true_and]
  induction w with
  | nil => rfl
  | cons a rest ih => simp [ih]; rfl

/-- Exact language equality for the intersection `productFr1TASS`. -/
theorem productFr1TASS_langAS_inter {α Γ₁ Γ₂ Q₁ Q₂ : Type*}
    (A : Fr1TASS α Γ₁ Q₁) (B : Fr1TASS α Γ₂ Q₂) :
    (productFr1TASS A B
      { p | p.1 ∈ A.toTotalNonErasing.toStickyAccept.accept ∧
            p.2 ∈ B.toTotalNonErasing.toStickyAccept.accept }
      (@decide (([] : List α) ∈ A.langAS ∧ ([] : List α) ∈ B.langAS)
        (Classical.propDecidable _))).langAS =
    A.langAS ⊓ B.langAS := by
  classical
  let A' := A.toTotalNonErasing.toStickyAccept
  let B' := B.toTotalNonErasing.toStickyAccept
  have hA' : A'.langAS = A.langAS := by
    rw [toStickyAccept_langAS, toTotalNonErasing_langAS]
  have hB' : B'.langAS = B.langAS := by
    rw [toStickyAccept_langAS, toTotalNonErasing_langAS]
  let acc : Set (Option Q₁ × Option Q₂) :=
    { p | p.1 ∈ A'.accept ∧ p.2 ∈ B'.accept }
  let accNil :=
    @decide (([] : List α) ∈ A.langAS ∧ ([] : List α) ∈ B.langAS) (Classical.propDecidable _)
  let C := productFr1TASS A B acc accNil
  refine Language.ext fun w => ?_
  rw [mem_langAS]
  change C.AcceptsAS w ↔ w ∈ A.langAS ∧ w ∈ B.langAS
  cases w with
  | nil =>
    rw [acceptsAS_nil_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact @of_decide_eq_true _ (Classical.propDecidable _) h
      · exact ⟨hA' ▸ (by rw [mem_langAS, acceptsAS_nil_iff]; exact Or.inr h1),
               hB' ▸ (by rw [mem_langAS, acceptsAS_nil_iff]; exact Or.inr h2)⟩
    · intro h
      exact Or.inl (@decide_eq_true _ (Classical.propDecidable _) h)
  | cons a rest =>
    have hw : a :: rest ≠ [] := List.cons_ne_nil _ _
    rw [acceptsAS_of_ne_nil hw, ← hA', ← hB', mem_langAS, mem_langAS,
      acceptsAS_of_ne_nil hw, acceptsAS_of_ne_nil hw]
    constructor
    · rintro ⟨⟨qf₁, qf₂⟩, ⟨hq₁, hq₂⟩, v, hsteps⟩
      obtain ⟨n, hn⟩ := exists_run_of_steps hsteps
      obtain ⟨d₁, hd₁, _⟩ := A.toTotalSticky_run_isSome (s := A'.start)
        (u := (a :: rest).map A'.embed) (by simp) n
      obtain ⟨d₂, hd₂, _⟩ := B.toTotalSticky_run_isSome (s := B'.start)
        (u := (a :: rest).map B'.embed) (by simp) n
      have hCrun := productFr1TASS_run_zip A B acc accNil n (by simp) hd₁ hd₂
      rw [← productFr1TASS_initial_eq_zip] at hCrun
      rw [hCrun, Option.some.injEq] at hn
      have hst : (d₁.state, d₂.state) = (qf₁, qf₂) := congrArg Config.state hn
      rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
      exact ⟨⟨d₁.state, hq₁, d₁.tape, steps_of_run hd₁⟩,
             ⟨d₂.state, hq₂, d₂.tape, steps_of_run hd₂⟩⟩
    · rintro ⟨⟨qf₁, hq₁, v₁, hst₁⟩, ⟨qf₂, hq₂, v₂, hst₂⟩⟩
      obtain ⟨n₁, hn₁⟩ := exists_run_of_steps hst₁
      obtain ⟨n₂, hn₂⟩ := exists_run_of_steps hst₂
      let N := max n₁ n₂
      have hv₁_ne : v₁ ≠ [] := by
        obtain ⟨d₁, hd₁, hlen₁⟩ := A.toTotalSticky_run_isSome (s := A'.start)
          (u := (a :: rest).map A'.embed) (by simp) n₁
        have heq : d₁ = ⟨qf₁, v₁⟩ := Option.some.inj (hd₁.symm.trans hn₁)
        subst heq
        intro hnil
        simp [hnil] at hlen₁
      have hv₂_ne : v₂ ≠ [] := by
        obtain ⟨d₂, hd₂, hlen₂⟩ := B.toTotalSticky_run_isSome (s := B'.start)
          (u := (a :: rest).map B'.embed) (by simp) n₂
        have heq : d₂ = ⟨qf₂, v₂⟩ := Option.some.inj (hd₂.symm.trans hn₂)
        subst heq
        intro hnil
        simp [hnil] at hlen₂
      have hq₁' : qf₁ ∈ A.toTotalNonErasing.accept := (toStickyAccept_accept _).symm ▸ hq₁
      have hq₂' : qf₂ ∈ B.toTotalNonErasing.accept := (toStickyAccept_accept _).symm ▸ hq₂
      obtain ⟨v₁', hv₁', _⟩ := toStickyAccept_run_mem_accept (A := A.toTotalNonErasing) hq₁' hv₁_ne
        (N - n₁)
      obtain ⟨v₂', hv₂', _⟩ := toStickyAccept_run_mem_accept (A := B.toTotalNonErasing) hq₂' hv₂_ne
        (N - n₂)
      have hN₁ : A'.run N (A'.initial (a :: rest)) = some ⟨qf₁, v₁'⟩ := by
        have heq : N = n₁ + (N - n₁) := by omega
        rw [heq, run_add, hn₁, Option.bind_some]
        exact hv₁'
      have hN₂ : B'.run N (B'.initial (a :: rest)) = some ⟨qf₂, v₂'⟩ := by
        have heq : N = n₂ + (N - n₂) := by omega
        rw [heq, run_add, hn₂, Option.bind_some]
        exact hv₂'
      have hCrun := productFr1TASS_run_zip A B acc accNil N (by simp) hN₁ hN₂
      rw [← productFr1TASS_initial_eq_zip] at hCrun
      exact ⟨(qf₁, qf₂), ⟨hq₁, hq₂⟩, v₁'.zip v₂', steps_of_run hCrun⟩

/-- **Theorem (Intersection, `main.tex:446-456`)**: The class of languages accepted by finite
Fr1TASS is closed under intersection. -/
theorem theorem_closure_inter {α : Type} {L₁ L₂ : Language α}
    (h₁ : IsFr1TASSLang L₁) (h₂ : IsFr1TASSLang L₂) :
    IsFr1TASSLang (L₁ ⊓ L₂) := by
  classical
  rw [isFr1TASSLang_iff] at h₁ h₂ ⊢
  obtain ⟨Γ₁, Q₁, hΓ₁, hQ₁, A, rfl⟩ := h₁
  obtain ⟨Γ₂, Q₂, hΓ₂, hQ₂, B, rfl⟩ := h₂
  have hΓf : Finite (WithBot Γ₁ × WithBot Γ₂) := by
    have : Finite (WithBot Γ₁) := Finite.of_equiv (Option Γ₁) (Equiv.refl _)
    have : Finite (WithBot Γ₂) := Finite.of_equiv (Option Γ₂) (Equiv.refl _)
    infer_instance
  exact ⟨WithBot Γ₁ × WithBot Γ₂, Option Q₁ × Option Q₂, hΓf, inferInstance, _,
    productFr1TASS_langAS_inter A B⟩

/-- **Theorem (Union, `main.tex:446-456`)**: The class of languages accepted by finite Fr1TASS is
closed under union. -/
theorem theorem_closure_union {α : Type} {L₁ L₂ : Language α}
    (h₁ : IsFr1TASSLang L₁) (h₂ : IsFr1TASSLang L₂) :
    IsFr1TASSLang (L₁ + L₂) := by
  classical
  rw [isFr1TASSLang_iff] at h₁ h₂ ⊢
  obtain ⟨Γ₁, Q₁, hΓ₁, hQ₁, A, rfl⟩ := h₁
  obtain ⟨Γ₂, Q₂, hΓ₂, hQ₂, B, rfl⟩ := h₂
  let A' := A.toTotalNonErasing.toStickyAccept
  let B' := B.toTotalNonErasing.toStickyAccept
  have hA' : A'.langAS = A.langAS := by
    rw [toStickyAccept_langAS, toTotalNonErasing_langAS]
  have hB' : B'.langAS = B.langAS := by
    rw [toStickyAccept_langAS, toTotalNonErasing_langAS]
  let acc : Set (Option Q₁ × Option Q₂) :=
    { p | p.1 ∈ A'.accept ∨ p.2 ∈ B'.accept }
  let accNil := decide (([] : List α) ∈ A.langAS ∨ ([] : List α) ∈ B.langAS)
  let C := productFr1TASS A B acc accNil
  have hΓf : Finite (WithBot Γ₁ × WithBot Γ₂) := by
    have : Finite (WithBot Γ₁) := Finite.of_equiv (Option Γ₁) (Equiv.refl _)
    have : Finite (WithBot Γ₂) := Finite.of_equiv (Option Γ₂) (Equiv.refl _)
    infer_instance
  refine ⟨WithBot Γ₁ × WithBot Γ₂, Option Q₁ × Option Q₂, hΓf, inferInstance, C, ?_⟩
  refine Language.ext fun w => ?_
  rw [mem_langAS, Language.mem_add]
  cases w with
  | nil =>
    rw [acceptsAS_nil_iff]
    constructor
    · rintro (h | (h1 | h2))
      · exact of_decide_eq_true h
      · exact Or.inl (hA' ▸ (by rw [mem_langAS, acceptsAS_nil_iff]; exact Or.inr h1))
      · exact Or.inr (hB' ▸ (by rw [mem_langAS, acceptsAS_nil_iff]; exact Or.inr h2))
    · intro h
      exact Or.inl (decide_eq_true h)
  | cons a rest =>
    have hw : a :: rest ≠ [] := List.cons_ne_nil _ _
    rw [acceptsAS_of_ne_nil hw, ← hA', ← hB', mem_langAS, mem_langAS,
      acceptsAS_of_ne_nil hw, acceptsAS_of_ne_nil hw]
    constructor
    · rintro ⟨⟨qf₁, qf₂⟩, hq, v, hsteps⟩
      obtain ⟨n, hn⟩ := exists_run_of_steps hsteps
      obtain ⟨d₁, hd₁, _⟩ := A.toTotalSticky_run_isSome (s := A'.start)
        (u := (a :: rest).map A'.embed) (by simp) n
      obtain ⟨d₂, hd₂, _⟩ := B.toTotalSticky_run_isSome (s := B'.start)
        (u := (a :: rest).map B'.embed) (by simp) n
      have hCrun := productFr1TASS_run_zip A B acc accNil n (by simp) hd₁ hd₂
      rw [← productFr1TASS_initial_eq_zip] at hCrun
      rw [hCrun, Option.some.injEq] at hn
      have hst : (d₁.state, d₂.state) = (qf₁, qf₂) := congrArg Config.state hn
      rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
      rcases hq with hq₁ | hq₂
      · exact Or.inl ⟨d₁.state, hq₁, d₁.tape, steps_of_run hd₁⟩
      · exact Or.inr ⟨d₂.state, hq₂, d₂.tape, steps_of_run hd₂⟩
    · rintro (⟨qf₁, hq₁, v₁, hst₁⟩ | ⟨qf₂, hq₂, v₂, hst₂⟩)
      · obtain ⟨n, hn₁⟩ := exists_run_of_steps hst₁
        obtain ⟨d₂, hd₂, _⟩ := B.toTotalSticky_run_isSome (s := B'.start)
          (u := (a :: rest).map B'.embed) (by simp) n
        have hCrun := productFr1TASS_run_zip A B acc accNil n (by simp) hn₁ hd₂
        rw [← productFr1TASS_initial_eq_zip] at hCrun
        exact ⟨(qf₁, d₂.state), Or.inl hq₁, v₁.zip d₂.tape, steps_of_run hCrun⟩
      · obtain ⟨n, hn₂⟩ := exists_run_of_steps hst₂
        obtain ⟨d₁, hd₁, _⟩ := A.toTotalSticky_run_isSome (s := A'.start)
          (u := (a :: rest).map A'.embed) (by simp) n
        have hCrun := productFr1TASS_run_zip A B acc accNil n (by simp) hd₁ hn₂
        rw [← productFr1TASS_initial_eq_zip] at hCrun
        exact ⟨(d₁.state, qf₂), Or.inr hq₂, d₁.tape.zip v₂, steps_of_run hCrun⟩

end Fr1TASS

/-! ### Freezing rank potential and complement construction (`main.tex:458-468`) -/

/-- Order rank of `x : Γ`, defined as the number of strictly smaller symbols in `(Γ, ord)`. -/
def ordRank {Γ : Type*} [Fintype Γ] (ord : LinearOrder Γ) (x : Γ) : ℕ :=
  let : LinearOrder Γ := ord
  (Finset.univ.filter (fun y : Γ => y < x)).card

/-- Freezing potential of a tape `u : List Γ`, summing `ordRank` across all cells. -/
def tapePotential {Γ : Type*} [Fintype Γ] (ord : LinearOrder Γ) (u : List Γ) : ℕ :=
  (u.map (ordRank ord)).sum

theorem ordRank_lt_card {Γ : Type*} [Fintype Γ] (ord : LinearOrder Γ) (x : Γ) :
    ordRank ord x < Fintype.card Γ := by
  let : LinearOrder Γ := ord
  change (Finset.univ.filter (fun y : Γ => y < x)).card < Finset.univ.card
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨x, Finset.mem_univ x, by simp⟩

theorem ordRank_le_of_le {Γ : Type*} [Fintype Γ] (ord : LinearOrder Γ) {y x : Γ}
    (h : ord.le y x) : ordRank ord y ≤ ordRank ord x := by
  let : LinearOrder Γ := ord
  change (Finset.univ.filter (fun z : Γ => z < y)).card ≤
    (Finset.univ.filter (fun z : Γ => z < x)).card
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact lt_of_lt_of_le hz h

theorem ordRank_lt_of_lt {Γ : Type*} [Fintype Γ] (ord : LinearOrder Γ) {y x : Γ}
    (h : ord.lt y x) : ordRank ord y < ordRank ord x := by
  let : LinearOrder Γ := ord
  change (Finset.univ.filter (fun z : Γ => z < y)).card <
    (Finset.univ.filter (fun z : Γ => z < x)).card
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨y, by simp [h], by simp⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact lt_trans hz h

theorem tapePotential_le_mul {Γ : Type*} [Fintype Γ] (ord : LinearOrder Γ) (u : List Γ) :
    tapePotential ord u ≤ u.length * Fintype.card Γ := by
  induction u with
  | nil => simp [tapePotential]
  | cons x rest ih =>
    have hx := Nat.le_of_lt (ordRank_lt_card ord x)
    simp only [tapePotential, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have hmul : (rest.length + 1) * Fintype.card Γ =
        rest.length * Fintype.card Γ + Fintype.card Γ := Nat.succ_mul _ _
    omega

theorem tapePotential_append {Γ : Type*} [Fintype Γ] (ord : LinearOrder Γ) (u v : List Γ) :
    tapePotential ord (u ++ v) = tapePotential ord u + tapePotential ord v := by
  simp [tapePotential]

theorem tapePotential_cons {Γ : Type*} [Fintype Γ] (ord : LinearOrder Γ) (x : Γ) (u : List Γ) :
    tapePotential ord (x :: u) = ordRank ord x + tapePotential ord u := by
  simp [tapePotential]

/-- State space of the complement Fr1TASS (`main.tex:462-468`). -/
inductive ComplState (Q : Type*) (N : ℕ) where
  | init
  | sim (q : Q) (k : Fin (N + 1)) (changed : Bool)
  | acc
  deriving DecidableEq

/-- Equivalence witnessing finiteness of `ComplState Q N`. -/
def complStateEquiv (Q : Type*) (N : ℕ) :
    ComplState Q N ≃ Option (Option (Q × Fin (N + 1) × Bool)) where
  toFun
    | .init => none
    | .acc => some none
    | .sim q k ch => some (some (q, k, ch))
  invFun
    | none => .init
    | some none => .acc
    | some (some (q, k, ch)) => .sim q k ch
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with _ | (_ | ⟨_, _, _⟩) <;> rfl

instance {Q : Type*} {N : ℕ} [Finite Q] : Finite (ComplState Q N) :=
  Finite.of_equiv _ (complStateEquiv Q N).symm

namespace Fr1TASS

/-- Complement Fr1TASS constructed from a total non-erasing Fr1TASS `B` (`main.tex:462-468`).
Marks cell 0 with `false` on the initial step, tracks whether each sweep modifies any cell,
halts (rejects) if `B` ever reaches `B.accept`, and transitions to the unique accepting state
`ComplState.acc` upon observing `|Q'|` consecutive completely unchanged sweeps (which by
pigeonhole witnesses an infinite rejecting loop of `B`). -/
noncomputable def complOfTotal {α Γ' Q' : Type*} [Fintype Q'] (B : Fr1TASS α Γ' Q') :
    Fr1TASS α (Bool × Γ') (ComplState Q' (Fintype.card Q')) where
  ord := prodLexOrd inferInstance B.ord
  embed := ⟨fun a => (true, B.embed a), fun _ _ h => B.embed.injective (Prod.mk.inj h).2⟩
  start := .init
  accept := {.acc}
  delta s bx := by
    classical
    let N := Fintype.card Q'
    exact match s, bx with
    | .init, (true, x) =>
      if B.start ∈ B.accept then none
      else match B.delta B.start x with
        | some (q₁, some y) => some (.sim q₁ ⟨0, Nat.zero_lt_succ N⟩ true, some (false, y))
        | _ => none
    | .sim q k ch, (true, x) =>
      if q ∈ B.accept then none
      else match B.delta q x with
        | some (q', some y) =>
          some (.sim q' k (ch || @decide (y ≠ x) (Classical.propDecidable _)), some (true, y))
        | _ => none
    | .sim q k ch, (false, x) =>
      if q ∈ B.accept then none
      else if ch then
        match B.delta q x with
        | some (q', some y) =>
          some (.sim q' ⟨0, Nat.zero_lt_succ N⟩ (@decide (y ≠ x) (Classical.propDecidable _)),
            some (false, y))
        | _ => none
      else if hk : k.val < N then
        match B.delta q x with
        | some (q', some y) =>
          some (.sim q' ⟨k.val + 1, Nat.succ_lt_succ hk⟩
            (@decide (y ≠ x) (Classical.propDecidable _)), some (false, y))
        | _ => none
      else
        some (.acc, some (false, x))
    | _, _ => none
  freezing := by
    classical
    intro s bx s' by' h
    rcases bx with ⟨b, x⟩
    cases s with
    | acc => simp at h
    | init =>
      cases b with
      | false => simp at h
      | true =>
        dsimp only at h
        by_cases hacc : B.start ∈ B.accept
        · simp [hacc] at h
        · simp only [hacc, ↓reduceIte] at h
          cases hd : B.delta B.start x with
          | none => simp [hd] at h
          | some r =>
            rcases r with ⟨q₁, oy⟩
            cases oy with
            | none => simp [hd] at h
            | some y =>
              simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              let : LinearOrder Γ' := B.ord
              change toLex (false, y) ≤ toLex (true, x)
              exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by dsimp only; decide))
    | sim q k ch =>
      cases b with
      | true =>
        dsimp only at h
        by_cases hacc : q ∈ B.accept
        · simp [hacc] at h
        · simp only [hacc, ↓reduceIte] at h
          cases hd : B.delta q x with
          | none => simp [hd] at h
          | some r =>
            rcases r with ⟨q', oy⟩
            cases oy with
            | none => simp [hd] at h
            | some y =>
              simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              exact prodLexOrd_le inferInstance B.ord le_rfl (B.freezing q x q' y hd)
      | false =>
        dsimp only at h
        by_cases hacc : q ∈ B.accept
        · simp [hacc] at h
        · simp only [hacc, ↓reduceIte] at h
          cases ch with
          | true =>
            simp only [↓reduceIte] at h
            cases hd : B.delta q x with
            | none => simp [hd] at h
            | some r =>
              rcases r with ⟨q', oy⟩
              cases oy with
              | none => simp [hd] at h
              | some y =>
                simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, rfl⟩
                exact prodLexOrd_le inferInstance B.ord le_rfl (B.freezing q x q' y hd)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            by_cases hk : k.val < Fintype.card Q'
            · simp only [hk, ↓reduceDIte] at h
              cases hd : B.delta q x with
              | none => simp [hd] at h
              | some r =>
                rcases r with ⟨q', oy⟩
                cases oy with
                | none => simp [hd] at h
                | some y =>
                  simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, rfl⟩
                  exact prodLexOrd_le inferInstance B.ord le_rfl (B.freezing q x q' y hd)
            · simp only [hk, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              exact prodLexOrd_le inferInstance B.ord le_rfl (B.ord.le_refl x)
  acceptEmpty := @decide (([] : List α) ∉ B.langAS) (Classical.propDecidable _)

theorem complOfTotal_embed {α Γ' Q' : Type*} [Fintype Q'] (B : Fr1TASS α Γ' Q') (a : α) :
    (complOfTotal B).embed a = (true, B.embed a) := by rfl

theorem complOfTotal_start {α Γ' Q' : Type*} [Fintype Q'] (B : Fr1TASS α Γ' Q') :
    (complOfTotal B).start = .init := by rfl

theorem complOfTotal_accept {α Γ' Q' : Type*} [Fintype Q'] (B : Fr1TASS α Γ' Q') :
    (complOfTotal B).accept = {.acc} := by rfl

theorem complOfTotal_acceptEmpty {α Γ' Q' : Type*} [Fintype Q'] (B : Fr1TASS α Γ' Q') :
    (complOfTotal B).acceptEmpty =
      @decide (([] : List α) ∉ B.langAS) (Classical.propDecidable _) := by rfl

theorem complOfTotal_delta_acc {α Γ' Q' : Type*} [Fintype Q'] (B : Fr1TASS α Γ' Q')
    (bx : Bool × Γ') : (complOfTotal B).delta .acc bx = none := by
  cases bx; rfl

theorem complOfTotal_delta_init_false {α Γ' Q' : Type*} [Fintype Q'] (B : Fr1TASS α Γ' Q')
    (x : Γ') : (complOfTotal B).delta .init (false, x) = none := by rfl

theorem complOfTotal_delta_init_true {α Γ' Q' : Type*} [Fintype Q'] (B : Fr1TASS α Γ' Q')
    (x : Γ') :
    (complOfTotal B).delta .init (true, x) =
      @ite _ (B.start ∈ B.accept) (Classical.propDecidable _) none
        (match B.delta B.start x with
        | some (q₁, some y) =>
          some (.sim q₁ ⟨0, Nat.zero_lt_succ (Fintype.card Q')⟩ true, some (false, y))
        | _ => none) := by rfl

theorem complOfTotal_delta_sim_true {α Γ' Q' : Type*} [Fintype Q'] (B : Fr1TASS α Γ' Q')
    (q : Q') (k : Fin (Fintype.card Q' + 1)) (ch : Bool) (x : Γ') :
    (complOfTotal B).delta (.sim q k ch) (true, x) =
      @ite _ (q ∈ B.accept) (Classical.propDecidable _) none
        (match B.delta q x with
        | some (q', some y) =>
          some (.sim q' k (ch || @decide (y ≠ x) (Classical.propDecidable _)), some (true, y))
        | _ => none) := by rfl

theorem complOfTotal_delta_sim_false {α Γ' Q' : Type*} [Fintype Q'] (B : Fr1TASS α Γ' Q')
    (q : Q') (k : Fin (Fintype.card Q' + 1)) (ch : Bool) (x : Γ') :
    (complOfTotal B).delta (.sim q k ch) (false, x) =
      @ite _ (q ∈ B.accept) (Classical.propDecidable _) none
        (if ch then
          match B.delta q x with
          | some (q', some y) =>
            some (.sim q' ⟨0, Nat.zero_lt_succ (Fintype.card Q')⟩
              (@decide (y ≠ x) (Classical.propDecidable _)), some (false, y))
          | _ => none
        else if hk : k.val < Fintype.card Q' then
          match B.delta q x with
          | some (q', some y) =>
            some (.sim q' ⟨k.val + 1, Nat.succ_lt_succ hk⟩
              (@decide (y ≠ x) (Classical.propDecidable _)), some (false, y))
          | _ => none
        else
          some (.acc, some (false, x))) := by rfl

/-- Periodic-run lemma: if a deterministic run repeats a configuration after `P > 0` steps
starting at step `t₀`, and never visits `B.accept` before `t₀ + P`, then it never visits
`B.accept` at any step `t : ℕ`. -/
private theorem run_periodic_avoids_accept {α Γ' Q' : Type*} (B : Fr1TASS α Γ' Q')
    {c₀ c₁ : Config Q' Γ'} {t₀ P : ℕ} (hP : 0 < P)
    (ht0 : B.run t₀ c₀ = some c₁)
    (hper : B.run (t₀ + P) c₀ = some c₁)
    (havoid : ∀ t < t₀ + P, ∀ c, B.run t c₀ = some c → c.state ∉ B.accept) :
    ∀ t c, B.run t c₀ = some c → c.state ∉ B.accept := by
  have hloop : ∀ q : ℕ, B.run (t₀ + q * P) c₀ = some c₁ := by
    intro q
    induction q with
    | zero => simpa using ht0
    | succ q ih =>
      have hstep : B.run P c₁ = some c₁ := by
        rw [run_add, ht0, Option.bind_some] at hper
        exact hper
      have heq : t₀ + (q + 1) * P = (t₀ + q * P) + P := by rw [Nat.succ_mul, Nat.add_assoc]
      rw [heq, run_add, ih, Option.bind_some, hstep]
  intro t c ht
  by_cases hlt : t < t₀ + P
  · exact havoid t hlt c ht
  · have hge : t₀ ≤ t := by omega
    let d := t - t₀
    let q := d / P
    let r := d % P
    have hr : r < P := Nat.mod_lt d hP
    have hdecomp : t = (t₀ + q * P) + r := by
      have hdiv := Nat.div_add_mod d P
      have hcomm : q * P + r = d := by rw [Nat.mul_comm]; exact hdiv
      omega
    rw [hdecomp, run_add, hloop q, Option.bind_some] at ht
    have ht' : B.run (t₀ + r) c₀ = some c := by
      rw [run_add, ht0, Option.bind_some, ht]
    exact havoid (t₀ + r) (by omega) c ht'

/-- Simulating `suf.length` interior (unmarked) cells of `complOfTotal B` in lockstep with `B`,
tracking `changed` and `tapePotential`. -/
private theorem complOfTotal_interior_steps {α Γ' Q' : Type*} [Fintype Γ'] [Fintype Q']
    (B : Fr1TASS α Γ' Q')
    (htot : ∀ q x, ∃ q' y, B.delta q x = some (q', some y))
    (suf pre : List Γ') (y₀ : Γ') :
    ∀ (q : Q') (k : Fin (Fintype.card Q' + 1)) (ch : Bool),
      (∀ j < suf.length, ∀ d, B.run j ⟨q, suf ++ y₀ :: pre⟩ = some d → d.state ∉ B.accept) →
      ∃ (q' : Q') (suf' : List Γ') (ch' : Bool),
        suf'.length = suf.length ∧
        B.run suf.length ⟨q, suf ++ y₀ :: pre⟩ = some ⟨q', y₀ :: (pre ++ suf')⟩ ∧
        (complOfTotal B).run suf.length
          ⟨.sim q k ch, suf.map (true, ·) ++ (false, y₀) :: pre.map (true, ·)⟩ =
          some ⟨.sim q' k ch', (false, y₀) :: (pre ++ suf').map (true, ·)⟩ ∧
        (∀ j ≤ suf.length, ∀ d,
          (complOfTotal B).run j
            ⟨.sim q k ch, suf.map (true, ·) ++ (false, y₀) :: pre.map (true, ·)⟩ = some d →
            d.state ≠ .acc) ∧
        tapePotential B.ord suf' ≤ tapePotential B.ord suf ∧
        (ch = true → ch' = true) ∧
        (ch = false → ch' = false → suf' = suf) ∧
        (ch = false → ch' = true → tapePotential B.ord suf' < tapePotential B.ord suf) := by
  classical
  induction suf generalizing pre with
  | nil =>
    intro q k ch _
    refine ⟨q, [], ch, rfl, by simp, by simp, ?_, le_rfl, id, fun _ _ => rfl, fun h1 h2 => by
      simp [h1] at h2⟩
    intro j hj d hd
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp only [run_zero, Option.some.injEq] at hd
    subst hd
    intro h; cases h
  | cons x rest ih =>
    intro q k ch havoid
    have hq_not : q ∉ B.accept := havoid 0 (by simp) ⟨q, (x :: rest) ++ y₀ :: pre⟩ rfl
    obtain ⟨q₁, y, hdB⟩ := htot q x
    have hstepB : B.step? ⟨q, x :: (rest ++ y₀ :: pre)⟩ =
        some ⟨q₁, rest ++ y₀ :: (pre ++ [y])⟩ := by
      simpa [List.append_assoc] using step?_cons_write (M := B) (rest := rest ++ y₀ :: pre) hdB
    let ch₁ : Bool := ch || decide (y ≠ x)
    have hdC : (complOfTotal B).delta (.sim q k ch) (true, x) =
        some (.sim q₁ k ch₁, some (true, y)) := by
      simp [complOfTotal, hq_not, hdB, ch₁]
    have hstepC : (complOfTotal B).step?
        ⟨.sim q k ch, (true, x) :: (rest.map (true, ·) ++ (false, y₀) :: pre.map (true, ·))⟩ =
        some ⟨.sim q₁ k ch₁, rest.map (true, ·) ++
          (false, y₀) :: (pre ++ [y]).map (true, ·)⟩ := by
      simpa [List.append_assoc] using
        step?_cons_write (M := complOfTotal B)
          (rest := rest.map (true, ·) ++ (false, y₀) :: pre.map (true, ·)) hdC
    have havoid' : ∀ j < rest.length, ∀ d,
        B.run j ⟨q₁, rest ++ y₀ :: (pre ++ [y])⟩ = some d → d.state ∉ B.accept := by
      intro j hj d hd
      apply havoid (j + 1) (by simpa using Nat.succ_lt_succ hj) d
      rw [run_succ, List.cons_append, hstepB, Option.bind_some]
      exact hd
    obtain ⟨q', rest', ch', hlen', hrunB', hrunC', hne', hpot', hchT', hchF', hchLt'⟩ :=
      ih (pre ++ [y]) q₁ k ch₁ havoid'
    have hle_yx : B.ord.le y x := B.freezing q x q₁ y hdB
    have hrank_le : ordRank B.ord y ≤ ordRank B.ord x := ordRank_le_of_le B.ord hle_yx
    refine ⟨q', y :: rest', ch', by simp [hlen'], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_cons, run_succ, List.cons_append, hstepB, Option.bind_some]
      simpa [List.append_assoc] using hrunB'
    · rw [List.length_cons, run_succ, List.map_cons, List.cons_append, hstepC, Option.bind_some]
      simpa [List.append_assoc] using hrunC'
    · intro j hj d hd
      cases j with
      | zero =>
        simp only [run_zero, Option.some.injEq] at hd
        subst hd
        intro h; cases h
      | succ j' =>
        rw [run_succ, List.map_cons, List.cons_append, hstepC, Option.bind_some] at hd
        exact hne' j' (Nat.le_of_succ_le_succ hj) d hd
    · simp only [tapePotential_cons]
      omega
    · intro hch
      have : ch₁ = true := by simp [ch₁, hch]
      exact hchT' this
    · intro hch hch'
      by_cases hyx : y = x
      · subst hyx
        have hch1 : ch₁ = false := by simp [ch₁, hch]
        rw [hchF' hch1 hch']
      · have hch1 : ch₁ = true := by simp [ch₁, hyx]
        exact absurd (hchT' hch1) (by simp [hch'])
    · intro hch hch'
      simp only [tapePotential_cons]
      by_cases hyx : y = x
      · subst hyx
        have hch1 : ch₁ = false := by simp [ch₁, hch]
        have hlt := hchLt' hch1 hch'
        omega
      · let : LinearOrder Γ' := B.ord
        have hlt_yx : B.ord.lt y x := lt_of_le_of_ne hle_yx hyx
        have hrank_lt : ordRank B.ord y < ordRank B.ord x := ordRank_lt_of_lt B.ord hlt_yx
        omega

/-- If `B` enters `B.accept` during the interior steps of a sweep, `complOfTotal B` halts before
ever reaching `.acc`. -/
private theorem complOfTotal_interior_halts_on_accept {α Γ' Q' : Type*} [Fintype Q']
    (B : Fr1TASS α Γ' Q')
    (htot : ∀ q x, ∃ q' y, B.delta q x = some (q', some y))
    (suf pre : List Γ') (y₀ : Γ') :
    ∀ (q : Q') (k : Fin (Fintype.card Q' + 1)) (ch : Bool),
      (∃ j < suf.length, ∃ d, B.run j ⟨q, suf ++ y₀ :: pre⟩ = some d ∧ d.state ∈ B.accept) →
      ∀ t d, (complOfTotal B).run t
        ⟨.sim q k ch, suf.map (true, ·) ++ (false, y₀) :: pre.map (true, ·)⟩ = some d →
        d.state ≠ .acc := by
  classical
  induction suf generalizing pre with
  | nil =>
    intro q k ch ⟨j, hj, _⟩
    simp at hj
  | cons x rest ih =>
    intro q k ch ⟨j, hj, dAcc, hdAcc, hAcc⟩ t d ht
    cases t with
    | zero =>
      simp only [run_zero, Option.some.injEq] at ht
      subst ht; intro h; cases h
    | succ t' =>
      by_cases hq : q ∈ B.accept
      · rw [run_succ, List.map_cons, List.cons_append] at ht
        simp [step?_cons, complOfTotal, hq] at ht
      · obtain ⟨q₁, y, hdB⟩ := htot q x
        have hstepB : B.step? ⟨q, x :: (rest ++ y₀ :: pre)⟩ =
            some ⟨q₁, rest ++ y₀ :: (pre ++ [y])⟩ := by
          simpa [List.append_assoc] using step?_cons_write (M := B) (rest := rest ++ y₀ :: pre) hdB
        let ch₁ : Bool := ch || decide (y ≠ x)
        have hdC : (complOfTotal B).delta (.sim q k ch) (true, x) =
            some (.sim q₁ k ch₁, some (true, y)) := by
          simp [complOfTotal, hq, hdB, ch₁]
        have hstepC : (complOfTotal B).step?
            ⟨.sim q k ch, (true, x) :: (rest.map (true, ·) ++ (false, y₀) :: pre.map (true, ·))⟩ =
            some ⟨.sim q₁ k ch₁, rest.map (true, ·) ++
              (false, y₀) :: (pre ++ [y]).map (true, ·)⟩ := by
          simpa [List.append_assoc] using
            step?_cons_write (M := complOfTotal B)
              (rest := rest.map (true, ·) ++ (false, y₀) :: pre.map (true, ·)) hdC
        rw [run_succ, List.map_cons, List.cons_append, hstepC, Option.bind_some] at ht
        cases j with
        | zero =>
          simp only [run_zero, Option.some.injEq] at hdAcc
          subst hdAcc
          exact absurd hAcc hq
        | succ j' =>
          rw [run_succ, List.cons_append, hstepB, Option.bind_some] at hdAcc
          exact ih (pre ++ [y]) q₁ k ch₁ ⟨j', Nat.lt_of_succ_lt_succ hj, dAcc, hdAcc, hAcc⟩ t' d ht

/-- Next sweep counter value when not yet triggering `.acc`. -/
private def nextSweepCount {N : ℕ} (k : Fin (N + 1)) (ch : Bool) (h : ch = true ∨ k.val < N) :
    Fin (N + 1) :=
  if hch : ch = true then ⟨0, Nat.zero_lt_succ N⟩
  else ⟨k.val + 1, Nat.succ_lt_succ (h.resolve_left hch)⟩

/-- One full sweep of `complOfTotal B` starting at the marked head `(false, x)` when not yet
ready to trigger `.acc` (`ch = true` or `k.val < N`), assuming `B` avoids `B.accept` during the
`m` steps of this sweep. -/
private theorem complOfTotal_full_sweep {α Γ' Q' : Type*} [Fintype Γ'] [Fintype Q']
    (B : Fr1TASS α Γ' Q')
    (htot : ∀ q x, ∃ q' y, B.delta q x = some (q', some y))
    (q : Q') (k : Fin (Fintype.card Q' + 1)) (ch : Bool)
    (hnot_trigger : ch = true ∨ k.val < Fintype.card Q')
    (x : Γ') (rest : List Γ')
    (havoid : ∀ j < rest.length + 1, ∀ d, B.run j ⟨q, x :: rest⟩ = some d → d.state ∉ B.accept) :
    ∃ (q' : Q') (x' : Γ') (rest' : List Γ') (ch' : Bool),
      rest'.length = rest.length ∧
      B.run (rest.length + 1) ⟨q, x :: rest⟩ = some ⟨q', x' :: rest'⟩ ∧
      (complOfTotal B).run (rest.length + 1)
        ⟨.sim q k ch, (false, x) :: rest.map (true, ·)⟩ =
        some ⟨.sim q' (nextSweepCount k ch hnot_trigger) ch',
          (false, x') :: rest'.map (true, ·)⟩ ∧
      (∀ j ≤ rest.length + 1, ∀ d,
        (complOfTotal B).run j ⟨.sim q k ch, (false, x) :: rest.map (true, ·)⟩ = some d →
          d.state ≠ .acc) ∧
      tapePotential B.ord (x' :: rest') ≤ tapePotential B.ord (x :: rest) ∧
      (ch' = false → x' :: rest' = x :: rest) ∧
      (ch' = true → tapePotential B.ord (x' :: rest') < tapePotential B.ord (x :: rest)) := by
  classical
  let k' := nextSweepCount k ch hnot_trigger
  have hq_not : q ∉ B.accept := havoid 0 (Nat.zero_lt_succ _) ⟨q, x :: rest⟩ rfl
  obtain ⟨q₁, y₀, hdB⟩ := htot q x
  let ch₀ : Bool := decide (y₀ ≠ x)
  have hdC : (complOfTotal B).delta (.sim q k ch) (false, x) =
      some (.sim q₁ k' ch₀, some (false, y₀)) := by
    cases ch with
    | true => simp [complOfTotal, hq_not, hdB, k', nextSweepCount, ch₀]
    | false =>
      have hk : k.val < Fintype.card Q' := hnot_trigger.resolve_left (by decide)
      simp [complOfTotal, hq_not, hdB, hk, k', nextSweepCount, ch₀]
  have hstepB : B.step? ⟨q, x :: rest⟩ = some ⟨q₁, rest ++ [y₀]⟩ := step?_cons_write hdB
  have hstepC : (complOfTotal B).step? ⟨.sim q k ch, (false, x) :: rest.map (true, ·)⟩ =
      some ⟨.sim q₁ k' ch₀, rest.map (true, ·) ++ [(false, y₀)]⟩ := step?_cons_write hdC
  have havoid_rest : ∀ j < rest.length, ∀ d,
      B.run j ⟨q₁, rest ++ y₀ :: []⟩ = some d → d.state ∉ B.accept := by
    intro j hj d hd
    apply havoid (j + 1) (Nat.succ_lt_succ hj) d
    rw [run_succ, hstepB, Option.bind_some]
    exact hd
  obtain ⟨q', rest', ch', hlen', hrunB', hrunC', hne', hpot', hchT', hchF', hchLt'⟩ :=
    complOfTotal_interior_steps B htot rest [] y₀ q₁ k' ch₀ havoid_rest
  have hle_yx : B.ord.le y₀ x := B.freezing q x q₁ y₀ hdB
  have hrank_le : ordRank B.ord y₀ ≤ ordRank B.ord x := ordRank_le_of_le B.ord hle_yx
  refine ⟨q', y₀, rest', ch', hlen', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [run_succ, hstepB, Option.bind_some]
    simpa using hrunB'
  · rw [run_succ, hstepC, Option.bind_some]
    simpa using hrunC'
  · intro j hj d hd
    cases j with
    | zero =>
      simp only [run_zero, Option.some.injEq] at hd
      subst hd; intro h; cases h
    | succ j' =>
      rw [run_succ, hstepC, Option.bind_some] at hd
      exact hne' j' (Nat.le_of_succ_le_succ hj) d hd
  · simp only [tapePotential_cons]
    omega
  · intro hch'
    by_cases hyx : y₀ = x
    · subst hyx
      have hch0 : ch₀ = false := by simp [ch₀]
      rw [hchF' hch0 hch']
    · have hch0 : ch₀ = true := by simp [ch₀, hyx]
      exact absurd (hchT' hch0) (by simp [hch'])
  · intro hch'
    simp only [tapePotential_cons]
    by_cases hyx : y₀ = x
    · subst hyx
      have hch0 : ch₀ = false := by simp [ch₀]
      have hlt := hchLt' hch0 hch'
      omega
    · let : LinearOrder Γ' := B.ord
      have hlt_yx : B.ord.lt y₀ x := lt_of_le_of_ne hle_yx hyx
      have hrank_lt : ordRank B.ord y₀ < ordRank B.ord x := ordRank_lt_of_lt B.ord hlt_yx
      omega

/-- Exact language equality for `complOfTotal B` on a total non-erasing finite Fr1TASS `B`. -/
theorem complOfTotal_langAS {α Γ' Q' : Type*} [Finite Γ'] [Fintype Q']
    (B : Fr1TASS α Γ' Q')
    (htot : ∀ q x, ∃ q' y, B.delta q x = some (q', some y)) :
    (complOfTotal B).langAS = B.langASᶜ := by
  classical
  let : Fintype Γ' := Fintype.ofFinite Γ'
  let N := Fintype.card Q'
  refine Language.ext fun w => ?_
  rw [mem_langAS]
  change (complOfTotal B).AcceptsAS w ↔ w ∉ B.langAS
  cases w with
  | nil =>
    rw [acceptsAS_nil_iff]
    simp [complOfTotal]
  | cons a rest =>
    have hw : a :: rest ≠ [] := List.cons_ne_nil _ _
    let m := (a :: rest).length
    have hm_eq : m = rest.length + 1 := rfl
    rw [acceptsAS_of_ne_nil hw, mem_langAS, acceptsAS_of_ne_nil hw]
    -- Sweep-0 analysis: if B avoids B.accept during steps 0 .. m-1, we reach sweep boundary s = 1
    have hinitC : (complOfTotal B).initial (a :: rest) =
        ⟨.init, (true, B.embed a) :: (rest.map B.embed).map (true, ·)⟩ := by
      simp only [initial_eq, complOfTotal, List.map_cons, List.map_map]
      exact congrArg (Config.mk _) (congrArg₂ List.cons rfl (List.map_congr_left fun _ _ => rfl))
    have hinitB : B.initial (a :: rest) = ⟨B.start, B.embed a :: rest.map B.embed⟩ := by
      simp [initial_eq]
    -- Helper: if B hits B.accept at some step t, then complOfTotal B NEVER reaches .acc
    have hsound_aux : ∀ (s : ℕ) (q : Q') (k : Fin (N + 1)) (ch : Bool) (x : Γ') (r : List Γ'),
        r.length = rest.length →
        B.run (s * m) (B.initial (a :: rest)) = some ⟨q, x :: r⟩ →
        (complOfTotal B).run (s * m) ((complOfTotal B).initial (a :: rest)) =
          some ⟨.sim q k ch, (false, x) :: r.map (true, ·)⟩ →
        (∀ t < s * m, ∀ d, B.run t (B.initial (a :: rest)) = some d → d.state ∉ B.accept) →
        (ch = false → k.val + 1 ≤ s ∧ ∀ i ≤ k.val + 1,
          ∃ q_i, B.run ((s - i) * m) (B.initial (a :: rest)) = some ⟨q_i, x :: r⟩) →
        ∀ t d, (complOfTotal B).run (s * m + t) ((complOfTotal B).initial (a :: rest)) = some d →
          d.state = .acc →
          ∀ n c, B.run n (B.initial (a :: rest)) = some c → c.state ∉ B.accept := by
      intro s q k ch x r hrlen hBs hCs havoid_s hinv_s t
      induction t using Nat.strong_induction_on generalizing s q k ch x r with
      | ind t ih =>
        intro d hd hacc
        by_cases htrig : ch = false ∧ k.val = N
        · -- Triggered at sweep boundary s!
          rcases htrig with ⟨rfl, hkN⟩
          by_cases hq : q ∈ B.accept
          · cases t with
            | zero =>
              simp only [add_zero] at hd
              rw [hCs, Option.some.injEq] at hd
              subst hd; exact absurd hacc (by intro h; cases h)
            | succ t' =>
              rw [run_add, hCs, Option.bind_some, run_succ] at hd
              simp [step?_cons, complOfTotal, hq] at hd
          · obtain ⟨hle_s, hsame⟩ := hinv_s rfl
            -- N + 1 sweep boundaries s - N, ..., s all have the exact same tape `x :: r`!
            have hstates : ∀ i : Fin (N + 1),
                ∃ q_i, B.run ((s - N + i.val) * m) (B.initial (a :: rest)) =
                  some ⟨q_i, x :: r⟩ := by
              intro i
              have hi_le : N - i.val ≤ k.val + 1 := by omega
              obtain ⟨q_i, hqi⟩ := hsame (N - i.val) hi_le
              have heq : s - (N - i.val) = s - N + i.val := by omega
              exact ⟨q_i, heq ▸ hqi⟩
            choose f hf using hstates
            have hcard : Fintype.card Q' < Fintype.card (Fin (N + 1)) := by
              simp [N]
            obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
            wlog hlt : i.val < j.val generalizing i j
            · exact this j i hij.symm hfeq.symm (by omega)
            let t₀ := (s - N + i.val) * m
            let P := (j.val - i.val) * m
            have hP_pos : 0 < P := Nat.mul_pos (by omega) (by omega)
            have ht₀P : t₀ + P = (s - N + j.val) * m := by
              have : (s - N + i.val) + (j.val - i.val) = s - N + j.val := by omega
              calc t₀ + P = ((s - N + i.val) + (j.val - i.val)) * m := (Nat.add_mul _ _ _).symm
                _ = (s - N + j.val) * m := by rw [this]
            have hle_sm : t₀ + P ≤ s * m := by
              rw [ht₀P]
              exact Nat.mul_le_mul_right m (by omega)
            exact run_periodic_avoids_accept B hP_pos (hf i) (ht₀P ▸ hfeq ▸ hf j)
              (fun t' ht' => havoid_s t' (lt_of_lt_of_le ht' hle_sm))
        · -- Not yet triggered: ch = true ∨ k.val < N
          have hnot_trig : ch = true ∨ k.val < N := by
            cases ch with
            | true => exact Or.inl rfl
            | false =>
              right
              have : k.val ≠ N := fun h => htrig ⟨rfl, h⟩
              omega
          by_cases hhit : ∃ j < m, ∃ dB,
              B.run j ⟨q, x :: r⟩ = some dB ∧ dB.state ∈ B.accept
          · -- B hits accept during this sweep, so complOfTotal halts without reaching .acc!
            exfalso
            obtain ⟨j, hj, dB, hdB, hBacc⟩ := hhit
            rw [run_add, hCs, Option.bind_some] at hd
            cases t with
            | zero =>
              simp only [run_zero, Option.some.injEq] at hd
              subst hd; exact absurd hacc (by intro h; cases h)
            | succ t' =>
              by_cases hq : q ∈ B.accept
              · rw [run_succ] at hd
                simp [step?_cons, complOfTotal, hq] at hd
              · cases j with
                | zero =>
                  simp only [run_zero, Option.some.injEq] at hdB
                  subst hdB; exact absurd hBacc hq
                | succ j' =>
                  obtain ⟨q₁, y₀, hdelB⟩ := htot q x
                  let ch₀ : Bool := decide (y₀ ≠ x)
                  let k' := nextSweepCount k ch hnot_trig
                  have hdC : (complOfTotal B).delta (.sim q k ch) (false, x) =
                      some (.sim q₁ k' ch₀, some (false, y₀)) := by
                    cases ch with
                    | true => simp [complOfTotal, hq, hdelB, k', nextSweepCount, ch₀]
                    | false =>
                      have hk : k.val < N := hnot_trig.resolve_left (by decide)
                      simp [complOfTotal, hq, hdelB, hk, k', nextSweepCount, ch₀, N]
                  have hstepB : B.step? ⟨q, x :: r⟩ = some ⟨q₁, r ++ [y₀]⟩ := step?_cons_write hdelB
                  have hstepC : (complOfTotal B).step?
                      ⟨.sim q k ch, (false, x) :: r.map (true, ·)⟩ =
                      some ⟨.sim q₁ k' ch₀, r.map (true, ·) ++ [(false, y₀)]⟩ :=
                    step?_cons_write hdC
                  rw [run_succ, hstepB, Option.bind_some] at hdB
                  rw [run_succ, hstepC, Option.bind_some] at hd
                  exact complOfTotal_interior_halts_on_accept B htot r [] y₀ q₁ k' ch₀
                    ⟨j', by omega, dB, hdB, hBacc⟩ t' d hd hacc
          · -- B avoids accept during the entire sweep: advance to sweep s + 1!
            push Not at hhit
            have havoid_sweep : ∀ j < r.length + 1, ∀ dB,
                B.run j ⟨q, x :: r⟩ = some dB → dB.state ∉ B.accept := by
              intro j hj; exact hhit j (by omega)
            obtain ⟨q', x', r', ch', hr'len, hBsw, hCsw, hne_sw, _, hchF, _⟩ :=
              complOfTotal_full_sweep B htot q k ch hnot_trig x r havoid_sweep
            have hgt_m : m ≤ t := by
              by_contra hlt_m
              rw [run_add, hCs, Option.bind_some] at hd
              exact hne_sw t (by omega) d hd hacc
            have ht_lt : t - m < t := by omega
            have hBs1 : B.run ((s + 1) * m) (B.initial (a :: rest)) = some ⟨q', x' :: r'⟩ := by
              have heq : (s + 1) * m = s * m + (r.length + 1) := by
                rw [Nat.succ_mul, hm_eq, hrlen]
              rw [heq, run_add, hBs, Option.bind_some, hBsw]
            let k' := nextSweepCount k ch hnot_trig
            have hCs1 : (complOfTotal B).run ((s + 1) * m) ((complOfTotal B).initial (a :: rest)) =
                some ⟨.sim q' k' ch', (false, x') :: r'.map (true, ·)⟩ := by
              have heq : (s + 1) * m = s * m + (r.length + 1) := by
                rw [Nat.succ_mul, hm_eq, hrlen]
              rw [heq, run_add, hCs, Option.bind_some, hCsw]
            have havoid_s1 : ∀ t' < (s + 1) * m, ∀ dB,
                B.run t' (B.initial (a :: rest)) = some dB → dB.state ∉ B.accept := by
              intro t' ht' dB hdB
              by_cases hlt_s : t' < s * m
              · exact havoid_s t' hlt_s dB hdB
              · have hge_s : s * m ≤ t' := Nat.le_of_not_lt hlt_s
                have heq : t' = s * m + (t' - s * m) := by omega
                rw [heq, run_add, hBs, Option.bind_some] at hdB
                exact havoid_sweep (t' - s * m) (by rw [Nat.succ_mul] at ht'; omega) dB hdB
            have hinv_s1 : ch' = false → k'.val + 1 ≤ s + 1 ∧ ∀ i ≤ k'.val + 1,
                ∃ q_i, B.run ((s + 1 - i) * m) (B.initial (a :: rest)) = some ⟨q_i, x' :: r'⟩ := by
              intro hch'
              have hsame_tape : x' :: r' = x :: r := hchF hch'
              cases ch with
              | true =>
                have hk'0 : k'.val = 0 := by simp [k', nextSweepCount]
                refine ⟨by omega, fun i hi => ?_⟩
                cases i with
                | zero => exact ⟨q', by simpa using hBs1⟩
                | succ i' =>
                  have hi'0 : i' = 0 := by omega
                  subst hi'0
                  exact ⟨q, by simpa [hsame_tape] using hBs⟩
              | false =>
                have hk' : k'.val = k.val + 1 := by simp [k', nextSweepCount]
                obtain ⟨hle_s, hsame⟩ := hinv_s rfl
                refine ⟨by omega, fun i hi => ?_⟩
                cases i with
                | zero => exact ⟨q', by simpa using hBs1⟩
                | succ i' =>
                  obtain ⟨q_i, hqi⟩ := hsame i' (by omega)
                  exact ⟨q_i, by simpa [Nat.succ_sub_succ, hsame_tape] using hqi⟩
            have hd' : (complOfTotal B).run ((s + 1) * m + (t - m))
                ((complOfTotal B).initial (a :: rest)) = some d := by
              have heq : (s + 1) * m + (t - m) = s * m + t := by rw [Nat.succ_mul]; omega
              rw [heq]; exact hd
            exact ih (t - m) ht_lt (s + 1) q' k' ch' x' r' (hr'len.trans hrlen)
              hBs1 hCs1 havoid_s1 hinv_s1 d hd' hacc
    -- Completeness helper: if B never hits B.accept, complOfTotal B reaches .acc from sweep s ≥ 1!
    have hcomp_aux : ∀ (measure : ℕ) (q : Q') (k : Fin (N + 1)) (ch : Bool) (x : Γ') (r : List Γ'),
        tapePotential B.ord (x :: r) * (N + 3) + (if ch then N + 2 else N - k.val) = measure →
        (∀ t d, B.run t ⟨q, x :: r⟩ = some d → d.state ∉ B.accept) →
        ∃ v, (complOfTotal B).Steps ⟨.sim q k ch, (false, x) :: r.map (true, ·)⟩ ⟨.acc, v⟩ := by
      intro measure
      induction measure using Nat.strong_induction_on with
      | ind measure ih =>
        intro q k ch x r hmeas havoid
        by_cases htrig : ch = false ∧ k.val = N
        · rcases htrig with ⟨rfl, hkN⟩
          have hq : q ∉ B.accept := havoid 0 ⟨q, x :: r⟩ rfl
          have hdC : (complOfTotal B).delta (.sim q k false) (false, x) =
              some (.acc, some (false, x)) := by
            simp [complOfTotal, hq, hkN, N]
          exact ⟨r.map (true, ·) ++ [(false, x)],
            Relation.ReflTransGen.single (step_of_write hdC)⟩
        · have hnot_trig : ch = true ∨ k.val < N := by
            cases ch with
            | true => exact Or.inl rfl
            | false =>
              right
              have : k.val ≠ N := fun h => htrig ⟨rfl, h⟩
              omega
          obtain ⟨q', x', r', ch', _, hBsw, hCsw, _, hpot_le, _, hchLt⟩ :=
            complOfTotal_full_sweep B htot q k ch hnot_trig x r
              (fun j _ d hd => havoid j d hd)
          let k' := nextSweepCount k ch hnot_trig
          have havoid' : ∀ t d, B.run t ⟨q', x' :: r'⟩ = some d → d.state ∉ B.accept := by
            intro t d hd
            apply havoid (r.length + 1 + t) d
            rw [run_add, hBsw, Option.bind_some, hd]
          have hmeas_lt : tapePotential B.ord (x' :: r') * (N + 3) +
              (if ch' then N + 2 else N - k'.val) < measure := by
            rw [← hmeas]
            cases ch' with
            | true =>
              have hlt := hchLt rfl
              have hmul : (tapePotential B.ord (x' :: r') + 1) * (N + 3) ≤
                  tapePotential B.ord (x :: r) * (N + 3) :=
                Nat.mul_le_mul_right (N + 3) hlt
              rw [Nat.succ_mul] at hmul
              simp only [↓reduceIte]
              omega
            | false =>
              have hmul : tapePotential B.ord (x' :: r') * (N + 3) ≤
                  tapePotential B.ord (x :: r) * (N + 3) :=
                Nat.mul_le_mul_right (N + 3) hpot_le
              cases ch with
              | true =>
                have hk'0 : k'.val = 0 := by simp [k', nextSweepCount]
                simp only [↓reduceIte, Bool.false_eq_true, hk'0]
                omega
              | false =>
                have hk_lt : k.val < N := hnot_trig.resolve_left (by decide)
                have hk'val : k'.val = k.val + 1 := by simp [k', nextSweepCount]
                simp only [Bool.false_eq_true, ↓reduceIte, hk'val]
                omega
          obtain ⟨v, hv⟩ := ih _ hmeas_lt q' k' ch' x' r' rfl havoid'
          exact ⟨v, (steps_of_run hCsw).trans hv⟩
    -- Combine sweep 0 with hsound_aux and hcomp_aux
    constructor
    · rintro ⟨sf, hsf, v, hsteps⟩
      have hsf_acc : sf = .acc := Set.mem_singleton_iff.mp hsf
      subst hsf_acc
      obtain ⟨T, hT⟩ := exists_run_of_steps hsteps
      rintro ⟨qf, hqf, vB, hstB⟩
      obtain ⟨nB, hnB⟩ := exists_run_of_steps hstB
      -- First check whether B hits accept during sweep 0 (steps 0 .. m-1)
      by_cases hhit0 : ∃ j < m, ∃ dB,
          B.run j (B.initial (a :: rest)) = some dB ∧ dB.state ∈ B.accept
      · obtain ⟨j, hj, dB, hdB, hBacc⟩ := hhit0
        cases T with
        | zero =>
          simp only [run_zero, Option.some.injEq] at hT
          have hst := congrArg Config.state hT
          simp [initial_eq, complOfTotal] at hst
        | succ T' =>
          by_cases hstart : B.start ∈ B.accept
          · rw [run_succ, hinitC] at hT
            simp [step?_cons, complOfTotal, hstart] at hT
          · cases j with
            | zero =>
              simp only [run_zero, Option.some.injEq] at hdB
              subst hdB; exact absurd hBacc hstart
            | succ j' =>
              obtain ⟨q₁, y₀, hdelB⟩ := htot B.start (B.embed a)
              have hdC : (complOfTotal B).delta .init (true, B.embed a) =
                  some (.sim q₁ ⟨0, Nat.zero_lt_succ N⟩ true, some (false, y₀)) := by
                simp [complOfTotal, hstart, hdelB]
              have hstepB : B.step? (B.initial (a :: rest)) =
                  some ⟨q₁, rest.map B.embed ++ [y₀]⟩ := by
                rw [hinitB]; exact step?_cons_write hdelB
              have hstepC : (complOfTotal B).step? ((complOfTotal B).initial (a :: rest)) =
                  some ⟨.sim q₁ ⟨0, Nat.zero_lt_succ N⟩ true,
                    (rest.map B.embed).map (true, ·) ++ [(false, y₀)]⟩ := by
                rw [hinitC]; exact step?_cons_write hdC
              rw [run_succ, hstepB, Option.bind_some] at hdB
              rw [run_succ, hstepC, Option.bind_some] at hT
              exact complOfTotal_interior_halts_on_accept B htot (rest.map B.embed) [] y₀
                q₁ ⟨0, Nat.zero_lt_succ N⟩ true ⟨j', by simpa [m] using hj, dB, hdB, hBacc⟩
                T' ⟨.acc, v⟩ hT rfl
      · push Not at hhit0
        have hstart : B.start ∉ B.accept := hhit0 0 (by simp [m]) _ rfl
        obtain ⟨q₁, y₀, hdelB⟩ := htot B.start (B.embed a)
        have hdC : (complOfTotal B).delta .init (true, B.embed a) =
            some (.sim q₁ ⟨0, Nat.zero_lt_succ N⟩ true, some (false, y₀)) := by
          simp [complOfTotal, hstart, hdelB]
        have hstepB : B.step? (B.initial (a :: rest)) =
            some ⟨q₁, rest.map B.embed ++ [y₀]⟩ := by
          rw [hinitB]; exact step?_cons_write hdelB
        have hstepC : (complOfTotal B).step? ((complOfTotal B).initial (a :: rest)) =
            some ⟨.sim q₁ ⟨0, Nat.zero_lt_succ N⟩ true,
              (rest.map B.embed).map (true, ·) ++ [(false, y₀)]⟩ := by
          rw [hinitC]; exact step?_cons_write hdC
        have havoid_rest : ∀ j < (rest.map B.embed).length, ∀ dB,
            B.run j ⟨q₁, rest.map B.embed ++ y₀ :: []⟩ = some dB → dB.state ∉ B.accept := by
          intro j hj dB hdB
          apply hhit0 (j + 1) (by simp only [List.length_map] at hj; omega) dB
          rw [run_succ, hstepB, Option.bind_some]; exact hdB
        obtain ⟨q_1, r_1, ch_1, hr1len, hB1_rest, hC1_rest, hne1, _, hch1T, _, _⟩ :=
          complOfTotal_interior_steps B htot (rest.map B.embed) [] y₀
            q₁ ⟨0, Nat.zero_lt_succ N⟩ true havoid_rest
        have hch1 : ch_1 = true := hch1T rfl
        subst hch1
        have hB1 : B.run (1 * m) (B.initial (a :: rest)) = some ⟨q_1, y₀ :: r_1⟩ := by
          have heq : 1 * m = (rest.map B.embed).length + 1 := by simp [m]
          rw [heq, run_succ, hstepB, Option.bind_some]
          simpa using hB1_rest
        have hC1 : (complOfTotal B).run (1 * m) ((complOfTotal B).initial (a :: rest)) =
            some ⟨.sim q_1 ⟨0, Nat.zero_lt_succ N⟩ true, (false, y₀) :: r_1.map (true, ·)⟩ := by
          have heq : 1 * m = (rest.map B.embed).length + 1 := by simp [m]
          rw [heq, run_succ, hstepC, Option.bind_some]
          simpa using hC1_rest
        have hT_ge : m ≤ T := by
          by_contra hlt
          cases T with
          | zero =>
            simp only [run_zero, Option.some.injEq] at hT
            have := congrArg Config.state hT
            simp [initial_eq, complOfTotal] at this
          | succ T' =>
            rw [run_succ, hstepC, Option.bind_some] at hT
            exact hne1 T' (by simp only [List.length_map]; omega) ⟨.acc, v⟩ hT rfl
        have hT' : (complOfTotal B).run (1 * m + (T - m)) ((complOfTotal B).initial (a :: rest)) =
            some ⟨.acc, v⟩ := by
          have heq : 1 * m + (T - m) = T := by omega
          rw [heq]; exact hT
        have hne_all := hsound_aux 1 q_1 ⟨0, Nat.zero_lt_succ N⟩ true y₀ r_1
          (by simpa using hr1len) hB1 hC1 (by simpa using hhit0) (fun h => nomatch h)
          (T - m) ⟨.acc, v⟩ hT' rfl
        exact hne_all nB ⟨qf, vB⟩ hnB hqf
    · intro hnot
      have havoid_all : ∀ t d, B.run t (B.initial (a :: rest)) = some d → d.state ∉ B.accept := by
        intro t d hd hacc
        exact hnot ⟨d.state, hacc, d.tape, steps_of_run hd⟩
      have hstart : B.start ∉ B.accept := havoid_all 0 _ rfl
      obtain ⟨q₁, y₀, hdelB⟩ := htot B.start (B.embed a)
      have hdC : (complOfTotal B).delta .init (true, B.embed a) =
          some (.sim q₁ ⟨0, Nat.zero_lt_succ N⟩ true, some (false, y₀)) := by
        simp [complOfTotal, hstart, hdelB]
      have hstepB : B.step? (B.initial (a :: rest)) =
          some ⟨q₁, rest.map B.embed ++ [y₀]⟩ := by
        rw [hinitB]; exact step?_cons_write hdelB
      have hstepC : (complOfTotal B).step? ((complOfTotal B).initial (a :: rest)) =
          some ⟨.sim q₁ ⟨0, Nat.zero_lt_succ N⟩ true,
            (rest.map B.embed).map (true, ·) ++ [(false, y₀)]⟩ := by
        rw [hinitC]; exact step?_cons_write hdC
      have havoid_rest : ∀ j < (rest.map B.embed).length, ∀ dB,
          B.run j ⟨q₁, rest.map B.embed ++ y₀ :: []⟩ = some dB → dB.state ∉ B.accept := by
        intro j _ dB hdB
        apply havoid_all (j + 1) dB
        rw [run_succ, hstepB, Option.bind_some]; exact hdB
      obtain ⟨q_1, r_1, ch_1, _, hB1_rest, hC1_rest, _, _, hch1T, _, _⟩ :=
        complOfTotal_interior_steps B htot (rest.map B.embed) [] y₀
          q₁ ⟨0, Nat.zero_lt_succ N⟩ true havoid_rest
      have hch1 : ch_1 = true := hch1T rfl
      subst hch1
      have hB1 : B.run ((rest.map B.embed).length + 1) (B.initial (a :: rest)) =
          some ⟨q_1, y₀ :: r_1⟩ := by
        rw [run_succ, hstepB, Option.bind_some]
        simpa using hB1_rest
      have hC1 : (complOfTotal B).run ((rest.map B.embed).length + 1)
          ((complOfTotal B).initial (a :: rest)) =
          some ⟨.sim q_1 ⟨0, Nat.zero_lt_succ N⟩ true, (false, y₀) :: r_1.map (true, ·)⟩ := by
        rw [run_succ, hstepC, Option.bind_some]
        simpa using hC1_rest
      have havoid1 : ∀ t d, B.run t ⟨q_1, y₀ :: r_1⟩ = some d → d.state ∉ B.accept := by
        intro t d hd
        apply havoid_all ((rest.map B.embed).length + 1 + t) d
        rw [run_add, hB1, Option.bind_some, hd]
      obtain ⟨v, hv⟩ := hcomp_aux _ q_1 ⟨0, Nat.zero_lt_succ N⟩ true y₀ r_1 rfl havoid1
      exact ⟨.acc, Set.mem_singleton _, v, (steps_of_run hC1).trans hv⟩

/-- **Theorem (Complement, `main.tex:458-468`)**: The class of languages accepted by finite
Fr1TASS is closed under complement. -/
theorem theorem_closure_compl {α : Type} {L : Language α} (h : IsFr1TASSLang L) :
    IsFr1TASSLang Lᶜ := by
  classical
  rw [isFr1TASSLang_iff] at h ⊢
  obtain ⟨Γ, Q, hΓ, hQ, A, rfl⟩ := h
  have hΓ' : Finite (WithBot Γ) := Finite.of_equiv (Option Γ) (Equiv.refl _)
  let : Fintype (Option Q) := Fintype.ofFinite (Option Q)
  let B := A.toTotalNonErasing
  refine ⟨Bool × WithBot Γ, ComplState (Option Q) (Fintype.card (Option Q)),
    inferInstance, inferInstance, complOfTotal B, ?_⟩
  rw [complOfTotal_langAS B A.toTotalNonErasing_total, A.toTotalNonErasing_langAS]

end Fr1TASS

end Papers.arxiv_2309_02753
