module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02749.Prelims
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Section 5 (Part 1): Finite Automata with Translucent Letters and Bounded Jumping

Definitions and first two main results from Section 5 of Victor Mitrana and Mihaela Păun,
*"On the Degree of Extension of Some Models Defining Non-Regular Languages"*
(`arXiv:2309.02749`, `main.tex:513-570`).

## Main definitions

* `Papers.arxiv_2309_02749.FATL`: nondeterministic finite automaton with translucent letters.
* `Papers.arxiv_2309_02749.DFATL`: deterministic finite automaton with translucent letters.
* `Papers.arxiv_2309_02749.FATL.Run`, `FATL.jcWord`, `FATL.jc`, `JCL`, `FATL.langBounded`.

## Main results

* `FATL.language_nonempty_iff`: emptiness characterization via underlying state reachability.
* `isRegular_fatlLangBounded` (Lemma `constant2`, `main.tex:561-563`): `L(M, ≤ c)` is regular.
* `jcl_one_eq_reg` (Theorem, `main.tex:567-569`): `JCL(1) = REG`.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Finite automata with translucent letters (FATL) -/

/-- A nondeterministic finite automaton with translucent letters (`main.tex:515-528`),
in the normal form without an end-of-input marker. -/
@[ext]
structure FATL (Q V : Type*) where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Accepting states `F`. -/
  accept : Set Q
  /-- Transition relation `δ : Q → V → Set Q`. -/
  trans : Q → V → Set Q

/-- A deterministic finite automaton with translucent letters (`main.tex:583-592`):
at most one successor state for each `(q, a)`. -/
@[ext]
structure DFATL (Q V : Type*) where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Accepting states `F`. -/
  accept : Set Q
  /-- Partial deterministic transition function `δ : Q → V → Option Q`. -/
  trans : Q → V → Option Q

namespace DFATL

/-- View a deterministic FATL as an `FATL`. -/
def toFATL {Q V : Type*} (M : DFATL Q V) : FATL Q V where
  start := M.start
  accept := M.accept
  trans q a := { p | M.trans q a = some p }

/-- Start state of `M.toFATL`. -/
@[simp]
theorem toFATL_start {Q V : Type*} (M : DFATL Q V) : M.toFATL.start = M.start := by
  simp [toFATL]

/-- Accepting states of `M.toFATL`. -/
@[simp]
theorem toFATL_accept {Q V : Type*} (M : DFATL Q V) : M.toFATL.accept = M.accept := by
  simp [toFATL]

/-- Membership in `M.toFATL.trans q a`. -/
theorem mem_toFATL_trans {Q V : Type*} (M : DFATL Q V) {q p : Q} {a : V} :
    p ∈ M.toFATL.trans q a ↔ M.trans q a = some p := Iff.rfl

end DFATL

namespace FATL

variable {Q V : Type*}

/-- A letter `b` is translucent for state `s` iff `δ(s, b) = ∅` (`main.tex:519`). -/
def IsTranslucent (M : FATL Q V) (s : Q) (b : V) : Prop :=
  ∀ p, p ∉ M.trans s b

/-- Characterization of `FATL.IsTranslucent`. -/
theorem isTranslucent_iff (M : FATL Q V) (s : Q) (b : V) :
    M.IsTranslucent s b ↔ ∀ p, p ∉ M.trans s b := Iff.rfl

/-- A regular (non-jumping) step `(s, a :: y) → (p, y)` (`main.tex:522`). -/
def RegStep (M : FATL Q V) (c₁ c₂ : Q × List V) : Prop :=
  ∃ a y, c₁.2 = a :: y ∧ c₂.1 ∈ M.trans c₁.1 a ∧ c₂.2 = y

/-- Characterization of `FATL.RegStep`. -/
theorem regStep_iff (M : FATL Q V) (c₁ c₂ : Q × List V) :
    M.RegStep c₁ c₂ ↔ ∃ a y, c₁.2 = a :: y ∧ c₂.1 ∈ M.trans c₁.1 a ∧ c₂.2 = y := Iff.rfl

/-- A jumping step `(s, x ++ a :: y) ↻ (p, x ++ y)` with `x ≠ []` and every letter of `x`
translucent for `s` (`main.tex:518-520`). -/
def JumpStep (M : FATL Q V) (c₁ c₂ : Q × List V) : Prop :=
  ∃ x a y, x ≠ [] ∧ c₁.2 = x ++ a :: y ∧ c₂.1 ∈ M.trans c₁.1 a ∧
    (∀ b ∈ x, M.IsTranslucent c₁.1 b) ∧ c₂.2 = x ++ y

/-- Characterization of `FATL.JumpStep`. -/
theorem jumpStep_iff (M : FATL Q V) (c₁ c₂ : Q × List V) :
    M.JumpStep c₁ c₂ ↔
      ∃ x a y, x ≠ [] ∧ c₁.2 = x ++ a :: y ∧ c₂.1 ∈ M.trans c₁.1 a ∧
        (∀ b ∈ x, M.IsTranslucent c₁.1 b) ∧ c₂.2 = x ++ y := Iff.rfl

/-- One computation step `⊨_M`: either a regular step or a jumping step (`main.tex:522`). -/
def Step (M : FATL Q V) (c₁ c₂ : Q × List V) : Prop :=
  M.RegStep c₁ c₂ ∨ M.JumpStep c₁ c₂

/-- Characterization of `FATL.Step`. -/
theorem step_iff (M : FATL Q V) (c₁ c₂ : Q × List V) :
    M.Step c₁ c₂ ↔ M.RegStep c₁ c₂ ∨ M.JumpStep c₁ c₂ := Iff.rfl

theorem not_regStep_and_jumpStep (M : FATL Q V) {c₁ c₂ : Q × List V} :
    ¬ (M.RegStep c₁ c₂ ∧ M.JumpStep c₁ c₂) := by
  rintro ⟨⟨a, y, h1, ha, _⟩, ⟨x, a', y', hx, h2, _, htr, _⟩⟩
  cases x with
  | nil => exact hx rfl
  | cons b x' =>
    rw [h1] at h2
    simp only [List.cons_append, List.cons.injEq] at h2
    rcases h2 with ⟨rfl, _⟩
    exact htr a List.mem_cons_self c₂.1 ha

/-- Multi-step computation tracking the exact number of jumping steps (`main.tex:530-534`). -/
inductive Run (M : FATL Q V) : Q × List V → Q × List V → ℕ → Prop
  | refl (c : Q × List V) : M.Run c c 0
  | reg {c₁ c₂ c₃ : Q × List V} {k : ℕ} (h : M.RegStep c₁ c₂) (hr : M.Run c₂ c₃ k) :
      M.Run c₁ c₃ k
  | jump {c₁ c₂ c₃ : Q × List V} {k : ℕ} (h : M.JumpStep c₁ c₂) (hr : M.Run c₂ c₃ k) :
      M.Run c₁ c₃ (k + 1)

theorem Run.trans {M : FATL Q V} {c₁ c₂ c₃ : Q × List V} {k₁ k₂ : ℕ}
    (h₁ : M.Run c₁ c₂ k₁) (h₂ : M.Run c₂ c₃ k₂) : M.Run c₁ c₃ (k₁ + k₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | reg h _ ih => exact Run.reg h (ih h₂)
  | jump h _ ih =>
    have := Run.jump h (ih h₂)
    simpa [Nat.succ_add] using this

theorem Run.length_step {M : FATL Q V} {c₁ c₂ : Q × List V} {k : ℕ}
    (h : M.Run c₁ c₂ k) : c₂.2.length + k ≤ c₁.2.length := by
  induction h with
  | refl => simp
  | reg hr _ ih =>
    rcases hr with ⟨a, y, h1, _, h2⟩
    rw [h1]; rw [h2] at ih; simp only [List.length_cons]; omega
  | jump hj _ ih =>
    rcases hj with ⟨x, a, y, _, h1, _, _, h2⟩
    rw [h1]; rw [h2] at ih
    simp only [List.length_append, List.length_cons] at ih ⊢
    omega

theorem Run.to_reflTransGen {M : FATL Q V} {c₁ c₂ : Q × List V} {k : ℕ}
    (h : M.Run c₁ c₂ k) : Relation.ReflTransGen M.Step c₁ c₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | reg hr _ ih => exact Relation.ReflTransGen.head (Or.inl hr) ih
  | jump hj _ ih => exact Relation.ReflTransGen.head (Or.inr hj) ih

theorem exists_run_of_reflTransGen {M : FATL Q V} {c₁ c₂ : Q × List V}
    (h : Relation.ReflTransGen M.Step c₁ c₂) : ∃ k, M.Run c₁ c₂ k := by
  induction h with
  | refl => exact ⟨0, Run.refl _⟩
  | tail _ hstep ih =>
    rcases ih with ⟨k, hk⟩
    rcases hstep with hr | hj
    · exact ⟨k, hk.trans (Run.reg hr (Run.refl _))⟩
    · exact ⟨k + 1, hk.trans (Run.jump hj (Run.refl _))⟩

/-- The language accepted by an FATL `M` (`main.tex:526`). -/
def language (M : FATL Q V) : Language V :=
  { w | ∃ f ∈ M.accept, Relation.ReflTransGen M.Step (M.start, w) (f, []) }

/-- Step-relation membership characterization of `FATL.language`. -/
theorem mem_language_step_iff (M : FATL Q V) (w : List V) :
    w ∈ M.language ↔ ∃ f ∈ M.accept, Relation.ReflTransGen M.Step (M.start, w) (f, []) :=
  Iff.rfl

theorem mem_language_iff (M : FATL Q V) (w : List V) :
    w ∈ M.language ↔ ∃ f ∈ M.accept, ∃ k, M.Run (M.start, w) (f, []) k := by
  constructor
  · rintro ⟨f, hf, hr⟩
    rcases exists_run_of_reflTransGen hr with ⟨k, hk⟩
    exact ⟨f, hf, k, hk⟩
  · rintro ⟨f, hf, k, hk⟩
    exact ⟨f, hf, hk.to_reflTransGen⟩

/-- Jumping complexity `jc_M(w)` of a word `w` (`main.tex:538-543`). -/
noncomputable def jcWord (M : FATL Q V) (w : List V) : ℕ :=
  sInf { k | ∃ f ∈ M.accept, M.Run (M.start, w) (f, []) k }

theorem jcWord_eq_zero_of_not_mem (M : FATL Q V) {w : List V} (hw : w ∉ M.language) :
    M.jcWord w = 0 := by
  have hempty : { k | ∃ f ∈ M.accept, M.Run (M.start, w) (f, []) k } = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨f, hf, hr⟩
    exact hw ((M.mem_language_iff w).mpr ⟨f, hf, k, hr⟩)
  simp [jcWord, hempty]

theorem jcWord_le_of_run (M : FATL Q V) {w : List V} {f : Q} {k : ℕ}
    (hf : f ∈ M.accept) (hr : M.Run (M.start, w) (f, []) k) : M.jcWord w ≤ k :=
  Nat.sInf_le ⟨f, hf, hr⟩

theorem exists_run_jcWord (M : FATL Q V) {w : List V} (hw : w ∈ M.language) :
    ∃ f ∈ M.accept, M.Run (M.start, w) (f, []) (M.jcWord w) := by
  have hne : { k | ∃ f ∈ M.accept, M.Run (M.start, w) (f, []) k }.Nonempty := by
    rcases (M.mem_language_iff w).mp hw with ⟨f, hf, k, hr⟩
    exact ⟨k, f, hf, hr⟩
  exact Nat.sInf_mem hne

theorem jcWord_le_length (M : FATL Q V) (w : List V) : M.jcWord w ≤ w.length := by
  by_cases hw : w ∈ M.language
  · rcases M.exists_run_jcWord hw with ⟨f, _, hr⟩
    have hlen := hr.length_step
    simpa using hlen
  · rw [M.jcWord_eq_zero_of_not_mem hw]
    exact Nat.zero_le _

/-- Jumping complexity `jc_M(n) = max { jc_M(w) | |w| = n }` (`main.tex:549`). -/
noncomputable def jc (M : FATL Q V) (n : ℕ) : ℕ :=
  sSup { k | ∃ w : List V, w.length = n ∧ M.jcWord w = k }

theorem jcWord_le_jc (M : FATL Q V) (w : List V) : M.jcWord w ≤ M.jc w.length := by
  refine le_csSup ?_ ⟨w, rfl, rfl⟩
  refine ⟨w.length, ?_⟩
  rintro k ⟨u, hu, rfl⟩
  exact hu ▸ M.jcWord_le_length u

theorem jc_le_self (M : FATL Q V) (n : ℕ) : M.jc n ≤ n := by
  by_cases hne : { k | ∃ w : List V, w.length = n ∧ M.jcWord w = k }.Nonempty
  · refine csSup_le hne ?_
    rintro k ⟨w, rfl, rfl⟩
    exact M.jcWord_le_length w
  · simp [jc, Set.not_nonempty_iff_eq_empty.mp hne]

theorem jc_le_iff (M : FATL Q V) (n c : ℕ) :
    M.jc n ≤ c ↔ ∀ w : List V, w.length = n → M.jcWord w ≤ c := by
  constructor
  · intro h w hw
    exact le_trans (hw ▸ M.jcWord_le_jc w) h
  · intro h
    by_cases hne : { k | ∃ w : List V, w.length = n ∧ M.jcWord w = k }.Nonempty
    · refine csSup_le hne ?_
      rintro k ⟨w, hw, rfl⟩
      exact h w hw
    · simp [jc, Set.not_nonempty_iff_eq_empty.mp hne]

/-- Bounded-jumping language `L(M, ≤ c) = {w ∈ L(M) | jc_M(w) ≤ c}` (`main.tex:556`). -/
def langBounded (M : FATL Q V) (c : ℕ) : Language V :=
  { w | w ∈ M.language ∧ M.jcWord w ≤ c }

theorem mem_langBounded_iff (M : FATL Q V) (c : ℕ) (w : List V) :
    w ∈ M.langBounded c ↔ ∃ f ∈ M.accept, ∃ k ≤ c, M.Run (M.start, w) (f, []) k := by
  constructor
  · rintro ⟨hw, hle⟩
    rcases M.exists_run_jcWord hw with ⟨f, hf, hr⟩
    exact ⟨f, hf, M.jcWord w, hle, hr⟩
  · rintro ⟨f, hf, k, hk, hr⟩
    exact ⟨(M.mem_language_iff w).mpr ⟨f, hf, k, hr⟩, le_trans (M.jcWord_le_of_run hf hr) hk⟩

/-- Emptiness characterization for any FATL: `L(M)` is nonempty iff `M.accept` is reachable
from `M.start` in the underlying state transition graph. -/
theorem language_nonempty_iff (M : FATL Q V) :
    (M.language : Set (List V)).Nonempty ↔
      ∃ f ∈ M.accept, Relation.ReflTransGen (fun q p ↦ ∃ a, p ∈ M.trans q a) M.start f := by
  constructor
  · rintro ⟨w, hw⟩
    rcases (M.mem_language_iff w).mp hw with ⟨f, hf, k, hrun⟩
    refine ⟨f, hf, ?_⟩
    have hpath : ∀ {c₁ c₂ : Q × List V} {m : ℕ}, M.Run c₁ c₂ m →
        Relation.ReflTransGen (fun q p ↦ ∃ a, p ∈ M.trans q a) c₁.1 c₂.1 := by
      intro c₁ c₂ m hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | reg h _ ih =>
        rcases h with ⟨a, _, _, ha, _⟩
        exact Relation.ReflTransGen.head ⟨a, ha⟩ ih
      | jump h _ ih =>
        rcases h with ⟨_, a, _, _, _, ha, _, _⟩
        exact Relation.ReflTransGen.head ⟨a, ha⟩ ih
    exact hpath hrun
  · rintro ⟨f, hf, hreach⟩
    have hword : ∀ {p : Q}, Relation.ReflTransGen (fun u v ↦ ∃ a, v ∈ M.trans u a) M.start p →
        ∃ w : List V, M.Run (M.start, w) (p, []) 0 := by
      intro p h
      induction h with
      | refl => exact ⟨[], Run.refl _⟩
      | @tail b c _ hbc ih =>
        rcases ih with ⟨w, hw⟩
        rcases hbc with ⟨a, ha⟩
        refine ⟨w ++ [a], ?_⟩
        have happ : ∀ {s t : Q} {u : List V}, M.Run (s, u) (t, []) 0 →
            M.Run (s, u ++ [a]) (t, [a]) 0 := by
          intro s t u hr
          generalize hc₁ : (s, u) = c₁ at hr
          generalize hc₂ : (t, ([] : List V)) = c₂ at hr
          generalize hk : (0 : ℕ) = k at hr
          induction hr generalizing s u with
          | refl _ =>
            rw [← hc₁] at hc₂
            rcases Prod.mk.inj hc₂ with ⟨rfl, rfl⟩
            exact Run.refl _
          | @reg _ c₂' _ _ hstep _ ih' =>
            rcases c₂' with ⟨q₂, u₂⟩
            rcases hstep with ⟨x, y, h1, hx, h2⟩
            subst hc₁
            simp only at h1 h2
            subst h1; subst h2
            exact Run.reg (c₂ := (q₂, u₂ ++ [a])) ⟨x, u₂ ++ [a], rfl, hx, rfl⟩ (ih' rfl hc₂ hk)
          | jump => omega
        exact (happ hw).trans (Run.reg ⟨a, [], rfl, ha, rfl⟩ (Run.refl _))
    rcases hword hreach with ⟨w, hw⟩
    exact ⟨w, (M.mem_language_iff w).mpr ⟨f, hf, 0, hw⟩⟩

end FATL

/-- The family `LJC(f)` / `JCL(f)` of languages accepted by an FATL with jumping complexity
in `O(f(n))` (`main.tex:554`). -/
def JCL {V : Type*} (f : ℕ → ℕ) : Set (Language V) :=
  { L | ∃ (Q : Type) (_ : Finite Q) (M : FATL Q V), M.language = L ∧ IsBigO M.jc f }

/-- Membership characterization for `JCL`. -/
theorem mem_jcl_iff {V : Type*} {f : ℕ → ℕ} {L : Language V} :
    L ∈ JCL f ↔ ∃ (Q : Type) (_ : Finite Q) (M : FATL Q V), M.language = L ∧ IsBigO M.jc f :=
  Iff.rfl

/-! ### Lemma `constant2` (`main.tex:561-563`): `L(M, ≤ c)` is regular -/

section Constant2

variable {Q V : Type*}

private inductive JumpStatus
  | pending
  | inFlight (sawNonErased : Bool)
  | done
deriving DecidableEq

private instance : Finite JumpStatus := by
  refine Finite.of_injective
    (fun s : JumpStatus ↦ match s with
      | .pending => (0 : Fin 4)
      | .inFlight false => 1
      | .inFlight true => 2
      | .done => 3) ?_
  intro a b h
  cases a with
  | pending =>
    cases b with
    | pending => rfl
    | inFlight sa => cases sa <;> cases h
    | done => cases h
  | inFlight sa =>
    cases sa <;> cases b with
    | pending => cases h
    | inFlight sb => cases sb <;> first | rfl | cases h
    | done => cases h
  | done =>
    cases b with
    | pending => cases h
    | inFlight sa => cases sa <;> cases h
    | done => rfl

private structure JumpSimState (Q : Type*) (k : ℕ) where
  state : Q
  nextJump : Fin (k + 1)
  status : Fin k → JumpStatus
deriving DecidableEq

private instance [Finite Q] {k : ℕ} : Finite (JumpSimState Q k) := by
  refine Finite.of_injective (fun s : JumpSimState Q k ↦ (s.state, s.nextJump, s.status)) ?_
  intro a b h
  cases a; cases b; simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩; rfl

private def checkInFlight (M : FATL Q V) {k : ℕ} (jSeq : Fin k → Q × V × Q)
    (st : Fin k → JumpStatus) (limit : ℕ) (b : V) : Prop :=
  ∀ t : Fin k, t.val < limit →
    match st t with
    | .inFlight _ => M.IsTranslucent (jSeq t).1 b
    | _ => True

private def advanceInFlight {k : ℕ} (st : Fin k → JumpStatus) (limit : ℕ) : Fin k → JumpStatus :=
  fun t ↦ if t.val < limit then
    match st t with
    | .inFlight _ => .inFlight true
    | other => other
  else st t

/-- Left-to-right `εNFA` simulating all accepting computations of `M` whose exact sequence of `k`
jumping transitions is `jSeq`. -/
private def jumpENFA (M : FATL Q V) (k : ℕ) (jSeq : Fin k → Q × V × Q) :
    εNFA V (JumpSimState Q k) where
  start := { ⟨M.start, ⟨0, Nat.zero_lt_succ k⟩, fun _ ↦ .pending⟩ }
  accept := { s | s.state ∈ M.accept ∧ s.nextJump.val = k ∧ ∀ t, s.status t = .done }
  step s
    | none => { s' | ∃ (h : s.nextJump.val < k),
        let t : Fin k := ⟨s.nextJump.val, h⟩
        s.state = (jSeq t).1 ∧
        (jSeq t).2.2 ∈ M.trans (jSeq t).1 (jSeq t).2.1 ∧
        s.status t = .pending ∧
        s' = ⟨(jSeq t).2.2, ⟨s.nextJump.val + 1, Nat.succ_lt_succ h⟩,
          Function.update s.status t (.inFlight false)⟩ }
    | some b => { s' |
        (checkInFlight M jSeq s.status k b ∧
          ∃ q' ∈ M.trans s.state b,
            s' = ⟨q', s.nextJump, advanceInFlight s.status k⟩)
        ∨
        (∃ t : Fin k,
          s.status t = .inFlight true ∧
          b = (jSeq t).2.1 ∧
          checkInFlight M jSeq s.status t.val b ∧
          s' = ⟨s.state, s.nextJump,
            Function.update (advanceInFlight s.status t.val) t .done⟩) }

private def eraseBefore {k : ℕ} (n : ℕ) (tw : List (V × Option (Fin k))) : List V :=
  (tw.filter (fun p ↦ match p.2 with | none => true | some t => decide (n ≤ t.val))).map Prod.fst

private lemma eraseBefore_zero {k : ℕ} (tw : List (V × Option (Fin k))) :
    eraseBefore 0 tw = tw.map Prod.fst := by
  induction tw with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨b, tag⟩
    cases tag with
    | none => exact congrArg (b :: ·) ih
    | some t =>
      change b :: eraseBefore 0 ps = b :: ps.map Prod.fst
      exact congrArg (b :: ·) ih

private lemma eraseBefore_append {k : ℕ} (n : ℕ) (tw₁ tw₂ : List (V × Option (Fin k))) :
    eraseBefore n (tw₁ ++ tw₂) = eraseBefore n tw₁ ++ eraseBefore n tw₂ := by
  simp [eraseBefore, List.filter_append, List.map_append]

private lemma eraseBefore_cons_none {k : ℕ} (n : ℕ) (b : V) (tw : List (V × Option (Fin k))) :
    eraseBefore n ((b, none) :: tw) = b :: eraseBefore n tw := by
  simp [eraseBefore]

private lemma eraseBefore_cons_some_lt {k : ℕ} {n : ℕ} {t : Fin k} (ht : t.val < n) (b : V)
    (tw : List (V × Option (Fin k))) :
    eraseBefore n ((b, some t) :: tw) = eraseBefore n tw := by
  have hnot : ¬ (n ≤ t.val) := Nat.not_le_of_lt ht
  simp [eraseBefore, hnot]

private lemma eraseBefore_cons_some_ge {k : ℕ} {n : ℕ} {t : Fin k} (ht : n ≤ t.val) (b : V)
    (tw : List (V × Option (Fin k))) :
    eraseBefore n ((b, some t) :: tw) = b :: eraseBefore n tw := by
  simp [eraseBefore, ht]

private def StateMatches (M : FATL Q V) {k : ℕ} (jSeq : Fin k → Q × V × Q)
    (s : JumpSimState Q k) (tw : List (V × Option (Fin k))) : Prop :=
  (∀ t : Fin k, s.nextJump.val ≤ t.val → s.status t = .pending) ∧
  (∀ t : Fin k, t.val < s.nextJump.val → s.status t ≠ .pending) ∧
  (∀ t : Fin k, ∀ saw, s.status t = .inFlight saw →
    ∃ tw₁ tw₂, tw = tw₁ ++ ((jSeq t).2.1, some t) :: tw₂ ∧
      (∀ p ∈ tw₁, p.2 ≠ some t) ∧
      (∀ p ∈ tw₂, p.2 ≠ some t) ∧
      (saw = false → eraseBefore t.val tw₁ ≠ []) ∧
      (∀ b ∈ eraseBefore t.val tw₁, M.IsTranslucent (jSeq t).1 b)) ∧
  (∀ t : Fin k, s.status t = .done → ∀ p ∈ tw, p.2 ≠ some t)

private lemma jumpENFA_sound_path (M : FATL Q V) {k : ℕ} (jSeq : Fin k → Q × V × Q)
    {s sf : JumpSimState Q k} {xs : List (Option V)}
    (hp : (jumpENFA M k jSeq).IsPath s sf xs)
    (hacc : sf ∈ (jumpENFA M k jSeq).accept) :
    ∃ tw : List (V × Option (Fin k)),
      tw.map Prod.fst = xs.reduceOption ∧
      StateMatches M jSeq s tw ∧
      M.Run (s.state, eraseBefore s.nextJump.val tw) (sf.state, []) (k - s.nextJump.val) := by
  induction hp with
  | nil s =>
    rcases hacc with ⟨_, hnext, hdone⟩
    refine ⟨[], rfl, ?_, ?_⟩
    · refine ⟨fun t ht ↦ by omega, fun t _ ↦ by rw [hdone t]; simp,
        fun t _ h ↦ ?_, fun t _ p h ↦ by cases h⟩
      rw [hdone t] at h; cases h
    · rw [hnext, Nat.sub_self]
      exact FATL.Run.refl _
  | cons s₂ s₁ sf a rest hstep _ ih =>
    rcases ih hacc with ⟨tw, hmap, hm₂, hr₂⟩
    cases a with
    | none =>
      rcases hstep with ⟨hlt, hst_eq, htrans, hpend, rfl⟩
      set t : Fin k := ⟨s₁.nextJump.val, hlt⟩
      rcases hm₂ with ⟨hge₂, hlt₂, hinfl₂, hdone₂⟩
      have ht_infl : Function.update s₁.status t (.inFlight false) t = .inFlight false := by simp
      rcases hinfl₂ t false ht_infl with ⟨tw₁, tw₂, htw_eq, hno₁, hno₂, hne₁, htr₁⟩
      have hne₁' : eraseBefore t.val tw₁ ≠ [] := hne₁ rfl
      have heq_before : eraseBefore s₁.nextJump.val tw =
          eraseBefore s₁.nextJump.val tw₁ ++ (jSeq t).2.1 :: eraseBefore s₁.nextJump.val tw₂ := by
        rw [htw_eq, eraseBefore_append,
          eraseBefore_cons_some_ge (show s₁.nextJump.val ≤ t.val from le_rfl)]
      have heq_after : eraseBefore (s₁.nextJump.val + 1) tw =
          eraseBefore s₁.nextJump.val tw₁ ++ eraseBefore s₁.nextJump.val tw₂ := by
        have hsub : ∀ l : List (V × Option (Fin k)), (∀ p ∈ l, p.2 ≠ some t) →
            eraseBefore (s₁.nextJump.val + 1) l = eraseBefore s₁.nextJump.val l := by
          intro l hl
          induction l with
          | nil => rfl
          | cons p ps ihp =>
            rcases p with ⟨b, tag⟩
            have hpne : tag ≠ some t := hl (b, tag) List.mem_cons_self
            have hps : ∀ q ∈ ps, q.2 ≠ some t :=
              fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
            cases tag with
            | none => simp [eraseBefore_cons_none, ihp hps]
            | some u =>
              by_cases hu : u.val < s₁.nextJump.val
              · rw [eraseBefore_cons_some_lt (Nat.lt_succ_of_lt hu),
                  eraseBefore_cons_some_lt hu, ihp hps]
              · have hge : s₁.nextJump.val ≤ u.val := Nat.le_of_not_lt hu
                have hne_val : u.val ≠ s₁.nextJump.val := fun heq ↦
                  hpne (congrArg some (Fin.ext heq))
                have hge' : s₁.nextJump.val + 1 ≤ u.val := by omega
                rw [eraseBefore_cons_some_ge hge', eraseBefore_cons_some_ge hge, ihp hps]
        rw [htw_eq, eraseBefore_append,
          eraseBefore_cons_some_lt (show t.val < s₁.nextJump.val + 1 from Nat.lt_succ_self _),
          hsub tw₁ hno₁, hsub tw₂ hno₂]
      have hjump : M.JumpStep (s₁.state, eraseBefore s₁.nextJump.val tw)
          ((jSeq t).2.2, eraseBefore (s₁.nextJump.val + 1) tw) := by
        refine ⟨eraseBefore s₁.nextJump.val tw₁, (jSeq t).2.1, eraseBefore s₁.nextJump.val tw₂,
          hne₁', heq_before, hst_eq.symm ▸ htrans, fun b hb ↦ hst_eq ▸ htr₁ b hb, heq_after⟩
      refine ⟨tw, by simpa using hmap, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro u hu
          by_cases hut : u = t
          · subst hut; exact hpend
          · have hu' : s₁.nextJump.val + 1 ≤ u.val := by
              have : u.val ≠ s₁.nextJump.val := fun heq ↦ hut (Fin.ext heq)
              omega
            simpa [Function.update, hut] using hge₂ u hu'
        · intro u hu
          have hut : u ≠ t := fun heq ↦ by subst heq; exact Nat.lt_irrefl _ hu
          simpa [Function.update, hut] using hlt₂ u (Nat.lt_succ_of_lt hu)
        · intro u saw hu
          have hut : u ≠ t := fun heq ↦ by subst heq; rw [hpend] at hu; cases hu
          exact hinfl₂ u saw (by simpa [Function.update, hut] using hu)
        · intro u hu
          have hut : u ≠ t := fun heq ↦ by subst heq; rw [hpend] at hu; cases hu
          exact hdone₂ u (by simpa [Function.update, hut] using hu)
      · have hsub : k - s₁.nextJump.val = (k - (s₁.nextJump.val + 1)) + 1 := by omega
        rw [hsub]
        exact FATL.Run.jump hjump hr₂
    | some b =>
      rcases hstep with ⟨hchk, q', hq', rfl⟩ | ⟨t, ht_infl, hb_eq, hchk, rfl⟩
      · refine ⟨(b, none) :: tw, by simpa using hmap, ?_, ?_⟩
        · rcases hm₂ with ⟨hge₂, hlt₂, hinfl₂, hdone₂⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro u hu
            have h2 := hge₂ u hu
            simp only [advanceInFlight, u.isLt, ↓reduceIte] at h2
            cases hsu : s₁.status u with
            | pending => rfl
            | inFlight _ => rw [hsu] at h2; cases h2
            | done => rw [hsu] at h2; cases h2
          · intro u hu hpend
            have h2 := hlt₂ u hu
            simp only [advanceInFlight, u.isLt, ↓reduceIte, hpend] at h2
            exact h2 rfl
          · intro u saw hu
            have h2 : advanceInFlight s₁.status k u = .inFlight true := by
              simp [advanceInFlight, u.isLt, hu]
            rcases hinfl₂ u true h2 with ⟨tw₁, tw₂, htw_eq, hno₁, hno₂, _, htr₁⟩
            refine ⟨(b, none) :: tw₁, tw₂, by simp [htw_eq], ?_, hno₂, ?_, ?_⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · simp
              · exact hno₁ p hp'
            · intro _; rw [eraseBefore_cons_none]; simp
            · intro x hx
              rw [eraseBefore_cons_none] at hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · have := hchk u u.isLt; rw [hu] at this; exact this
              · exact htr₁ x hx'
          · intro u hu p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp
            · exact hdone₂ u (by simp [advanceInFlight, u.isLt, hu]) p hp'
        · exact FATL.Run.reg ⟨b, eraseBefore s₁.nextJump.val tw, eraseBefore_cons_none _ _ _,
            hq', rfl⟩ hr₂
      · subst hb_eq
        have ht_lt : t.val < s₁.nextJump.val := by
          by_contra hnot
          have := hm₂.1 t (Nat.le_of_not_lt hnot)
          simp at this
        refine ⟨((jSeq t).2.1, some t) :: tw, by simpa using hmap, ?_, ?_⟩
        · rcases hm₂ with ⟨hge₂, hlt₂, hinfl₂, hdone₂⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro u hu
            have hut : u ≠ t := fun heq ↦ by subst heq; omega
            have h2 := hge₂ u hu
            dsimp only at h2
            rw [Function.update_of_ne hut] at h2
            have hnot_lt : ¬ (u.val < t.val) := by omega
            simpa [advanceInFlight, hnot_lt] using h2
          · intro u hu
            by_cases hut : u = t
            · subst hut; rw [ht_infl]; simp
            · have h2 := hlt₂ u hu
              dsimp only at h2
              rw [Function.update_of_ne hut] at h2
              intro hpend
              simp only [advanceInFlight, hpend] at h2
              split_ifs at h2 <;> exact h2 rfl
          · intro u saw hu
            by_cases hut : u = t
            · subst hut
              rw [ht_infl] at hu; cases hu
              have hdt : Function.update (advanceInFlight s₁.status u.val) u .done u = .done := by
                simp
              refine ⟨[], tw, rfl, (fun _ h ↦ by cases h), hdone₂ u hdt,
                (fun h ↦ by cases h), (fun _ h ↦ by cases h)⟩
            · by_cases hlt_ut : u.val < t.val
              · have h2 : Function.update (advanceInFlight s₁.status t.val) t .done u =
                    .inFlight true := by
                  rw [Function.update_of_ne hut]; simp [advanceInFlight, hlt_ut, hu]
                rcases hinfl₂ u true h2 with ⟨tw₁, tw₂, htw_eq, hno₁, hno₂, _, htr₁⟩
                refine ⟨((jSeq t).2.1, some t) :: tw₁, tw₂, by simp [htw_eq], ?_, hno₂, ?_, ?_⟩
                · intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · simp [Ne.symm hut]
                  · exact hno₁ p hp'
                · intro _; rw [eraseBefore_cons_some_ge (Nat.le_of_lt hlt_ut)]; simp
                · intro x hx
                  rw [eraseBefore_cons_some_ge (Nat.le_of_lt hlt_ut)] at hx
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · have := hchk u hlt_ut; rw [hu] at this; exact this
                  · exact htr₁ x hx'
              · have h2 : Function.update (advanceInFlight s₁.status t.val) t .done u =
                    .inFlight saw := by
                  rw [Function.update_of_ne hut]; simp [advanceInFlight, hlt_ut, hu]
                rcases hinfl₂ u saw h2 with ⟨tw₁, tw₂, htw_eq, hno₁, hno₂, hsaw, htr₁⟩
                have htu : t.val < u.val := by
                  have : u.val ≠ t.val := fun heq ↦ hut (Fin.ext heq)
                  omega
                refine ⟨((jSeq t).2.1, some t) :: tw₁, tw₂, by simp [htw_eq], ?_, hno₂, ?_, ?_⟩
                · intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · simp [Ne.symm hut]
                  · exact hno₁ p hp'
                · intro hsf; rw [eraseBefore_cons_some_lt htu]; exact hsaw hsf
                · intro x hx; rw [eraseBefore_cons_some_lt htu] at hx; exact htr₁ x hx
          · intro u hu p hp
            have hut : u ≠ t := fun heq ↦ by subst heq; rw [ht_infl] at hu; cases hu
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp [Ne.symm hut]
            · have h2 : Function.update (advanceInFlight s₁.status t.val) t .done u = .done := by
                rw [Function.update_of_ne hut]
                simp only [advanceInFlight, hu]
                split_ifs <;> rfl
              exact hdone₂ u h2 p hp'
        · rw [eraseBefore_cons_some_lt ht_lt]
          exact hr₂

private def liftJumpState {k : ℕ} (st0 : JumpStatus) (s : JumpSimState Q k) :
    JumpSimState Q (k + 1) :=
  ⟨s.state, s.nextJump.succ, Fin.cons st0 s.status⟩

private lemma liftJumpState_step_done (M : FATL Q V) {k : ℕ} (j0 : Q × V × Q)
    (jSeq : Fin k → Q × V × Q) {s₁ s₂ : JumpSimState Q k} {a : Option V}
    (hstep : s₂ ∈ (jumpENFA M k jSeq).step s₁ a) :
    liftJumpState .done s₂ ∈
      (jumpENFA M (k + 1) (Fin.cons j0 jSeq)).step (liftJumpState .done s₁) a := by
  cases a with
  | none =>
    rcases hstep with ⟨hlt, hst_eq, htrans, hpend, rfl⟩
    set t : Fin k := ⟨s₁.nextJump.val, hlt⟩
    have hsucc : (⟨s₁.nextJump.val + 1, Nat.succ_lt_succ hlt⟩ : Fin (k + 1)) = t.succ :=
      Fin.ext rfl
    refine ⟨Nat.succ_lt_succ hlt, ?_, ?_, ?_, ?_⟩
    · dsimp only [liftJumpState, Fin.val_succ]; rw [hsucc, Fin.cons_succ]; exact hst_eq
    · dsimp only [liftJumpState, Fin.val_succ]; rw [hsucc, Fin.cons_succ]; exact htrans
    · dsimp only [liftJumpState, Fin.val_succ]; rw [hsucc, Fin.cons_succ]; exact hpend
    · simp only [liftJumpState, Fin.val_succ, JumpSimState.mk.injEq]
      refine ⟨by rw [hsucc, Fin.cons_succ], Fin.ext rfl, funext fun i ↦ ?_⟩
      rw [hsucc]
      refine Fin.cases (by simp [Function.update, (Fin.succ_ne_zero t).symm]) (fun j ↦ ?_) i
      by_cases hje : j = t
      · subst hje; simp [Function.update]
      · have hne : j.succ ≠ t.succ := fun h ↦ hje (Fin.succ_inj.mp h)
        simp [Function.update, hje, hne]
  | some b =>
    rcases hstep with ⟨hchk, q', hq', rfl⟩ | ⟨t, ht_infl, hb, hchk, rfl⟩
    · left
      refine ⟨fun i _ ↦ Fin.cases trivial (fun j ↦ hchk j j.isLt) i, q', hq', ?_⟩
      simp only [liftJumpState, JumpSimState.mk.injEq, true_and]
      exact funext fun i ↦
        Fin.cases (by simp [advanceInFlight]) (fun j ↦ by simp [advanceInFlight]) i
    · right
      refine ⟨t.succ, ht_infl, hb, fun i hi ↦
          Fin.cases (fun _ ↦ trivial) (fun j hj ↦ hchk j (Nat.lt_of_succ_lt_succ hj)) i hi, ?_⟩
      simp only [liftJumpState, JumpSimState.mk.injEq, true_and]
      refine funext fun i ↦
        Fin.cases (by simp [advanceInFlight, Function.update, (Fin.succ_ne_zero t).symm])
          (fun j ↦ ?_) i
      by_cases hjt : j = t
      · subst hjt; simp [Function.update]
      · have hne : j.succ ≠ t.succ := fun h ↦ hjt (Fin.succ_inj.mp h)
        simp only [Function.update_of_ne hjt, Function.update_of_ne hne, Fin.cons_succ,
          advanceInFlight, Fin.val_succ, Nat.succ_lt_succ_iff]

private lemma liftJumpState_isPath_done (M : FATL Q V) {k : ℕ} (j0 : Q × V × Q)
    (jSeq : Fin k → Q × V × Q) {s sf : JumpSimState Q k} {xs : List (Option V)}
    (hp : (jumpENFA M k jSeq).IsPath s sf xs) :
    (jumpENFA M (k + 1) (Fin.cons j0 jSeq)).IsPath (liftJumpState .done s)
      (liftJumpState .done sf) xs := by
  induction hp with
  | nil _ => exact εNFA.IsPath.nil _
  | cons _ _ _ _ _ hstep _ ih =>
    exact εNFA.IsPath.cons _ _ _ _ _ (liftJumpState_step_done M j0 jSeq hstep) ih

private lemma liftJumpState_isPath_inFlight (M : FATL Q V) {k : ℕ} (j0 : Q × V × Q)
    (jSeq : Fin k → Q × V × Q) {s sf : JumpSimState Q k} {xs : List (Option V)} (saw : Bool)
    (htr : ∀ b ∈ xs.reduceOption, M.IsTranslucent j0.1 b)
    (hp : (jumpENFA M k jSeq).IsPath s sf xs) :
    (jumpENFA M (k + 1) (Fin.cons j0 jSeq)).IsPath (liftJumpState (.inFlight saw) s)
      (liftJumpState (.inFlight (saw || !xs.reduceOption.isEmpty)) sf) xs := by
  induction hp generalizing saw with
  | nil _ =>
    simp only [List.reduceOption_nil, List.isEmpty_nil, Bool.not_true, Bool.or_false]
    exact εNFA.IsPath.nil _
  | cons s₂ s₁ sf a rest hstep _ ih =>
    cases a with
    | none =>
      have hst : liftJumpState (.inFlight saw) s₂ ∈
          (jumpENFA M (k + 1) (Fin.cons j0 jSeq)).step (liftJumpState (.inFlight saw) s₁) none := by
        rcases hstep with ⟨hlt, hst_eq, htrans, hpend, rfl⟩
        set t : Fin k := ⟨s₁.nextJump.val, hlt⟩
        have hsucc : (⟨s₁.nextJump.val + 1, Nat.succ_lt_succ hlt⟩ : Fin (k + 1)) = t.succ :=
          Fin.ext rfl
        refine ⟨Nat.succ_lt_succ hlt, ?_, ?_, ?_, ?_⟩
        · dsimp only [liftJumpState, Fin.val_succ]; rw [hsucc, Fin.cons_succ]; exact hst_eq
        · dsimp only [liftJumpState, Fin.val_succ]; rw [hsucc, Fin.cons_succ]; exact htrans
        · dsimp only [liftJumpState, Fin.val_succ]; rw [hsucc, Fin.cons_succ]; exact hpend
        · simp only [liftJumpState, Fin.val_succ, JumpSimState.mk.injEq]
          refine ⟨by rw [hsucc, Fin.cons_succ], Fin.ext rfl, funext fun i ↦ ?_⟩
          rw [hsucc]
          refine Fin.cases (by simp [Function.update, (Fin.succ_ne_zero t).symm]) (fun j ↦ ?_) i
          by_cases hje : j = t
          · subst hje; simp [Function.update]
          · have hne : j.succ ≠ t.succ := fun h ↦ hje (Fin.succ_inj.mp h)
            simp [Function.update, hje, hne]
      simpa using εNFA.IsPath.cons _ _ _ _ _ hst (ih saw htr)
    | some b =>
      have htrb : M.IsTranslucent j0.1 b := htr b (by simp)
      have htr_rest : ∀ c ∈ rest.reduceOption, M.IsTranslucent j0.1 c :=
        fun c hc ↦ htr c (by simp [hc])
      have hst : liftJumpState (.inFlight true) s₂ ∈
          (jumpENFA M (k + 1) (Fin.cons j0 jSeq)).step
            (liftJumpState (.inFlight saw) s₁) (some b) := by
        rcases hstep with ⟨hchk, q', hq', rfl⟩ | ⟨t, ht_infl, hb, hchk, rfl⟩
        · left
          refine ⟨fun i _ ↦ Fin.cases htrb (fun j ↦ hchk j j.isLt) i, q', hq', ?_⟩
          simp only [liftJumpState, JumpSimState.mk.injEq, true_and]
          exact funext fun i ↦
            Fin.cases (by simp [advanceInFlight]) (fun j ↦ by simp [advanceInFlight]) i
        · right
          refine ⟨t.succ, ht_infl, hb, fun i hi ↦
              Fin.cases (fun _ ↦ htrb) (fun j hj ↦ hchk j (Nat.lt_of_succ_lt_succ hj)) i hi, ?_⟩
          simp only [liftJumpState, JumpSimState.mk.injEq, true_and]
          refine funext fun i ↦
            Fin.cases (by simp [advanceInFlight, Function.update, (Fin.succ_ne_zero t).symm])
              (fun j ↦ ?_) i
          by_cases hjt : j = t
          · subst hjt; simp [Function.update]
          · have hne : j.succ ≠ t.succ := fun h ↦ hjt (Fin.succ_inj.mp h)
            simp only [Function.update_of_ne hjt, Function.update_of_ne hne, Fin.cons_succ,
              advanceInFlight, Fin.val_succ, Nat.succ_lt_succ_iff]
      simpa using εNFA.IsPath.cons _ _ _ _ _ hst (ih true htr_rest)

private lemma reduceOption_split {α : Type*} {xs : List (Option α)} {u v : List α}
    (h : xs.reduceOption = u ++ v) :
    ∃ xs₁ xs₂, xs = xs₁ ++ xs₂ ∧ xs₁.reduceOption = u ∧ xs₂.reduceOption = v := by
  induction xs generalizing u with
  | nil =>
    simp only [List.reduceOption_nil] at h
    have hu : u = [] ∧ v = [] := List.append_eq_nil_iff.mp h.symm
    exact ⟨[], [], rfl, hu.1.symm, hu.2.symm⟩
  | cons o rest ih =>
    cases o with
    | none =>
      simp only [List.reduceOption_cons_of_none] at h
      rcases ih h with ⟨xs₁, xs₂, rfl, h1, h2⟩
      exact ⟨none :: xs₁, xs₂, rfl, by simp [h1], h2⟩
    | some a =>
      simp only [List.reduceOption_cons_of_some] at h
      cases u with
      | nil =>
        exact ⟨[], some a :: rest, rfl, rfl, by simpa using h⟩
      | cons b us =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, hrest⟩
        rcases ih hrest with ⟨xs₁, xs₂, rfl, h1, h2⟩
        exact ⟨some a :: xs₁, xs₂, rfl, by simp [h1], h2⟩

private lemma jumpENFA_complete (M : FATL Q V) {q f : Q} {u : List V} {k : ℕ}
    (hf : f ∈ M.accept) (hr : M.Run (q, u) (f, []) k) :
    ∃ (jSeq : Fin k → Q × V × Q) (sf : JumpSimState Q k) (xs : List (Option V)),
      xs.reduceOption = u ∧
      (jumpENFA M k jSeq).IsPath ⟨q, ⟨0, Nat.zero_lt_succ k⟩, fun _ ↦ .pending⟩ sf xs ∧
      sf ∈ (jumpENFA M k jSeq).accept := by
  generalize hc₁ : (q, u) = c₁ at hr
  generalize hc₂ : (f, ([] : List V)) = c₂ at hr
  induction hr generalizing q u with
  | refl _ =>
    rw [← hc₁] at hc₂
    rcases Prod.mk.inj hc₂ with ⟨rfl, rfl⟩
    exact ⟨Fin.elim0, ⟨f, ⟨0, Nat.zero_lt_succ 0⟩, fun _ ↦ .pending⟩, [], rfl,
      εNFA.IsPath.nil _, ⟨hf, rfl, fun t ↦ Fin.elim0 t⟩⟩
  | @reg _ c₂' _ k' hreg _ ih =>
    subst hc₁
    rcases c₂' with ⟨q₂, u₂⟩
    rcases hreg with ⟨a, y, h1, ha, h2⟩
    simp only at h1 h2; subst h1; subst h2
    rcases ih rfl hc₂ with ⟨jSeq, sf, xs, hred, hpath, hacc⟩
    refine ⟨jSeq, sf, some a :: xs, by simp [hred], ?_, hacc⟩
    refine εNFA.IsPath.cons _ _ _ _ _ ?_ hpath
    left
    refine ⟨fun t _ ↦ trivial, q₂, ha, ?_⟩
    simp only [JumpSimState.mk.injEq, true_and]
    exact funext fun t ↦ by simp [advanceInFlight]
  | @jump _ c₂' _ k' hjmp _ ih =>
    subst hc₁
    rcases c₂' with ⟨q₂, u₂⟩
    rcases hjmp with ⟨x, a, y, hxne, h1, ha, htr, h2⟩
    simp only at h1 h2; subst h1; subst h2
    rcases ih rfl hc₂ with ⟨jSeq, sf, xs, hred, hpath, hacc⟩
    let j0 : Q × V × Q := (q, a, q₂)
    let jSeq' : Fin (k' + 1) → Q × V × Q := Fin.cons j0 jSeq
    rcases reduceOption_split hred with ⟨xs₁, xs₂, rfl, hred₁, hred₂⟩
    rcases (jumpENFA M k' jSeq).isPath_append.mp hpath with ⟨sm, hp₁, hp₂⟩
    have hε0 : liftJumpState (.inFlight false) ⟨q₂, ⟨0, Nat.zero_lt_succ k'⟩, fun _ ↦ .pending⟩ ∈
        (jumpENFA M (k' + 1) jSeq').step
          ⟨q, ⟨0, Nat.zero_lt_succ (k' + 1)⟩, fun _ ↦ .pending⟩ none := by
      refine ⟨Nat.zero_lt_succ k', rfl, ha, rfl, ?_⟩
      simp only [liftJumpState, JumpSimState.mk.injEq]
      refine ⟨rfl, Fin.ext rfl, funext fun i ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [Function.update]
      · simp [Function.update, Fin.ext_iff]
    have hp₁' := liftJumpState_isPath_inFlight M j0 jSeq false (hred₁.symm ▸ htr) hp₁
    have hne_bool : (false || !xs₁.reduceOption.isEmpty) = true := by
      rw [hred₁]; cases x with | nil => exact absurd rfl hxne | cons _ _ => rfl
    rw [hne_bool] at hp₁'
    have ha_step : liftJumpState .done sm ∈
        (jumpENFA M (k' + 1) jSeq').step (liftJumpState (.inFlight true) sm) (some a) := by
      right
      refine ⟨0, rfl, rfl, fun t ht ↦ by simp at ht, ?_⟩
      simp only [liftJumpState, JumpSimState.mk.injEq, true_and]
      exact funext fun i ↦ Fin.cases (by simp [Function.update])
        (fun j ↦ by simp [Function.update, advanceInFlight]) i
    have hp₂' := liftJumpState_isPath_done M j0 jSeq hp₂
    have hfull : (jumpENFA M (k' + 1) jSeq').IsPath
        ⟨q, ⟨0, Nat.zero_lt_succ (k' + 1)⟩, fun _ ↦ .pending⟩
        (liftJumpState .done sf) (none :: (xs₁ ++ some a :: xs₂)) :=
      εNFA.IsPath.cons _ _ _ _ _ hε0
        ((jumpENFA M (k' + 1) jSeq').isPath_append.mpr
          ⟨liftJumpState (.inFlight true) sm, hp₁',
            εNFA.IsPath.cons _ _ _ _ _ ha_step hp₂'⟩)
    refine ⟨jSeq', liftJumpState .done sf, none :: (xs₁ ++ some a :: xs₂), ?_, hfull, ?_⟩
    · simp [List.reduceOption_append, hred₁, hred₂]
    · rcases hacc with ⟨hacc_st, hacc_next, hacc_done⟩
      exact ⟨hacc_st, by simp [liftJumpState, hacc_next], fun i ↦ Fin.cases rfl hacc_done i⟩

/-- **Lemma `constant2` (`main.tex:561-563`)**: Given a finite-state FATL `M` over a finite
alphabet `V` and an integer `c`, the language `L(M, ≤ c)` is regular. -/
theorem isRegular_fatlLangBounded [Finite Q] [Finite V] (M : FATL Q V) (c : ℕ) :
    (M.langBounded c).IsRegular := by
  have heq : M.langBounded c =
      ⨆ (k : Fin (c + 1)), ⨆ (jSeq : Fin k.val → Q × V × Q),
        (jumpENFA M k.val jSeq).accepts := by
    ext w
    simp only [Language.mem_iSup]
    rw [M.mem_langBounded_iff]
    constructor
    · rintro ⟨f, hf, k, hk, hr⟩
      rcases jumpENFA_complete M hf hr with ⟨jSeq, sf, xs, hred, hpath, hacc⟩
      refine ⟨⟨k, Nat.lt_succ_of_le hk⟩, jSeq, sf, hacc, ?_⟩
      exact (jumpENFA M k jSeq).mem_evalFrom_iff_exists_path.mpr ⟨xs, hred, hpath⟩
    · rintro ⟨⟨k, hk⟩, jSeq, sf, hacc, heval⟩
      rcases (jumpENFA M k jSeq).mem_evalFrom_iff_exists_path.mp heval with ⟨xs, hred, hpath⟩
      rcases jumpENFA_sound_path M jSeq hpath hacc with ⟨tw, hmap, _, hr⟩
      have herase : eraseBefore 0 tw = w := by
        rw [eraseBefore_zero, hmap, hred]
      rw [herase] at hr
      exact ⟨sf.state, hacc.1, k, Nat.lt_succ_iff.mp hk, by simpa using hr⟩
  rw [heq]
  have h1 : (⨆ (k : Fin (c + 1)), ⨆ (jSeq : Fin k.val → Q × V × Q),
      (jumpENFA M k.val jSeq).accepts) =
      ⨆ (k : Fin (c + 1)) (_ : k ∈ (Set.univ : Set (Fin (c + 1)))),
        ⨆ (jSeq : Fin k.val → Q × V × Q)
          (_ : jSeq ∈ (Set.univ : Set (Fin k.val → Q × V × Q))),
          (jumpENFA M k.val jSeq).accepts := by
    ext w; simp
  rw [h1]
  exact Cslib.Language.IsRegular.iSup fun k _ ↦
    Cslib.Language.IsRegular.iSup fun jSeq _ ↦ isRegular_of_εNFA (jumpENFA M k.val jSeq)

end Constant2

/-! ### Theorem (`main.tex:567-569`): `JCL(1) = REG` -/

/-- **Theorem (`main.tex:567-569`)**: `JCL(1)` equals the class of regular languages. -/
theorem jcl_one_eq_reg {V : Type*} [Finite V] :
    JCL (V := V) (fun _ ↦ 1) = { L : Language V | L.IsRegular } := by
  ext L
  simp only [JCL, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q, hQ, M, rfl, hbigO⟩
    rcases isBigO_const_one_iff.mp hbigO with ⟨C, hC⟩
    have hlang_eq : M.language = M.langBounded C := by
      ext w
      change w ∈ M.language ↔ w ∈ M.language ∧ M.jcWord w ≤ C
      simp only [iff_self_and]
      intro _
      exact le_trans (M.jcWord_le_jc w) (hC w.length)
    rw [hlang_eq]
    exact isRegular_fatlLangBounded M C
  · rintro ⟨σ, hσ, D, rfl⟩
    let M : FATL σ V := {
      start := D.start
      accept := D.accept
      trans := fun q a ↦ {D.step q a}
    }
    have hnojump : ∀ c₁ c₂, ¬ M.JumpStep c₁ c₂ := by
      rintro c₁ c₂ ⟨x, a, y, hx, _, _, htr, _⟩
      cases x with
      | nil => exact hx rfl
      | cons b x' => exact htr b List.mem_cons_self (D.step c₁.1 b) rfl
    have hrun_iff : ∀ (q f : σ) (w : List V),
        (∃ k, M.Run (q, w) (f, []) k) ↔ D.evalFrom q w = f := by
      intro q f w
      induction w generalizing q with
      | nil =>
        constructor
        · rintro ⟨k, hr⟩
          cases hr with
          | refl => rfl
          | reg h => rcases h with ⟨_, _, h1, _, _⟩; cases h1
          | jump h => exact absurd h (hnojump _ _)
        · intro h; subst h; exact ⟨0, FATL.Run.refl _⟩
      | cons a ws ih =>
        constructor
        · rintro ⟨k, hr⟩
          cases hr with
          | @reg _ c₂ _ _ h hrest =>
            rcases h with ⟨a', y', h1, ha, h2⟩
            simp only [List.cons.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩
            have hq : c₂.1 = D.step q a := ha
            rw [DFA.evalFrom_cons]
            exact (ih (D.step q a)).mp ⟨k, by rw [← hq, ← h2]; exact hrest⟩
          | jump h => exact absurd h (hnojump _ _)
        · intro h
          rw [DFA.evalFrom_cons] at h
          rcases (ih (D.step q a)).mpr h with ⟨k, hr⟩
          exact ⟨k, FATL.Run.reg (c₂ := (D.step q a, ws)) ⟨a, ws, rfl, rfl, rfl⟩ hr⟩
    refine ⟨σ, inferInstance, M, ?_, ?_⟩
    · ext w
      rw [M.mem_language_iff, DFA.mem_accepts, DFA.eval]
      constructor
      · rintro ⟨f, hf, k, hr⟩
        exact ((hrun_iff D.start f w).mp ⟨k, hr⟩) ▸ hf
      · intro hacc
        rcases (hrun_iff D.start (D.evalFrom D.start w) w).mpr rfl with ⟨k, hr⟩
        exact ⟨D.evalFrom D.start w, hacc, k, hr⟩
    · refine IsBigO.of_le (fun n ↦ ?_)
      rw [M.jc_le_iff]
      intro w _
      by_cases hw : w ∈ M.language
      · have hrun0 : ∀ (q : σ) (u : List V), M.Run (q, u) (D.evalFrom q u, []) 0 := by
          intro q u
          induction u generalizing q with
          | nil => exact FATL.Run.refl _
          | cons a us ih =>
            rw [DFA.evalFrom_cons]
            exact FATL.Run.reg (c₂ := (D.step q a, us)) ⟨a, us, rfl, rfl, rfl⟩ (ih (D.step q a))
        rcases (M.mem_language_iff w).mp hw with ⟨f, hf, k, hr⟩
        have heq : D.evalFrom D.start w = f := (hrun_iff D.start f w).mp ⟨k, hr⟩
        have hle0 := M.jcWord_le_of_run (heq ▸ hf) (hrun0 D.start w)
        omega
      · rw [M.jcWord_eq_zero_of_not_mem hw]
        exact Nat.zero_le 1

end Papers.arxiv_2309_02749
