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

public import Mathlib.Algebra.Group.Defs
public import Mathlib.GroupTheory.Finiteness
public import Papers.arxiv_2309_02749.Prelims
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Section 4 (Part 1): Extended Finite Automata over Groups and Monoids

Definitions and core regularity theorems from Section 4 of Victor Mitrana and Mihaela Păun,
*"On the Degree of Extension of Some Models Defining Non-Regular Languages"*
(`arXiv:2309.02749`, `main.tex:314-415`).

## Main definitions

* `Papers.arxiv_2309_02749.EFA`: extended finite automaton over a monoid/group `M`.
* `Papers.arxiv_2309_02749.EFA.gmcWord`, `EFA.gmc`, `EFA.langBounded`: group memory
  complexity measures (`main.tex:372-394`).
* `Papers.arxiv_2309_02749.PolycyclicMonoid`: the polycyclic monoid `P_k` (`main.tex:411-415`).
* `Papers.arxiv_2309_02749.AcceptedByEFA`: languages accepted by some finite-state EFA over `M`.

## Main results

* `isRegular_efaLangBounded` (Theorem `constanta`, `main.tex:398-400`): `L(A, ≤ c)` is regular.
* `isRegular_efa_of_fg_finite` (Theorem, `main.tex:402-405`): EFA over a locally finite group
  accepts a regular language.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Extended finite automata over a monoid/group (`main.tex:316-394`) -/

/-- An extended finite automaton (EFA) over a monoid or group `(M, ·, 1)` (`main.tex:319-325`):
`A = (Q, V, M, f, q₀, F)` with `f : Q → V → Finset (Q × M)`. -/
@[ext]
structure EFA (Q V M : Type*) [Monoid M] where
  /-- Initial state `q₀`. -/
  start : Q
  /-- Accepting states `F`. -/
  accept : Set Q
  /-- Transition function `f : Q → V → Finset (Q × M)`. -/
  trans : Q → V → Finset (Q × M)

namespace EFA

variable {Q V M : Type*} [Monoid M]

/-- One step `(q, a :: w, m) ⊨_A (s, w, m * r)` iff `(s, r) ∈ f(q, a)` (`main.tex:335`). -/
def Step (A : EFA Q V M) (c₁ c₂ : Q × List V × M) : Prop :=
  ∃ a w r, c₁.2.1 = a :: w ∧ (c₂.1, r) ∈ A.trans c₁.1 a ∧ c₂.2.1 = w ∧ c₂.2.2 = c₁.2.2 * r

/-- Characterization of `EFA.Step`. -/
theorem step_iff (A : EFA Q V M) (c₁ c₂ : Q × List V × M) :
    A.Step c₁ c₂ ↔
      ∃ a w r, c₁.2.1 = a :: w ∧ (c₂.1, r) ∈ A.trans c₁.1 a ∧ c₂.2.1 = w ∧ c₂.2.2 = c₁.2.2 * r :=
  Iff.rfl

/-- Multi-step computation tracking the exact number of non-regular transitions (`r ≠ 1`,
matching `N(C_A(w))` in `main.tex:372-379`). -/
inductive Run (A : EFA Q V M) : Q × List V × M → Q × List V × M → ℕ → Prop
  | refl (c : Q × List V × M) : A.Run c c 0
  | reg {q s : Q} {a : V} {w : List V} {m : M} {c₃ : Q × List V × M} {k : ℕ}
      (h : (s, (1 : M)) ∈ A.trans q a) (hr : A.Run (s, w, m) c₃ k) :
      A.Run (q, a :: w, m) c₃ k
  | nonreg {q s : Q} {a : V} {w : List V} {m r : M} {c₃ : Q × List V × M} {k : ℕ}
      (hr1 : r ≠ 1) (h : (s, r) ∈ A.trans q a) (hr : A.Run (s, w, m * r) c₃ k) :
      A.Run (q, a :: w, m) c₃ (k + 1)

/-- Concatenation of EFA runs adds their non-regular step counts. -/
theorem Run.trans {A : EFA Q V M} {c₁ c₂ c₃ : Q × List V × M} {k₁ k₂ : ℕ}
    (h₁ : A.Run c₁ c₂ k₁) (h₂ : A.Run c₂ c₃ k₂) : A.Run c₁ c₃ (k₁ + k₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | reg h _ ih => exact Run.reg h (ih h₂)
  | nonreg hr1 h _ ih =>
    have := Run.nonreg hr1 h (ih h₂)
    simpa [Nat.succ_add] using this

/-- Inversion lemma for an EFA run starting on the empty word. -/
theorem Run.inv_nil {A : EFA Q V M} {q₁ q₂ : Q} {m₁ m₂ : M} {k : ℕ}
    (h : A.Run (q₁, [], m₁) (q₂, [], m₂) k) : q₁ = q₂ ∧ m₁ = m₂ ∧ k = 0 := by
  generalize hc₁ : (q₁, ([] : List V), m₁) = c₁ at h
  generalize hc₂ : (q₂, ([] : List V), m₂) = c₂ at h
  cases h with
  | refl =>
    rw [← hc₁] at hc₂
    rcases Prod.mk.inj hc₂ with ⟨rfl, hc'⟩
    rcases Prod.mk.inj hc' with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | reg _ _ => cases (Prod.mk.inj (Prod.mk.inj hc₁).2).1
  | nonreg _ _ _ => cases (Prod.mk.inj (Prod.mk.inj hc₁).2).1

/-- Inversion lemma for an EFA run starting on a nonempty word `a :: w`. -/
theorem Run.inv_cons {A : EFA Q V M} {q₁ q₂ : Q} {a : V} {w : List V} {m₁ m₂ : M} {k : ℕ}
    (h : A.Run (q₁, a :: w, m₁) (q₂, [], m₂) k) :
    (∃ s, (s, (1 : M)) ∈ A.trans q₁ a ∧ A.Run (s, w, m₁) (q₂, [], m₂) k) ∨
    (∃ s r k', k = k' + 1 ∧ r ≠ 1 ∧ (s, r) ∈ A.trans q₁ a ∧
      A.Run (s, w, m₁ * r) (q₂, [], m₂) k') := by
  generalize hc₁ : (q₁, a :: w, m₁) = c₁ at h
  generalize hc₂ : (q₂, ([] : List V), m₂) = c₂ at h
  cases h with
  | refl =>
    rw [← hc₁] at hc₂
    cases (Prod.mk.inj (Prod.mk.inj hc₂).2).1
  | @reg _ s _ _ _ _ _ htr hrest =>
    rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
    rcases Prod.mk.inj hc' with ⟨hw', rfl⟩
    rcases List.cons.inj hw' with ⟨rfl, rfl⟩
    subst hc₂
    exact Or.inl ⟨s, htr, hrest⟩
  | @nonreg _ s _ _ _ r _ k' hr1 htr hrest =>
    rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
    rcases Prod.mk.inj hc' with ⟨hw', rfl⟩
    rcases List.cons.inj hw' with ⟨rfl, rfl⟩
    subst hc₂
    exact Or.inr ⟨s, r, k', rfl, hr1, htr, hrest⟩

/-- The number of non-regular steps in an EFA run is bounded by the number of consumed symbols. -/
theorem Run.length_step {A : EFA Q V M} {c₁ c₂ : Q × List V × M} {k : ℕ}
    (h : A.Run c₁ c₂ k) : c₂.2.1.length + k ≤ c₁.2.1.length := by
  induction h with
  | refl => simp
  | reg _ _ ih => simp only [List.length_cons] at ih ⊢; omega
  | nonreg _ _ _ ih => simp only [List.length_cons] at ih ⊢; omega

private lemma efa_run_mul_left_aux {A : EFA Q V M} {c₁ c₂ : Q × List V × M} {k : ℕ}
    (h : A.Run c₁ c₂ k) (g : M) :
    A.Run (c₁.1, c₁.2.1, g * c₁.2.2) (c₂.1, c₂.2.1, g * c₂.2.2) k := by
  induction h with
  | refl _ => exact Run.refl _
  | reg htr _ ih => exact Run.reg htr ih
  | nonreg hr1 htr _ ih =>
    have h' := ih
    rw [← mul_assoc] at h'
    exact Run.nonreg hr1 htr h'

/-- Multiplying the initial register on the left shifts all register values uniformly. -/
theorem Run.mul_left {A : EFA Q V M} {q₁ q₂ : Q} {w₁ w₂ : List V} {m₁ m₂ : M} {k : ℕ}
    (h : A.Run (q₁, w₁, m₁) (q₂, w₂, m₂) k) (g : M) :
    A.Run (q₁, w₁, g * m₁) (q₂, w₂, g * m₂) k :=
  efa_run_mul_left_aux h g

/-- Any counted EFA run induces a multi-step `EFA.Step` derivation. -/
theorem Run.to_reflTransGen {A : EFA Q V M} {c₁ c₂ : Q × List V × M} {k : ℕ}
    (h : A.Run c₁ c₂ k) : Relation.ReflTransGen A.Step c₁ c₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @reg q s a w m c₃ k htr _ ih =>
    exact Relation.ReflTransGen.head (b := (s, w, m))
      ⟨a, w, 1, rfl, htr, rfl, (mul_one m).symm⟩ ih
  | @nonreg q s a w m r c₃ k _ htr _ ih =>
    exact Relation.ReflTransGen.head (b := (s, w, m * r))
      ⟨a, w, r, rfl, htr, rfl, rfl⟩ ih

/-- Any multi-step `EFA.Step` derivation carries some non-regular step count `k`. -/
theorem exists_run_of_reflTransGen {A : EFA Q V M} {c₁ c₂ : Q × List V × M}
    (h : Relation.ReflTransGen A.Step c₁ c₂) : ∃ k, A.Run c₁ c₂ k := by
  classical
  induction h with
  | refl => exact ⟨0, Run.refl _⟩
  | @tail b c _ hstep ih =>
    rcases ih with ⟨k, hk⟩
    rcases b with ⟨qb, wb, mb⟩
    rcases c with ⟨qc, wc, mc⟩
    rcases hstep with ⟨a, w, r, hwb, htr, hwc, hmc⟩
    simp only at hwb hwc hmc
    subst hwb; subst hwc; subst hmc
    by_cases hr1 : r = 1
    · subst hr1
      rw [mul_one]
      exact ⟨k, hk.trans (Run.reg htr (Run.refl _))⟩
    · exact ⟨k + 1, hk.trans (Run.nonreg hr1 htr (Run.refl _))⟩

/-- The language accepted by an EFA `A` (`main.tex:341-348`). -/
def language (A : EFA Q V M) : Language V :=
  { w | ∃ f ∈ A.accept, Relation.ReflTransGen A.Step (A.start, w, 1) (f, [], 1) }

/-- Characterization of `EFA.language` via `EFA.Run`. -/
theorem mem_language_iff (A : EFA Q V M) (w : List V) :
    w ∈ A.language ↔ ∃ f ∈ A.accept, ∃ k, A.Run (A.start, w, 1) (f, [], 1) k := by
  constructor
  · rintro ⟨f, hf, hr⟩
    rcases exists_run_of_reflTransGen hr with ⟨k, hk⟩
    exact ⟨f, hf, k, hk⟩
  · rintro ⟨f, hf, k, hk⟩
    exact ⟨f, hf, hk.to_reflTransGen⟩

/-- Group memory complexity `gmc_A(w)` of a word `w` (`main.tex:381-387`):
minimum number of non-regular transitions over accepting computations, or `0` if `w ∉ L(A)`. -/
noncomputable def gmcWord (A : EFA Q V M) (w : List V) : ℕ :=
  sInf { k | ∃ f ∈ A.accept, A.Run (A.start, w, 1) (f, [], 1) k }

/-- Words outside `L(A)` have `gmcWord` equal to `0`. -/
theorem gmcWord_eq_zero_of_not_mem (A : EFA Q V M) {w : List V} (hw : w ∉ A.language) :
    A.gmcWord w = 0 := by
  have hempty : { k | ∃ f ∈ A.accept, A.Run (A.start, w, 1) (f, [], 1) k } = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨f, hf, hr⟩
    exact hw ((A.mem_language_iff w).mpr ⟨f, hf, k, hr⟩)
  simp [gmcWord, hempty]

/-- Any accepting run with `k` non-regular transitions upper-bounds `gmcWord`. -/
theorem gmcWord_le_of_run (A : EFA Q V M) {w : List V} {f : Q} {k : ℕ}
    (hf : f ∈ A.accept) (hr : A.Run (A.start, w, 1) (f, [], 1) k) : A.gmcWord w ≤ k :=
  Nat.sInf_le ⟨f, hf, hr⟩

/-- Every accepted word admits an accepting run achieving `A.gmcWord w`. -/
theorem exists_run_gmcWord (A : EFA Q V M) {w : List V} (hw : w ∈ A.language) :
    ∃ f ∈ A.accept, A.Run (A.start, w, 1) (f, [], 1) (A.gmcWord w) := by
  have hne : { k | ∃ f ∈ A.accept, A.Run (A.start, w, 1) (f, [], 1) k }.Nonempty := by
    rcases (A.mem_language_iff w).mp hw with ⟨f, hf, k, hr⟩
    exact ⟨k, f, hf, hr⟩
  exact Nat.sInf_mem hne

/-- `gmcWord` is bounded above by word length. -/
theorem gmcWord_le_length (A : EFA Q V M) (w : List V) : A.gmcWord w ≤ w.length := by
  by_cases hw : w ∈ A.language
  · rcases A.exists_run_gmcWord hw with ⟨f, _, hr⟩
    have hlen := hr.length_step
    simpa using hlen
  · rw [A.gmcWord_eq_zero_of_not_mem hw]
    exact Nat.zero_le _

/-- Group memory complexity `gmc_A(n) = max { gmc_A(w) | |w| = n }` (`main.tex:390`). -/
noncomputable def gmc (A : EFA Q V M) (n : ℕ) : ℕ :=
  sSup { k | ∃ w : List V, w.length = n ∧ A.gmcWord w = k }

/-- Every word's `gmcWord` is at most `A.gmc w.length`. -/
theorem gmcWord_le_gmc (A : EFA Q V M) (w : List V) : A.gmcWord w ≤ A.gmc w.length := by
  refine le_csSup ?_ ⟨w, rfl, rfl⟩
  refine ⟨w.length, ?_⟩
  rintro k ⟨u, hu, rfl⟩
  exact hu ▸ A.gmcWord_le_length u

/-- Characterization of `A.gmc n ≤ c` over all words of length `n`. -/
theorem gmc_le_iff (A : EFA Q V M) (n c : ℕ) :
    A.gmc n ≤ c ↔ ∀ w : List V, w.length = n → A.gmcWord w ≤ c := by
  constructor
  · intro h w hw
    exact le_trans (hw ▸ A.gmcWord_le_gmc w) h
  · intro h
    by_cases hne : { k | ∃ w : List V, w.length = n ∧ A.gmcWord w = k }.Nonempty
    · refine csSup_le hne ?_
      rintro k ⟨w, hw, rfl⟩
      exact h w hw
    · simp only [gmc]
      rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp

/-- Bounded group-memory language `L(A, ≤ c) = {w ∈ L(A) | gmc_A(w) ≤ c}` (`main.tex:393`). -/
def langBounded (A : EFA Q V M) (c : ℕ) : Language V :=
  { w | w ∈ A.language ∧ A.gmcWord w ≤ c }

/-- Characterization of membership in `A.langBounded c`. -/
theorem mem_langBounded_iff (A : EFA Q V M) (c : ℕ) (w : List V) :
    w ∈ A.langBounded c ↔ ∃ f ∈ A.accept, ∃ k ≤ c, A.Run (A.start, w, 1) (f, [], 1) k := by
  constructor
  · rintro ⟨hw, hle⟩
    rcases A.exists_run_gmcWord hw with ⟨f, hf, hr⟩
    exact ⟨f, hf, A.gmcWord w, hle, hr⟩
  · rintro ⟨f, hf, k, hk, hr⟩
    exact ⟨(A.mem_language_iff w).mpr ⟨f, hf, k, hr⟩, le_trans (A.gmcWord_le_of_run hf hr) hk⟩

/-- Transport an EFA along a monoid homomorphism `φ : M →* N`. When `φ` is injective, this
preserves both the accepted language and exact group memory complexity. -/
noncomputable def mapMonoid {N : Type*} [Monoid N] (A : EFA Q V M) (φ : M →* N) : EFA Q V N where
  start := A.start
  accept := A.accept
  trans q a := by
    classical
    exact (A.trans q a).image (fun p ↦ (p.1, φ p.2))

/-- Start state of `EFA.mapMonoid`. -/
theorem mapMonoid_start {N : Type*} [Monoid N] (A : EFA Q V M) (φ : M →* N) :
    (A.mapMonoid φ).start = A.start := by
  simp [mapMonoid]

/-- Accepting states of `EFA.mapMonoid`. -/
theorem mapMonoid_accept {N : Type*} [Monoid N] (A : EFA Q V M) (φ : M →* N) :
    (A.mapMonoid φ).accept = A.accept := by
  simp [mapMonoid]

/-- Transitions of `EFA.mapMonoid`. -/
theorem mem_mapMonoid_trans {N : Type*} [Monoid N] (A : EFA Q V M) (φ : M →* N)
    {q : Q} {a : V} {p : Q × N} :
    p ∈ (A.mapMonoid φ).trans q a ↔ ∃ r : M, (p.1, r) ∈ A.trans q a ∧ φ r = p.2 := by
  classical
  simp only [mapMonoid, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨s, r, hmem, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, hr⟩
    exact ⟨r, hmem, hr⟩
  · rintro ⟨r, hmem, hr⟩
    exact ⟨p.1, r, hmem, Prod.ext rfl hr⟩

/-- Exact run correspondence for `EFA.mapMonoid` along an injective homomorphism. -/
theorem mapMonoid_run_iff {N : Type*} [Monoid N] (A : EFA Q V M) (φ : M →* N)
    (hinj : Function.Injective φ) {q₁ q₂ : Q} {w₁ w₂ : List V} {m₁ m₂ : M} {k : ℕ} :
    (A.mapMonoid φ).Run (q₁, w₁, φ m₁) (q₂, w₂, φ m₂) k ↔ A.Run (q₁, w₁, m₁) (q₂, w₂, m₂) k := by
  classical
  constructor
  · intro h
    generalize hc₁ : (q₁, w₁, φ m₁) = c₁ at h
    generalize hc₂ : (q₂, w₂, φ m₂) = c₂ at h
    induction h generalizing q₁ w₁ m₁ with
    | refl _ =>
      rw [← hc₁] at hc₂
      rcases Prod.mk.inj hc₂ with ⟨rfl, hc'⟩
      rcases Prod.mk.inj hc' with ⟨rfl, hm⟩
      rw [hinj hm]
      exact Run.refl _
    | @reg q s a w m c₃ k' htr _ ih =>
      rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
      rcases Prod.mk.inj hc' with ⟨rfl, hm⟩
      subst hm
      simp only [mapMonoid, Finset.mem_image, Prod.mk.injEq] at htr
      rcases htr with ⟨⟨s', r'⟩, hmem, rfl, hφr⟩
      have hr1 : r' = 1 := hinj (hφr.trans φ.map_one.symm)
      subst hr1
      exact Run.reg hmem (ih rfl hc₂)
    | @nonreg q s a w m r c₃ k' hr1 htr _ ih =>
      rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
      rcases Prod.mk.inj hc' with ⟨rfl, hm⟩
      subst hm
      simp only [mapMonoid, Finset.mem_image, Prod.mk.injEq] at htr
      rcases htr with ⟨⟨s', r'⟩, hmem, rfl, rfl⟩
      have hr'1 : r' ≠ 1 := fun h1 ↦ hr1 (by rw [h1, φ.map_one])
      exact Run.nonreg hr'1 hmem (ih (by simp [φ.map_mul]) hc₂)
  · intro h
    generalize hc₁ : (q₁, w₁, m₁) = c₁ at h
    generalize hc₂ : (q₂, w₂, m₂) = c₂ at h
    induction h generalizing q₁ w₁ m₁ with
    | refl _ =>
      rw [← hc₁] at hc₂
      rcases Prod.mk.inj hc₂ with ⟨rfl, hc'⟩
      rcases Prod.mk.inj hc' with ⟨rfl, rfl⟩
      exact Run.refl _
    | @reg q s a w m c₃ k' htr _ ih =>
      rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
      rcases Prod.mk.inj hc' with ⟨rfl, rfl⟩
      refine Run.reg (s := s) ?_ (ih rfl hc₂)
      simp only [mapMonoid, Finset.mem_image]
      exact ⟨(s, 1), htr, by simp⟩
    | @nonreg q s a w m r c₃ k' hr1 htr _ ih =>
      rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
      rcases Prod.mk.inj hc' with ⟨rfl, rfl⟩
      have hφ1 : φ r ≠ 1 := fun h1 ↦ hr1 (hinj (h1.trans φ.map_one.symm))
      refine Run.nonreg (s := s) hφ1 ?_ ?_
      · simp only [mapMonoid, Finset.mem_image]
        exact ⟨(s, r), htr, rfl⟩
      · simpa [φ.map_mul] using ih rfl hc₂

/-- Transporting along an injective homomorphism preserves `EFA.language`. -/
theorem mapMonoid_language {N : Type*} [Monoid N] (A : EFA Q V M) (φ : M →* N)
    (hinj : Function.Injective φ) : (A.mapMonoid φ).language = A.language := by
  ext w
  rw [(A.mapMonoid φ).mem_language_iff, A.mem_language_iff]
  have hstart : (A.mapMonoid φ).start = A.start := rfl
  have hacc : (A.mapMonoid φ).accept = A.accept := rfl
  rw [hstart, hacc]
  constructor
  · rintro ⟨f, hf, k, hr⟩
    rw [← φ.map_one] at hr
    exact ⟨f, hf, k, (A.mapMonoid_run_iff φ hinj).mp hr⟩
  · rintro ⟨f, hf, k, hr⟩
    have hr' := (A.mapMonoid_run_iff φ hinj).mpr hr
    rw [φ.map_one] at hr'
    exact ⟨f, hf, k, hr'⟩

/-- Transporting along an injective homomorphism preserves `EFA.gmc`. -/
theorem mapMonoid_gmc {N : Type*} [Monoid N] (A : EFA Q V M) (φ : M →* N)
    (hinj : Function.Injective φ) (n : ℕ) : (A.mapMonoid φ).gmc n = A.gmc n := by
  have hstart : (A.mapMonoid φ).start = A.start := rfl
  have hacc : (A.mapMonoid φ).accept = A.accept := rfl
  have hw : ∀ w, (A.mapMonoid φ).gmcWord w = A.gmcWord w := by
    intro w
    simp only [gmcWord]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    rw [hstart, hacc]
    constructor
    · rintro ⟨f, hf, hr⟩
      rw [← φ.map_one] at hr
      exact ⟨f, hf, (A.mapMonoid_run_iff φ hinj).mp hr⟩
    · rintro ⟨f, hf, hr⟩
      have hr' := (A.mapMonoid_run_iff φ hinj).mpr hr
      rw [φ.map_one] at hr'
      exact ⟨f, hf, hr'⟩
  simp [gmc, hw]

/-- All monoid elements appearing on transitions of `A` (finite when `Q, V` are finite). -/
noncomputable def transitionElements [Fintype Q] [Fintype V] (A : EFA Q V M) : Finset M := by
  classical
  exact Finset.univ.biUnion fun q : Q ↦ Finset.univ.biUnion fun a : V ↦
    (A.trans q a).image Prod.snd

/-- Every monoid element labeling a transition of `A` belongs to `A.transitionElements`. -/
theorem mem_transitionElements [Fintype Q] [Fintype V] (A : EFA Q V M) {q s : Q} {a : V} {r : M}
    (h : (s, r) ∈ A.trans q a) : r ∈ A.transitionElements := by
  classical
  simp only [transitionElements, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨q, a, (s, r), h, rfl⟩

end EFA

/-- Predicate that a language `L` over `V` is accepted by some finite-state EFA over `M`. -/
def AcceptedByEFA (M : Type*) [Monoid M] {V : Type*} (L : Language V) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : EFA Q V M), A.language = L

/-- Characterization of `AcceptedByEFA`. -/
theorem mem_acceptedByEFA_iff {M : Type*} [Monoid M] {V : Type*} {L : Language V} :
    AcceptedByEFA M L ↔ ∃ (Q : Type) (_ : Finite Q) (A : EFA Q V M), A.language = L :=
  Iff.rfl

/-- Any finite-state EFA over `M` (at any universe level for `Q`) witnesses `AcceptedByEFA M`. -/
theorem acceptedByEFA_of_efa {Q V M : Type*} [Monoid M] [Finite Q] (A : EFA Q V M) :
    AcceptedByEFA M A.language := by
  classical
  rcases Finite.exists_equiv_fin Q with ⟨n, ⟨e⟩⟩
  let A' : EFA (Fin n) V M := {
    start := e A.start
    accept := e '' A.accept
    trans := fun q a ↦ (A.trans (e.symm q) a).image (fun p ↦ (e p.1, p.2))
  }
  have hrun : ∀ {q₁ q₂ : Q} {w₁ w₂ : List V} {m₁ m₂ : M} {k : ℕ},
      A'.Run (e q₁, w₁, m₁) (e q₂, w₂, m₂) k ↔ A.Run (q₁, w₁, m₁) (q₂, w₂, m₂) k := by
    intro q₁ q₂ w₁ w₂ m₁ m₂ k
    constructor
    · intro h
      generalize hc₁ : (e q₁, w₁, m₁) = c₁ at h
      generalize hc₂ : (e q₂, w₂, m₂) = c₂ at h
      induction h generalizing q₁ w₁ m₁ with
      | refl =>
        rw [← hc₁] at hc₂
        rcases Prod.mk.inj hc₂ with ⟨hq, hc'⟩
        rcases Prod.mk.inj hc' with ⟨rfl, rfl⟩
        rw [e.injective hq]
        exact EFA.Run.refl _
      | @reg q s a w m c₃ k' htr _ ih =>
        rcases Prod.mk.inj hc₁ with ⟨hq, hc'⟩
        rcases Prod.mk.inj hc' with ⟨rfl, rfl⟩
        subst hq
        simp only [A', Equiv.symm_apply_apply, Finset.mem_image, Prod.mk.injEq] at htr
        rcases htr with ⟨⟨s', r'⟩, hmem, rfl, rfl⟩
        exact EFA.Run.reg hmem (ih rfl hc₂)
      | @nonreg q s a w m r c₃ k' hr1 htr _ ih =>
        rcases Prod.mk.inj hc₁ with ⟨hq, hc'⟩
        rcases Prod.mk.inj hc' with ⟨rfl, rfl⟩
        subst hq
        simp only [A', Equiv.symm_apply_apply, Finset.mem_image, Prod.mk.injEq] at htr
        rcases htr with ⟨⟨s', r'⟩, hmem, rfl, rfl⟩
        exact EFA.Run.nonreg hr1 hmem (ih rfl hc₂)
    · intro h
      generalize hc₁ : (q₁, w₁, m₁) = c₁ at h
      generalize hc₂ : (q₂, w₂, m₂) = c₂ at h
      induction h generalizing q₁ w₁ m₁ with
      | refl =>
        rw [← hc₁] at hc₂
        rcases Prod.mk.inj hc₂ with ⟨rfl, hc'⟩
        rcases Prod.mk.inj hc' with ⟨rfl, rfl⟩
        exact EFA.Run.refl _
      | @reg q s a w m c₃ k' htr _ ih =>
        rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
        rcases Prod.mk.inj hc' with ⟨rfl, rfl⟩
        refine EFA.Run.reg (s := e s) ?_ (ih rfl hc₂)
        simp only [A', Equiv.symm_apply_apply, Finset.mem_image]
        exact ⟨(s, 1), htr, rfl⟩
      | @nonreg q s a w m r c₃ k' hr1 htr _ ih =>
        rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
        rcases Prod.mk.inj hc' with ⟨rfl, rfl⟩
        refine EFA.Run.nonreg (s := e s) hr1 ?_ (ih rfl hc₂)
        simp only [A', Equiv.symm_apply_apply, Finset.mem_image]
        exact ⟨(s, r), htr, rfl⟩
  refine ⟨Fin n, inferInstance, A', ?_⟩
  ext w
  rw [A'.mem_language_iff, A.mem_language_iff]
  constructor
  · rintro ⟨f', ⟨f, hf, rfl⟩, k, hr⟩
    exact ⟨f, hf, k, hrun.mp hr⟩
  · rintro ⟨f, hf, k, hr⟩
    exact ⟨e f, ⟨f, hf, rfl⟩, k, hrun.mpr hr⟩

/-! ### Polycyclic monoid `P_k` (`main.tex:411-415`) -/

/-- The polycyclic monoid `P_k` on `k` pairs of generators `p_i, q_i` (`p_i q_i = 1`,
`p_i q_j = 0` for `i ≠ j`), realized concretely by `zero` and pairs `(u, v)` representing
`q_{u} p_{v}` (partial bijections `v ++ w ↦ u ++ w` on `(Fin k)*`). -/
inductive PolycyclicMonoid (k : ℕ)
  | zero
  | elem (u v : List (Fin k))
deriving DecidableEq

namespace PolycyclicMonoid

/-- Action of `x : PolycyclicMonoid k` as a partial map on `List (Fin k)`:
`elem u v` strips prefix `v` and prepends `u`. -/
def apply {k : ℕ} : PolycyclicMonoid k → List (Fin k) → Option (List (Fin k))
  | .zero, _ => none
  | .elem u v, w =>
    if v <+: w then some (u ++ w.drop v.length) else none

/-- Multiplication on `PolycyclicMonoid k` matching composition of partial maps:
`apply (x * y) w = (apply y w).bind (apply x)`. -/
def mul {k : ℕ} : PolycyclicMonoid k → PolycyclicMonoid k → PolycyclicMonoid k
  | .zero, _ => .zero
  | _, .zero => .zero
  | .elem u₁ v₁, .elem u₂ v₂ =>
    if v₁ <+: u₂ then .elem (u₁ ++ u₂.drop v₁.length) v₂
    else if u₂ <+: v₁ then .elem u₁ (v₂ ++ v₁.drop u₂.length)
    else .zero

/-- Multiplication corresponds to composition of partial string transformations. -/
theorem apply_mul {k : ℕ} (x y : PolycyclicMonoid k) (w : List (Fin k)) :
    (x.mul y).apply w = (y.apply w).bind x.apply := by
  cases x with
  | zero =>
    cases y with
    | zero => rfl
    | elem u₂ v₂ =>
      simp only [mul, apply]
      split_ifs <;> rfl
  | elem u₁ v₁ =>
    cases y with
    | zero => rfl
    | elem u₂ v₂ =>
      simp only [mul]
      by_cases h1 : v₁ <+: u₂
      · simp only [h1, ↓reduceIte, apply]
        by_cases h2 : v₂ <+: w
        · simp only [h2, ↓reduceIte, Option.bind_some, apply]
          rcases h1 with ⟨r, hr⟩
          have hpref : v₁ <+: u₂ ++ w.drop v₂.length := ⟨r ++ w.drop v₂.length, by
            rw [← hr, List.append_assoc]⟩
          simp only [hpref, ↓reduceIte, Option.some.injEq]
          rw [← hr, List.drop_left, List.append_assoc v₁, List.drop_left, List.append_assoc]
        · simp [h2]
      · by_cases h2 : u₂ <+: v₁
        · simp only [h1, h2, ↓reduceIte, apply]
          rcases h2 with ⟨s, hs⟩
          by_cases hw : v₂ <+: w
          · simp only [hw, ↓reduceIte, Option.bind_some, apply]
            rcases hw with ⟨t, ht⟩
            have hdrop : w.drop v₂.length = t := by rw [← ht, List.drop_left]
            have hs_iff : v₂ ++ v₁.drop u₂.length <+: w ↔ v₁ <+: u₂ ++ w.drop v₂.length := by
              rw [hdrop, ← hs, List.drop_left, ← ht]
              simp only [List.prefix_append_right_inj]
            by_cases hst : s <+: t
            · have hL : v₂ ++ v₁.drop u₂.length <+: w := by
                rw [← hs, List.drop_left, ← ht]
                exact (List.prefix_append_right_inj v₂).mpr hst
              have hR : v₁ <+: u₂ ++ w.drop v₂.length := hs_iff.mp hL
              simp only [hL, hR, ↓reduceIte, Option.some.injEq]
              rcases hst with ⟨z, hz⟩
              rw [hdrop, ← ht, ← hs, ← hz, List.drop_left, ← List.append_assoc v₂ s z,
                List.drop_left, ← List.append_assoc u₂ s z, List.drop_left]
            · have hL : ¬ (v₂ ++ v₁.drop u₂.length <+: w) := by
                rw [← hs, List.drop_left, ← ht]
                simpa [List.prefix_append_right_inj] using hst
              have hR : ¬ (v₁ <+: u₂ ++ w.drop v₂.length) := fun h ↦ hL (hs_iff.mpr h)
              simp only [hL, hR, ↓reduceIte]
          · have hL : ¬ (v₂ ++ v₁.drop u₂.length <+: w) := fun h ↦
              hw ((List.prefix_append v₂ _).trans h)
            simp only [hw, hL, ↓reduceIte, Option.bind_none]
        · simp only [h1, h2, ↓reduceIte, apply]
          by_cases hw : v₂ <+: w
          · simp only [hw, ↓reduceIte, Option.bind_some, apply]
            have hnot : ¬ (v₁ <+: u₂ ++ w.drop v₂.length) := by
              intro hpref
              have := List.prefix_or_prefix_of_prefix hpref (List.prefix_append u₂ _)
              rcases this with h | h
              · exact h1 h
              · exact h2 h
            simp only [hnot, ↓reduceIte]
          · simp only [hw, ↓reduceIte, Option.bind_none]

/-- Elements of `PolycyclicMonoid k` are uniquely determined by their action on `List (Fin k)`. -/
theorem apply_injective {k : ℕ} : Function.Injective (@apply k) := by
  intro x y h
  have happ : ∀ w, x.apply w = y.apply w := congrFun h
  cases x with
  | zero =>
    cases y with
    | zero => rfl
    | elem u₂ v₂ =>
      have := happ v₂
      simp [apply] at this
  | elem u₁ v₁ =>
    cases y with
    | zero =>
      have := happ v₁
      simp [apply] at this
    | elem u₂ v₂ =>
      have h1 := happ v₁
      have h2 := happ v₂
      simp only [apply, List.prefix_refl, ↓reduceIte, List.drop_length, List.append_nil] at h1 h2
      have hv21 : v₂ <+: v₁ := by
        by_contra hnot
        simp [hnot] at h1
      have hv12 : v₁ <+: v₂ := by
        by_contra hnot
        simp [hnot] at h2
      have hv : v₁ = v₂ := List.IsPrefix.eq_of_length hv12
        (le_antisymm hv12.length_le hv21.length_le)
      subst hv
      simp only [List.prefix_refl, ↓reduceIte, List.drop_length, List.append_nil,
        Option.some.injEq] at h1
      subst h1
      rfl

instance {k : ℕ} : MonoidWithZero (PolycyclicMonoid k) where
  mul := mul
  one := .elem [] []
  zero := .zero
  mul_assoc x y z := apply_injective (funext fun w ↦ by
    change (mul (mul x y) z).apply w = (mul x (mul y z)).apply w
    simp [apply_mul, Option.bind_assoc])
  one_mul x := apply_injective (funext fun w ↦ by
    change (mul (.elem [] []) x).apply w = x.apply w
    rw [apply_mul]
    cases x.apply w <;> simp [apply])
  mul_one x := apply_injective (funext fun w ↦ by
    change (mul x (.elem [] [])).apply w = x.apply w
    rw [apply_mul]
    simp [apply])
  zero_mul x := apply_injective (funext fun w ↦ by
    change (mul .zero x).apply w = (PolycyclicMonoid.zero).apply w
    rw [apply_mul]
    cases x.apply w <;> simp [apply])
  mul_zero x := apply_injective (funext fun w ↦ by
    change (mul x .zero).apply w = (PolycyclicMonoid.zero).apply w
    rw [apply_mul]
    simp [apply])

/-- Push generator `q_i = elem [i] []` (`p_i * q_i = 1`). -/
def qGen {k : ℕ} (i : Fin k) : PolycyclicMonoid k := .elem [i] []

/-- Pop generator `p_i = elem [] [i]` (`p_i * q_i = 1`). -/
def pGen {k : ℕ} (i : Fin k) : PolycyclicMonoid k := .elem [] [i]

/-- Matching pop/push cancellation `p_i * q_i = 1`. -/
theorem pGen_mul_qGen_self {k : ℕ} (i : Fin k) : pGen i * qGen i = 1 :=
  apply_injective (funext fun w ↦ by
    change (mul (pGen i) (qGen i)).apply w = (PolycyclicMonoid.elem [] []).apply w
    rw [apply_mul]
    simp [pGen, qGen, apply])

/-- Mismatched pop/push annihilation `p_i * q_j = 0` for `i ≠ j`. -/
theorem pGen_mul_qGen_of_ne {k : ℕ} {i j : Fin k} (hij : i ≠ j) : pGen i * qGen j = 0 :=
  apply_injective (funext fun w ↦ by
    change (mul (pGen i) (qGen j)).apply w = (PolycyclicMonoid.zero).apply w
    rw [apply_mul]
    simp [pGen, qGen, apply, hij])

/-- Right-multiplying `elem u v` by `pGen i` prepends `i` to `v`. -/
theorem elem_mul_pGen {k : ℕ} (u v : List (Fin k)) (i : Fin k) :
    elem u v * pGen i = elem u (i :: v) := by
  change mul (elem u v) (elem [] [i]) = elem u (i :: v)
  unfold mul
  cases v with
  | nil => simp
  | cons a rest => simp

/-- Right-multiplying `elem u []` by `qGen i` appends `i` to `u`. -/
theorem elem_mul_qGen_nil {k : ℕ} (u : List (Fin k)) (i : Fin k) :
    elem u [] * qGen i = elem (u ++ [i]) [] := by
  change mul (elem u []) (elem [i] []) = elem (u ++ [i]) []
  simp [mul]

/-- Right-multiplying `elem u (i :: v)` by matching `qGen i` cancels `i`. -/
theorem elem_mul_qGen_cons_eq {k : ℕ} (u v : List (Fin k)) (i : Fin k) :
    elem u (i :: v) * qGen i = elem u v := by
  change mul (elem u (i :: v)) (elem [i] []) = elem u v
  unfold mul
  cases v with
  | nil => simp
  | cons b bs =>
    have h1 : ¬ ((i :: b :: bs) <+: [i]) := by
      intro h; have := h.length_le; simp at this
    have h2 : [i] <+: i :: b :: bs := ⟨b :: bs, rfl⟩
    simp [h1, h2]

/-- Right-multiplying `elem u (j :: v)` by mismatched `qGen i` (`i ≠ j`) yields `0`. -/
theorem elem_mul_qGen_cons_ne {k : ℕ} (u v : List (Fin k)) {i j : Fin k} (hij : i ≠ j) :
    elem u (j :: v) * qGen i = 0 := by
  change mul (elem u (j :: v)) (elem [i] []) = zero
  unfold mul
  have h1 : ¬ ((j :: v) <+: [i]) := by
    rintro ⟨r, hr⟩; simp only [List.cons_append, List.cons.injEq] at hr; exact hij hr.1.symm
  have h2 : ¬ ([i] <+: j :: v) := by
    rintro ⟨r, hr⟩; simp only [List.singleton_append, List.cons.injEq] at hr; exact hij hr.1
  simp [h1, h2]

/-- Factoring `elem u v = elem u [] * elem [] v`. -/
theorem elem_nil_mul_nil_elem {k : ℕ} (u v : List (Fin k)) :
    elem u [] * elem [] v = elem u v := by
  change mul (elem u []) (elem [] v) = elem u v
  simp [mul]

/-- The identity element of `PolycyclicMonoid k` is `elem [] []`. -/
theorem one_eq_elem_nil {k : ℕ} : (1 : PolycyclicMonoid k) = elem [] [] := rfl

/-- The zero element of `PolycyclicMonoid k` is `zero`. -/
theorem zero_eq_zero {k : ℕ} : (0 : PolycyclicMonoid k) = zero := rfl

end PolycyclicMonoid

/-! ### Theorem `constanta` (`main.tex:398-400`): `L(A, ≤ c)` is regular -/

/-- Reachable monoid products of at most `c` transition elements of `A`. -/
private noncomputable def boundedProducts {Q V M : Type*} [Monoid M] [Fintype Q] [Fintype V]
    (A : EFA Q V M) : ℕ → Finset M
  | 0 => {1}
  | c + 1 => by
    classical
    let prev := boundedProducts A c
    exact prev ∪ prev.biUnion (fun m ↦ A.transitionElements.image (fun r ↦ m * r))

private lemma one_mem_boundedProducts {Q V M : Type*} [Monoid M] [Fintype Q] [Fintype V]
    (A : EFA Q V M) (c : ℕ) : (1 : M) ∈ boundedProducts A c := by
  induction c with
  | zero => simp [boundedProducts]
  | succ c ih =>
    classical
    simp only [boundedProducts, Finset.mem_union]
    exact Or.inl ih

private lemma mem_boundedProducts_mul {Q V M : Type*} [Monoid M] [Fintype Q] [Fintype V]
    (A : EFA Q V M) {c : ℕ} {m r : M}
    (hm : m ∈ boundedProducts A c) (hr : r ∈ A.transitionElements) :
    m * r ∈ boundedProducts A (c + 1) := by
  classical
  simp only [boundedProducts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
  exact Or.inr ⟨m, hm, r, hr, rfl⟩

private lemma boundedProducts_mono {Q V M : Type*} [Monoid M] [Fintype Q] [Fintype V]
    (A : EFA Q V M) {c₁ c₂ : ℕ} (h : c₁ ≤ c₂) :
    boundedProducts A c₁ ⊆ boundedProducts A c₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    classical
    intro x hx
    simp only [boundedProducts, Finset.mem_union]
    exact Or.inl (ih hx)

/-- **Theorem `constanta` (`main.tex:398-400`)**: Given a finite-state EFA `A` over a monoid or
group `M` (on a finite alphabet `V`) and `c : ℕ`, the language `L(A, ≤ c)` is regular. -/
theorem isRegular_efaLangBounded {Q V M : Type*} [Monoid M] [Finite Q] [Finite V]
    (A : EFA Q V M) (c : ℕ) : (A.langBounded c).IsRegular := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype V := Fintype.ofFinite V
  let Mset := boundedProducts A c
  let State := Q × Mset × Fin (c + 1)
  let N : NFA V State := {
    start := { (A.start, ⟨1, one_mem_boundedProducts A c⟩, ⟨0, Nat.zero_lt_succ c⟩) }
    accept := { s | s.1 ∈ A.accept ∧ s.2.1.val = 1 }
    step := fun s a ↦ { s' |
      ((s'.1, (1 : M)) ∈ A.trans s.1 a ∧ s'.2.1 = s.2.1 ∧ s'.2.2 = s.2.2) ∨
      (∃ r : M, r ≠ 1 ∧ (s'.1, r) ∈ A.trans s.1 a ∧
        s'.2.1.val = s.2.1.val * r ∧ s'.2.2.val = s.2.2.val + 1) }
  }
  have hsound : ∀ (w : List V) (s sf : State),
      sf ∈ N.evalFrom {s} w →
      ∃ k, s.2.2.val + k = sf.2.2.val ∧
        A.Run (s.1, w, s.2.1.val) (sf.1, [], sf.2.1.val) k := by
    intro w
    induction w with
    | nil =>
      intro s sf h
      rw [NFA.evalFrom_nil] at h
      rcases Set.mem_singleton_iff.mp h with rfl
      exact ⟨0, by simp, EFA.Run.refl _⟩
    | cons a ws ih =>
      intro s sf h
      rw [NFA.evalFrom_cons, NFA.mem_evalFrom_iff_exists] at h
      rcases h with ⟨s₁, hs₁, hrest⟩
      simp only [NFA.stepSet_singleton] at hs₁
      rcases ih s₁ sf hrest with ⟨k, hk, hr⟩
      rcases hs₁ with ⟨htr, hm, hcnt⟩ | ⟨r, hr1, htr, hm, hcnt⟩
      · rw [hm] at hr
        rw [hcnt] at hk
        exact ⟨k, hk, EFA.Run.reg htr hr⟩
      · rw [hm] at hr
        exact ⟨k + 1, by omega, EFA.Run.nonreg hr1 htr hr⟩
  have hcomp : ∀ (w : List V) (s sf : State) (k : ℕ),
      A.Run (s.1, w, s.2.1.val) (sf.1, [], sf.2.1.val) k →
      s.2.2.val + k = sf.2.2.val →
      s.2.1.val ∈ boundedProducts A s.2.2.val →
      sf ∈ N.evalFrom {s} w := by
    intro w
    induction w with
    | nil =>
      rintro ⟨q, ⟨m, hm⟩, cnt⟩ ⟨qf, ⟨mf, hmf⟩, cntf⟩ k hr hk _
      simp only at hr hk
      generalize hc₁ : (q, ([] : List V), m) = c₁ at hr
      generalize hc₂ : (qf, ([] : List V), mf) = c₂ at hr
      cases hr with
      | refl =>
        rw [← hc₁] at hc₂
        rcases Prod.mk.inj hc₂ with ⟨rfl, hc'⟩
        rcases Prod.mk.inj hc' with ⟨_, rfl⟩
        rw [NFA.evalFrom_nil, Set.mem_singleton_iff]
        have hcnt : cnt = cntf := Fin.ext (by omega)
        subst hcnt
        rfl
      | reg _ _ => cases (Prod.mk.inj (Prod.mk.inj hc₁).2).1
      | nonreg _ _ _ => cases (Prod.mk.inj (Prod.mk.inj hc₁).2).1
    | cons a ws ih =>
      rintro ⟨q, m, cnt⟩ ⟨qf, mf, cntf⟩ k hr hk hmem
      simp only at hr hk hmem
      rw [NFA.evalFrom_cons, NFA.mem_evalFrom_iff_exists]
      generalize hc₁ : (q, a :: ws, m.val) = c₁ at hr
      generalize hc₂ : (qf, ([] : List V), mf.val) = c₂ at hr
      cases hr with
      | refl =>
        rw [← hc₁] at hc₂
        cases (Prod.mk.inj (Prod.mk.inj hc₂).2).1
      | @reg _ q₁ _ _ _ _ _ htr hrest =>
        rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
        rcases Prod.mk.inj hc' with ⟨hw', hm'⟩
        rcases List.cons.inj hw' with ⟨rfl, rfl⟩
        subst hm'; subst hc₂
        let s₁ : State := (q₁, m, cnt)
        refine ⟨s₁, ?_, ih s₁ (qf, mf, cntf) k hrest hk hmem⟩
        rw [NFA.stepSet_singleton]
        exact Or.inl ⟨htr, rfl, rfl⟩
      | @nonreg _ q₁ _ _ _ r _ k' hr1 htr hrest =>
        rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
        rcases Prod.mk.inj hc' with ⟨hw', hm'⟩
        rcases List.cons.inj hw' with ⟨rfl, rfl⟩
        subst hm'; subst hc₂
        have hlt : cnt.val + 1 < c + 1 := by have := cntf.isLt; omega
        have hmul_mem : m.val * r ∈ boundedProducts A (cnt.val + 1) :=
          mem_boundedProducts_mul A hmem (A.mem_transitionElements htr)
        have hmul_c : m.val * r ∈ Mset :=
          boundedProducts_mono A (Nat.lt_succ_iff.mp hlt) hmul_mem
        let s₁ : State := (q₁, ⟨m.val * r, hmul_c⟩, ⟨cnt.val + 1, hlt⟩)
        refine ⟨s₁, ?_, ih s₁ (qf, mf, cntf) k' hrest (by dsimp [s₁]; omega) hmul_mem⟩
        rw [NFA.stepSet_singleton]
        exact Or.inr ⟨r, hr1, htr, rfl, rfl⟩
  have hlang : A.langBounded c = N.accepts := by
    ext w
    rw [A.mem_langBounded_iff, NFA.mem_accepts]
    constructor
    · rintro ⟨f, hf, k, hk, hr⟩
      let sf : State := (f, ⟨1, one_mem_boundedProducts A c⟩, ⟨k, Nat.lt_succ_of_le hk⟩)
      refine ⟨sf, ⟨hf, rfl⟩, ?_⟩
      exact hcomp w _ sf k hr (by simp [sf]) (one_mem_boundedProducts A 0)
    · rintro ⟨sf, ⟨hf, hm1⟩, heval⟩
      rcases hsound w _ sf heval with ⟨k, hk, hr⟩
      rw [hm1] at hr
      have hk_le : k ≤ c := by have := sf.2.2.isLt; dsimp at hk; omega
      exact ⟨sf.1, hf, k, hk_le, hr⟩
  rw [hlang]
  exact isRegular_of_nfa N

/-! ### Theorem (`main.tex:402-405`): Locally finite groups give regular languages -/

/-- **Theorem (`main.tex:402-405`)**: If every finitely generated subgroup of a group `M` is finite,
then the language accepted by any finite-state EFA over `M` is regular. -/
theorem isRegular_efa_of_fg_finite {Q V M : Type*} [Group M] [Finite Q] [Finite V]
    (hfg : ∀ H : Subgroup M, H.FG → Finite H) (A : EFA Q V M) :
    A.language.IsRegular := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype V := Fintype.ofFinite V
  let H : Subgroup M := Subgroup.closure (A.transitionElements : Set M)
  have hfinH : Finite H :=
    hfg H ((Subgroup.fg_iff H).mpr ⟨A.transitionElements, rfl, A.transitionElements.finite_toSet⟩)
  let N : NFA V (Q × H) := {
    start := { (A.start, 1) }
    accept := { s | s.1 ∈ A.accept ∧ s.2 = 1 }
    step := fun s a ↦ { s' | ∃ r, (s'.1, r) ∈ A.trans s.1 a ∧ s'.2.val = s.2.val * r }
  }
  have heval : ∀ (w : List V) (s sf : Q × H),
      sf ∈ N.evalFrom {s} w ↔ ∃ k, A.Run (s.1, w, s.2.val) (sf.1, [], sf.2.val) k := by
    intro w
    induction w with
    | nil =>
      rintro ⟨q, m⟩ ⟨qf, mf⟩
      rw [NFA.evalFrom_nil, Set.mem_singleton_iff]
      constructor
      · rintro h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨0, EFA.Run.refl _⟩
      · rintro ⟨k, hr⟩
        simp only at hr
        generalize hc₁ : (q, ([] : List V), m.val) = c₁ at hr
        generalize hc₂ : (qf, ([] : List V), mf.val) = c₂ at hr
        cases hr with
        | refl =>
          rw [← hc₁] at hc₂
          rcases Prod.mk.inj hc₂ with ⟨rfl, hc'⟩
          rcases Prod.mk.inj hc' with ⟨_, hm⟩
          exact Prod.ext rfl (Subtype.ext hm)
        | reg _ _ => cases (Prod.mk.inj (Prod.mk.inj hc₁).2).1
        | nonreg _ _ _ => cases (Prod.mk.inj (Prod.mk.inj hc₁).2).1
    | cons a ws ih =>
      rintro ⟨q, m⟩ ⟨qf, mf⟩
      rw [NFA.evalFrom_cons, NFA.mem_evalFrom_iff_exists]
      constructor
      · rintro ⟨s₁, hs₁, hrest⟩
        rw [NFA.stepSet_singleton] at hs₁
        rcases hs₁ with ⟨r, htr, hmul⟩
        rcases (ih s₁ (qf, mf)).mp hrest with ⟨k, hr⟩
        rw [hmul] at hr
        by_cases hr1 : r = 1
        · subst hr1; rw [mul_one] at hr; exact ⟨k, EFA.Run.reg htr hr⟩
        · exact ⟨k + 1, EFA.Run.nonreg hr1 htr hr⟩
      · rintro ⟨k, hr⟩
        simp only at hr
        generalize hc₁ : (q, a :: ws, m.val) = c₁ at hr
        generalize hc₂ : (qf, ([] : List V), mf.val) = c₂ at hr
        cases hr with
        | refl =>
          rw [← hc₁] at hc₂
          cases (Prod.mk.inj (Prod.mk.inj hc₂).2).1
        | @reg _ q₁ _ _ _ _ _ htr hrest =>
          rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
          rcases Prod.mk.inj hc' with ⟨hw', hm'⟩
          rcases List.cons.inj hw' with ⟨rfl, rfl⟩
          subst hm'; subst hc₂
          refine ⟨(q₁, m), ?_, (ih (q₁, m) (qf, mf)).mpr ⟨k, hrest⟩⟩
          rw [NFA.stepSet_singleton]
          exact ⟨1, htr, (mul_one _).symm⟩
        | @nonreg _ q₁ _ _ _ r _ k' _ htr hrest =>
          rcases Prod.mk.inj hc₁ with ⟨rfl, hc'⟩
          rcases Prod.mk.inj hc' with ⟨hw', hm'⟩
          rcases List.cons.inj hw' with ⟨rfl, rfl⟩
          subst hm'; subst hc₂
          have hrH : r ∈ H := Subgroup.subset_closure (A.mem_transitionElements htr)
          let h₁ : H := m * ⟨r, hrH⟩
          refine ⟨(q₁, h₁), ?_, (ih (q₁, h₁) (qf, mf)).mpr ⟨k', hrest⟩⟩
          rw [NFA.stepSet_singleton]
          exact ⟨r, htr, rfl⟩
  have hlang : A.language = N.accepts := by
    ext w
    rw [A.mem_language_iff, NFA.mem_accepts]
    constructor
    · rintro ⟨f, hf, k, hr⟩
      exact ⟨(f, 1), ⟨hf, rfl⟩, (heval w (A.start, 1) (f, 1)).mpr ⟨k, hr⟩⟩
    · rintro ⟨⟨f, hfH⟩, ⟨hf, rfl⟩, hacc⟩
      rcases (heval w (A.start, 1) (f, 1)).mp hacc with ⟨k, hr⟩
      exact ⟨f, hf, k, hr⟩
  rw [hlang]
  exact isRegular_of_nfa N

end Papers.arxiv_2309_02749
