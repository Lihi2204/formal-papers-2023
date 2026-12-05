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

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2309_02749.EFADefs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 3a): EFA Combinators and `O(√n)` Group Memory Complexity

DFA lifting and disjoint-union combinators for EFAs, the Goldstine language `langGoldstine`,
and the `O(√n)` group memory complexity results from Section 4 of Victor Mitrana and Mihaela
Păun, *"On the Degree of Extension of Some Models Defining Non-Regular Languages"*
(`arXiv:2309.02749`, `main.tex:441-473`).

## Main definitions

* `Papers.arxiv_2309_02749.efaOfDFA`, `efaUnion`: DFA lifting and union combinators for EFAs.
* `Papers.arxiv_2309_02749.goldstineWord`, `langGoldstine`: the Goldstine language
  `{ a^{n₁} b ... a^{n_p} b | p ≥ 1, ∃ j, n_j ≠ j }` over `Bool` (`false = a`, `true = b`).
* `Papers.arxiv_2309_02749.goldstineEFA`: 10-state EFA over `Multiplicative ℤ` accepting
  `langGoldstine` with `gmc ∈ O(√n)`.

## Main results

* `not_isRegular_langGoldstine`: `langGoldstine` is not regular.
* `exists_efa_z_prod_zmod2_gmc_sqrt` (Lemma `ante_radical`, `main.tex:446-448`): EFA over
  `ℤ × ℤ₂` accepting a non-regular language with `gmc ∈ O(√n)`.
* `exists_efa_of_infinite_cyclic_gmc_sqrt` (Theorem `radical2`, `main.tex:470-472`): for any
  group `M` containing an infinite cyclic subgroup, an EFA over `M` accepting a non-regular
  language with `gmc ∈ O(√n)`.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### DFA lifting and disjoint union combinators for EFAs -/

/-- Lift a DFA `D` to an EFA over any monoid `M` using only identity transitions (`gmc = 0`). -/
def efaOfDFA {σ V M : Type*} [Monoid M] (D : DFA V σ) : EFA σ V M where
  start := D.start
  accept := D.accept
  trans q a := {(D.step q a, 1)}

/-- Exact run characterization for `efaOfDFA`. -/
theorem efaOfDFA_run_iff {σ V M : Type*} [Monoid M] (D : DFA V σ)
    {q f : σ} {w : List V} {m₁ m₂ : M} {k : ℕ} :
    (efaOfDFA (M := M) D).Run (q, w, m₁) (f, [], m₂) k ↔
      D.evalFrom q w = f ∧ m₁ = m₂ ∧ k = 0 := by
  induction w generalizing q k with
  | nil =>
    constructor
    · intro h; exact h.inv_nil
    · rintro ⟨rfl, rfl, rfl⟩; exact EFA.Run.refl _
  | cons a ws ih =>
    constructor
    · intro h
      rcases h.inv_cons with ⟨s, htr, hrest⟩ | ⟨s, r, k', _, hr1, htr, _⟩
      · simp only [efaOfDFA, Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, _⟩
        rw [DFA.evalFrom_cons]
        exact ih.mp hrest
      · simp only [efaOfDFA, Finset.mem_singleton, Prod.mk.injEq] at htr
        exact absurd htr.2 hr1
    · rintro ⟨heval, rfl, rfl⟩
      rw [DFA.evalFrom_cons] at heval
      exact EFA.Run.reg (Finset.mem_singleton_self _) (ih.mpr ⟨heval, rfl, rfl⟩)

/-- `efaOfDFA D` accepts `D.accepts`. -/
theorem efaOfDFA_language {σ V M : Type*} [Monoid M] (D : DFA V σ) :
    (efaOfDFA (M := M) D).language = D.accepts := by
  ext w
  rw [(efaOfDFA (M := M) D).mem_language_iff, DFA.mem_accepts, DFA.eval]
  constructor
  · rintro ⟨f, hf, k, hr⟩
    rcases (efaOfDFA_run_iff D).mp hr with ⟨rfl, _, _⟩
    exact hf
  · intro hf
    exact ⟨D.evalFrom D.start w, hf, 0, (efaOfDFA_run_iff D).mpr ⟨rfl, rfl, rfl⟩⟩

/-- `efaOfDFA D` uses zero non-regular transitions on every word. -/
theorem efaOfDFA_gmcWord {σ V M : Type*} [Monoid M] (D : DFA V σ) (w : List V) :
    (efaOfDFA (M := M) D).gmcWord w = 0 := by
  by_cases hw : w ∈ (efaOfDFA (M := M) D).language
  · rw [efaOfDFA_language, DFA.mem_accepts, DFA.eval] at hw
    have hle := (efaOfDFA (M := M) D).gmcWord_le_of_run hw
      ((efaOfDFA_run_iff D).mpr ⟨rfl, rfl, rfl⟩)
    omega
  · exact (efaOfDFA (M := M) D).gmcWord_eq_zero_of_not_mem hw

/-- Nondeterministic union of two EFAs over the same monoid `M` and alphabet `V`. -/
noncomputable def efaUnion {Q₁ Q₂ V M : Type*} [Monoid M]
    (A₁ : EFA Q₁ V M) (A₂ : EFA Q₂ V M) : EFA (Option (Q₁ ⊕ Q₂)) V M where
  start := none
  accept := { s | match s with
    | none => A₁.start ∈ A₁.accept ∨ A₂.start ∈ A₂.accept
    | some (Sum.inl q) => q ∈ A₁.accept
    | some (Sum.inr q) => q ∈ A₂.accept }
  trans s a := by
    classical
    exact match s with
      | none =>
        (A₁.trans A₁.start a).image (fun p ↦ (some (Sum.inl p.1), p.2)) ∪
        (A₂.trans A₂.start a).image (fun p ↦ (some (Sum.inr p.1), p.2))
      | some (Sum.inl q) => (A₁.trans q a).image (fun p ↦ (some (Sum.inl p.1), p.2))
      | some (Sum.inr q) => (A₂.trans q a).image (fun p ↦ (some (Sum.inr p.1), p.2))

private lemma efaUnion_run_inl {Q₁ Q₂ V M : Type*} [Monoid M]
    (A₁ : EFA Q₁ V M) (A₂ : EFA Q₂ V M) {q : Q₁} {sf : Option (Q₁ ⊕ Q₂)}
    {w : List V} {m₁ m₂ : M} {k : ℕ} :
    (efaUnion A₁ A₂).Run (some (Sum.inl q), w, m₁) (sf, [], m₂) k ↔
      ∃ f : Q₁, sf = some (Sum.inl f) ∧ A₁.Run (q, w, m₁) (f, [], m₂) k := by
  classical
  induction w generalizing q m₁ k with
  | nil =>
    constructor
    · intro h; rcases h.inv_nil with ⟨rfl, rfl, rfl⟩; exact ⟨q, rfl, EFA.Run.refl _⟩
    · rintro ⟨f, rfl, h⟩; rcases h.inv_nil with ⟨rfl, rfl, rfl⟩; exact EFA.Run.refl _
  | cons a ws ih =>
    constructor
    · intro h
      rcases h.inv_cons with ⟨s₁, htr, hrest⟩ | ⟨s₁, r, k', rfl, hr1, htr, hrest⟩
      · simp only [efaUnion, Finset.mem_image, Prod.mk.injEq] at htr
        rcases htr with ⟨⟨q₁, r⟩, hmem, rfl, rfl⟩
        rcases ih.mp hrest with ⟨f, rfl, hr⟩
        exact ⟨f, rfl, EFA.Run.reg hmem hr⟩
      · simp only [efaUnion, Finset.mem_image, Prod.mk.injEq] at htr
        rcases htr with ⟨⟨q₁, r'⟩, hmem, rfl, rfl⟩
        rcases ih.mp hrest with ⟨f, rfl, hr⟩
        exact ⟨f, rfl, EFA.Run.nonreg hr1 hmem hr⟩
    · rintro ⟨f, rfl, h⟩
      rcases h.inv_cons with ⟨q₁, htr, hrest⟩ | ⟨q₁, r, k', rfl, hr1, htr, hrest⟩
      · refine EFA.Run.reg (s := some (Sum.inl q₁)) ?_ (ih.mpr ⟨f, rfl, hrest⟩)
        simp only [efaUnion, Finset.mem_image]; exact ⟨(q₁, 1), htr, rfl⟩
      · refine EFA.Run.nonreg (s := some (Sum.inl q₁)) hr1 ?_ (ih.mpr ⟨f, rfl, hrest⟩)
        simp only [efaUnion, Finset.mem_image]; exact ⟨(q₁, r), htr, rfl⟩

private lemma efaUnion_run_inr {Q₁ Q₂ V M : Type*} [Monoid M]
    (A₁ : EFA Q₁ V M) (A₂ : EFA Q₂ V M) {q : Q₂} {sf : Option (Q₁ ⊕ Q₂)}
    {w : List V} {m₁ m₂ : M} {k : ℕ} :
    (efaUnion A₁ A₂).Run (some (Sum.inr q), w, m₁) (sf, [], m₂) k ↔
      ∃ f : Q₂, sf = some (Sum.inr f) ∧ A₂.Run (q, w, m₁) (f, [], m₂) k := by
  classical
  induction w generalizing q m₁ k with
  | nil =>
    constructor
    · intro h; rcases h.inv_nil with ⟨rfl, rfl, rfl⟩; exact ⟨q, rfl, EFA.Run.refl _⟩
    · rintro ⟨f, rfl, h⟩; rcases h.inv_nil with ⟨rfl, rfl, rfl⟩; exact EFA.Run.refl _
  | cons a ws ih =>
    constructor
    · intro h
      rcases h.inv_cons with ⟨s₁, htr, hrest⟩ | ⟨s₁, r, k', rfl, hr1, htr, hrest⟩
      · simp only [efaUnion, Finset.mem_image, Prod.mk.injEq] at htr
        rcases htr with ⟨⟨q₁, r⟩, hmem, rfl, rfl⟩
        rcases ih.mp hrest with ⟨f, rfl, hr⟩
        exact ⟨f, rfl, EFA.Run.reg hmem hr⟩
      · simp only [efaUnion, Finset.mem_image, Prod.mk.injEq] at htr
        rcases htr with ⟨⟨q₁, r'⟩, hmem, rfl, rfl⟩
        rcases ih.mp hrest with ⟨f, rfl, hr⟩
        exact ⟨f, rfl, EFA.Run.nonreg hr1 hmem hr⟩
    · rintro ⟨f, rfl, h⟩
      rcases h.inv_cons with ⟨q₁, htr, hrest⟩ | ⟨q₁, r, k', rfl, hr1, htr, hrest⟩
      · refine EFA.Run.reg (s := some (Sum.inr q₁)) ?_ (ih.mpr ⟨f, rfl, hrest⟩)
        simp only [efaUnion, Finset.mem_image]; exact ⟨(q₁, 1), htr, rfl⟩
      · refine EFA.Run.nonreg (s := some (Sum.inr q₁)) hr1 ?_ (ih.mpr ⟨f, rfl, hrest⟩)
        simp only [efaUnion, Finset.mem_image]; exact ⟨(q₁, r), htr, rfl⟩

/-- Exact accepting-run characterization for `efaUnion`. -/
theorem efaUnion_accept_run_iff {Q₁ Q₂ V M : Type*} [Monoid M]
    (A₁ : EFA Q₁ V M) (A₂ : EFA Q₂ V M) (w : List V) (k : ℕ) :
    (∃ f ∈ (efaUnion A₁ A₂).accept,
      (efaUnion A₁ A₂).Run ((efaUnion A₁ A₂).start, w, 1) (f, [], 1) k) ↔
      (∃ f ∈ A₁.accept, A₁.Run (A₁.start, w, 1) (f, [], 1) k) ∨
      (∃ f ∈ A₂.accept, A₂.Run (A₂.start, w, 1) (f, [], 1) k) := by
  classical
  cases w with
  | nil =>
    constructor
    · rintro ⟨f, hf, hr⟩
      rcases hr.inv_nil with ⟨rfl, _, rfl⟩
      rcases hf with h1 | h2
      · exact Or.inl ⟨A₁.start, h1, EFA.Run.refl _⟩
      · exact Or.inr ⟨A₂.start, h2, EFA.Run.refl _⟩
    · rintro (⟨f, hf, hr⟩ | ⟨f, hf, hr⟩)
      · rcases hr.inv_nil with ⟨rfl, _, rfl⟩; exact ⟨none, Or.inl hf, EFA.Run.refl _⟩
      · rcases hr.inv_nil with ⟨rfl, _, rfl⟩; exact ⟨none, Or.inr hf, EFA.Run.refl _⟩
  | cons a ws =>
    constructor
    · rintro ⟨f, hf, hr⟩
      rcases hr.inv_cons with ⟨s₁, htr, hrest⟩ | ⟨s₁, r, k', rfl, hr1, htr, hrest⟩
      · simp only [efaUnion, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at htr
        rcases htr with ⟨⟨q₁, r⟩, hmem, rfl, rfl⟩ | ⟨⟨q₂, r⟩, hmem, rfl, rfl⟩
        · rcases (efaUnion_run_inl A₁ A₂).mp hrest with ⟨f₁, rfl, hr₁⟩
          exact Or.inl ⟨f₁, hf, EFA.Run.reg hmem hr₁⟩
        · rcases (efaUnion_run_inr A₁ A₂).mp hrest with ⟨f₂, rfl, hr₂⟩
          exact Or.inr ⟨f₂, hf, EFA.Run.reg hmem hr₂⟩
      · simp only [efaUnion, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at htr
        rcases htr with ⟨⟨q₁, r'⟩, hmem, rfl, rfl⟩ | ⟨⟨q₂, r'⟩, hmem, rfl, rfl⟩
        · rcases (efaUnion_run_inl A₁ A₂).mp hrest with ⟨f₁, rfl, hr₁⟩
          exact Or.inl ⟨f₁, hf, EFA.Run.nonreg hr1 hmem hr₁⟩
        · rcases (efaUnion_run_inr A₁ A₂).mp hrest with ⟨f₂, rfl, hr₂⟩
          exact Or.inr ⟨f₂, hf, EFA.Run.nonreg hr1 hmem hr₂⟩
    · rintro (⟨f, hf, hr⟩ | ⟨f, hf, hr⟩)
      · rcases hr.inv_cons with ⟨q₁, htr, hrest⟩ | ⟨q₁, r, k', rfl, hr1, htr, hrest⟩
        · refine ⟨some (Sum.inl f), hf, EFA.Run.reg (s := some (Sum.inl q₁)) ?_
            ((efaUnion_run_inl A₁ A₂).mpr ⟨f, rfl, hrest⟩)⟩
          simp only [efaUnion, Finset.mem_union, Finset.mem_image]
          exact Or.inl ⟨(q₁, 1), htr, rfl⟩
        · refine ⟨some (Sum.inl f), hf, EFA.Run.nonreg (s := some (Sum.inl q₁)) hr1 ?_
            ((efaUnion_run_inl A₁ A₂).mpr ⟨f, rfl, hrest⟩)⟩
          simp only [efaUnion, Finset.mem_union, Finset.mem_image]
          exact Or.inl ⟨(q₁, r), htr, rfl⟩
      · rcases hr.inv_cons with ⟨q₂, htr, hrest⟩ | ⟨q₂, r, k', rfl, hr1, htr, hrest⟩
        · refine ⟨some (Sum.inr f), hf, EFA.Run.reg (s := some (Sum.inr q₂)) ?_
            ((efaUnion_run_inr A₁ A₂).mpr ⟨f, rfl, hrest⟩)⟩
          simp only [efaUnion, Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨(q₂, 1), htr, rfl⟩
        · refine ⟨some (Sum.inr f), hf, EFA.Run.nonreg (s := some (Sum.inr q₂)) hr1 ?_
            ((efaUnion_run_inr A₁ A₂).mpr ⟨f, rfl, hrest⟩)⟩
          simp only [efaUnion, Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨(q₂, r), htr, rfl⟩

/-- Membership characterization for `(efaUnion A₁ A₂).language`. -/
theorem mem_efaUnion_language_iff {Q₁ Q₂ V M : Type*} [Monoid M]
    (A₁ : EFA Q₁ V M) (A₂ : EFA Q₂ V M) (w : List V) :
    w ∈ (efaUnion A₁ A₂).language ↔ w ∈ A₁.language ∨ w ∈ A₂.language := by
  rw [(efaUnion A₁ A₂).mem_language_iff, A₁.mem_language_iff, A₂.mem_language_iff]
  constructor
  · rintro ⟨f, hf, k, hr⟩
    rcases (efaUnion_accept_run_iff A₁ A₂ w k).mp ⟨f, hf, hr⟩ with ⟨f₁, hf₁, hr₁⟩ | ⟨f₂, hf₂, hr₂⟩
    · exact Or.inl ⟨f₁, hf₁, k, hr₁⟩
    · exact Or.inr ⟨f₂, hf₂, k, hr₂⟩
  · rintro (⟨f₁, hf₁, k, hr₁⟩ | ⟨f₂, hf₂, k, hr₂⟩)
    · rcases (efaUnion_accept_run_iff A₁ A₂ w k).mpr (Or.inl ⟨f₁, hf₁, hr₁⟩) with ⟨f, hf, hr⟩
      exact ⟨f, hf, k, hr⟩
    · rcases (efaUnion_accept_run_iff A₁ A₂ w k).mpr (Or.inr ⟨f₂, hf₂, hr₂⟩) with ⟨f, hf, hr⟩
      exact ⟨f, hf, k, hr⟩

/-- `gmcWord` of `efaUnion` is at most `A₁.gmcWord` on words in `A₁.language`. -/
theorem efaUnion_gmcWord_le_left {Q₁ Q₂ V M : Type*} [Monoid M]
    (A₁ : EFA Q₁ V M) (A₂ : EFA Q₂ V M) {w : List V} (hw : w ∈ A₁.language) :
    (efaUnion A₁ A₂).gmcWord w ≤ A₁.gmcWord w := by
  rcases A₁.exists_run_gmcWord hw with ⟨f₁, hf₁, hr₁⟩
  rcases (efaUnion_accept_run_iff A₁ A₂ w (A₁.gmcWord w)).mpr (Or.inl ⟨f₁, hf₁, hr₁⟩) with
    ⟨f, hf, hr⟩
  exact (efaUnion A₁ A₂).gmcWord_le_of_run hf hr

/-- `gmcWord` of `efaUnion` is at most `A₂.gmcWord` on words in `A₂.language`. -/
theorem efaUnion_gmcWord_le_right {Q₁ Q₂ V M : Type*} [Monoid M]
    (A₁ : EFA Q₁ V M) (A₂ : EFA Q₂ V M) {w : List V} (hw : w ∈ A₂.language) :
    (efaUnion A₁ A₂).gmcWord w ≤ A₂.gmcWord w := by
  rcases A₂.exists_run_gmcWord hw with ⟨f₂, hf₂, hr₂⟩
  rcases (efaUnion_accept_run_iff A₁ A₂ w (A₂.gmcWord w)).mpr (Or.inr ⟨f₂, hf₂, hr₂⟩) with
    ⟨f, hf, hr⟩
  exact (efaUnion A₁ A₂).gmcWord_le_of_run hf hr

/-! ### Goldstine language and `O(√n)` EFA (`main.tex:446-472`) -/

/-- Encode a list of block lengths `[n₁, ..., n_p]` as `a^{n₁} b ... a^{n_p} b` over `Bool`
(`false = a`, `true = b`). -/
def goldstineWord (ns : List ℕ) : List Bool :=
  (ns.map fun n ↦ List.replicate n false ++ [true]).flatten

/-- `goldstineWord` on empty list. -/
theorem goldstineWord_nil : goldstineWord [] = [] := by
  simp [goldstineWord]

/-- `goldstineWord` on cons. -/
theorem goldstineWord_cons (n : ℕ) (ns : List ℕ) :
    goldstineWord (n :: ns) = List.replicate n false ++ true :: goldstineWord ns := by
  simp [goldstineWord]

/-- `goldstineWord` on append. -/
theorem goldstineWord_append (ns₁ ns₂ : List ℕ) :
    goldstineWord (ns₁ ++ ns₂) = goldstineWord ns₁ ++ goldstineWord ns₂ := by
  simp [goldstineWord, List.flatten_append]

private lemma replicate_false_cons_true_inj {n₁ n₂ : ℕ} {u₁ u₂ : List Bool}
    (h : List.replicate n₁ false ++ true :: u₁ = List.replicate n₂ false ++ true :: u₂) :
    n₁ = n₂ ∧ u₁ = u₂ := by
  induction n₁ generalizing n₂ with
  | zero =>
    cases n₂ with
    | zero => exact ⟨rfl, (List.cons.inj h).2⟩
    | succ k => cases (List.cons.inj h).1
  | succ m ih =>
    cases n₂ with
    | zero => cases (List.cons.inj h).1
    | succ k =>
      rcases ih (List.cons.inj h).2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

/-- `goldstineWord` is injective on `List ℕ`. -/
theorem goldstineWord_injective : Function.Injective goldstineWord := by
  intro ns₁ ns₂ h
  induction ns₁ generalizing ns₂ with
  | nil =>
    cases ns₂ with
    | nil => rfl
    | cons n₂ ns₂' =>
      rw [goldstineWord_nil, goldstineWord_cons] at h
      have hlen := congrArg List.length h
      simp at hlen
  | cons n₁ ns₁' ih =>
    cases ns₂ with
    | nil =>
      rw [goldstineWord_cons, goldstineWord_nil] at h
      have hlen := congrArg List.length h
      simp at hlen
    | cons n₂ ns₂' =>
      rw [goldstineWord_cons, goldstineWord_cons] at h
      rcases replicate_false_cons_true_inj h with ⟨rfl, htail⟩
      rw [ih htail]

/-- The Goldstine language `G = {a^{n₁} b ... a^{n_p} b | p ≥ 1, ∃ j, n_j ≠ j}`
(`main.tex:452-453`), with `false = a` and `true = b`. -/
def langGoldstine : Language Bool :=
  { w | ∃ ns : List ℕ, ns ≠ [] ∧ w = goldstineWord ns ∧
      ∃ i : Fin ns.length, ns[i] ≠ i.val + 1 }

/-- Characterization of `langGoldstine`. -/
theorem mem_langGoldstine_iff (w : List Bool) :
    w ∈ langGoldstine ↔
      ∃ ns : List ℕ, ns ≠ [] ∧ w = goldstineWord ns ∧
        ∃ i : Fin ns.length, ns[i] ≠ i.val + 1 :=
  Iff.rfl

/-- `langGoldstine` is not regular. -/
theorem not_isRegular_langGoldstine : ¬ langGoldstine.IsRegular := by
  rintro ⟨σ, hfin, D, hL⟩
  let u : ℕ → List Bool := fun m ↦ goldstineWord (List.range' 1 m)
  have hcard : Fintype.card σ < Fintype.card (Fin (Fintype.card σ + 1)) := by
    simp only [Fintype.card_fin]; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card σ + 1) ↦ D.eval (u i.val))
    hcard with ⟨i, j, hij, heq⟩
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm heq.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hij.symm))
  let suf : List Bool := goldstineWord [i.val + 1]
  have heval_suf : D.eval (u i.val ++ suf) = D.eval (u j.val ++ suf) := by
    simp only [DFA.eval, DFA.evalFrom_of_append]
    exact congrArg (D.evalFrom · suf) heq
  have hnot_mem : u i.val ++ suf ∉ langGoldstine := by
    rw [mem_langGoldstine_iff]
    rintro ⟨ns, _, hw, k, hk⟩
    have hrange : List.range' 1 i.val ++ [i.val + 1] = List.range' 1 (i.val + 1) := by
      have := List.range'_concat (s := 1) (n := i.val) (step := 1)
      simpa [Nat.add_comm] using this.symm
    have hns : ns = List.range' 1 (i.val + 1) :=
      goldstineWord_injective (by rw [← hw, ← goldstineWord_append, hrange])
    subst hns
    have hget : (List.range' 1 (i.val + 1))[k.val] = 1 + k.val := by
      simp [List.getElem_range']
    have hkeq : (List.range' 1 (i.val + 1))[k] = k.val + 1 := by
      change (List.range' 1 (i.val + 1))[k.val] = k.val + 1
      omega
    exact hk hkeq
  have hmem : u j.val ++ suf ∈ langGoldstine := by
    rw [mem_langGoldstine_iff]
    let ns := List.range' 1 j.val ++ [i.val + 1]
    have hlen : ns.length = j.val + 1 := by simp [ns]
    refine ⟨ns, by intro h; simp [ns] at h, by simp [u, suf, ns, goldstineWord_append],
      ⟨j.val, by omega⟩, ?_⟩
    change ns[j.val]'(by omega) ≠ j.val + 1
    have hget : ns[j.val]'(by omega) = i.val + 1 := by simp [ns]
    rw [hget]
    omega
  have hiff : u i.val ++ suf ∈ D.accepts ↔ u j.val ++ suf ∈ D.accepts := by
    simp only [DFA.mem_accepts, heval_suf]
  rw [hL] at hiff
  exact hnot_mem (hiff.mpr hmem)

/-- State space of the 10-state EFA accepting `langGoldstine` over `Multiplicative ℤ`. -/
inductive GoldstineState
  | start
  | gtStart
  | gtPre
  | gtOne
  | gtDec
  | ltStart
  | ltPre
  | ltDec
  | done
  | doneIn
deriving DecidableEq

/-- `GoldstineState` is finite (10 states). -/
instance : Finite GoldstineState := by
  let f : GoldstineState → Fin 10 := fun s ↦
    match s with
    | .start => 0 | .gtStart => 1 | .gtPre => 2 | .gtOne => 3 | .gtDec => 4
    | .ltStart => 5 | .ltPre => 6 | .ltDec => 7 | .done => 8 | .doneIn => 9
  exact Finite.of_injective f (fun a b h ↦ by cases a <;> cases b <;> simp [f] at h ⊢)

private abbrev zOne : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
private abbrev zNegOne : Multiplicative ℤ := Multiplicative.ofAdd (-1 : ℤ)

private lemma zOne_ne_one : zOne ≠ 1 := fun h ↦ by
  have : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h; omega

private lemma one_ne_zOne : (1 : Multiplicative ℤ) ≠ zOne := zOne_ne_one.symm

private lemma zNegOne_ne_one : zNegOne ≠ 1 := fun h ↦ by
  have : (-1 : ℤ) = 0 := congrArg Multiplicative.toAdd h; omega

private lemma one_ne_zNegOne : (1 : Multiplicative ℤ) ≠ zNegOne := zNegOne_ne_one.symm

/-- 10-state EFA over `Multiplicative ℤ` accepting `langGoldstine` with `gmc ∈ O(√n)`. -/
def goldstineEFA : EFA GoldstineState Bool (Multiplicative ℤ) where
  start := .start
  accept := {.done}
  trans q a :=
    match q, a with
    | .start, false => {(.gtPre, 1), (.gtOne, 1), (.ltPre, 1)}
    | .start, true => {(.gtStart, zOne), (.ltStart, zOne), (.ltStart, 1), (.done, 1)}
    | .gtStart, false => {(.gtPre, 1), (.gtOne, 1)}
    | .gtStart, true => {(.gtStart, zOne)}
    | .gtPre, false => {(.gtPre, 1)}
    | .gtPre, true => {(.gtStart, zOne)}
    | .gtOne, false => {(.gtDec, 1)}
    | .gtOne, true => ∅
    | .gtDec, false => {(.gtDec, zNegOne), (.gtDec, 1)}
    | .gtDec, true => {(.done, 1)}
    | .ltStart, false => {(.ltPre, 1), (.ltDec, zNegOne)}
    | .ltStart, true => {(.ltStart, zOne), (.ltStart, 1), (.done, 1)}
    | .ltPre, false => {(.ltPre, 1)}
    | .ltPre, true => {(.ltStart, zOne), (.ltStart, 1)}
    | .ltDec, false => {(.ltDec, zNegOne)}
    | .ltDec, true => {(.done, 1)}
    | .done, false => {(.doneIn, 1)}
    | .done, true => {(.done, 1)}
    | .doneIn, false => {(.doneIn, 1)}
    | .doneIn, true => {(.done, 1)}

private lemma goldstine_done_sound {w : List Bool} {m₁ m₂ : Multiplicative ℤ} {k : ℕ}
    {q : GoldstineState} (hq : q = .done ∨ q = .doneIn)
    (hr : goldstineEFA.Run (q, w, m₁) (.done, [], m₂) k) :
    m₁ = m₂ ∧
      ((q = .done ∧ ∃ ns, w = goldstineWord ns) ∨
       (q = .doneIn ∧ ∃ n ns, w = List.replicate n false ++ true :: goldstineWord ns)) := by
  induction w generalizing q m₁ k with
  | nil =>
    rcases hr.inv_nil with ⟨rfl, rfl, _⟩
    exact ⟨rfl, Or.inl ⟨rfl, [], goldstineWord_nil.symm⟩⟩
  | cons a ws ih =>
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨s, r, k', _, hr1, htr, _⟩
    · rcases hq with rfl | rfl <;> cases a
      · simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, _⟩
        rcases ih (Or.inr rfl) hrest with ⟨rfl, ⟨hbad, _⟩ | ⟨_, n, ns, rfl⟩⟩
        · cases hbad
        · exact ⟨rfl, Or.inl ⟨rfl, (n + 1) :: ns,
            by simp [goldstineWord_cons, List.replicate_succ]⟩⟩
      · simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, _⟩
        rcases ih (Or.inl rfl) hrest with ⟨rfl, ⟨_, ns, rfl⟩ | ⟨hbad, _⟩⟩
        · exact ⟨rfl, Or.inl ⟨rfl, 0 :: ns, by simp [goldstineWord_cons]⟩⟩
        · cases hbad
      · simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, _⟩
        rcases ih (Or.inr rfl) hrest with ⟨rfl, ⟨hbad, _⟩ | ⟨_, n, ns, rfl⟩⟩
        · cases hbad
        · exact ⟨rfl, Or.inr ⟨rfl, n + 1, ns, by simp [List.replicate_succ]⟩⟩
      · simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, _⟩
        rcases ih (Or.inl rfl) hrest with ⟨rfl, ⟨_, ns, rfl⟩ | ⟨hbad, _⟩⟩
        · exact ⟨rfl, Or.inr ⟨rfl, 0, ns, rfl⟩⟩
        · cases hbad
    · rcases hq with rfl | rfl <;> cases a <;>
        (simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
         exact absurd htr.2 hr1)

private lemma goldstine_gtDec_sound {w : List Bool} {m : Multiplicative ℤ} {k : ℕ}
    (hr : goldstineEFA.Run (.gtDec, w, m) (.done, [], 1) k) :
    ∃ n ns, w = List.replicate n false ++ true :: goldstineWord ns ∧
      Multiplicative.toAdd m ≤ (n : ℤ) := by
  induction w generalizing m k with
  | nil => rcases hr.inv_nil with ⟨h, _, _⟩; cases h
  | cons a ws ih =>
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨s, r, k', _, hr1, htr, hrest⟩
    · cases a with
      | false =>
        simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨_, hbad⟩ | ⟨rfl, _⟩
        · exact absurd hbad one_ne_zNegOne
        · rcases ih hrest with ⟨n, ns, rfl, hle⟩
          exact ⟨n + 1, ns, by simp [List.replicate_succ], by omega⟩
      | true =>
        simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, _⟩
        rcases goldstine_done_sound (Or.inl rfl) hrest with ⟨hm1, ⟨_, ns, rfl⟩ | ⟨hbad, _⟩⟩
        · exact ⟨0, ns, rfl, by rw [hm1]; simp⟩
        · cases hbad
    · cases a with
      | false =>
        simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, rfl⟩ | ⟨_, h1⟩
        · rcases ih hrest with ⟨n, ns, rfl, hle⟩
          refine ⟨n + 1, ns, by simp [List.replicate_succ], ?_⟩
          simp only [toAdd_mul, zNegOne, toAdd_ofAdd] at hle; omega
        · exact absurd h1 hr1
      | true =>
        simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
        exact absurd htr.2 hr1

private lemma goldstine_ltDec_sound {w : List Bool} {m : Multiplicative ℤ} {k : ℕ}
    (hr : goldstineEFA.Run (.ltDec, w, m) (.done, [], 1) k) :
    ∃ n ns, w = List.replicate n false ++ true :: goldstineWord ns ∧
      Multiplicative.toAdd m = (n : ℤ) := by
  induction w generalizing m k with
  | nil => rcases hr.inv_nil with ⟨h, _, _⟩; cases h
  | cons a ws ih =>
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨s, r, k', _, hr1, htr, hrest⟩
    · cases a with
      | false =>
        simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
        exact absurd htr.2 one_ne_zNegOne
      | true =>
        simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, _⟩
        rcases goldstine_done_sound (Or.inl rfl) hrest with ⟨hm1, ⟨_, ns, rfl⟩ | ⟨hbad, _⟩⟩
        · exact ⟨0, ns, rfl, by rw [hm1]; simp⟩
        · cases hbad
    · cases a with
      | false =>
        simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, rfl⟩
        rcases ih hrest with ⟨n, ns, rfl, heq⟩
        refine ⟨n + 1, ns, by simp [List.replicate_succ], ?_⟩
        simp only [toAdd_mul, zNegOne, toAdd_ofAdd] at heq; omega
      | true =>
        simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
        exact absurd htr.2 hr1

private lemma goldstine_gt_sound {w : List Bool} {m : Multiplicative ℤ} {k : ℕ}
    {q : GoldstineState} (hq : q = .gtStart ∨ q = .gtPre)
    (hr : goldstineEFA.Run (q, w, m) (.done, [], 1) k) :
    (q = .gtStart ∧ ∃ ns, ns ≠ [] ∧ w = goldstineWord ns ∧
      ∃ i : Fin ns.length, (i.val : ℤ) + Multiplicative.toAdd m + 1 < (ns[i] : ℤ)) ∨
    (q = .gtPre ∧ ∃ n₀ ns, ns ≠ [] ∧ w = List.replicate n₀ false ++ true :: goldstineWord ns ∧
      ∃ i : Fin ns.length, (i.val : ℤ) + (Multiplicative.toAdd m + 1) + 1 < (ns[i] : ℤ)) := by
  induction w generalizing q m k with
  | nil =>
    rcases hr.inv_nil with ⟨rfl, _, _⟩
    rcases hq with h | h <;> cases h
  | cons a ws ih =>
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨s, r, k', _, hr1, htr, hrest⟩
    · rcases hq with rfl | rfl
      · cases a with
        | false =>
          simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rcases ih (Or.inr rfl) hrest with ⟨hbad, _⟩ | ⟨_, n₀, ns, hne, rfl, i, hi⟩
            · cases hbad
            · refine Or.inl ⟨rfl, (n₀ + 1) :: ns, List.cons_ne_nil _ _,
                by simp [goldstineWord_cons, List.replicate_succ], ⟨i.val + 1, by simp⟩, ?_⟩
              simp only [Fin.getElem_fin, List.getElem_cons_succ] at hi ⊢; omega
          · cases ws with
            | nil => rcases hrest.inv_nil with ⟨h, _, _⟩; cases h
            | cons a₂ ws₂ =>
              rcases hrest.inv_cons with ⟨s₂, htr₂, hrest₂⟩ | ⟨_, _, _, _, hr1₂, htr₂, _⟩
              · cases a₂ with
                | false =>
                  simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr₂
                  rcases htr₂ with ⟨rfl, _⟩
                  rcases goldstine_gtDec_sound hrest₂ with ⟨n, ns, rfl, hle⟩
                  refine Or.inl ⟨rfl, (n + 2) :: ns, List.cons_ne_nil _ _,
                    by simp [goldstineWord_cons, List.replicate_succ], ⟨0, by simp⟩, ?_⟩
                  simp only [Fin.getElem_fin, List.getElem_cons_zero]; omega
                | true => simp [goldstineEFA] at htr₂
              · cases a₂ with
                | false =>
                  simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr₂
                  exact absurd htr₂.2 hr1₂
                | true => simp only [goldstineEFA, Finset.notMem_empty] at htr₂
        | true =>
          simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
          exact absurd htr.2 one_ne_zOne
      · cases a with
        | false =>
          simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, _⟩
          rcases ih (Or.inr rfl) hrest with ⟨hbad, _⟩ | ⟨_, n₀, ns, hne, rfl, i, hi⟩
          · cases hbad
          · exact Or.inr ⟨rfl, n₀ + 1, ns, hne, by simp [List.replicate_succ], i, hi⟩
        | true =>
          simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
          exact absurd htr.2 one_ne_zOne
    · rcases hq with rfl | rfl
      · cases a with
        | false =>
          simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨_, h1⟩ | ⟨_, h1⟩ <;> exact absurd h1 hr1
        | true =>
          simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          rcases ih (Or.inl rfl) hrest with ⟨_, ns, hne, rfl, i, hi⟩ | ⟨hbad, _⟩
          · refine Or.inl ⟨rfl, 0 :: ns, List.cons_ne_nil _ _, by simp [goldstineWord_cons],
              ⟨i.val + 1, by simp⟩, ?_⟩
            simp only [Fin.getElem_fin, List.getElem_cons_succ, toAdd_mul, zOne,
              toAdd_ofAdd] at hi ⊢
            omega
          · cases hbad
      · cases a with
        | false =>
          simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
          exact absurd htr.2 hr1
        | true =>
          simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          rcases ih (Or.inl rfl) hrest with ⟨_, ns, hne, rfl, i, hi⟩ | ⟨hbad, _⟩
          · refine Or.inr ⟨rfl, 0, ns, hne, rfl, i, ?_⟩
            simp only [toAdd_mul, zOne, toAdd_ofAdd] at hi ⊢; exact hi
          · cases hbad

private lemma goldstine_lt_sound {w : List Bool} {m : Multiplicative ℤ} {k : ℕ}
    {q : GoldstineState} (hq : q = .ltStart ∨ q = .ltPre)
    (hr : goldstineEFA.Run (q, w, m) (.done, [], 1) k) :
    (q = .ltStart ∧ ∃ ns, ns ≠ [] ∧ w = goldstineWord ns ∧
      ∃ i : Fin ns.length, (ns[i] : ℤ) ≤ Multiplicative.toAdd m + (i.val : ℤ)) ∨
    (q = .ltPre ∧ ∃ n₀ ns, ns ≠ [] ∧ w = List.replicate n₀ false ++ true :: goldstineWord ns ∧
      ∃ i : Fin ns.length, (ns[i] : ℤ) ≤ Multiplicative.toAdd m + 1 + (i.val : ℤ)) := by
  induction w generalizing q m k with
  | nil =>
    rcases hr.inv_nil with ⟨rfl, _, _⟩
    rcases hq with h | h <;> cases h
  | cons a ws ih =>
    rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨s, r, k', _, hr1, htr, hrest⟩
    · rcases hq with rfl | rfl
      · cases a with
        | false =>
          simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, _⟩ | ⟨_, hbad⟩
          · rcases ih (Or.inr rfl) hrest with ⟨hbad, _⟩ | ⟨_, n₀, ns, hne, rfl, i, hi⟩
            · cases hbad
            · refine Or.inl ⟨rfl, (n₀ + 1) :: ns, List.cons_ne_nil _ _,
                by simp [goldstineWord_cons, List.replicate_succ], ⟨i.val + 1, by simp⟩, ?_⟩
              simp only [Fin.getElem_fin, List.getElem_cons_succ] at hi ⊢; omega
          · exact absurd hbad one_ne_zNegOne
        | true =>
          simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨_, hbad⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd hbad one_ne_zOne
          · rcases ih (Or.inl rfl) hrest with ⟨_, ns, hne, rfl, i, hi⟩ | ⟨hbad, _⟩
            · refine Or.inl ⟨rfl, 0 :: ns, List.cons_ne_nil _ _, by simp [goldstineWord_cons],
                ⟨i.val + 1, by simp⟩, ?_⟩
              simp only [Fin.getElem_fin, List.getElem_cons_succ] at hi ⊢; omega
            · cases hbad
          · rcases goldstine_done_sound (Or.inl rfl) hrest with ⟨hm1, ⟨_, ns, rfl⟩ | ⟨hbad, _⟩⟩
            · refine Or.inl ⟨rfl, 0 :: ns, List.cons_ne_nil _ _, by simp [goldstineWord_cons],
                ⟨0, by simp⟩, ?_⟩
              rw [hm1]; simp
            · cases hbad
      · cases a with
        | false =>
          simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, _⟩
          rcases ih (Or.inr rfl) hrest with ⟨hbad, _⟩ | ⟨_, n₀, ns, hne, rfl, i, hi⟩
          · cases hbad
          · exact Or.inr ⟨rfl, n₀ + 1, ns, hne, by simp [List.replicate_succ], i, hi⟩
        | true =>
          simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨_, hbad⟩ | ⟨rfl, _⟩
          · exact absurd hbad one_ne_zOne
          · rcases ih (Or.inl rfl) hrest with ⟨_, ns, hne, rfl, i, hi⟩ | ⟨hbad, _⟩
            · exact Or.inr ⟨rfl, 0, ns, hne, rfl, i, by omega⟩
            · cases hbad
    · rcases hq with rfl | rfl
      · cases a with
        | false =>
          simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨_, h1⟩ | ⟨rfl, rfl⟩
          · exact absurd h1 hr1
          · rcases goldstine_ltDec_sound hrest with ⟨n, ns, rfl, heq⟩
            refine Or.inl ⟨rfl, (n + 1) :: ns, List.cons_ne_nil _ _,
              by simp [goldstineWord_cons, List.replicate_succ], ⟨0, by simp⟩, ?_⟩
            simp only [Fin.getElem_fin, List.getElem_cons_zero, toAdd_mul, zNegOne,
              toAdd_ofAdd] at heq ⊢
            omega
        | true =>
          simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
          · rcases ih (Or.inl rfl) hrest with ⟨_, ns, hne, rfl, i, hi⟩ | ⟨hbad, _⟩
            · refine Or.inl ⟨rfl, 0 :: ns, List.cons_ne_nil _ _, by simp [goldstineWord_cons],
                ⟨i.val + 1, by simp⟩, ?_⟩
              simp only [Fin.getElem_fin, List.getElem_cons_succ, toAdd_mul, zOne,
                toAdd_ofAdd] at hi ⊢
              omega
            · cases hbad
          · exact absurd h1 hr1
          · exact absurd h1 hr1
      · cases a with
        | false =>
          simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr
          exact absurd htr.2 hr1
        | true =>
          simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩ | ⟨_, h1⟩
          · rcases ih (Or.inl rfl) hrest with ⟨_, ns, hne, rfl, i, hi⟩ | ⟨hbad, _⟩
            · refine Or.inr ⟨rfl, 0, ns, hne, rfl, i, ?_⟩
              simp only [toAdd_mul, zOne, toAdd_ofAdd] at hi ⊢; exact hi
            · cases hbad
          · exact absurd h1 hr1

private lemma goldstine_done_run (ns : List ℕ) (m : Multiplicative ℤ) :
    goldstineEFA.Run (.done, goldstineWord ns, m) (.done, [], m) 0 := by
  induction ns with
  | nil => rw [goldstineWord_nil]; exact EFA.Run.refl _
  | cons n ns ih =>
    rw [goldstineWord_cons]
    cases n with
    | zero => exact EFA.Run.reg (s := .done) (by simp [goldstineEFA]) ih
    | succ n' =>
      have hin : ∀ t, goldstineEFA.Run
          (.doneIn, List.replicate t false ++ true :: goldstineWord ns, m) (.done, [], m) 0 := by
        intro t
        induction t with
        | zero => exact EFA.Run.reg (s := .done) (by simp [goldstineEFA]) ih
        | succ t' iht => exact EFA.Run.reg (s := .doneIn) (by simp [goldstineEFA]) iht
      exact EFA.Run.reg (s := .doneIn) (by simp [goldstineEFA]) (hin n')

private lemma goldstine_gt_prefix_run (ns : List ℕ) (tail : List Bool) (m : Multiplicative ℤ) :
    goldstineEFA.Run (.gtStart, goldstineWord ns ++ tail, m)
      (.gtStart, tail, m * Multiplicative.ofAdd (ns.length : ℤ)) ns.length := by
  induction ns generalizing m with
  | nil =>
    simp only [goldstineWord_nil, List.nil_append, List.length_nil, Nat.cast_zero]
    have h1 : Multiplicative.ofAdd (0 : ℤ) = 1 := rfl
    rw [h1, mul_one]; exact EFA.Run.refl _
  | cons n ns ih =>
    rw [goldstineWord_cons, List.append_assoc]
    have hstep : goldstineEFA.Run
        (.gtStart, List.replicate n false ++ true :: (goldstineWord ns ++ tail), m)
        (.gtStart, goldstineWord ns ++ tail, m * zOne) 1 := by
      cases n with
      | zero =>
        exact EFA.Run.nonreg (s := .gtStart) zOne_ne_one (by simp [goldstineEFA]) (EFA.Run.refl _)
      | succ n' =>
        have hpre : ∀ t, goldstineEFA.Run
            (.gtPre, List.replicate t false ++ true :: (goldstineWord ns ++ tail), m)
            (.gtStart, goldstineWord ns ++ tail, m * zOne) 1 := by
          intro t
          induction t with
          | zero =>
            exact EFA.Run.nonreg (s := .gtStart) zOne_ne_one
              (by simp [goldstineEFA]) (EFA.Run.refl _)
          | succ t' iht => exact EFA.Run.reg (s := .gtPre) (by simp [goldstineEFA]) iht
        exact EFA.Run.reg (s := .gtPre) (by simp [goldstineEFA]) (hpre n')
    have hcomb := hstep.trans (ih (m * zOne))
    have hmul : m * zOne * Multiplicative.ofAdd (ns.length : ℤ) =
        m * Multiplicative.ofAdd ((n :: ns).length : ℤ) := by
      apply Multiplicative.toAdd.injective; simp [zOne]; omega
    have hlen : 1 + ns.length = (n :: ns).length := by simp [Nat.add_comm]
    rw [hmul, hlen] at hcomb
    exact hcomb

private lemma goldstine_lt_prefix_run (ns : List ℕ) (s : ℕ) (hs : s ≤ ns.length)
    (tail : List Bool) (m : Multiplicative ℤ) :
    goldstineEFA.Run (.ltStart, goldstineWord ns ++ tail, m)
      (.ltStart, tail, m * Multiplicative.ofAdd (s : ℤ)) s := by
  induction ns generalizing s m with
  | nil =>
    have hs0 : s = 0 := by simp at hs; omega
    subst hs0
    simp only [goldstineWord_nil, List.nil_append, Nat.cast_zero]
    have h1 : Multiplicative.ofAdd (0 : ℤ) = 1 := rfl
    rw [h1, mul_one]; exact EFA.Run.refl _
  | cons n ns ih =>
    rw [goldstineWord_cons, List.append_assoc]
    by_cases hs0 : s = 0
    · subst hs0
      have hstep : goldstineEFA.Run
          (.ltStart, List.replicate n false ++ true :: (goldstineWord ns ++ tail), m)
          (.ltStart, goldstineWord ns ++ tail, m) 0 := by
        cases n with
        | zero => exact EFA.Run.reg (s := .ltStart) (by simp [goldstineEFA]) (EFA.Run.refl _)
        | succ n' =>
          have hpre : ∀ t, goldstineEFA.Run
              (.ltPre, List.replicate t false ++ true :: (goldstineWord ns ++ tail), m)
              (.ltStart, goldstineWord ns ++ tail, m) 0 := by
            intro t
            induction t with
            | zero => exact EFA.Run.reg (s := .ltStart) (by simp [goldstineEFA]) (EFA.Run.refl _)
            | succ t' iht => exact EFA.Run.reg (s := .ltPre) (by simp [goldstineEFA]) iht
          exact EFA.Run.reg (s := .ltPre) (by simp [goldstineEFA]) (hpre n')
      simpa using hstep.trans (ih 0 (Nat.zero_le _) m)
    · have hs' : s - 1 ≤ ns.length := by simp at hs; omega
      have hstep : goldstineEFA.Run
          (.ltStart, List.replicate n false ++ true :: (goldstineWord ns ++ tail), m)
          (.ltStart, goldstineWord ns ++ tail, m * zOne) 1 := by
        cases n with
        | zero =>
          exact EFA.Run.nonreg (s := .ltStart) zOne_ne_one (by simp [goldstineEFA]) (EFA.Run.refl _)
        | succ n' =>
          have hpre : ∀ t, goldstineEFA.Run
              (.ltPre, List.replicate t false ++ true :: (goldstineWord ns ++ tail), m)
              (.ltStart, goldstineWord ns ++ tail, m * zOne) 1 := by
            intro t
            induction t with
            | zero =>
              exact EFA.Run.nonreg (s := .ltStart) zOne_ne_one (by simp [goldstineEFA])
                (EFA.Run.refl _)
            | succ t' iht => exact EFA.Run.reg (s := .ltPre) (by simp [goldstineEFA]) iht
          exact EFA.Run.reg (s := .ltPre) (by simp [goldstineEFA]) (hpre n')
      have hcomb := hstep.trans (ih (s - 1) hs' (m * zOne))
      have hmul : m * zOne * Multiplicative.ofAdd ((s - 1 : ℕ) : ℤ) =
          m * Multiplicative.ofAdd (s : ℤ) := by
        apply Multiplicative.toAdd.injective; simp [zOne]; omega
      rw [hmul, show 1 + (s - 1) = s by omega] at hcomb
      exact hcomb

private lemma goldstine_gtDec_run (d r : ℕ) (suf : List ℕ) :
    goldstineEFA.Run (.gtDec, List.replicate (d + r) false ++ true :: goldstineWord suf,
      Multiplicative.ofAdd (d : ℤ)) (.done, [], 1) d := by
  induction d with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_zero]
    have h1 : Multiplicative.ofAdd (0 : ℤ) = 1 := rfl
    rw [h1]
    induction r with
    | zero => exact EFA.Run.reg (s := .done) (by simp [goldstineEFA]) (goldstine_done_run suf 1)
    | succ r' ihr => exact EFA.Run.reg (s := .gtDec) (by simp [goldstineEFA]) ihr
  | succ d' ih =>
    rw [show d' + 1 + r = (d' + r) + 1 by omega, List.replicate_succ, List.cons_append]
    have hmul : Multiplicative.ofAdd ((d' + 1 : ℕ) : ℤ) * zNegOne =
        Multiplicative.ofAdd (d' : ℤ) := by
      apply Multiplicative.toAdd.injective; simp [zNegOne]
    refine EFA.Run.nonreg (s := .gtDec) zNegOne_ne_one (by simp [goldstineEFA]) ?_
    rw [hmul]; exact ih

private lemma goldstine_ltDec_run (d : ℕ) (suf : List ℕ) :
    goldstineEFA.Run (.ltDec, List.replicate d false ++ true :: goldstineWord suf,
      Multiplicative.ofAdd (d : ℤ)) (.done, [], 1) d := by
  induction d with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.cast_zero]
    have h1 : Multiplicative.ofAdd (0 : ℤ) = 1 := rfl
    rw [h1]
    exact EFA.Run.reg (s := .done) (by simp [goldstineEFA]) (goldstine_done_run suf 1)
  | succ d' ih =>
    rw [List.replicate_succ, List.cons_append]
    have hmul : Multiplicative.ofAdd ((d' + 1 : ℕ) : ℤ) * zNegOne =
        Multiplicative.ofAdd (d' : ℤ) := by
      apply Multiplicative.toAdd.injective; simp [zNegOne]
    refine EFA.Run.nonreg (s := .ltDec) zNegOne_ne_one (by simp [goldstineEFA]) ?_
    rw [hmul]; exact ih

private lemma goldstineEFA_run_at_index (ns : List ℕ) (j : Fin ns.length)
    (hj : ns[j] ≠ j.val + 1) :
    ∃ k ≤ 2 * j.val, goldstineEFA.Run (.start, goldstineWord ns, 1) (.done, [], 1) k := by
  have hsplit : ns = ns.take j.val ++ ns[j] :: ns.drop (j.val + 1) := by
    have h1 := List.take_append_drop j.val ns
    have h2 : ns.drop j.val = ns[j] :: ns.drop (j.val + 1) := List.drop_eq_getElem_cons j.isLt
    rw [h2] at h1; exact h1.symm
  let pre := ns.take j.val
  let suf := ns.drop (j.val + 1)
  have hpre_len : pre.length = j.val := List.length_take_of_le (le_of_lt j.isLt)
  have hw_eq : goldstineWord ns = goldstineWord pre ++ List.replicate ns[j] false ++
      true :: goldstineWord suf := by
    conv_lhs => rw [hsplit]
    rw [goldstineWord_append, goldstineWord_cons, List.append_assoc]
  by_cases hgt : j.val + 1 < ns[j]
  · let r := ns[j] - (j.val + 2)
    have hnj : ns[j] = (j.val + r) + 2 := by omega
    have htail : goldstineEFA.Run (.gtStart,
        List.replicate ns[j] false ++ true :: goldstineWord suf,
        Multiplicative.ofAdd (j.val : ℤ)) (.done, [], 1) j.val := by
      rw [hnj, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
      exact EFA.Run.reg (s := .gtOne) (by simp [goldstineEFA])
        (EFA.Run.reg (s := .gtDec) (by simp [goldstineEFA]) (goldstine_gtDec_run j.val r suf))
    cases hpre : pre with
    | nil =>
      have hj0 : j.val = 0 := by rw [← hpre_len, hpre]; rfl
      refine ⟨0, by omega, ?_⟩
      rw [hw_eq, hpre, goldstineWord_nil, List.nil_append, hnj, hj0,
        List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
      have hdec := goldstine_gtDec_run 0 r suf
      rw [Nat.cast_zero] at hdec
      have h1 : Multiplicative.ofAdd (0 : ℤ) = 1 := rfl
      rw [h1] at hdec
      exact EFA.Run.reg (s := .gtOne) (by simp [goldstineEFA])
        (EFA.Run.reg (s := .gtDec) (by simp [goldstineEFA]) hdec)
    | cons n₀ pre' =>
      have hjpos : j.val = pre'.length + 1 := by rw [← hpre_len, hpre]; rfl
      have hstep0 : goldstineEFA.Run
          (.start, goldstineWord (n₀ :: pre') ++
            (List.replicate ns[j] false ++ true :: goldstineWord suf), 1)
          (.gtStart, goldstineWord pre' ++
            (List.replicate ns[j] false ++ true :: goldstineWord suf), zOne) 1 := by
        rw [goldstineWord_cons, List.append_assoc, List.cons_append]
        cases n₀ with
        | zero =>
          rw [← one_mul zOne]
          exact EFA.Run.nonreg (s := .gtStart) zOne_ne_one (by simp [goldstineEFA]) (EFA.Run.refl _)
        | succ n₀' =>
          have hpre_in : ∀ t, goldstineEFA.Run
              (.gtPre, List.replicate t false ++ true :: (goldstineWord pre' ++
                (List.replicate ns[j] false ++ true :: goldstineWord suf)), 1)
              (.gtStart, goldstineWord pre' ++
                (List.replicate ns[j] false ++ true :: goldstineWord suf), zOne) 1 := by
            intro t
            induction t with
            | zero =>
              rw [← one_mul zOne]
              exact EFA.Run.nonreg (s := .gtStart) zOne_ne_one (by simp [goldstineEFA])
                (EFA.Run.refl _)
            | succ t' iht => exact EFA.Run.reg (s := .gtPre) (by simp [goldstineEFA]) iht
          exact EFA.Run.reg (s := .gtPre) (by simp [goldstineEFA]) (hpre_in n₀')
      have hmid := goldstine_gt_prefix_run pre'
        (List.replicate ns[j] false ++ true :: goldstineWord suf) zOne
      have hmul : zOne * Multiplicative.ofAdd (pre'.length : ℤ) =
          Multiplicative.ofAdd (j.val : ℤ) := by
        apply Multiplicative.toAdd.injective; simp [zOne, hjpos]; omega
      rw [hmul] at hmid
      refine ⟨1 + pre'.length + j.val, by omega, ?_⟩
      rw [hw_eq, hpre, List.append_assoc]
      exact (hstep0.trans hmid).trans htail
  · have hle : ns[j] ≤ j.val := by omega
    cases hpre : pre with
    | nil =>
      have hj0 : j.val = 0 := by rw [← hpre_len, hpre]; rfl
      have hnj0 : ns[j] = 0 := by omega
      refine ⟨0, by omega, ?_⟩
      rw [hw_eq, hpre, goldstineWord_nil, List.nil_append, hnj0, List.replicate_zero,
        List.nil_append]
      exact EFA.Run.reg (s := .done) (by simp [goldstineEFA]) (goldstine_done_run suf 1)
    | cons n₀ pre' =>
      have hjpos : j.val = pre'.length + 1 := by rw [← hpre_len, hpre]; rfl
      let s := ns[j]
      have htail : goldstineEFA.Run (.ltStart,
          List.replicate s false ++ true :: goldstineWord suf,
          Multiplicative.ofAdd (s : ℤ)) (.done, [], 1) s := by
        cases hs : s with
        | zero =>
          rw [Nat.cast_zero]
          have h1 : Multiplicative.ofAdd (0 : ℤ) = 1 := rfl
          rw [h1]
          exact EFA.Run.reg (s := .done) (by simp [goldstineEFA]) (goldstine_done_run suf 1)
        | succ s' =>
          rw [List.replicate_succ, List.cons_append]
          have hmul : Multiplicative.ofAdd ((s' + 1 : ℕ) : ℤ) * zNegOne =
              Multiplicative.ofAdd (s' : ℤ) := by
            apply Multiplicative.toAdd.injective; simp [zNegOne]
          refine EFA.Run.nonreg (s := .ltDec) zNegOne_ne_one (by simp [goldstineEFA]) ?_
          rw [hmul]; exact goldstine_ltDec_run s' suf
      by_cases hs0 : s = 0
      · have hstep0 : goldstineEFA.Run
            (.start, goldstineWord (n₀ :: pre') ++
              (List.replicate s false ++ true :: goldstineWord suf), 1)
            (.ltStart, goldstineWord pre' ++
              (List.replicate s false ++ true :: goldstineWord suf), 1) 0 := by
          rw [goldstineWord_cons, List.append_assoc, List.cons_append]
          cases n₀ with
          | zero => exact EFA.Run.reg (s := .ltStart) (by simp [goldstineEFA]) (EFA.Run.refl _)
          | succ n₀' =>
            have hpre_in : ∀ t, goldstineEFA.Run
                (.ltPre, List.replicate t false ++ true :: (goldstineWord pre' ++
                  (List.replicate s false ++ true :: goldstineWord suf)), 1)
                (.ltStart, goldstineWord pre' ++
                  (List.replicate s false ++ true :: goldstineWord suf), 1) 0 := by
              intro t
              induction t with
              | zero => exact EFA.Run.reg (s := .ltStart) (by simp [goldstineEFA]) (EFA.Run.refl _)
              | succ t' iht => exact EFA.Run.reg (s := .ltPre) (by simp [goldstineEFA]) iht
            exact EFA.Run.reg (s := .ltPre) (by simp [goldstineEFA]) (hpre_in n₀')
        have hmid := goldstine_lt_prefix_run pre' 0 (Nat.zero_le _)
          (List.replicate s false ++ true :: goldstineWord suf) 1
        rw [Nat.cast_zero] at hmid
        have h1 : (1 : Multiplicative ℤ) * Multiplicative.ofAdd (0 : ℤ) =
            Multiplicative.ofAdd (s : ℤ) := by
          rw [hs0]; apply Multiplicative.toAdd.injective; simp
        rw [h1] at hmid
        refine ⟨0 + 0 + s, by omega, ?_⟩
        rw [hw_eq, hpre, List.append_assoc]
        exact (hstep0.trans hmid).trans htail
      · have hs' : s - 1 ≤ pre'.length := by omega
        have hstep0 : goldstineEFA.Run
            (.start, goldstineWord (n₀ :: pre') ++
              (List.replicate s false ++ true :: goldstineWord suf), 1)
            (.ltStart, goldstineWord pre' ++
              (List.replicate s false ++ true :: goldstineWord suf), zOne) 1 := by
          rw [goldstineWord_cons, List.append_assoc, List.cons_append]
          cases n₀ with
          | zero =>
            rw [← one_mul zOne]
            exact EFA.Run.nonreg (s := .ltStart) zOne_ne_one (by simp [goldstineEFA])
              (EFA.Run.refl _)
          | succ n₀' =>
            have hpre_in : ∀ t, goldstineEFA.Run
                (.ltPre, List.replicate t false ++ true :: (goldstineWord pre' ++
                  (List.replicate s false ++ true :: goldstineWord suf)), 1)
                (.ltStart, goldstineWord pre' ++
                  (List.replicate s false ++ true :: goldstineWord suf), zOne) 1 := by
              intro t
              induction t with
              | zero =>
                rw [← one_mul zOne]
                exact EFA.Run.nonreg (s := .ltStart) zOne_ne_one (by simp [goldstineEFA])
                  (EFA.Run.refl _)
              | succ t' iht => exact EFA.Run.reg (s := .ltPre) (by simp [goldstineEFA]) iht
            exact EFA.Run.reg (s := .ltPre) (by simp [goldstineEFA]) (hpre_in n₀')
        have hmid := goldstine_lt_prefix_run pre' (s - 1) hs'
          (List.replicate s false ++ true :: goldstineWord suf) zOne
        have hmul : zOne * Multiplicative.ofAdd ((s - 1 : ℕ) : ℤ) =
            Multiplicative.ofAdd (s : ℤ) := by
          apply Multiplicative.toAdd.injective; simp [zOne]; omega
        rw [hmul] at hmid
        refine ⟨1 + (s - 1) + s, by omega, ?_⟩
        rw [hw_eq, hpre, List.append_assoc]
        exact (hstep0.trans hmid).trans htail

/-- `goldstineEFA` accepts exactly `langGoldstine`. -/
theorem goldstineEFA_language : goldstineEFA.language = langGoldstine := by
  ext w
  rw [goldstineEFA.mem_language_iff, mem_langGoldstine_iff]
  constructor
  · rintro ⟨f, hf, k, hr⟩
    have hf_eq : f = .done := hf
    subst hf_eq
    cases w with
    | nil => rcases hr.inv_nil with ⟨h, _, _⟩; cases h
    | cons a ws =>
      rcases hr.inv_cons with ⟨s, htr, hrest⟩ | ⟨s, r, k', _, hr1, htr, hrest⟩
      · cases a with
        | false =>
          simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rcases goldstine_gt_sound (Or.inr rfl) hrest with
                ⟨hbad, _⟩ | ⟨_, n₀, ns, hne, rfl, i, hi⟩
            · cases hbad
            · refine ⟨(n₀ + 1) :: ns, List.cons_ne_nil _ _,
                by simp [goldstineWord_cons, List.replicate_succ], ⟨i.val + 1, by simp⟩, ?_⟩
              simp only [Fin.getElem_fin, List.getElem_cons_succ, toAdd_one] at hi ⊢; omega
          · cases ws with
            | nil => rcases hrest.inv_nil with ⟨h, _, _⟩; cases h
            | cons a₂ ws₂ =>
              rcases hrest.inv_cons with ⟨s₂, htr₂, hrest₂⟩ | ⟨_, _, _, _, hr1₂, htr₂, _⟩
              · cases a₂ with
                | false =>
                  simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr₂
                  rcases htr₂ with ⟨rfl, _⟩
                  rcases goldstine_gtDec_sound hrest₂ with ⟨n, ns, rfl, _⟩
                  exact ⟨(n + 2) :: ns, List.cons_ne_nil _ _,
                    by simp [goldstineWord_cons, List.replicate_succ], ⟨0, by simp⟩, by simp⟩
                | true => simp [goldstineEFA] at htr₂
              · cases a₂ with
                | false =>
                  simp only [goldstineEFA, Finset.mem_singleton, Prod.mk.injEq] at htr₂
                  exact absurd htr₂.2 hr1₂
                | true => simp only [goldstineEFA, Finset.notMem_empty] at htr₂
          · rcases goldstine_lt_sound (Or.inr rfl) hrest with
                ⟨hbad, _⟩ | ⟨_, n₀, ns, hne, rfl, i, hi⟩
            · cases hbad
            · refine ⟨(n₀ + 1) :: ns, List.cons_ne_nil _ _,
                by simp [goldstineWord_cons, List.replicate_succ], ⟨i.val + 1, by simp⟩, ?_⟩
              simp only [Fin.getElem_fin, List.getElem_cons_succ, toAdd_one] at hi ⊢; omega
        | true =>
          simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨_, hbad⟩ | ⟨_, hbad⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd hbad one_ne_zOne
          · exact absurd hbad one_ne_zOne
          · rcases goldstine_lt_sound (Or.inl rfl) hrest with ⟨_, ns, hne, rfl, i, hi⟩ | ⟨hbad, _⟩
            · refine ⟨0 :: ns, List.cons_ne_nil _ _, by simp [goldstineWord_cons],
                ⟨i.val + 1, by simp⟩, ?_⟩
              simp only [Fin.getElem_fin, List.getElem_cons_succ, toAdd_one] at hi ⊢; omega
            · cases hbad
          · rcases goldstine_done_sound (Or.inl rfl) hrest with ⟨_, ⟨_, ns, rfl⟩ | ⟨hbad, _⟩⟩
            · exact ⟨0 :: ns, List.cons_ne_nil _ _, by simp [goldstineWord_cons],
                ⟨0, by simp⟩, by simp⟩
            · cases hbad
      · cases a with
        | false =>
          simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> exact absurd h1 hr1
        | true =>
          simp only [goldstineEFA, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
          · rcases goldstine_gt_sound (Or.inl rfl) hrest with ⟨_, ns, hne, rfl, i, hi⟩ | ⟨hbad, _⟩
            · refine ⟨0 :: ns, List.cons_ne_nil _ _, by simp [goldstineWord_cons],
                ⟨i.val + 1, by simp⟩, ?_⟩
              simp only [Fin.getElem_fin, List.getElem_cons_succ, one_mul, zOne,
                toAdd_ofAdd] at hi ⊢
              omega
            · cases hbad
          · rcases goldstine_lt_sound (Or.inl rfl) hrest with ⟨_, ns, hne, rfl, i, hi⟩ | ⟨hbad, _⟩
            · refine ⟨0 :: ns, List.cons_ne_nil _ _, by simp [goldstineWord_cons],
                ⟨i.val + 1, by simp⟩, ?_⟩
              simp only [Fin.getElem_fin, List.getElem_cons_succ, one_mul, zOne,
                toAdd_ofAdd] at hi ⊢
              omega
            · cases hbad
          · exact absurd h1 hr1
          · exact absurd h1 hr1
  · rintro ⟨ns, _, rfl, j, hj⟩
    rcases goldstineEFA_run_at_index ns j hj with ⟨k, _, hr⟩
    exact ⟨.done, rfl, k, hr⟩

private lemma goldstineWord_length (ns : List ℕ) :
    (goldstineWord ns).length = (ns.map (· + 1)).sum := by
  induction ns with
  | nil => rw [goldstineWord_nil]; rfl
  | cons n ns ih =>
    rw [goldstineWord_cons, List.length_append, List.length_replicate, List.length_cons, ih]
    simp [Nat.add_comm, Nat.add_left_comm]

private lemma sum_range'_succ_ge (j : ℕ) :
    j * j ≤ 2 * ((List.range' 1 j).map (· + 1)).sum := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hcat : List.range' 1 (j + 1) = List.range' 1 j ++ [1 + j] := by
      simpa using List.range'_concat (s := 1) (n := j) (step := 1)
    rw [hcat, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    nlinarith

/-- `goldstineEFA` has group memory complexity in `O(√n)`. -/
theorem goldstineEFA_gmc_bigO_sqrt : IsBigO goldstineEFA.gmc Nat.sqrt := by
  rw [isBigO_iff]
  refine ⟨6, by decide, 1, le_rfl, fun n hn ↦ ?_⟩
  rw [goldstineEFA.gmc_le_iff]
  intro w hw
  by_cases hmem : w ∈ goldstineEFA.language
  · rw [goldstineEFA_language, mem_langGoldstine_iff] at hmem
    rcases hmem with ⟨ns, _, rfl, j_any, hj_any⟩
    classical
    have hex : ∃ idx : ℕ, ∃ h : idx < ns.length, ns[idx] ≠ idx + 1 :=
      ⟨j_any.val, j_any.isLt, hj_any⟩
    let j₀ := Nat.find hex
    rcases Nat.find_spec hex with ⟨hj₀_lt, hj₀_ne⟩
    have hj₀_min : ∀ i < j₀, ∀ hi : i < ns.length, ns[i] = i + 1 := by
      intro i hi hilen
      by_contra hne
      exact Nat.find_min hex hi ⟨hilen, hne⟩
    have htake : ns.take j₀ = List.range' 1 j₀ := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_range']; omega
      · intro i hi₁ hi₂
        rw [List.getElem_take, List.getElem_range']
        have hilt : i < j₀ := by simp only [List.length_range'] at hi₂; exact hi₂
        have := hj₀_min i hilt (lt_trans hilt hj₀_lt)
        omega
    have hlen_ge : j₀ * j₀ ≤ 2 * n := by
      have hsplit : ns = ns.take j₀ ++ ns.drop j₀ := (List.take_append_drop j₀ ns).symm
      have hsum : ((ns.take j₀).map (· + 1)).sum ≤ (ns.map (· + 1)).sum := by
        conv_rhs => rw [hsplit, List.map_append, List.sum_append]
        exact Nat.le_add_right _ _
      rw [htake] at hsum
      rw [← hw, goldstineWord_length]
      exact le_trans (sum_range'_succ_ge j₀) (Nat.mul_le_mul_left 2 hsum)
    have hsqrt_pos : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have hlt_sq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hj₀_le : j₀ ≤ 3 * Nat.sqrt n := by
      by_contra hgt
      push Not at hgt
      nlinarith
    rcases goldstineEFA_run_at_index ns ⟨j₀, hj₀_lt⟩ hj₀_ne with ⟨k, hk, hr⟩
    have hgmc := goldstineEFA.gmcWord_le_of_run rfl hr
    dsimp only at hk
    omega
  · rw [goldstineEFA.gmcWord_eq_zero_of_not_mem hmem]
    exact Nat.zero_le _

/-- **Lemma `ante_radical` (`main.tex:446-448`)**: There exists a finite-state EFA `A` over
`ℤ × ℤ₂` such that `L(A)` is not regular and `gmc_A(n) ∈ O(√n)`. -/
theorem exists_efa_z_prod_zmod2_gmc_sqrt :
    ∃ (Q V : Type) (_ : Finite Q) (_ : Finite V)
      (A : EFA Q V (Multiplicative ℤ × Multiplicative (ZMod 2))),
      ¬ A.language.IsRegular ∧ IsBigO A.gmc Nat.sqrt := by
  let φ : Multiplicative ℤ →* Multiplicative ℤ × Multiplicative (ZMod 2) :=
    MonoidHom.inl (Multiplicative ℤ) (Multiplicative (ZMod 2))
  have hφ : Function.Injective φ := fun x y h ↦ congrArg Prod.fst h
  refine ⟨GoldstineState, Bool, inferInstance, inferInstance, goldstineEFA.mapMonoid φ, ?_, ?_⟩
  · rw [goldstineEFA.mapMonoid_language φ hφ, goldstineEFA_language]
    exact not_isRegular_langGoldstine
  · have hg : (goldstineEFA.mapMonoid φ).gmc = goldstineEFA.gmc :=
      funext (goldstineEFA.mapMonoid_gmc φ hφ)
    rw [hg]
    exact goldstineEFA_gmc_bigO_sqrt

/-- **Theorem `radical2` (`main.tex:470-472`)**: If a group `M` has an infinite cyclic subgroup,
then there exists a finite-state EFA `A` over `M` accepting a non-regular language with
`gmc_A(n) ∈ O(√n)`. -/
theorem exists_efa_of_infinite_cyclic_gmc_sqrt {M : Type*} [Group M]
    (hinf : ∃ g : M, Infinite (Subgroup.zpowers g)) :
    ∃ (Q V : Type) (_ : Finite Q) (_ : Finite V) (A : EFA Q V M),
      ¬ A.language.IsRegular ∧ IsBigO A.gmc Nat.sqrt := by
  rcases hinf with ⟨g, hg_inf⟩
  let φ : Multiplicative ℤ →* M := zpowersHom M g
  have hφ : Function.Injective φ := by
    intro x y hxy
    have h0 : orderOf g = 0 := by
      by_contra hne
      have : NeZero (orderOf g) := ⟨hne⟩
      have hfin : Finite (Subgroup.zpowers g) := by
        let f : ZMod (orderOf g) → Subgroup.zpowers g := fun k ↦
          ⟨g ^ k.val, Subgroup.mem_zpowers_iff.mpr ⟨(k.val : ℤ), zpow_natCast g k.val⟩⟩
        have hsurj : Function.Surjective f := by
          rintro ⟨z, hz⟩
          rcases Subgroup.mem_zpowers_iff.mp hz with ⟨k, rfl⟩
          refine ⟨(k : ZMod (orderOf g)), Subtype.ext ?_⟩
          have hdvd : (orderOf g : ℤ) ∣ ((k : ZMod (orderOf g)).val : ℤ) - k := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
          rcases hdvd with ⟨t, ht⟩
          have h1 : ((k : ZMod (orderOf g)).val : ℤ) = k + (orderOf g : ℤ) * t := by linarith
          change g ^ (k : ZMod (orderOf g)).val = g ^ k
          rw [← zpow_natCast, h1, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
            one_zpow, mul_one]
        exact Finite.of_surjective f hsurj
      exact not_finite (Subgroup.zpowers g)
    have hpow : g ^ Multiplicative.toAdd x = g ^ Multiplicative.toAdd y := hxy
    have hdiff : g ^ (Multiplicative.toAdd x - Multiplicative.toAdd y) = 1 := by
      rw [zpow_sub, hpow, mul_inv_cancel]
    have hzero : Multiplicative.toAdd x - Multiplicative.toAdd y = 0 := by
      by_contra hne
      let d := (Multiplicative.toAdd x - Multiplicative.toAdd y).natAbs
      have hd_pos : 0 < d := Int.natAbs_pos.mpr hne
      have hgd : g ^ d = 1 := by
        rcases Int.natAbs_eq (Multiplicative.toAdd x - Multiplicative.toAdd y) with h | h
        · rw [← zpow_natCast, ← h, hdiff]
        · have h' : (d : ℤ) = -(Multiplicative.toAdd x - Multiplicative.toAdd y) := by omega
          rw [← zpow_natCast, h', zpow_neg, hdiff, inv_one]
      have hord_pos : 0 < orderOf g :=
        orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd_pos, hgd⟩)
      omega
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp hzero)
  refine ⟨GoldstineState, Bool, inferInstance, inferInstance, goldstineEFA.mapMonoid φ, ?_, ?_⟩
  · rw [goldstineEFA.mapMonoid_language φ hφ, goldstineEFA_language]
    exact not_isRegular_langGoldstine
  · have hg : (goldstineEFA.mapMonoid φ).gmc = goldstineEFA.gmc :=
      funext (goldstineEFA.mapMonoid_gmc φ hφ)
    rw [hg]
    exact goldstineEFA_gmc_bigO_sqrt

end Papers.arxiv_2309_02749
