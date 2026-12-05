module

public import PaperLib.Combinatorics.BooleanFunction.VanHam
public import Papers.arxiv_2305_13766.CanalizingMultivalued

import Mathlib.Tactic

/-!
# Segments, Multivalued Canalization, and Nested Canalization

Defines proper initial/final segments `IsSegment` on `Fin k`, single-variable canalization
`IsCanalizing`, mixed-arity nested canalization (`IsMixedNCWith`, `IsMixedNC`), and uniform-arity
multivalued nested canalization (`IsMultivaluedNC`), together with their Van Ham threshold
characterization `isSegment_vanHamBit`.
-/

@[expose] public section

namespace MultivaluedFunction

open Finset PaperLib.MultivaluedFunction

/-! ### Proper Initial and Final Segments on `Fin k` -/

/-- A subset `A ⊆ Fin k` is a segment if it is nonempty, proper (`A ≠ univ`), and equals either
an initial interval `{y | y.1 ≤ u.1}` or a final interval `{y | l.1 ≤ y.1}`. -/
def IsSegment {k : ℕ} (A : Finset (Fin k)) : Prop :=
  A.Nonempty ∧ A ≠ Finset.univ ∧
    ((∃ u : Fin k, A = Finset.univ.filter (fun y : Fin k ↦ y.1 ≤ u.1)) ∨
      (∃ l : Fin k, A = Finset.univ.filter (fun y : Fin k ↦ l.1 ≤ y.1)))

/-- Characterization of `IsSegment` via `Finset.Iic` and `Finset.Ici`. -/
lemma isSegment_iff {k : ℕ} (A : Finset (Fin k)) :
    IsSegment A ↔ A.Nonempty ∧ A ≠ Finset.univ ∧
      ((∃ u : Fin k, A = Finset.Iic u) ∨ (∃ l : Fin k, A = Finset.Ici l)) := by
  have hIic : ∀ u : Fin k, Finset.univ.filter (fun y : Fin k ↦ y.1 ≤ u.1) = Finset.Iic u :=
    fun u ↦ by ext y; simp
  have hIci : ∀ l : Fin k, Finset.univ.filter (fun y : Fin k ↦ l.1 ≤ y.1) = Finset.Ici l :=
    fun l ↦ by ext y; simp
  rw [IsSegment]
  simp only [hIic, hIci]

/-- Every segment `A ⊆ Fin k` has a nonempty complement. -/
lemma isSegment_compl_nonempty {k : ℕ} {A : Finset (Fin k)} (hA : IsSegment A) :
    ∃ y : Fin k, y ∉ A := by
  by_contra h
  push Not at h
  exact hA.2.1 (Finset.eq_univ_iff_forall.mpr h)

/-- Any segment in `Fin k` forces `2 ≤ k`. -/
lemma IsSegment.two_le {k : ℕ} {A : Finset (Fin k)} (hA : IsSegment A) : 2 ≤ k := by
  obtain ⟨x, hx⟩ := hA.1
  obtain ⟨y, hy⟩ := isSegment_compl_nonempty hA
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  have h2 : 2 ≤ Fintype.card (Fin k) :=
    Finset.one_lt_card.mpr ⟨x, Finset.mem_univ x, y, Finset.mem_univ y, hxy⟩
  simpa using h2

/-! ### Canalization and Multivalued Nested Canalization -/

/-- A function `f : (Fin n → Fin k) → Fin k` is canalizing if some coordinate `i` and value `a`
force `f` to a constant value `b`, while `f` is not globally constant equal to `b`. -/
def IsCanalizing {n k : ℕ} (f : (Fin n → Fin k) → Fin k) : Prop :=
  ∃ (i : Fin n) (a b : Fin k),
    (∀ x : Fin n → Fin k, x i = a → f x = b) ∧ ∃ x : Fin n → Fin k, x i ≠ a ∧ f x ≠ b

/-- Definitional characterization of `IsCanalizing`. -/
lemma isCanalizing_iff {n k : ℕ} {f : (Fin n → Fin k) → Fin k} :
    IsCanalizing f ↔
      ∃ (i : Fin n) (a b : Fin k),
        (∀ x : Fin n → Fin k, x i = a → f x = b) ∧ ∃ x : Fin n → Fin k, x i ≠ a ∧ f x ≠ b :=
  Iff.rfl

/-- Mixed-arity nested canalization witness `(σ, A, c)` for `f`. -/
def IsMixedNCWith {n m : ℕ} {k : Fin n → ℕ} (hn : 0 < n)
    (f : ((i : Fin n) → Fin (k i)) → Fin m)
    (σ : Equiv.Perm (Fin n)) (A : (r : Fin n) → Finset (Fin (k (σ r))))
    (c : Fin (n + 1) → Fin m) : Prop :=
  (∀ r : Fin n, IsSegment (A r)) ∧
    c ⟨n - 1, by omega⟩ ≠ c ⟨n, by omega⟩ ∧
    ∀ x : (i : Fin n) → Fin (k i),
      (∀ r : Fin n, (∀ j : Fin n, j < r → x (σ j) ∉ A j) → x (σ r) ∈ A r → f x = c r.castSucc) ∧
      ((∀ j : Fin n, x (σ j) ∉ A j) → f x = c ⟨n, by omega⟩)

/-- Definitional unfolding of `IsMixedNCWith`. -/
lemma isMixedNCWith_def {n m : ℕ} {k : Fin n → ℕ} {hn : 0 < n}
    {f : ((i : Fin n) → Fin (k i)) → Fin m}
    {σ : Equiv.Perm (Fin n)} {A : (r : Fin n) → Finset (Fin (k (σ r)))}
    {c : Fin (n + 1) → Fin m} :
    IsMixedNCWith hn f σ A c ↔
      (∀ r : Fin n, IsSegment (A r)) ∧
        c ⟨n - 1, by omega⟩ ≠ c ⟨n, by omega⟩ ∧
        ∀ x : (i : Fin n) → Fin (k i),
          (∀ r : Fin n, (∀ j : Fin n, j < r → x (σ j) ∉ A j) →
            x (σ r) ∈ A r → f x = c r.castSucc) ∧
          ((∀ j : Fin n, x (σ j) ∉ A j) → f x = c ⟨n, by omega⟩) :=
  Iff.rfl

/-- Mixed-arity nested canalization (NC). -/
def IsMixedNC {n m : ℕ} {k : Fin n → ℕ} (hn : 0 < n)
    (f : ((i : Fin n) → Fin (k i)) → Fin m) : Prop :=
  ∃ σ A c, IsMixedNCWith hn f σ A c

/-- Existential characterization of `IsMixedNC`. -/
lemma isMixedNC_iff {n m : ℕ} {k : Fin n → ℕ} {hn : 0 < n}
    {f : ((i : Fin n) → Fin (k i)) → Fin m} :
    IsMixedNC hn f ↔ ∃ σ A c, IsMixedNCWith hn f σ A c := Iff.rfl

/-- Every mixed-arity NC function has `2 ≤ k i` for all coordinates `i`. -/
lemma IsMixedNC.two_le_arity {n m : ℕ} {k : Fin n → ℕ} {hn : 0 < n}
    {f : ((i : Fin n) → Fin (k i)) → Fin m} (hnc : IsMixedNC hn f) :
    ∀ i : Fin n, 2 ≤ k i := by
  obtain ⟨σ, A, _, hseg, _, _⟩ := hnc
  intro i
  have h2 := (hseg (σ.symm i)).two_le
  simpa using h2

/-- Along any single-coordinate fiber, a mixed-arity NC function takes at most `2` distinct values.
-/
lemma IsMixedNC.card_image_fiber_le_two {n m : ℕ} {k : Fin n → ℕ} {hn : 0 < n}
    {f : ((i : Fin n) → Fin (k i)) → Fin m} (hnc : IsMixedNC hn f)
    (v : (i : Fin n) → Fin (k i)) (i₀ : Fin n) :
    (Finset.univ.image (fun x : Fin (k i₀) ↦ f (Function.update v i₀ x))).card ≤ 2 := by
  obtain ⟨σ, A, c, _, _, heval⟩ := hnc
  let r₀ := σ.symm i₀
  by_cases hprev : ∃ j : Fin n, j < r₀ ∧ v (σ j) ∈ A j
  · let S := Finset.univ.filter (fun j : Fin n ↦ j < r₀ ∧ v (σ j) ∈ A j)
    have hSne : S.Nonempty := by
      obtain ⟨j, hj1, hj2⟩ := hprev
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩⟩
    let j₀ := S.min' hSne
    have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    have hconst : ∀ x : Fin (k i₀), f (Function.update v i₀ x) = c j₀.castSucc := fun x ↦ by
      refine (heval _).1 j₀ (fun j hj hmem ↦ ?_) ?_
      · have hj_lt : j < r₀ := lt_trans hj hj₀_mem.2.1
        have hσne : σ j ≠ i₀ := fun heq ↦ hj_lt.ne (by simpa [r₀] using congrArg σ.symm heq)
        have hvj : v (σ j) ∈ A j := by simpa [Function.update_of_ne hσne] using hmem
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt, hvj⟩
        exact absurd (Finset.min'_le S j hjS) (not_le_of_gt hj)
      · have hσne : σ j₀ ≠ i₀ := fun heq ↦
          hj₀_mem.2.1.ne (by simpa [r₀] using congrArg σ.symm heq)
        simpa [Function.update_of_ne hσne] using hj₀_mem.2.2
    have hsub : Finset.univ.image (fun x : Fin (k i₀) ↦ f (Function.update v i₀ x)) ⊆
        {c j₀.castSucc} := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      simp [hconst x]
    exact (Finset.card_le_card hsub).trans (by simp)
  · push Not at hprev
    by_cases hafter : ∃ j : Fin n, r₀ < j ∧ v (σ j) ∈ A j
    · let S := Finset.univ.filter (fun j : Fin n ↦ r₀ < j ∧ v (σ j) ∈ A j)
      have hSne : S.Nonempty := by
        obtain ⟨j, hj1, hj2⟩ := hafter
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩⟩
      let j₁ := S.min' hSne
      have hj₁_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
      have hsub : Finset.univ.image (fun x : Fin (k i₀) ↦ f (Function.update v i₀ x)) ⊆
          {c r₀.castSucc, c j₁.castSucc} := fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        by_cases hx : Function.update v i₀ x (σ r₀) ∈ A r₀
        · have h1 : f (Function.update v i₀ x) = c r₀.castSucc :=
            (heval _).1 r₀ (fun j hj ↦ by
              have hσne : σ j ≠ i₀ := fun h ↦ hj.ne (by simpa [r₀] using congrArg σ.symm h)
              simpa [Function.update_of_ne hσne] using hprev j hj) hx
          simp [h1]
        · have h2 : f (Function.update v i₀ x) = c j₁.castSucc := by
            refine (heval _).1 j₁ (fun j hj hmem ↦ ?_) ?_
            · rcases lt_trichotomy j r₀ with hlt | rfl | hgt
              · have hσne : σ j ≠ i₀ := fun h ↦ hlt.ne (by simpa [r₀] using congrArg σ.symm h)
                exact hprev j hlt (by simpa [Function.update_of_ne hσne] using hmem)
              · exact hx hmem
              · have hσne : σ j ≠ i₀ := fun h ↦ hgt.ne' (by simpa [r₀] using congrArg σ.symm h)
                have hvj : v (σ j) ∈ A j := by simpa [Function.update_of_ne hσne] using hmem
                have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hvj⟩
                exact absurd (Finset.min'_le S j hjS) (not_le_of_gt hj)
            · have hσne : σ j₁ ≠ i₀ := fun h ↦
                hj₁_mem.2.1.ne' (by simpa [r₀] using congrArg σ.symm h)
              simpa [Function.update_of_ne hσne] using hj₁_mem.2.2
          simp [h2]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    · push Not at hafter
      have hsub : Finset.univ.image (fun x : Fin (k i₀) ↦ f (Function.update v i₀ x)) ⊆
          {c r₀.castSucc, c ⟨n, by omega⟩} := fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        by_cases hx : Function.update v i₀ x (σ r₀) ∈ A r₀
        · have h1 : f (Function.update v i₀ x) = c r₀.castSucc :=
            (heval _).1 r₀ (fun j hj ↦ by
              have hσne : σ j ≠ i₀ := fun h ↦ hj.ne (by simpa [r₀] using congrArg σ.symm h)
              simpa [Function.update_of_ne hσne] using hprev j hj) hx
          simp [h1]
        · have h2 : f (Function.update v i₀ x) = c ⟨n, by omega⟩ :=
            (heval _).2 fun j ↦ by
              rcases lt_trichotomy j r₀ with hlt | rfl | hgt
              · have hσne : σ j ≠ i₀ := fun h ↦ hlt.ne (by simpa [r₀] using congrArg σ.symm h)
                simpa [Function.update_of_ne hσne] using hprev j hlt
              · exact hx
              · have hσne : σ j ≠ i₀ := fun h ↦ hgt.ne' (by simpa [r₀] using congrArg σ.symm h)
                simpa [Function.update_of_ne hσne] using hafter j hgt
          simp [h2]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- Uniform-arity multivalued nested canalization. -/
def IsMultivaluedNC {n k : ℕ} (hn : 0 < n) (f : (Fin n → Fin k) → Fin k) : Prop :=
  IsMixedNC hn f

/-- Uniform-arity NC implies mixed-arity NC. -/
lemma IsMultivaluedNC.isMixedNC {n k : ℕ} {hn : 0 < n} {f : (Fin n → Fin k) → Fin k}
    (h : IsMultivaluedNC hn f) :
    IsMixedNC hn f := h

/-- Explicit existential characterization of `IsMultivaluedNC`. -/
lemma isMultivaluedNC_iff {n k : ℕ} {hn : 0 < n} {f : (Fin n → Fin k) → Fin k} :
    IsMultivaluedNC hn f ↔
      ∃ (σ : Equiv.Perm (Fin n)) (A : Fin n → Finset (Fin k)) (d : Fin (n + 1) → Fin k),
        (∀ r : Fin n, IsSegment (A r)) ∧
        d ⟨n - 1, by omega⟩ ≠ d ⟨n, by omega⟩ ∧
        ∀ x : Fin n → Fin k,
          (∀ r : Fin n, (∀ j : Fin n, j < r → x (σ j) ∉ A j) →
            x (σ r) ∈ A r → f x = d r.castSucc) ∧
          ((∀ j : Fin n, x (σ j) ∉ A j) → f x = d ⟨n, by omega⟩) := Iff.rfl

end MultivaluedFunction
