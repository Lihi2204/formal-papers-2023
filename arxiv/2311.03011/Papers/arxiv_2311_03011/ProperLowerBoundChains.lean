module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Mantas Ališauskas, Giedrius
   Alkauskas, Valdas Dičiūnas, "Full Grid Lattice Polygons with Maximal Sum of Squares of
   Edge-Lengths", arXiv:2311.03011, https://arxiv.org/abs/2311.03011. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03011.ProperLowerBoundBoundary

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proper $\theta = 1/2$ Comb Boundary: Edge Primitivity, Triples, and Non-Crossing

Verifies edge primitivity and noncollinear consecutive triples along the boundary chain of
`properHalfVertices n` (`12 ≤ n`) by combining periodic linear-monotone chains with finite
`rfl`-checked corner templates.

## Main declarations

* `Papers.arxiv_2311_03011.properHalfBoundary_edges_primitive`: every boundary edge (including
  closing edge to `(k, n - 4)`) is primitive.
* `Papers.arxiv_2311_03011.properHalfBoundary_triples_nonzero`: every consecutive triple along
  the boundary chain closing at `(k, n - 4)` is noncollinear.

## Source correspondence

* `full-grid.tex` Section 4 (`\section{The second sequence}`,
  lines 334–339).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03011

/-! ### Finite Boolean checkers and soundness -/

private def crossZ (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma crossZ_eq (a b c : ℤ × ℤ) : crossZ a b c = latticeCross a b c := by
  rw [crossZ, latticeCross_def]

private def edgesL : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ))
  | [] => []
  | [_] => []
  | a :: b :: xs => (a, b) :: edgesL (b :: xs)

private lemma edgesL_eq : ∀ xs : List (ℤ × ℤ), edgesL xs = chainEdges xs
  | [] => by simp [edgesL]
  | [_] => by simp [edgesL]
  | a :: b :: xs => by simp [edgesL, edgesL_eq (b :: xs)]

private def triplesL : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))
  | a :: b :: c :: xs => (a, b, c) :: triplesL (b :: c :: xs)
  | _ => []

private lemma shiftList_tail (a b : ℤ) (xs : List (ℤ × ℤ)) :
    (shiftList a b xs).tail = shiftList a b xs.tail := by
  simp [shiftList_def]

private def isPrimB (u w : ℤ × ℤ) : Bool := Int.gcd (w.1 - u.1) (w.2 - u.2) == 1
private def crossNZB (t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : Bool := crossZ t.1 t.2.1 t.2.2 != 0

private def isNegB : ℤ → Bool
  | .negSucc _ => true
  | .ofNat _ => false

private lemma isNegB_eq_true {x : ℤ} : isNegB x = true ↔ x < 0 := by
  cases x with
  | ofNat n => simp [isNegB]
  | negSucc n => simp [isNegB, Int.negSucc_lt_zero]

private def noCrossB (e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  !(isNegB (crossZ e₂.1 e₂.2 e₁.1 * crossZ e₂.1 e₂.2 e₁.2) &&
    isNegB (crossZ e₁.1 e₁.2 e₂.1 * crossZ e₁.1 e₁.2 e₂.2))

private def linearMonoB (α β : ℤ) (xs : List (ℤ × ℤ)) : Bool :=
  (edgesL xs).all fun e ↦ !isNegB (α * e.2.1 + β * e.2.2 - (α * e.1.1 + β * e.1.2))

private def isProperOpenChain (xs : List (ℤ × ℤ)) : Bool :=
  (edgesL xs).all (fun e ↦ isPrimB e.1 e.2) &&
  (triplesL xs).all crossNZB &&
  (edgesL xs).all (fun e₁ ↦ (edgesL xs).all (fun e₂ ↦ noCrossB e₁ e₂))

private def edgesNoCrossB (A B : List (ℤ × ℤ)) : Bool :=
  (edgesL A).all (fun e₁ ↦ (edgesL B).all (fun e₂ ↦ noCrossB e₁ e₂))

private lemma noCrossB_sound {e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ)} (h : noCrossB e₁ e₂ = true) :
    ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
  simp only [noCrossB, Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false] at h
  rw [latticeSegmentsCross_def]
  rintro ⟨h1, h2⟩
  rcases h with h | h <;> rw [← isNegB_eq_true] at * <;> simp_all [crossZ_eq]

private lemma isProperOpenChain_sound {xs : List (ℤ × ℤ)} (h : isProperOpenChain xs = true) :
    (∀ e ∈ chainEdges xs, IsPrimitiveStep e.1 e.2) ∧
      (∀ t ∈ triplesL xs, latticeCross t.1 t.2.1 t.2.2 ≠ 0) ∧
      (∀ e₁ ∈ chainEdges xs, ∀ e₂ ∈ chainEdges xs,
        ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2) := by
  simp only [isProperOpenChain, Bool.and_eq_true, List.all_eq_true, edgesL_eq] at h
  refine ⟨fun e he ↦ ?_, fun t ht ↦ ?_, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
  · have hp := h.1.1 e he; simpa [isPrimB, isPrimitiveStep_def] using hp
  · have ht' := h.1.2 t ht; simpa [crossNZB, crossZ_eq] using ht'
  · exact noCrossB_sound ((h.2 e₁ he₁) e₂ he₂)

private lemma edgesNoCrossB_sound {A B : List (ℤ × ℤ)} (h : edgesNoCrossB A B = true) :
    ∀ e₁ ∈ chainEdges A, ∀ e₂ ∈ chainEdges B, ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
  simp only [edgesNoCrossB, List.all_eq_true, edgesL_eq] at h
  exact fun e₁ he₁ e₂ he₂ ↦ noCrossB_sound ((h e₁ he₁) e₂ he₂)

private lemma linearMonoB_sound {α β : ℤ} {xs : List (ℤ × ℤ)} (h : linearMonoB α β xs = true) :
    ∀ e ∈ chainEdges xs, α * e.1.1 + β * e.1.2 ≤ α * e.2.1 + β * e.2.2 := by
  simp only [linearMonoB, List.all_eq_true, edgesL_eq, Bool.not_eq_true'] at h
  intro e he
  have h1 := h e he
  by_contra hlt; push Not at hlt
  have hneg : α * e.2.1 + β * e.2.2 - (α * e.1.1 + β * e.1.2) < 0 := by omega
  rw [← isNegB_eq_true] at hneg; simp_all

/-! ### Shift, slice, and periodic chain helpers -/

private lemma triplesL_shiftList (a b : ℤ) :
    ∀ xs : List (ℤ × ℤ),
      triplesL (shiftList a b xs) =
        (triplesL xs).map fun t ↦ (shiftPt a b t.1, shiftPt a b t.2.1, shiftPt a b t.2.2)
  | [] => by simp [shiftList_def, triplesL]
  | [_] => by simp [shiftList_def, triplesL]
  | [_, _] => by simp [shiftList_def, triplesL]
  | u :: v :: w :: t => by
    have ih := triplesL_shiftList a b (v :: w :: t)
    simp only [shiftList_def, List.map_cons, triplesL] at ih ⊢; rw [ih]

private lemma triplesL_append_cons_cons (b₀ b₁ : ℤ × ℤ) (R : List (ℤ × ℤ)) :
    ∀ A : List (ℤ × ℤ),
      triplesL (A ++ b₀ :: b₁ :: R) = triplesL (A ++ [b₀, b₁]) ++ triplesL (b₀ :: b₁ :: R)
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: a₁ :: a₂ :: A' => by
    have ih := triplesL_append_cons_cons b₀ b₁ R (a₁ :: a₂ :: A')
    simpa [List.cons_append, triplesL] using ih

private lemma mem_triplesL_append_of_slice (A B C : List (ℤ × ℤ)) (hB : 2 ≤ B.length)
    {t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)} (ht : t ∈ triplesL (A ++ B ++ C)) :
    t ∈ triplesL (A ++ B) ∨ t ∈ triplesL (B ++ C) := by
  rcases B with _ | ⟨b₀, _ | ⟨b₁, B'⟩⟩
  · simp at hB
  · simp at hB
  · rw [List.append_assoc, List.cons_append, List.cons_append, triplesL_append_cons_cons] at ht
    rcases List.mem_append.mp ht with ht1 | ht2
    · left; rw [triplesL_append_cons_cons]; exact List.mem_append_left _ ht1
    · exact Or.inr ht2

private lemma mem_chainEdges_append_of_slice (A B C : List (ℤ × ℤ)) (hB : 2 ≤ B.length)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (he : e ∈ chainEdges (A ++ B ++ C)) :
    e ∈ chainEdges (A ++ B) ∨ e ∈ chainEdges (B ++ C) := by
  have hBne : B ≠ [] := by rw [← List.length_pos_iff_ne_nil]; omega
  cases A with
  | nil => exact Or.inr (by simpa using he)
  | cons a A' =>
    cases C with
    | nil => exact Or.inl (by simpa using he)
    | cons c C' =>
      have hAB : (a :: A') ++ B ≠ [] := List.append_ne_nil_of_right_ne_nil _ hBne
      rw [chainEdges_append ((a :: A') ++ B) (c :: C') hAB (List.cons_ne_nil c C'),
        List.getLast_append_of_ne_nil _ hBne, List.append_assoc, List.mem_append] at he
      rcases he with hL | hR
      · exact Or.inl hL
      · right; rw [chainEdges_append B (c :: C') hBne (List.cons_ne_nil c C'), List.append_assoc]
        exact List.mem_append_right _ hR

private lemma mem_F_step {α : Type*} (F : List (ℤ × ℤ) → List α)
    (hslice : ∀ A B C : List (ℤ × ℤ), 2 ≤ B.length →
      ∀ {x}, x ∈ F (A ++ B ++ C) → x ∈ F (A ++ B) ∨ x ∈ F (B ++ C))
    {A B P C P₀ R I P₁ : List (ℤ × ℤ)}
    (h1 : P = P₀ ++ R) (h1len : 2 ≤ P₀.length)
    (h2 : P = I ++ P₁) (h2len : 2 ≤ P₁.length)
    {x : α} (hx : x ∈ F (A ++ (B ++ (P ++ C)))) :
    x ∈ F (A ++ B ++ P₀) ∨ x ∈ F P ∨ x ∈ F (P₁ ++ C) := by
  have hx1 : x ∈ F ((A ++ B) ++ P₀ ++ (R ++ C)) := by simpa [h1, List.append_assoc] using hx
  rcases hslice (A ++ B) P₀ (R ++ C) h1len hx1 with hL | hR
  · exact Or.inl hL
  · rw [← List.append_assoc P₀ R C, ← h1, h2] at hR
    rcases hslice I P₁ C h2len hR with hP' | hC
    · exact Or.inr (Or.inl (by simpa [← h2] using hP'))
    · exact Or.inr (Or.inr hC)

private lemma mem_shiftList_tail {α : Type*} {F : List (ℤ × ℤ) → List α}
    (htail : ∀ (p : ℤ × ℤ) (xs : List (ℤ × ℤ)) (x : α), x ∈ F xs → x ∈ F (p :: xs))
    {a b : ℤ} {xs : List (ℤ × ℤ)} (hne : xs ≠ []) {x : α}
    (hx : x ∈ F (shiftList a b xs).tail) : x ∈ F (shiftList a b xs) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons p ps =>
    rw [shiftList_def, List.map_cons, List.tail_cons, ← shiftList_def] at hx
    rw [shiftList_def, List.map_cons, ← shiftList_def]
    exact htail _ _ _ hx

private lemma getElem_triplesL :
    ∀ (xs : List (ℤ × ℤ)) (i : ℕ) (hi : i + 2 < xs.length),
      (xs[i], xs[i + 1], xs[i + 2]) ∈ triplesL xs
  | a :: b :: c :: t, 0, _ => by simp [triplesL]
  | a :: b :: c :: t, i + 1, hi => by
    simp only [List.length_cons] at hi
    rw [triplesL, List.mem_cons]
    exact Or.inr (getElem_triplesL (b :: c :: t) i (by simp; omega))

private lemma chainEdges_subset_append_left (A B : List (ℤ × ℤ)) :
    ∀ {e}, e ∈ chainEdges A → e ∈ chainEdges (A ++ B) := by
  cases A with
  | nil => simp
  | cons a A' =>
    cases B with
    | nil => simp
    | cons b B' =>
      intro e he
      rw [chainEdges_append _ _ (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]
      exact List.mem_append_left _ (List.mem_append_left _ he)

private lemma chainEdges_subset_append_right (A B : List (ℤ × ℤ)) :
    ∀ {e}, e ∈ chainEdges B → e ∈ chainEdges (A ++ B) := by
  cases A with
  | nil => simp
  | cons a A' =>
    cases B with
    | nil => simp
    | cons b B' =>
      intro e he
      rw [chainEdges_append _ _ (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]
      exact List.mem_append_right _ he

private lemma periodicChain_pair_eq (a₀ b₀ da db : ℤ) (i : ℕ) (T₀ : List (ℤ × ℤ)) :
    shiftList (a₀ + (i : ℤ) * da) (b₀ + (i : ℤ) * db) T₀ ++
      shiftList (a₀ + ((i + 1 : ℕ) : ℤ) * da) (b₀ + ((i + 1 : ℕ) : ℤ) * db) T₀ =
      shiftList (a₀ + (i : ℤ) * da) (b₀ + (i : ℤ) * db) (T₀ ++ shiftList da db T₀) := by
  rw [shiftList_append, shiftList_shiftList]; congr 1; congr 1 <;> push_cast <;> ring

private lemma mem_triplesL_flatMap_pair {α : Type*} (f : α → List (ℤ × ℤ)) :
    ∀ (xs : List α), 2 ≤ xs.length → (∀ x ∈ xs, 2 ≤ (f x).length) →
      ∀ {t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)}, t ∈ triplesL (xs.flatMap f) →
        ∃ i : ℕ, ∃ hi : i + 1 < xs.length, t ∈ triplesL (f xs[i] ++ f xs[i + 1])
  | [], h, _, _, _ => by simp at h
  | [_], h, _, _, _ => by simp at h
  | [x, y], _, _, t, ht => ⟨0, by simp, by simpa using ht⟩
  | x :: y :: z :: rest, _, hf, t, ht => by
    have hfy : 2 ≤ (f y).length := hf y (List.mem_cons_of_mem x List.mem_cons_self)
    have hsplit : (x :: y :: z :: rest).flatMap f =
        f x ++ f y ++ (z :: rest).flatMap f := by simp [List.flatMap_cons, List.append_assoc]
    rw [hsplit] at ht
    rcases mem_triplesL_append_of_slice (f x) (f y) ((z :: rest).flatMap f) hfy ht with hL | hR
    · exact ⟨0, by simp, hL⟩
    · have hR' : t ∈ triplesL ((y :: z :: rest).flatMap f) := by simpa [List.flatMap_cons] using hR
      rcases mem_triplesL_flatMap_pair f (y :: z :: rest) (by simp)
        (fun w hw ↦ hf w (List.mem_cons_of_mem x hw)) hR' with ⟨i, hi, hit⟩
      exact ⟨i + 1, by simpa using hi, hit⟩

/-- Every edge of a `periodicChain` belongs to a pair of adjacent translated tiles. -/
lemma periodicChain_edges_in {m : ℕ} {a₀ b₀ da db : ℤ} {T₀ : List (ℤ × ℤ)}
    (hm : 2 ≤ m) (hT : T₀ ≠ []) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ chainEdges (periodicChain m a₀ b₀ da db T₀)) :
    ∃ i, i + 1 < m ∧
      e ∈ chainEdges (shiftList (a₀ + (i : ℤ) * da) (b₀ + (i : ℤ) * db)
        (T₀ ++ shiftList da db T₀)) := by
  have hne : ∀ i ∈ List.range m,
      shiftList (a₀ + (i : ℤ) * da) (b₀ + (i : ℤ) * db) T₀ ≠ [] := fun i _ ↦ by
    simpa [shiftList_def] using hT
  rw [periodicChain_def] at he
  rcases mem_chainEdges_flatMap_tiles _ (List.range m) hne he with
      ⟨i, hi, hei⟩ | ⟨i, hi, h1, h2, rfl⟩
  · rw [List.mem_range] at hi
    by_cases hil : i + 1 < m
    · refine ⟨i, hil, ?_⟩
      rw [← periodicChain_pair_eq]; exact chainEdges_subset_append_left _ _ hei
    · refine ⟨i - 1, by omega, ?_⟩
      rw [← periodicChain_pair_eq, show (i - 1 + 1 : ℕ) = i by omega]
      exact chainEdges_subset_append_right _ _ hei
  · simp only [List.length_range, List.getElem_range] at hi h1 h2 ⊢
    refine ⟨i, hi, ?_⟩
    rw [← periodicChain_pair_eq, chainEdges_append _ _ h1 h2]
    simp

private lemma periodicChain_props (α β : ℤ) {m : ℕ} {a₀ b₀ da db : ℤ} {T₀ : List (ℤ × ℤ)}
    (hm : 2 ≤ m) (hT : 2 ≤ T₀.length) (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hok : isProperOpenChain (T₀ ++ T₀.map (fun p ↦ (p.1 + da, p.2 + db))) = true)
    (hmono : linearMonoB α β (T₀ ++ T₀.map (fun p ↦ (p.1 + da, p.2 + db))) = true) :
    (∀ e ∈ chainEdges (periodicChain m a₀ b₀ da db T₀), IsPrimitiveStep e.1 e.2) ∧
    (∀ t ∈ triplesL (periodicChain m a₀ b₀ da db T₀), latticeCross t.1 t.2.1 t.2.2 ≠ 0) ∧
    (∀ e₁ ∈ chainEdges (periodicChain m a₀ b₀ da db T₀),
      ∀ e₂ ∈ chainEdges (periodicChain m a₀ b₀ da db T₀),
        ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2) := by
  have hsh : T₀.map (fun p ↦ (p.1 + da, p.2 + db)) = shiftList da db T₀ := by
    rw [shiftList_def]; exact (List.map_congr_left fun p _ ↦ by simp [shiftPt_def]).symm
  rw [hsh] at hok hmono
  obtain ⟨hprimP, htripP, _⟩ := isProperOpenChain_sound hok
  have hmonoP := linearMonoB_sound hmono
  have hTne : T₀ ≠ [] := by rw [← List.length_pos_iff_ne_nil]; omega
  have hlen2 : ∀ i ∈ List.range m,
      2 ≤ (shiftList (a₀ + (i : ℤ) * da) (b₀ + (i : ℤ) * db) T₀).length := fun i _ ↦ by
    rw [shiftList_def, List.length_map]; exact hT
  have hprim : ∀ e ∈ chainEdges (periodicChain m a₀ b₀ da db T₀), IsPrimitiveStep e.1 e.2 := by
    intro e he
    rcases periodicChain_edges_in hm hTne he with ⟨i, _, hei⟩
    rw [chainEdges_shiftList, List.mem_map] at hei
    rcases hei with ⟨e', he', rfl⟩
    exact (isPrimitiveStep_shiftPt _ _ _ _).mpr (hprimP e' he')
  have hmonoAll : ∀ e ∈ chainEdges (periodicChain m a₀ b₀ da db T₀),
      α * e.1.1 + β * e.1.2 ≤ α * e.2.1 + β * e.2.2 := by
    intro e he
    rcases periodicChain_edges_in hm hTne he with ⟨i, _, hei⟩
    rw [chainEdges_shiftList, List.mem_map] at hei
    rcases hei with ⟨e', he', rfl⟩
    have hm' := hmonoP e' he'
    simp only [shiftPt_def]; linarith
  have htrip : ∀ t ∈ triplesL (periodicChain m a₀ b₀ da db T₀),
      latticeCross t.1 t.2.1 t.2.2 ≠ 0 := by
    intro t ht
    rw [periodicChain_def] at ht
    rcases mem_triplesL_flatMap_pair _ (List.range m) (by simpa using hm) hlen2 ht with
      ⟨i, hi, hit⟩
    simp only [List.length_range, List.getElem_range] at hi hit
    rw [periodicChain_pair_eq, triplesL_shiftList, List.mem_map] at hit
    rcases hit with ⟨t', ht', rfl⟩
    rw [latticeCross_shiftPt]; exact htripP t' ht'
  exact ⟨hprim, htrip, chainEdges_noncrossing_of_linear_mono α β hαβ _ hmonoAll⟩

/-! ### Constant corner/transition templates verified by `rfl` -/

/-- Bottom-left corner template. -/
def tplBL : List (ℤ × ℤ) :=
  [(3, 6), (3, 5), (2, 6), (1, 6), (1, 5), (2, 5), (1, 4), (1, 3), (2, 3), (1, 2), (1, 1),
    (2, 2), (2, 1), (3, 1), (3, 2), (2, 4), (3, 3)]

lemma tplBL_def :
    tplBL = [(3, 6), (3, 5), (2, 6), (1, 6), (1, 5), (2, 5), (1, 4), (1, 3), (2, 3), (1, 2),
      (1, 1), (2, 2), (2, 1), (3, 1), (3, 2), (2, 4), (3, 3)] := by rfl

/-- Bottom-middle transition template. -/
def tplMB : List (ℤ × ℤ) :=
  [(-2, 3), (-1, 1), (-1, 2), (-2, 4), (-1, 3), (-1, 4), (0, 1), (0, 2), (1, 1), (0, 3),
    (1, 2), (0, 4), (1, 3), (1, 4), (2, 1), (2, 2), (1, 5), (2, 3), (2, 4)]

lemma tplMB_def :
    tplMB = [(-2, 3), (-1, 1), (-1, 2), (-2, 4), (-1, 3), (-1, 4), (0, 1), (0, 2), (1, 1), (0, 3),
      (1, 2), (0, 4), (1, 3), (1, 4), (2, 1), (2, 2), (1, 5), (2, 3), (2, 4)] := by rfl

/-- Even bottom-right corner template. -/
def tplBRe : List (ℤ × ℤ) :=
  [(-1, 4), (0, 1), (0, 2), (-1, 5), (0, 3), (0, 4), (1, 1), (0, 5), (1, 2), (1, 3), (2, 1),
    (1, 4), (2, 2), (2, 3), (1, 5), (2, 4), (2, 5), (1, 6), (2, 6)]

lemma tplBRe_def :
    tplBRe = [(-1, 4), (0, 1), (0, 2), (-1, 5), (0, 3), (0, 4), (1, 1), (0, 5), (1, 2), (1, 3),
      (2, 1), (1, 4), (2, 2), (2, 3), (1, 5), (2, 4), (2, 5), (1, 6), (2, 6)] := by rfl

/-- Odd bottom-right corner template. -/
def tplBRo : List (ℤ × ℤ) :=
  [(-1, 4), (0, 1), (0, 2), (-1, 5), (0, 3), (0, 4), (1, 1), (0, 5), (1, 2), (1, 3), (2, 1),
    (1, 4), (1, 5), (2, 2), (2, 3), (3, 1), (2, 4), (3, 2), (3, 3), (2, 5), (3, 4), (3, 5),
    (1, 6), (2, 6), (1, 7), (3, 6), (2, 7), (3, 7)]

lemma tplBRo_def :
    tplBRo = [(-1, 4), (0, 1), (0, 2), (-1, 5), (0, 3), (0, 4), (1, 1), (0, 5), (1, 2), (1, 3),
      (2, 1), (1, 4), (1, 5), (2, 2), (2, 3), (3, 1), (2, 4), (3, 2), (3, 3), (2, 5), (3, 4),
      (3, 5), (1, 6), (2, 6), (1, 7), (3, 6), (2, 7), (3, 7)] := by rfl

/-- Even top-right corner template. -/
def tplTRe : List (ℤ × ℤ) :=
  [(1, 0), (2, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (1, 3), (2, 3), (2, 4),
    (1, 4), (0, 3), (0, 4), (-1, 4), (-1, 3), (0, 0), (-1, 2), (-1, 1)]

lemma tplTRe_def :
    tplTRe = [(1, 0), (2, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (1, 3), (2, 3),
      (2, 4), (1, 4), (0, 3), (0, 4), (-1, 4), (-1, 3), (0, 0), (-1, 2), (-1, 1)] := by rfl

/-- Odd top-right corner template. -/
def tplTRo : List (ℤ × ℤ) :=
  [(1, -1), (2, -1), (1, 0), (3, -1), (2, 0), (3, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1),
    (2, 2), (3, 1), (3, 2), (2, 3), (3, 3), (3, 4), (1, 3), (2, 4), (1, 4), (0, 3), (0, 4),
    (-1, 4), (-1, 3), (0, 0), (-1, 2), (-1, 1)]

lemma tplTRo_def :
    tplTRo = [(1, -1), (2, -1), (1, 0), (3, -1), (2, 0), (3, 0), (0, 1), (0, 2), (1, 1), (1, 2),
      (2, 1), (2, 2), (3, 1), (3, 2), (2, 3), (3, 3), (3, 4), (1, 3), (2, 4), (1, 4), (0, 3),
      (0, 4), (-1, 4), (-1, 3), (0, 0), (-1, 2), (-1, 1)] := by rfl

/-- Top-middle upper transition template. -/
def tplMTA : List (ℤ × ℤ) :=
  [(2, 1), (1, 4), (1, 3), (2, 0), (1, 2), (1, 1), (0, 4), (-1, 4), (-1, 3)]

lemma tplMTA_def :
    tplMTA = [(2, 1), (1, 4), (1, 3), (2, 0), (1, 2), (1, 1), (0, 4), (-1, 4), (-1, 3)] := by rfl

/-- Top-left corner template. -/
def tplTL : List (ℤ × ℤ) :=
  [(3, 4), (3, 3), (2, 4), (1, 4), (1, 3), (2, 3), (1, 2), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2)]

lemma tplTL_def :
    tplTL = [(3, 4), (3, 3), (2, 4), (1, 4), (1, 3), (2, 3), (1, 2), (1, 1), (2, 1), (2, 2),
      (3, 1), (3, 2)] := by rfl

/-- Top-middle lower transition template. -/
def tplMTB : List (ℤ × ℤ) :=
  [(-1, 1), (-1, 2), (0, 2), (0, 3), (1, 0), (0, 1), (0, 0)]

lemma tplMTB_def :
    tplMTB = [(-1, 1), (-1, 2), (0, 2), (0, 3), (1, 0), (0, 1), (0, 0)] := by rfl

private lemma tplBL_ok : isProperOpenChain tplBL = true := by rfl
private lemma tplMB_ok : isProperOpenChain tplMB = true := by rfl
private lemma tplBRe_ok : isProperOpenChain tplBRe = true := by rfl
private lemma tplBRo_ok : isProperOpenChain tplBRo = true := by rfl
private lemma tplTRe_ok : isProperOpenChain tplTRe = true := by rfl
private lemma tplTRo_ok : isProperOpenChain tplTRo = true := by rfl
private lemma tplMTA_ok : isProperOpenChain tplMTA = true := by rfl
private lemma tplTL_ok : isProperOpenChain tplTL = true := by rfl
private lemma tplMTB_ok : isProperOpenChain tplMTB = true := by rfl
private lemma tplMTA_MTB_ok : edgesNoCrossB tplMTA tplMTB = true := by rfl

/-- No edge of `tplMTA` crosses any edge of `tplMTB`. -/
lemma tplMTA_MTB_nocross :
    ∀ e₁ ∈ chainEdges tplMTA, ∀ e₂ ∈ chainEdges tplMTB,
      ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 :=
  edgesNoCrossB_sound tplMTA_MTB_ok

/-! ### Periodic chain verification and corner template bridges -/

private lemma shift_chain_proper {a b : ℤ} {xs : List (ℤ × ℤ)} (hok : isProperOpenChain xs = true) :
    (∀ e ∈ chainEdges (shiftList a b xs), IsPrimitiveStep e.1 e.2) ∧
    (∀ t ∈ triplesL (shiftList a b xs), latticeCross t.1 t.2.1 t.2.2 ≠ 0) ∧
    (∀ e₁ ∈ chainEdges (shiftList a b xs), ∀ e₂ ∈ chainEdges (shiftList a b xs),
      ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2) := by
  obtain ⟨hp, ht, hnc⟩ := isProperOpenChain_sound hok
  refine ⟨fun e he ↦ ?_, fun t htp ↦ ?_, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
  · rw [chainEdges_shiftList, List.mem_map] at he; rcases he with ⟨e', he', rfl⟩
    exact (isPrimitiveStep_shiftPt _ _ _ _).mpr (hp e' he')
  · rw [triplesL_shiftList, List.mem_map] at htp; rcases htp with ⟨t', ht', rfl⟩
    rw [latticeCross_shiftPt]; exact ht t' ht'
  · rw [chainEdges_shiftList, List.mem_map] at he₁ he₂
    rcases he₁ with ⟨e₁', he₁', rfl⟩; rcases he₂ with ⟨e₂', he₂', rfl⟩
    exact mt (latticeSegmentsCross_shiftPt _ _ _ _ _ _).mp (hnc e₁' he₁' e₂' he₂')

private lemma mem_triplesL_tail {x : ℤ × ℤ} {xs : List (ℤ × ℤ)} {t}
    (ht : t ∈ triplesL xs) : t ∈ triplesL (x :: xs) := by
  rcases xs with _ | ⟨a, _ | ⟨b, ys⟩⟩
  · simp [triplesL] at ht
  · simp [triplesL] at ht
  · exact List.mem_cons_of_mem _ ht

private lemma mem_chainEdges_tail {x : ℤ × ℤ} {xs : List (ℤ × ℤ)} {e}
    (he : e ∈ chainEdges xs) : e ∈ chainEdges (x :: xs) := by
  cases xs with
  | nil => simp at he
  | cons a ys => rw [chainEdges_cons_cons]; exact List.mem_cons_of_mem _ he

private lemma periodic_blocks_proper {n : ℕ} (hn : 12 ≤ n) :
    ∀ P ∈ [properHalfBotSaw n, properHalfBotH4 n, properHalfBotH5 n, properHalfRight n,
        properHalfTopH5 n, properHalfTopSawHi n, properHalfTopSawLo n],
      (∀ e ∈ chainEdges P, IsPrimitiveStep e.1 e.2) ∧
      (∀ t ∈ triplesL P, latticeCross t.1 t.2.1 t.2.2 ≠ 0) ∧
      (∀ e₁ ∈ chainEdges P, ∀ e₂ ∈ chainEdges P,
        ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2) := by
  have hk := (properHalfK_spec hn).1
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [botSaw_eq_periodic]
    exact periodicChain_props (-1) 0 (by omega) (by rw [tileBotSaw_def]; simp) (Or.inl (by decide))
      (by rw [tileBotSaw_def]; rfl) (by rw [tileBotSaw_def]; rfl)
  · rw [botH4_eq_periodic]
    exact periodicChain_props 2 1 (by omega) (by rw [tileBotH4_def]; simp) (Or.inl (by decide))
      (by rw [tileBotH4_def]; rfl) (by rw [tileBotH4_def]; rfl)
  · rw [botH5_eq_periodic]
    exact periodicChain_props 3 1 (by omega) (by rw [tileBotH5_def]; simp) (Or.inl (by decide))
      (by rw [tileBotH5_def]; rfl) (by rw [tileBotH5_def]; rfl)
  · by_cases he : n % 2 = 0
    · rw [rightE_eq_periodic he]
      exact periodicChain_props 1 2 (by omega) (by rw [tileRightE_def]; simp) (Or.inl (by decide))
        (by rw [tileRightE_def]; rfl) (by rw [tileRightE_def]; rfl)
    · rw [rightO_eq_periodic he]
      exact periodicChain_props 1 2 (by omega) (by rw [tileRightO_def]; simp) (Or.inl (by decide))
        (by rw [tileRightO_def]; rfl) (by rw [tileRightO_def]; rfl)
  · rw [topH5_eq_periodic]
    exact periodicChain_props (-3) (-1) (by omega) (by rw [tileTopH5_def]; simp)
      (Or.inl (by decide)) (by rw [tileTopH5_def]; rfl) (by rw [tileTopH5_def]; rfl)
  · rw [topSawHi_eq_periodic]
    exact periodicChain_props (-1) 0 (by omega) (by rw [tileTopSawHi_def]; simp)
      (Or.inl (by decide)) (by rw [tileTopSawHi_def]; rfl) (by rw [tileTopSawHi_def]; rfl)
  · rw [topSawLo_eq_periodic]
    exact periodicChain_props 1 0 (by omega) (by rw [tileTopSawLo_def]; simp) (Or.inl (by decide))
      (by rw [tileTopSawLo_def]; rfl) (by rw [tileTopSawLo_def]; rfl)

private lemma corner_tpl_eqs (n : ℕ) :
    ([(3, 6), (3, 5)] ++ properHalfBotBL ++ [(3, 1), (3, 2), (2, 4), (3, 3)] = tplBL) ∧
    (shiftList (properHalfK n) 0 [(-1, 1), (-1, 2), (-2, 4), (-1, 3)] ++ properHalfMidBot n ++
        shiftList (properHalfK n) 0 [(2, 1), (2, 2), (1, 5), (2, 3), (2, 4)] =
      (shiftList (properHalfK n) 0 tplMB).tail) ∧
    (shiftList (2 * (properHalfK n : ℤ)) 0 [(0, 1), (0, 2), (-1, 5), (0, 3), (0, 4)] ++
        properHalfBotBR n ++
        shiftList (2 * (properHalfK n : ℤ)) 0 (if n % 2 = 0 then [(1, 6), (2, 6)]
          else [(1, 6), (2, 6), (1, 7), (3, 6), (2, 7), (3, 7)]) =
      (shiftList (2 * (properHalfK n : ℤ)) 0 (if n % 2 = 0 then tplBRe else tplBRo)).tail) ∧
    (shiftList (2 * (properHalfK n : ℤ)) ((n : ℤ) - 4) (if n % 2 = 0 then [(1, 0), (2, 0)]
          else [(1, -1), (2, -1), (1, 0), (3, -1), (2, 0), (3, 0)]) ++ properHalfTopTR n ++
        shiftList (2 * (properHalfK n : ℤ)) ((n : ℤ) - 4)
          [(-1, 4), (-1, 3), (0, 0), (-1, 2), (-1, 1)] =
      shiftList (2 * (properHalfK n : ℤ)) ((n : ℤ) - 4)
        (if n % 2 = 0 then tplTRe else tplTRo)) ∧
    (shiftList (properHalfK n) ((n : ℤ) - 4) [(1, 4), (1, 3), (2, 0), (1, 2), (1, 1)] ++
        properHalfMidTopA n ++ shiftList (properHalfK n) ((n : ℤ) - 4) [(-1, 4), (-1, 3)] =
      (shiftList (properHalfK n) ((n : ℤ) - 4) tplMTA).tail) ∧
    (shiftList 0 ((n : ℤ) - 4) [(3, 4), (3, 3)] ++ properHalfTopTL n ++
        shiftList 0 ((n : ℤ) - 4) [(3, 1), (3, 2)] =
      shiftList 0 ((n : ℤ) - 4) tplTL) ∧
    (shiftList (properHalfK n) ((n : ℤ) - 4) [(-1, 1), (-1, 2)] ++ properHalfMidTopB n ++
        [((properHalfK n : ℤ), (n : ℤ) - 4)] =
      shiftList (properHalfK n) ((n : ℤ) - 4) tplMTB) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [properHalfBotBL_def]; rfl
  · rw [properHalfMidBot_def, ← shiftList_append, ← shiftList_append, shiftList_tail]; congr 1
  · rw [properHalfBotBR_def]
    by_cases he : n % 2 = 0 <;>
      simp only [he, ↓reduceIte, ← shiftList_append, shiftList_tail] <;> congr 1
  · rw [properHalfTopTR_def]
    by_cases he : n % 2 = 0 <;> simp only [he, ↓reduceIte, ← shiftList_append] <;> congr 1
  · rw [properHalfMidTopA_def]
    have hpt : [((properHalfK n : ℤ), (n : ℤ))] =
        shiftList (properHalfK n) ((n : ℤ) - 4) [(0, 4)] := by
      simp [shiftList_def, shiftPt_def]
    rw [hpt, ← shiftList_append, ← shiftList_append, shiftList_tail]; congr 1
  · rw [properHalfTopTL_def, ← shiftList_append, ← shiftList_append]; congr 1
  · rw [properHalfMidTopB_def]
    have hpt : [((properHalfK n : ℤ), (n : ℤ) - 4)] =
        shiftList (properHalfK n) ((n : ℤ) - 4) [(0, 0)] := by
      simp [shiftList_def, shiftPt_def]
    rw [hpt, ← shiftList_append, ← shiftList_append]; congr 1

/-- Index of the 14 overlapping boundary chain pieces. -/
inductive BPiece : Type
  | botSaw | tplBL | botH4 | tplMB | botH5 | tplBR | right
  | tplTR | topH5 | tplMTA | topSawHi | tplTL | topSawLo | tplMTB
  deriving DecidableEq

/-- Vertex list for boundary piece `p` at parameter `n`. -/
def bPieceList (n : ℕ) : BPiece → List (ℤ × ℤ)
  | .botSaw => properHalfBotSaw n
  | .tplBL => tplBL
  | .botH4 => properHalfBotH4 n
  | .tplMB => shiftList (properHalfK n) 0 tplMB
  | .botH5 => properHalfBotH5 n
  | .tplBR => shiftList (2 * (properHalfK n : ℤ)) 0 (if n % 2 = 0 then tplBRe else tplBRo)
  | .right => properHalfRight n
  | .tplTR => shiftList (2 * (properHalfK n : ℤ)) ((n : ℤ) - 4)
      (if n % 2 = 0 then tplTRe else tplTRo)
  | .topH5 => properHalfTopH5 n
  | .tplMTA => shiftList (properHalfK n) ((n : ℤ) - 4) tplMTA
  | .topSawHi => properHalfTopSawHi n
  | .tplTL => shiftList 0 ((n : ℤ) - 4) tplTL
  | .topSawLo => properHalfTopSawLo n
  | .tplMTB => shiftList (properHalfK n) ((n : ℤ) - 4) tplMTB

lemma bPieceList_def (n : ℕ) :
    bPieceList n = fun p : BPiece ↦
      match p with
      | .botSaw => properHalfBotSaw n
      | .tplBL => tplBL
      | .botH4 => properHalfBotH4 n
      | .tplMB => shiftList (properHalfK n) 0 tplMB
      | .botH5 => properHalfBotH5 n
      | .tplBR => shiftList (2 * (properHalfK n : ℤ)) 0 (if n % 2 = 0 then tplBRe else tplBRo)
      | .right => properHalfRight n
      | .tplTR => shiftList (2 * (properHalfK n : ℤ)) ((n : ℤ) - 4)
          (if n % 2 = 0 then tplTRe else tplTRo)
      | .topH5 => properHalfTopH5 n
      | .tplMTA => shiftList (properHalfK n) ((n : ℤ) - 4) tplMTA
      | .topSawHi => properHalfTopSawHi n
      | .tplTL => shiftList 0 ((n : ℤ) - 4) tplTL
      | .topSawLo => properHalfTopSawLo n
      | .tplMTB => shiftList (properHalfK n) ((n : ℤ) - 4) tplMTB := by rfl

private lemma bPiece_proper_full {n : ℕ} (hn : 12 ≤ n) (p : BPiece) :
    (∀ e ∈ chainEdges (bPieceList n p), IsPrimitiveStep e.1 e.2) ∧
    (∀ t ∈ triplesL (bPieceList n p), latticeCross t.1 t.2.1 t.2.2 ≠ 0) ∧
    (∀ e₁ ∈ chainEdges (bPieceList n p), ∀ e₂ ∈ chainEdges (bPieceList n p),
      ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2) := by
  have hp := periodic_blocks_proper hn
  cases p <;> dsimp [bPieceList]
  · exact hp _ (by simp)
  · exact isProperOpenChain_sound tplBL_ok
  · exact hp _ (by simp)
  · exact shift_chain_proper tplMB_ok
  · exact hp _ (by simp)
  · by_cases he : n % 2 = 0 <;> simp only [he, ↓reduceIte]
    · exact shift_chain_proper tplBRe_ok
    · exact shift_chain_proper tplBRo_ok
  · exact hp _ (by simp)
  · by_cases he : n % 2 = 0 <;> simp only [he, ↓reduceIte]
    · exact shift_chain_proper tplTRe_ok
    · exact shift_chain_proper tplTRo_ok
  · exact hp _ (by simp)
  · exact shift_chain_proper tplMTA_ok
  · exact hp _ (by simp)
  · exact shift_chain_proper tplTL_ok
  · exact hp _ (by simp)
  · exact shift_chain_proper tplMTB_ok

/-- Every edge inside boundary piece `p` is primitive and no two cross strictly. -/
lemma bPiece_edges_proper {n : ℕ} (hn : 12 ≤ n) (p : BPiece) :
    (∀ e ∈ chainEdges (bPieceList n p), IsPrimitiveStep e.1 e.2) ∧
    (∀ e₁ ∈ chainEdges (bPieceList n p), ∀ e₂ ∈ chainEdges (bPieceList n p),
      ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2) :=
  ⟨(bPiece_proper_full hn p).1, (bPiece_proper_full hn p).2.2⟩

private lemma mem_boundary_gen {α : Type*} (F : List (ℤ × ℤ) → List α)
    (hslice : ∀ A B C : List (ℤ × ℤ), 2 ≤ B.length →
      ∀ {x}, x ∈ F (A ++ B ++ C) → x ∈ F (A ++ B) ∨ x ∈ F (B ++ C))
    (htail : ∀ (p : ℤ × ℤ) (xs : List (ℤ × ℤ)) (x : α), x ∈ F xs → x ∈ F (p :: xs))
    {n : ℕ} (hn : 12 ≤ n) {x : α}
    (hx : x ∈ F (properHalfBoundary n ++ [((properHalfK n : ℤ), (n : ℤ) - 4)])) :
    ∃ p : BPiece, x ∈ F (bPieceList n p) := by
  obtain ⟨_, h1b, h3a, h3b, h5a, h5b⟩ := bot_tile_splits hn
  obtain ⟨h7a, h7b, h9a, h9b, h11a, h11b, h13a, h13b⟩ := top_tile_splits hn
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := corner_tpl_eqs n
  rw [properHalfBoundary_def] at hx; simp only [List.append_assoc] at hx
  obtain ⟨I1, h1⟩ := h1b
  rw [h1, List.append_assoc, ← List.append_assoc I1 [(3, 6), (3, 5)]] at hx
  rcases hslice I1 [(3, 6), (3, 5)] _ (by decide) hx with hB1 | hR1
  · exact ⟨.botSaw, by dsimp [bPieceList]; rw [h1]; exact hB1⟩
  obtain ⟨R3, h3f⟩ := h3a; obtain ⟨I3, h3l⟩ := h3b
  rcases mem_F_step F hslice h3f (by decide) h3l (by simp [shiftList_def]) hR1 with hC1 | hB3 | hR3
  · exact ⟨.tplBL, by simpa [bPieceList, ← c1] using hC1⟩
  · exact ⟨.botH4, hB3⟩
  obtain ⟨R5, h5f⟩ := h5a; obtain ⟨I5, h5l⟩ := h5b
  rcases mem_F_step F hslice h5f (by simp [shiftList_def]) h5l (by simp [shiftList_def]) hR3
      with hC2 | hB5 | hR5
  · rw [c2] at hC2
    exact ⟨.tplMB, mem_shiftList_tail htail (by rw [tplMB_def]; exact List.cons_ne_nil _ _) hC2⟩
  · exact ⟨.botH5, hB5⟩
  obtain ⟨R7, h7f⟩ := h7a; obtain ⟨I7, h7l⟩ := h7b
  have h7flen : 2 ≤ (shiftList (2 * (properHalfK n : ℤ)) 0
      (if n % 2 = 0 then [(1, 6), (2, 6)]
       else [(1, 6), (2, 6), (1, 7), (3, 6), (2, 7), (3, 7)])).length := by
    split_ifs <;> simp [shiftList_def]
  have h7llen : 2 ≤ (shiftList (2 * (properHalfK n : ℤ)) ((n : ℤ) - 4)
      (if n % 2 = 0 then [(1, 0), (2, 0)]
       else [(1, -1), (2, -1), (1, 0), (3, -1), (2, 0), (3, 0)])).length := by
    split_ifs <;> simp [shiftList_def]
  rcases mem_F_step F hslice h7f h7flen h7l h7llen hR5 with hC3 | hB7 | hR7
  · rw [c3] at hC3
    have hne : (if n % 2 = 0 then tplBRe else tplBRo) ≠ [] := by
      split_ifs <;> simp [tplBRe_def, tplBRo_def]
    exact ⟨.tplBR, mem_shiftList_tail htail hne hC3⟩
  · exact ⟨.right, hB7⟩
  obtain ⟨R9, h9f⟩ := h9a; obtain ⟨I9, h9l⟩ := h9b
  rcases mem_F_step F hslice h9f (by simp [shiftList_def]) h9l (by simp [shiftList_def]) hR7
      with hC4 | hB9 | hR9
  · exact ⟨.tplTR, by simpa [bPieceList, c4] using hC4⟩
  · exact ⟨.topH5, hB9⟩
  obtain ⟨R11, h11f⟩ := h11a; obtain ⟨I11, h11l⟩ := h11b
  rcases mem_F_step F hslice h11f (by simp [shiftList_def]) h11l (by simp [shiftList_def]) hR9
      with hC5 | hB11 | hR11
  · rw [c5] at hC5
    exact ⟨.tplMTA,
      mem_shiftList_tail htail (by rw [tplMTA_def]; exact List.cons_ne_nil _ _) hC5⟩
  · exact ⟨.topSawHi, hB11⟩
  obtain ⟨R13, h13f⟩ := h13a; obtain ⟨I13, h13l⟩ := h13b
  rcases mem_F_step F hslice h13f (by simp [shiftList_def]) h13l (by simp [shiftList_def]) hR11
      with hC6 | hB13 | hR13
  · exact ⟨.tplTL, by simpa [bPieceList, c6] using hC6⟩
  · exact ⟨.topSawLo, hB13⟩
  · rw [← List.append_assoc, c7] at hR13; exact ⟨.tplMTB, hR13⟩

private lemma mem_triplesL_boundary {n : ℕ} (hn : 12 ≤ n)
    {t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)}
    (ht : t ∈ triplesL (properHalfBoundary n ++ [((properHalfK n : ℤ), (n : ℤ) - 4)])) :
    ∃ p : BPiece, t ∈ triplesL (bPieceList n p) :=
  mem_boundary_gen triplesL (fun A B C hB _ h ↦ mem_triplesL_append_of_slice A B C hB h)
    (fun _ _ _ h ↦ mem_triplesL_tail h) hn ht

/-- Every edge of the closed boundary chain belongs to one of the 14 boundary pieces. -/
lemma mem_chainEdges_boundary {n : ℕ} (hn : 12 ≤ n) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ chainEdges (properHalfBoundary n ++ [((properHalfK n : ℤ), (n : ℤ) - 4)])) :
    ∃ p : BPiece, e ∈ chainEdges (bPieceList n p) :=
  mem_boundary_gen chainEdges (fun A B C hB _ h ↦ mem_chainEdges_append_of_slice A B C hB h)
    (fun _ _ _ h ↦ mem_chainEdges_tail h) hn he

/-- Every consecutive triple along the boundary chain closing at `(k, n - 4)` is noncollinear. -/
lemma properHalfBoundary_triples_nonzero {n : ℕ} (hn : 12 ≤ n) :
    let xs := properHalfBoundary n ++ [((properHalfK n : ℤ), (n : ℤ) - 4)]
    ∀ i, ∀ hi : i + 2 < xs.length,
      latticeCross (xs[i]'(by omega)) (xs[i + 1]'(by omega)) xs[i + 2] ≠ 0 := by
  intro xs i hi
  obtain ⟨p, hp⟩ := mem_triplesL_boundary hn (getElem_triplesL xs i hi)
  exact (bPiece_proper_full hn p).2.1 _ hp

/-- Every edge of the closed boundary chain (including closing at `(k, n - 4)`) is primitive. -/
lemma properHalfBoundary_edges_primitive {n : ℕ} (hn : 12 ≤ n) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ chainEdges (properHalfBoundary n ++ [((properHalfK n : ℤ), (n : ℤ) - 4)])) :
    IsPrimitiveStep e.1 e.2 := by
  obtain ⟨p, hp⟩ := mem_chainEdges_boundary hn he
  exact (bPiece_edges_proper hn p).1 e hp

end Papers.arxiv_2311_03011
