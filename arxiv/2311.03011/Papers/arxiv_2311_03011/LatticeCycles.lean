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

public import Papers.arxiv_2311_03011.Defs

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# List-Based Lattice Cycles and Linear Separation Criteria

Provides list-based cycle constructions (`listToCycle`, `chainEdges`, `cycleEdges`,
`chainTriples`, `cycleTriples`, `cycleSqSum`) bridging explicit concatenated vertex lists to
`gridPolygon`, `IsGridPolygon`, `IsProperGridPolygon`, and `seqA` / `seqA0` lower bounds.

Also provides linear half-space separation criteria (`not_latticeSegmentsCross_of_linear_le`,
`not_latticeSegmentsCross_of_x_le`, `not_latticeSegmentsCross_of_y_le`,
`not_latticeSegmentsCross_of_diag_le`, `not_latticeSegmentsCross_of_antiDiag_le`) to rule out
strict interior segment crossings across coordinate, diagonal, and anti-diagonal strips.

## Main declarations

* `Papers.arxiv_2311_03011.listToCycle`: indexes a vertex list of length `N` over `Fin N`.
* `Papers.arxiv_2311_03011.cycleEdges`, `chainEdges`: list of consecutive cycle/path edges.
* `Papers.arxiv_2311_03011.cycleTriples`, `chainTriples`: list of consecutive vertex triples.
* `Papers.arxiv_2311_03011.cycleSqSum`, `chainSqSum`: integer squared edge-length sums.
* `Papers.arxiv_2311_03011.isGridPolygon_listToCycle`: list-based `IsGridPolygon` criterion.
* `Papers.arxiv_2311_03011.isProperGridPolygon_listToCycle`: list-based `IsProperGridPolygon`
  criterion.
* `Papers.arxiv_2311_03011.not_latticeSegmentsCross_of_linear_le`: general linear separator
  for ruling out `LatticeSegmentsCross`.

## Source correspondence

* Infrastructure supporting the explicit lattice polygon constructions in
  `full-grid.tex` Sections 2, 3, and 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03011

/-! ### List-to-cycle indexing, edges, triples, and squared sums -/

/-- Index a vertex list `xs` of length `N` as a cycle `Fin N → ℤ × ℤ`. -/
def listToCycle (xs : List (ℤ × ℤ)) {N : ℕ} (hlen : xs.length = N) (i : Fin N) : ℤ × ℤ :=
  xs[i.1]'(hlen ▸ i.2)

lemma listToCycle_def (xs : List (ℤ × ℤ)) {N : ℕ} (hlen : xs.length = N) (i : Fin N) :
    listToCycle xs hlen i = xs[i.1]'(hlen ▸ i.2) := by rfl

@[simp]
lemma listToCycle_mk (xs : List (ℤ × ℤ)) {N : ℕ} (hlen : xs.length = N) (k : ℕ) (hk : k < N) :
    listToCycle xs hlen ⟨k, hk⟩ = xs[k]'(hlen ▸ hk) := by rfl

lemma listToCycle_injective_iff (xs : List (ℤ × ℤ)) {N : ℕ} (hlen : xs.length = N) :
    Function.Injective (listToCycle xs hlen) ↔ xs.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hinj ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hfin := hinj (a₁ := ⟨i, hlen ▸ hi⟩) (a₂ := ⟨j, hlen ▸ hj⟩) heq
    ext
    simpa using congrArg Fin.val hfin
  · intro hinj i j heq
    have hfin := hinj (a₁ := ⟨i.1, hlen.symm ▸ i.2⟩) (a₂ := ⟨j.1, hlen.symm ▸ j.2⟩) heq
    ext
    simpa using congrArg Fin.val hfin

lemma mem_gridFinset_listToCycle_iff {n N : ℕ} (xs : List (ℤ × ℤ)) (hlen : xs.length = N) :
    (∀ i : Fin N, listToCycle xs hlen i ∈ gridFinset n) ↔ ∀ p ∈ xs, p ∈ gridFinset n := by
  constructor
  · intro h p hp
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
    exact h ⟨k, hlen ▸ hk⟩
  · intro h i
    exact h _ (List.getElem_mem _)

/-- Consecutive directed edges of an open polygonal chain. -/
def chainEdges : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ))
  | [] => []
  | [_] => []
  | a :: b :: xs => (a, b) :: chainEdges (b :: xs)

@[simp]
lemma chainEdges_nil : chainEdges [] = [] := by rfl

@[simp]
lemma chainEdges_singleton (a : ℤ × ℤ) : chainEdges [a] = [] := by rfl

@[simp]
lemma chainEdges_cons_cons (a b : ℤ × ℤ) (xs : List (ℤ × ℤ)) :
    chainEdges (a :: b :: xs) = (a, b) :: chainEdges (b :: xs) := by rfl

/-- Consecutive directed edges of a closed polygonal cycle. -/
def cycleEdges : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ))
  | [] => []
  | x :: xs => (x :: xs).zip (xs ++ [x])

lemma cycleEdges_def :
    cycleEdges = fun xs : List (ℤ × ℤ) ↦
      match xs with
      | [] => []
      | x :: t => (x :: t).zip (t ++ [x]) := by rfl

@[simp]
lemma cycleEdges_nil : cycleEdges [] = [] := by rfl

@[simp]
lemma cycleEdges_cons (x : ℤ × ℤ) (xs : List (ℤ × ℤ)) :
    cycleEdges (x :: xs) = (x :: xs).zip (xs ++ [x]) := by rfl

lemma length_cycleEdges (xs : List (ℤ × ℤ)) : (cycleEdges xs).length = xs.length := by
  cases xs with
  | nil => simp
  | cons x t => simp [cycleEdges_cons]

private lemma chainEdges_append_aux (x₀ : ℤ × ℤ) :
    ∀ (xs : List (ℤ × ℤ)) (hxs : xs ≠ []),
      xs.zip (xs.tail ++ [x₀]) = chainEdges xs ++ [(xs.getLast hxs, x₀)]
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: t, _ => by
    have hne : b :: t ≠ [] := List.cons_ne_nil b t
    have ih := chainEdges_append_aux x₀ (b :: t) hne
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, chainEdges_cons_cons,
      List.getLast_cons hne] at ih ⊢
    rw [ih]

lemma cycleEdges_eq_chainEdges_append (x : ℤ × ℤ) (xs : List (ℤ × ℤ)) :
    cycleEdges (x :: xs) =
      chainEdges (x :: xs) ++ [((x :: xs).getLast (List.cons_ne_nil x xs), x)] := by
  simpa using chainEdges_append_aux x (x :: xs) (List.cons_ne_nil x xs)

lemma chainEdges_append (A B : List (ℤ × ℤ)) (hA : A ≠ []) (hB : B ≠ []) :
    chainEdges (A ++ B) = chainEdges A ++ [(A.getLast hA, B.head hB)] ++ chainEdges B := by
  induction A with
  | nil => exact absurd rfl hA
  | cons a A' ih =>
    cases A' with
    | nil =>
      cases B with
      | nil => exact absurd rfl hB
      | cons b B' => simp
    | cons a' A'' =>
      have hne : a' :: A'' ≠ [] := List.cons_ne_nil a' A''
      have ih' := ih hne
      simp only [List.cons_append, chainEdges_cons_cons, List.getLast_cons hne,
        List.append_assoc] at ih' ⊢
      rw [ih']

private lemma finRotate_val_eq {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (finRotate N i).1 = (i.1 + 1) % N := by
  rcases eq_or_ne N 1 with rfl | hne1
  · have hi0 : i = 0 := Subsingleton.elim _ _
    subst hi0
    simp
  · rw [finRotate_apply, Fin.val_add]
    have h1lt : 1 < N := by omega
    simp [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt h1lt]

private lemma list_getElem_eq_of_idx {α : Type*} {xs : List α} {i j : ℕ}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst h
  rfl

lemma getElem_cycleEdges {xs : List (ℤ × ℤ)} {N : ℕ} (hlen : xs.length = N) (hN : 0 < N)
    (i : Fin N) :
    (cycleEdges xs)[i.1]'(by rw [length_cycleEdges, hlen]; exact i.2) =
      (listToCycle xs hlen i, listToCycle xs hlen (finRotate N i)) := by
  cases xs with
  | nil => simp at hlen; omega
  | cons x t =>
    simp only [cycleEdges_cons, List.getElem_zip]
    refine Prod.ext rfl ?_
    have hrot : (finRotate N i).1 = (i.1 + 1) % N := finRotate_val_eq hN i
    simp only [listToCycle_def]
    by_cases hlast : i.1 + 1 < N
    · have hi_lt : i.1 < t.length := by simp only [List.length_cons] at hlen; omega
      have hmod : (i.1 + 1) % N = i.1 + 1 := Nat.mod_eq_of_lt hlast
      rw [List.getElem_append_left hi_lt]
      refine (List.getElem_cons_succ x t i.1
        (by simp only [List.length_cons]; omega)).symm.trans ?_
      exact list_getElem_eq_of_idx _ _ (by rw [hrot, hmod])
    · have hi_eq : i.1 = t.length := by simp only [List.length_cons] at hlen; have := i.2; omega
      have hmod : (i.1 + 1) % N = 0 := by
        have h1 : i.1 + 1 = N := by simp only [List.length_cons] at hlen; omega
        rw [h1, Nat.mod_self]
      rw [List.getElem_append_right (by omega)]
      simp only [hi_eq, Nat.sub_self, List.getElem_cons_zero]
      refine (List.getElem_cons_zero x t (by simp)).symm.trans ?_
      exact list_getElem_eq_of_idx _ _ (by rw [hrot, hmod])

lemma mem_cycleEdges_iff {xs : List (ℤ × ℤ)} {N : ℕ} (hlen : xs.length = N) (hN : 0 < N)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ cycleEdges xs ↔
      ∃ i : Fin N, e = (listToCycle xs hlen i, listToCycle xs hlen (finRotate N i)) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hkN : k < N := by rwa [length_cycleEdges, hlen] at hk
    exact ⟨⟨k, hkN⟩, getElem_cycleEdges hlen hN ⟨k, hkN⟩⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, by rw [length_cycleEdges, hlen]; exact i.2, getElem_cycleEdges hlen hN i⟩

/-- Consecutive vertex triples along an open polygonal chain. -/
def chainTriples : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))
  | a :: b :: c :: xs => (a, b, c) :: chainTriples (b :: c :: xs)
  | _ => []

@[simp]
lemma chainTriples_cons_cons_cons (a b c : ℤ × ℤ) (xs : List (ℤ × ℤ)) :
    chainTriples (a :: b :: c :: xs) = (a, b, c) :: chainTriples (b :: c :: xs) := by rfl

/-- Consecutive vertex triples along a closed polygonal cycle of length `≥ 2`. -/
def cycleTriples : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))
  | [] => []
  | [_] => []
  | x :: y :: xs => (x :: y :: xs).zip ((y :: xs ++ [x]).zip (xs ++ [x, y]))

lemma length_cycleTriples {xs : List (ℤ × ℤ)} (h : 2 ≤ xs.length) :
    (cycleTriples xs).length = xs.length := by
  rcases xs with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at h
  · simp at h
  · simp [cycleTriples]

lemma getElem_cycleTriples {xs : List (ℤ × ℤ)} {N : ℕ} (hlen : xs.length = N) (hN : 2 ≤ N)
    (i : Fin N) :
    (cycleTriples xs)[i.1]'(by rw [length_cycleTriples (hlen ▸ hN), hlen]; exact i.2) =
      (listToCycle xs hlen i, listToCycle xs hlen (finRotate N i),
        listToCycle xs hlen (finRotate N (finRotate N i))) := by
  rcases xs with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at hlen; omega
  · simp at hlen; omega
  · have hNpos : 0 < N := by omega
    have hlen' : t.length + 2 = N := by simp only [List.length_cons] at hlen; omega
    have hrot1 : (finRotate N i).1 = (i.1 + 1) % N := finRotate_val_eq hNpos i
    have hrot2 : (finRotate N (finRotate N i)).1 = (i.1 + 2) % N := by
      rw [finRotate_val_eq hNpos, hrot1, Nat.mod_add_mod]
    simp only [cycleTriples, List.getElem_zip]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [listToCycle_def]
      by_cases h1 : i.1 + 1 < N
      · have hilt : i.1 < (y :: t).length := by simp only [List.length_cons]; omega
        have hmod : (i.1 + 1) % N = i.1 + 1 := Nat.mod_eq_of_lt h1
        rw [List.getElem_append_left hilt]
        refine (List.getElem_cons_succ x (y :: t) i.1
          (by simp only [List.length_cons]; omega)).symm.trans ?_
        exact list_getElem_eq_of_idx _ _ (by rw [hrot1, hmod])
      · have hieq : i.1 = t.length + 1 := by have := i.2; omega
        have hmod : (i.1 + 1) % N = 0 := by rw [show i.1 + 1 = N by omega, Nat.mod_self]
        rw [List.getElem_append_right (by simp only [List.length_cons]; omega)]
        simp only [hieq, List.length_cons, Nat.sub_self, List.getElem_cons_zero]
        refine (List.getElem_cons_zero x (y :: t) (by simp)).symm.trans ?_
        exact list_getElem_eq_of_idx _ _ (by rw [hrot1, hmod])
    · simp only [listToCycle_def]
      by_cases h2 : i.1 + 2 < N
      · have hilt : i.1 < t.length := by omega
        have hmod : (i.1 + 2) % N = i.1 + 2 := Nat.mod_eq_of_lt h2
        rw [List.getElem_append_left hilt]
        have hstep : t[i.1]'hilt =
            (x :: y :: t)[i.1 + 2]'(by simp only [List.length_cons]; omega) := by
          simp only [List.getElem_cons_succ]
        exact hstep.trans (list_getElem_eq_of_idx _ _ (by rw [hrot2, hmod]))
      · rcases eq_or_ne (i.1 + 2) N with hEq | hNe
        · have hieq : i.1 = t.length := by omega
          have hmod : (i.1 + 2) % N = 0 := by rw [hEq, Nat.mod_self]
          rw [List.getElem_append_right (by omega)]
          simp only [hieq, Nat.sub_self, List.getElem_cons_zero]
          refine (List.getElem_cons_zero x (y :: t) (by simp)).symm.trans ?_
          exact list_getElem_eq_of_idx _ _ (by rw [hrot2, hmod])
        · have hi1 : i.1 + 1 = N := by have := i.2; omega
          have hieq : i.1 = t.length + 1 := by omega
          have hmod : (i.1 + 2) % N = 1 := by
            rw [show i.1 + 2 = N + 1 by omega, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          rw [List.getElem_append_right (by omega)]
          simp only [hieq, show t.length + 1 - t.length = 1 by omega,
            List.getElem_cons_succ, List.getElem_cons_zero]
          refine (show y = (x :: y :: t)[1]'(by simp) from rfl).trans ?_
          exact list_getElem_eq_of_idx _ _ (by rw [hrot2, hmod])

lemma mem_cycleTriples_iff {xs : List (ℤ × ℤ)} {N : ℕ} (hlen : xs.length = N) (hN : 2 ≤ N)
    {t : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)} :
    t ∈ cycleTriples xs ↔
      ∃ i : Fin N,
        t = (listToCycle xs hlen i, listToCycle xs hlen (finRotate N i),
          listToCycle xs hlen (finRotate N (finRotate N i))) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hkN : k < N := by rwa [length_cycleTriples (hlen ▸ hN), hlen] at hk
    exact ⟨⟨k, hkN⟩, getElem_cycleTriples hlen hN ⟨k, hkN⟩⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, by rw [length_cycleTriples (hlen ▸ hN), hlen]; exact i.2,
      getElem_cycleTriples hlen hN i⟩

/-- Squared Euclidean length of an integer edge pair `(p, q)`. -/
def edgeSqLen (e : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ :=
  (e.2.1 - e.1.1).natAbs ^ 2 + (e.2.2 - e.1.2).natAbs ^ 2

@[simp]
lemma edgeSqLen_def (p q : ℤ × ℤ) :
    edgeSqLen (p, q) = (q.1 - p.1).natAbs ^ 2 + (q.2 - p.2).natAbs ^ 2 := by rfl

/-- Integer squared edge-length sum along an open chain `xs`. -/
def chainSqSum (xs : List (ℤ × ℤ)) : ℕ :=
  ((chainEdges xs).map edgeSqLen).sum

lemma chainSqSum_def (xs : List (ℤ × ℤ)) :
    chainSqSum xs = ((chainEdges xs).map edgeSqLen).sum := by rfl

@[simp]
lemma chainSqSum_nil : chainSqSum [] = 0 := by rfl

@[simp]
lemma chainSqSum_singleton (a : ℤ × ℤ) : chainSqSum [a] = 0 := by rfl

@[simp]
lemma chainSqSum_cons_cons (a b : ℤ × ℤ) (xs : List (ℤ × ℤ)) :
    chainSqSum (a :: b :: xs) = edgeSqLen (a, b) + chainSqSum (b :: xs) := by
  simp [chainSqSum]

lemma chainSqSum_append (A B : List (ℤ × ℤ)) (hA : A ≠ []) (hB : B ≠ []) :
    chainSqSum (A ++ B) = chainSqSum A + edgeSqLen (A.getLast hA, B.head hB) + chainSqSum B := by
  simp [chainSqSum, chainEdges_append A B hA hB, add_assoc]

/-- Integer squared edge-length sum along a closed list cycle `xs`. -/
def cycleSqSum (xs : List (ℤ × ℤ)) : ℕ :=
  ((cycleEdges xs).map edgeSqLen).sum

lemma cycleSqSum_def (xs : List (ℤ × ℤ)) :
    cycleSqSum xs = ((cycleEdges xs).map edgeSqLen).sum := by rfl

lemma cycleSqSum_cons (x : ℤ × ℤ) (xs : List (ℤ × ℤ)) :
    cycleSqSum (x :: xs) =
      chainSqSum (x :: xs) + edgeSqLen ((x :: xs).getLast (List.cons_ne_nil x xs), x) := by
  rw [cycleSqSum_def, cycleEdges_eq_chainEdges_append]
  simp [chainSqSum]

lemma gridSqSum_listToCycle (xs : List (ℤ × ℤ)) {N : ℕ} (hlen : xs.length = N) :
    gridSqSum (listToCycle xs hlen) = cycleSqSum xs := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hnil : xs = [] := List.length_eq_zero_iff.mp hlen
    subst hnil
    rw [gridSqSum_def, cycleSqSum_def]
    simp
  · have heq :
        ((cycleEdges xs).map edgeSqLen) =
          List.ofFn (fun i : Fin N ↦ edgeSqLen (listToCycle xs hlen i,
            listToCycle xs hlen (finRotate N i))) := by
      apply List.ext_getElem
      · simp [length_cycleEdges, hlen]
      · intro k hk1 hk2
        have hkN : k < N := by simpa using hk2
        simp only [List.getElem_map, List.getElem_ofFn]
        rw [getElem_cycleEdges hlen hN ⟨k, hkN⟩]
    rw [cycleSqSum_def, heq, List.sum_ofFn, gridSqSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [edgeSqLen]

/-- List-based `IsGridPolygon` criterion. -/
theorem isGridPolygon_listToCycle {n : ℕ} (hn : 3 ≤ n * n) (xs : List (ℤ × ℤ))
    (hlen : xs.length = n * n) (hnodup : xs.Nodup)
    (hmem : ∀ p ∈ xs, p ∈ gridFinset n)
    (hprim : ∀ e ∈ cycleEdges xs, IsPrimitiveStep e.1 e.2)
    (hnocross : ∀ e₁ ∈ cycleEdges xs, ∀ e₂ ∈ cycleEdges xs,
      e₁.1 ≠ e₂.1 → ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2) :
    IsGridPolygon n (gridPolygon (listToCycle xs hlen)) := by
  have hN : 0 < n * n := by omega
  have hinj : Function.Injective (listToCycle xs hlen) :=
    (listToCycle_injective_iff xs hlen).mpr hnodup
  refine isGridPolygon_of_primitive hn (listToCycle xs hlen) hinj
    ((mem_gridFinset_listToCycle_iff xs hlen).mpr hmem) ?_ ?_
  · intro i
    exact hprim _ ((mem_cycleEdges_iff hlen hN).mpr ⟨i, rfl⟩)
  · intro i j hij
    have hi := (mem_cycleEdges_iff hlen hN).mpr ⟨i, rfl⟩
    have hj := (mem_cycleEdges_iff hlen hN).mpr ⟨j, rfl⟩
    exact hnocross _ hi _ hj (fun heq ↦ hij (hinj heq))

/-- List-based lower bound on `seqA n`. -/
theorem cycleSqSum_le_seqA {n : ℕ} (hn : 3 ≤ n * n) (xs : List (ℤ × ℤ))
    (hlen : xs.length = n * n) (hnodup : xs.Nodup)
    (hmem : ∀ p ∈ xs, p ∈ gridFinset n)
    (hprim : ∀ e ∈ cycleEdges xs, IsPrimitiveStep e.1 e.2)
    (hnocross : ∀ e₁ ∈ cycleEdges xs, ∀ e₂ ∈ cycleEdges xs,
      e₁.1 ≠ e₂.1 → ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2) :
    cycleSqSum xs ≤ seqA n := by
  rw [← gridSqSum_listToCycle xs hlen]
  exact le_seqA_of_gridCycle _ (isGridPolygon_listToCycle hn xs hlen hnodup hmem hprim hnocross)

/-- List-based `IsProperGridPolygon` criterion (no straight angles). -/
theorem isProperGridPolygon_listToCycle {n : ℕ} (hn : 3 ≤ n * n) (xs : List (ℤ × ℤ))
    (hlen : xs.length = n * n) (hnodup : xs.Nodup)
    (hmem : ∀ p ∈ xs, p ∈ gridFinset n)
    (hprim : ∀ e ∈ cycleEdges xs, IsPrimitiveStep e.1 e.2)
    (hnocross : ∀ e₁ ∈ cycleEdges xs, ∀ e₂ ∈ cycleEdges xs,
      e₁.1 ≠ e₂.1 → ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2)
    (hproper : ∀ t ∈ cycleTriples xs, latticeCross t.1 t.2.1 t.2.2 ≠ 0) :
    IsProperGridPolygon n (gridPolygon (listToCycle xs hlen)) := by
  have hN : 2 ≤ n * n := by omega
  have hNpos : 0 < n * n := by omega
  have hinj : Function.Injective (listToCycle xs hlen) :=
    (listToCycle_injective_iff xs hlen).mpr hnodup
  refine isProperGridPolygon_of_primitive hn (listToCycle xs hlen) hinj
    ((mem_gridFinset_listToCycle_iff xs hlen).mpr hmem) ?_ ?_ ?_
  · intro i
    exact hprim _ ((mem_cycleEdges_iff hlen hNpos).mpr ⟨i, rfl⟩)
  · intro i j hij
    have hi := (mem_cycleEdges_iff hlen hNpos).mpr ⟨i, rfl⟩
    have hj := (mem_cycleEdges_iff hlen hNpos).mpr ⟨j, rfl⟩
    exact hnocross _ hi _ hj (fun heq ↦ hij (hinj heq))
  · intro i
    exact hproper _ ((mem_cycleTriples_iff hlen hN).mpr ⟨i, rfl⟩)

/-- List-based lower bound on `seqA0 n`. -/
theorem cycleSqSum_le_seqA0 {n : ℕ} (hn : 3 ≤ n * n) (xs : List (ℤ × ℤ))
    (hlen : xs.length = n * n) (hnodup : xs.Nodup)
    (hmem : ∀ p ∈ xs, p ∈ gridFinset n)
    (hprim : ∀ e ∈ cycleEdges xs, IsPrimitiveStep e.1 e.2)
    (hnocross : ∀ e₁ ∈ cycleEdges xs, ∀ e₂ ∈ cycleEdges xs,
      e₁.1 ≠ e₂.1 → ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2)
    (hproper : ∀ t ∈ cycleTriples xs, latticeCross t.1 t.2.1 t.2.2 ≠ 0) :
    cycleSqSum xs ≤ seqA0 n := by
  rw [← gridSqSum_listToCycle xs hlen]
  exact le_seqA0_of_gridCycle _
    (isProperGridPolygon_listToCycle hn xs hlen hnodup hmem hprim hnocross hproper)

/-! ### Linear separation criteria ruling out strict interior crossings -/

private lemma latticeCross_mul_neg_cases {x y : ℤ} (h : x * y < 0) :
    (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · left
    refine ⟨hx, ?_⟩
    by_contra hy
    push Not at hy
    have : 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos hx.le hy
    omega
  · simp at h
  · right
    refine ⟨hx, ?_⟩
    by_contra hy
    push Not at hy
    have : 0 ≤ x * y := mul_nonneg hx.le hy
    omega

/-- Any nonzero linear functional separating two integer segments rules out strict interior
crossings between them. -/
theorem not_latticeSegmentsCross_of_linear_le (α β : ℤ) (hαβ : α ≠ 0 ∨ β ≠ 0)
    {a b c d : ℤ × ℤ}
    (hsep : max (α * a.1 + β * a.2) (α * b.1 + β * b.2) ≤
      min (α * c.1 + β * c.2) (α * d.1 + β * d.2)) :
    ¬ LatticeSegmentsCross a b c d := by
  rw [latticeSegmentsCross_def]
  rintro ⟨hr, hs⟩
  set r₁ := latticeCross c d a
  set r₂ := latticeCross c d b
  set s₁ := latticeCross a b c
  set s₂ := latticeCross a b d
  have hr_ne : r₁ ≠ r₂ := by
    intro h
    have : r₁ ^ 2 < 0 := by simpa [sq, h] using hr
    nlinarith [sq_nonneg r₁]
  have hs_ne : s₁ ≠ s₂ := by
    intro h
    have : s₁ ^ 2 < 0 := by simpa [sq, h] using hs
    nlinarith [sq_nonneg s₁]
  have hden_eq : (r₂ : ℝ) - (r₁ : ℝ) = -((s₂ : ℝ) - (s₁ : ℝ)) := by
    dsimp [r₁, r₂, s₁, s₂]
    rw [latticeCross_def, latticeCross_def, latticeCross_def, latticeCross_def]
    push_cast
    ring
  have hD1 : (r₂ : ℝ) - (r₁ : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hr_ne.symm
  have hD2 : (s₂ : ℝ) - (s₁ : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hs_ne.symm
  have hx_eq : -((r₁ : ℝ) * (b.1 : ℝ) - (r₂ : ℝ) * a.1) / ((r₂ : ℝ) - (r₁ : ℝ)) =
      ((s₂ : ℝ) * (c.1 : ℝ) - (s₁ : ℝ) * d.1) / ((s₂ : ℝ) - (s₁ : ℝ)) := by
    rw [div_eq_div_iff hD1 hD2, hden_eq]
    dsimp [r₁, r₂, s₁, s₂]
    rw [latticeCross_def, latticeCross_def, latticeCross_def, latticeCross_def]
    push_cast
    ring
  have hy_eq : -((r₁ : ℝ) * (b.2 : ℝ) - (r₂ : ℝ) * a.2) / ((r₂ : ℝ) - (r₁ : ℝ)) =
      ((s₂ : ℝ) * (c.2 : ℝ) - (s₁ : ℝ) * d.2) / ((s₂ : ℝ) - (s₁ : ℝ)) := by
    rw [div_eq_div_iff hD1 hD2, hden_eq]
    dsimp [r₁, r₂, s₁, s₂]
    rw [latticeCross_def, latticeCross_def, latticeCross_def, latticeCross_def]
    push_cast
    ring
  let t : ℝ := -(r₁ : ℝ) / ((r₂ : ℝ) - (r₁ : ℝ))
  let s : ℝ := -(s₁ : ℝ) / ((s₂ : ℝ) - (s₁ : ℝ))
  have ht01 : 0 < t ∧ t < 1 := by
    rcases latticeCross_mul_neg_cases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hden : (0 : ℝ) < (r₂ : ℝ) - r₁ := by exact_mod_cast show 0 < r₂ - r₁ by omega
      have hnum : (0 : ℝ) < -(r₁ : ℝ) := by exact_mod_cast show 0 < -r₁ by omega
      have hlt : -(r₁ : ℝ) < (r₂ : ℝ) - r₁ := by exact_mod_cast show -r₁ < r₂ - r₁ by omega
      exact ⟨div_pos hnum hden, (div_lt_one hden).mpr hlt⟩
    · have hden : (0 : ℝ) < (r₁ : ℝ) - r₂ := by exact_mod_cast show 0 < r₁ - r₂ by omega
      have hnum : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast h1
      have hlt : (r₁ : ℝ) < (r₁ : ℝ) - r₂ := by exact_mod_cast show r₁ < r₁ - r₂ by omega
      have ht_eq : t = (r₁ : ℝ) / ((r₁ : ℝ) - r₂) := by
        dsimp [t]; rw [← neg_div_neg_eq]; ring_nf
      rw [ht_eq]
      exact ⟨div_pos hnum hden, (div_lt_one hden).mpr hlt⟩
  have hs01 : 0 < s ∧ s < 1 := by
    rcases latticeCross_mul_neg_cases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hden : (0 : ℝ) < (s₂ : ℝ) - s₁ := by exact_mod_cast show 0 < s₂ - s₁ by omega
      have hnum : (0 : ℝ) < -(s₁ : ℝ) := by exact_mod_cast show 0 < -s₁ by omega
      have hlt : -(s₁ : ℝ) < (s₂ : ℝ) - s₁ := by exact_mod_cast show -s₁ < s₂ - s₁ by omega
      exact ⟨div_pos hnum hden, (div_lt_one hden).mpr hlt⟩
    · have hden : (0 : ℝ) < (s₁ : ℝ) - s₂ := by exact_mod_cast show 0 < s₁ - s₂ by omega
      have hnum : (0 : ℝ) < (s₁ : ℝ) := by exact_mod_cast h1
      have hlt : (s₁ : ℝ) < (s₁ : ℝ) - s₂ := by exact_mod_cast show s₁ < s₁ - s₂ by omega
      have hs_eq : s = (s₁ : ℝ) / ((s₁ : ℝ) - s₂) := by
        dsimp [s]; rw [← neg_div_neg_eq]; ring_nf
      rw [hs_eq]
      exact ⟨div_pos hnum hden, (div_lt_one hden).mpr hlt⟩
  have hD1 : (r₂ : ℝ) - (r₁ : ℝ) ≠ 0 := by exact_mod_cast show r₂ - r₁ ≠ 0 by omega
  have hD2 : (s₂ : ℝ) - (s₁ : ℝ) ≠ 0 := by exact_mod_cast show s₂ - s₁ ≠ 0 by omega
  have hpt_x : (1 - t) * a.1 + t * b.1 = (1 - s) * c.1 + s * d.1 := by
    have hL : (1 - t) * a.1 + t * b.1 =
        -((r₁ : ℝ) * (b.1 : ℝ) - (r₂ : ℝ) * a.1) / ((r₂ : ℝ) - (r₁ : ℝ)) := by
      dsimp [t]; field_simp [hD1]; ring
    have hR : (1 - s) * c.1 + s * d.1 =
        ((s₂ : ℝ) * (c.1 : ℝ) - (s₁ : ℝ) * d.1) / ((s₂ : ℝ) - (s₁ : ℝ)) := by
      dsimp [s]; field_simp [hD2]; ring
    rw [hL, hR, hx_eq]
  have hpt_y : (1 - t) * a.2 + t * b.2 = (1 - s) * c.2 + s * d.2 := by
    have hL : (1 - t) * a.2 + t * b.2 =
        -((r₁ : ℝ) * (b.2 : ℝ) - (r₂ : ℝ) * a.2) / ((r₂ : ℝ) - (r₁ : ℝ)) := by
      dsimp [t]; field_simp [hD1]; ring
    have hR : (1 - s) * c.2 + s * d.2 =
        ((s₂ : ℝ) * (c.2 : ℝ) - (s₁ : ℝ) * d.2) / ((s₂ : ℝ) - (s₁ : ℝ)) := by
      dsimp [s]; field_simp [hD2]; ring
    rw [hL, hR, hy_eq]
  let M : ℤ := min (α * c.1 + β * c.2) (α * d.1 + β * d.2)
  let la : ℤ := α * a.1 + β * a.2
  let lb : ℤ := α * b.1 + β * b.2
  let lc : ℤ := α * c.1 + β * c.2
  let ld : ℤ := α * d.1 + β * d.2
  have hL_eq : (1 - t) * (la : ℝ) + t * (lb : ℝ) = (1 - s) * (lc : ℝ) + s * (ld : ℝ) := by
    dsimp [la, lb, lc, ld]
    push_cast
    calc
      (1 - t) * ((α : ℝ) * a.1 + (β : ℝ) * a.2) + t * ((α : ℝ) * b.1 + (β : ℝ) * b.2) =
          (α : ℝ) * ((1 - t) * a.1 + t * b.1) + (β : ℝ) * ((1 - t) * a.2 + t * b.2) := by ring
      _ = (α : ℝ) * ((1 - s) * c.1 + s * d.1) + (β : ℝ) * ((1 - s) * c.2 + s * d.2) := by
          rw [hpt_x, hpt_y]
      _ = (1 - s) * ((α : ℝ) * c.1 + (β : ℝ) * c.2) +
          s * ((α : ℝ) * d.1 + (β : ℝ) * d.2) := by ring
  have haM : (la : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_left _ _).trans hsep
  have hbM : (lb : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_right _ _).trans hsep
  have hcM : (M : ℝ) ≤ (lc : ℝ) := by exact_mod_cast min_le_left _ _
  have hdM : (M : ℝ) ≤ (ld : ℝ) := by exact_mod_cast min_le_right _ _
  have h1t : 0 < 1 - t := sub_pos.mpr ht01.2
  have h1s : 0 < 1 - s := sub_pos.mpr hs01.2
  have ha_nn : 0 ≤ (1 - t) * ((M : ℝ) - la) := mul_nonneg h1t.le (sub_nonneg.mpr haM)
  have hb_nn : 0 ≤ t * ((M : ℝ) - lb) := mul_nonneg ht01.1.le (sub_nonneg.mpr hbM)
  have hc_nn : 0 ≤ (1 - s) * ((lc : ℝ) - M) := mul_nonneg h1s.le (sub_nonneg.mpr hcM)
  have hd_nn : 0 ≤ s * ((ld : ℝ) - M) := mul_nonneg hs01.1.le (sub_nonneg.mpr hdM)
  have hsum0 : (1 - t) * ((M : ℝ) - la) + t * ((M : ℝ) - lb) +
      (1 - s) * ((lc : ℝ) - M) + s * ((ld : ℝ) - M) = 0 := by
    linarith [hL_eq]
  have ha_eq : (la : ℝ) = M := by
    have h0 : (1 - t) * ((M : ℝ) - la) = 0 := by linarith
    linarith [(mul_eq_zero.mp h0).resolve_left h1t.ne']
  have hc_eq : (lc : ℝ) = M := by
    have h0 : (1 - s) * ((lc : ℝ) - M) = 0 := by linarith
    linarith [(mul_eq_zero.mp h0).resolve_left h1s.ne']
  have hd_eq : (ld : ℝ) = M := by
    have h0 : s * ((ld : ℝ) - M) = 0 := by linarith
    linarith [(mul_eq_zero.mp h0).resolve_left hs01.1.ne']
  have hZeq : α * a.1 + β * a.2 = α * c.1 + β * c.2 ∧
      α * d.1 + β * d.2 = α * c.1 + β * c.2 := by
    have h1 : la = lc := Int.cast_injective (α := ℝ) (ha_eq.trans hc_eq.symm)
    have h2 : ld = lc := Int.cast_injective (α := ℝ) (hd_eq.trans hc_eq.symm)
    exact ⟨h1, h2⟩
  have hr1_zero : r₁ = 0 := by
    have hαr : α * r₁ = 0 := by
      dsimp [r₁]; rw [latticeCross_def]
      linear_combination -(d.2 - c.2) * hZeq.1 + (a.2 - c.2) * hZeq.2
    have hβr : β * r₁ = 0 := by
      dsimp [r₁]; rw [latticeCross_def]
      linear_combination (d.1 - c.1) * hZeq.1 - (a.1 - c.1) * hZeq.2
    rcases hαβ with hα | hβ
    · exact (mul_eq_zero.mp hαr).resolve_left hα
    · exact (mul_eq_zero.mp hβr).resolve_left hβ
  simp [hr1_zero] at hr

lemma not_latticeSegmentsCross_of_x_le {a b c d : ℤ × ℤ} (h : max a.1 b.1 ≤ min c.1 d.1) :
    ¬ LatticeSegmentsCross a b c d :=
  not_latticeSegmentsCross_of_linear_le 1 0 (Or.inl one_ne_zero) (by simpa using h)

lemma not_latticeSegmentsCross_of_x_ge {a b c d : ℤ × ℤ} (h : max c.1 d.1 ≤ min a.1 b.1) :
    ¬ LatticeSegmentsCross a b c d :=
  not_latticeSegmentsCross_of_linear_le (-1) 0 (Or.inl (by decide)) (by
    simp only [neg_mul, one_mul, zero_mul, add_zero]
    omega)

lemma not_latticeSegmentsCross_of_y_le {a b c d : ℤ × ℤ} (h : max a.2 b.2 ≤ min c.2 d.2) :
    ¬ LatticeSegmentsCross a b c d :=
  not_latticeSegmentsCross_of_linear_le 0 1 (Or.inr one_ne_zero) (by simpa using h)

lemma not_latticeSegmentsCross_of_y_ge {a b c d : ℤ × ℤ} (h : max c.2 d.2 ≤ min a.2 b.2) :
    ¬ LatticeSegmentsCross a b c d :=
  not_latticeSegmentsCross_of_linear_le 0 (-1) (Or.inr (by decide)) (by
    simp only [zero_mul, zero_add, neg_mul, one_mul]
    omega)

lemma not_latticeSegmentsCross_of_diag_le {a b c d : ℤ × ℤ}
    (h : max (a.1 + a.2) (b.1 + b.2) ≤ min (c.1 + c.2) (d.1 + d.2)) :
    ¬ LatticeSegmentsCross a b c d :=
  not_latticeSegmentsCross_of_linear_le 1 1 (Or.inl one_ne_zero) (by simpa using h)

lemma not_latticeSegmentsCross_of_diag_ge {a b c d : ℤ × ℤ}
    (h : max (c.1 + c.2) (d.1 + d.2) ≤ min (a.1 + a.2) (b.1 + b.2)) :
    ¬ LatticeSegmentsCross a b c d :=
  not_latticeSegmentsCross_of_linear_le (-1) (-1) (Or.inl (by decide)) (by
    simp only [neg_mul, one_mul]
    omega)

lemma not_latticeSegmentsCross_of_antiDiag_le {a b c d : ℤ × ℤ}
    (h : max (a.1 - a.2) (b.1 - b.2) ≤ min (c.1 - c.2) (d.1 - d.2)) :
    ¬ LatticeSegmentsCross a b c d :=
  not_latticeSegmentsCross_of_linear_le 1 (-1) (Or.inl one_ne_zero) (by
    simpa [sub_eq_add_neg] using h)

/-- Symmetry of strict interior lattice segment crossing. -/
lemma not_latticeSegmentsCross_symm {a b c d : ℤ × ℤ} :
    LatticeSegmentsCross a b c d → LatticeSegmentsCross c d a b := by
  rw [latticeSegmentsCross_def, latticeSegmentsCross_def]
  exact fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩

/-- Two lattice segments sharing an endpoint do not cross strictly in their open interiors. -/
lemma not_latticeSegmentsCross_of_shared {a b c d : ℤ × ℤ}
    (h : a = c ∨ a = d ∨ b = c ∨ b = d) : ¬ LatticeSegmentsCross a b c d := by
  rw [latticeSegmentsCross_def]
  rintro ⟨_, hs⟩
  have hz : ∀ p q : ℤ × ℤ, latticeCross p q p = 0 ∧ latticeCross p q q = 0 := fun p q ↦ by
    simp [latticeCross_def]
    ring
  rcases h with rfl | rfl | rfl | rfl <;> simp [hz] at hs

/-- A lattice step with `(dx + dy) = ±1` is primitive. -/
lemma isPrimitiveStep_of_sum_eq {u w : ℤ × ℤ}
    (h : (w.1 - u.1) + (w.2 - u.2) = 1 ∨ (w.1 - u.1) + (w.2 - u.2) = -1) :
    IsPrimitiveStep u w := by
  rw [isPrimitiveStep_def, ← Int.isCoprime_iff_gcd_eq_one]
  rcases h with h | h
  · exact ⟨1, 1, by linarith⟩
  · exact ⟨-1, -1, by linarith⟩

/-- Every endpoint of an edge in `chainEdges xs` belongs to `xs`. -/
lemma chainEdges_mem {xs : List (ℤ × ℤ)} {ed : (ℤ × ℤ) × (ℤ × ℤ)}
    (hed : ed ∈ chainEdges xs) : ed.1 ∈ xs ∧ ed.2 ∈ xs := by
  match xs with
  | [] => simp at hed
  | [_] => simp at hed
  | a :: b :: t =>
    rw [chainEdges_cons_cons, List.mem_cons] at hed
    rcases hed with rfl | hed
    · exact ⟨by simp, by simp⟩
    · have ih := chainEdges_mem hed
      exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

/-- Concatenating `A` with `B.tail` when `A.getLast = B.head` appends their edge lists. -/
lemma chainEdges_append_tail {A B : List (ℤ × ℤ)} (hA : A ≠ []) (hB : B ≠ [])
    (heq : A.getLast hA = B.head hB) :
    chainEdges (A ++ B.tail) = chainEdges A ++ chainEdges B := by
  rcases B with _ | ⟨v, _ | ⟨w, t⟩⟩
  · exact absurd rfl hB
  · simp
  · simp only [List.head_cons] at heq
    rw [List.tail_cons, chainEdges_append A (w :: t) hA (List.cons_ne_nil w t),
      heq, List.head_cons, chainEdges_cons_cons, List.append_assoc]
    rfl

/-- Concatenating `A` with `B.tail` when `A.getLast = B.head` sums their squared edge lengths. -/
lemma chainSqSum_append_tail {A B : List (ℤ × ℤ)} (hA : A ≠ []) (hB : B ≠ [])
    (heq : A.getLast hA = B.head hB) :
    chainSqSum (A ++ B.tail) = chainSqSum A + chainSqSum B := by
  rw [chainSqSum_def, chainSqSum_def, chainSqSum_def, chainEdges_append_tail hA hB heq,
    List.map_append, List.sum_append]

private lemma chainEdges_linear_mono_le (α β : ℤ) (x : ℤ × ℤ) (xs : List (ℤ × ℤ))
    (hmono : ∀ e ∈ chainEdges (x :: xs), α * e.1.1 + β * e.1.2 ≤ α * e.2.1 + β * e.2.2) :
    ∀ e ∈ chainEdges (x :: xs),
      α * x.1 + β * x.2 ≤ α * e.1.1 + β * e.1.2 ∧
        α * e.1.1 + β * e.1.2 ≤ α * e.2.1 + β * e.2.2 := by
  induction xs generalizing x with
  | nil => simp
  | cons y t ih =>
    intro e he
    rw [chainEdges_cons_cons, List.mem_cons] at he
    have hxy := hmono (x, y) (by simp)
    rcases he with rfl | he
    · exact ⟨le_rfl, hxy⟩
    · have iht := ih y (fun e' he' ↦ hmono e' (by simp [he'])) e he
      exact ⟨hxy.trans iht.1, iht.2⟩

/-- A polygonal chain monotone along a nonzero linear functional has no self-crossing edges. -/
lemma chainEdges_noncrossing_of_linear_mono (α β : ℤ) (hαβ : α ≠ 0 ∨ β ≠ 0)
    (xs : List (ℤ × ℤ))
    (hmono : ∀ e ∈ chainEdges xs, α * e.1.1 + β * e.1.2 ≤ α * e.2.1 + β * e.2.2) :
    ∀ e₁ ∈ chainEdges xs, ∀ e₂ ∈ chainEdges xs, ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y t' =>
      intro e₁ he₁ e₂ he₂
      have ih' := ih (fun e he ↦ hmono e (by simp [he]))
      rw [chainEdges_cons_cons, List.mem_cons] at he₁ he₂
      have hxy : α * x.1 + β * x.2 ≤ α * y.1 + β * y.2 := hmono (x, y) (by simp)
      have hsub := chainEdges_linear_mono_le α β y t' (fun e he ↦ hmono e (by simp [he]))
      rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
      · exact not_latticeSegmentsCross_of_shared (Or.inl rfl)
      · have hy := hsub e₂ he₂
        exact not_latticeSegmentsCross_of_linear_le α β hαβ
          (max_le (le_min (hxy.trans hy.1) (hxy.trans (hy.1.trans hy.2)))
            (le_min hy.1 (hy.1.trans hy.2)))
      · have hy := hsub e₁ he₁
        exact fun hc ↦ not_latticeSegmentsCross_of_linear_le α β hαβ
          (max_le (le_min (hxy.trans hy.1) (hxy.trans (hy.1.trans hy.2)))
            (le_min hy.1 (hy.1.trans hy.2)))
          (not_latticeSegmentsCross_symm hc)
      · exact ih' e₁ he₁ e₂ he₂

end Papers.arxiv_2311_03011
